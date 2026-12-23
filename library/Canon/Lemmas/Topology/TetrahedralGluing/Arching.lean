/-
Gluings with an arch inserted at a position.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.ArchCertificates
import Canon.Lemmas.Topology.TetrahedralGluing.ArchedTetrahedron
import Canon.Lemmas.Topology.TetrahedralGluing.PositionRelation
import Canon.Lemmas.Topology.TetrahedralGluing.Transport

/-!
# Arching a position

Arching a position replaces its tetrahedron by the arched tetrahedron, so that the ends of the
position become one vertex.  Up to moves the result depends on the position alone, is the same
for the reversed position, and is kept by relabellings.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

variable {α α' B : Type} {b n m : ℕ}

/-- Patches carried to the two ends of a certified sequence of moves are equivalent. -/
theorem MoveEquivalent.of_isPath {P : Patch α B} {Q : Patch α' B} {T U I : List ℕ}
    {s : List MoveCode} (h : IsPath b n T s m U I) (hT : IsTable n b T) (hU : IsTable m b U)
    {eP : α ≃ Fin n} {πP : α → Perm (Fin 4)} {eQ : α' ≃ Fin m} {πQ : α' → Perm (Fin 4)}
    {p : B ≃ Fin b} {r : B → Perm (Fin 4)} (hr : ∀ c, r c 3 = 3)
    (hP : P.IsCarriedTo (ofTable n b T hT) eP πP p r)
    (hQ : Q.IsCarriedTo (ofTable m b U hU) eQ πQ p r) : P.MoveEquivalent Q := fun τ C =>
  (h.moveEquivalent hT hU τ _).congr (hP.isIso_assemble hr C (.refl τ) fun _ => 1).symm
    (hQ.isIso_assemble hr C (.refl τ) fun _ => 1).symm

/-- The frames of the ports of a tetrahedron when its labels are permuted. -/
def cornerFrame (s : Perm (Fin 4)) (i : Fin 4) : Perm (Fin 4) :=
  swap (s i) 3 * s * swap i 3

/-- The frames keep the labels of the ports. -/
theorem cornerFrame_three (s : Perm (Fin 4)) (i : Fin 4) : cornerFrame s i 3 = 3 := by
  simp [cornerFrame]

/-- A permutation of the labels carries the tetrahedron to itself. -/
theorem isCarriedTo_tetrahedron (s : Perm (Fin 4)) :
    tetrahedron.IsCarriedTo tetrahedron (.refl _) (fun _ => s) s (cornerFrame s) := by
  revert s
  decide +kernel

end Patch

variable {σ σ' σ'' ρ : Type} {K : TetrahedralGluing σ} {L : TetrahedralGluing σ'}
  {L' : TetrahedralGluing σ''}

/-- Surroundings carried along identities are unchanged. -/
theorem carryContext_refl {τ B : Type} (C : Context τ B) :
    C.carryContext (.refl τ) (fun _ => 1) (.refl B) (fun _ => 1) (fun _ => rfl) = C := by
  have he : ∀ x, faceEquiv (.refl τ) (fun _ => 1) (.refl B) x = x := by rintro (f | b) <;> rfl
  have hr : ∀ x : τ × Fin 4 ⊕ B, faceFrame (fun _ => 1) (fun _ => 1) x = 1 := by
    rintro (f | b) <;> rfl
  have hs : ∀ x, (faceEquiv (.refl τ) (fun _ => 1) (.refl B)).symm x = x := fun x =>
    (Equiv.symm_apply_eq _).2 (he x).symm
  refine Pairing.ext (fun x => ?_) fun x => ?_ <;>
    simp [Pairing.carryContext, Pairing.transport, he, hr, hs]

/-- Relabelling twice is relabelling once. -/
theorem relabel_relabel (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4))
    (e' : σ' ≃ σ'') (π' : σ' → Perm (Fin 4)) :
    (K.relabel e π).relabel e' π' = K.relabel (e.trans e') fun s => π' (e s) * π s :=
  Patch.gluing_ext (fun f => by simp [relabel]) fun f => by simp [relabel, mul_assoc]

/-- A bijection of sums that respects the right summands is a sum of bijections. -/
theorem exists_eq_sumCongr {A B X Y : Type} (f : A ⊕ X ≃ B ⊕ Y) (h : X ≃ Y)
    (hf : ∀ x, f (.inr x) = .inr (h x)) : ∃ g : A ≃ B, f = g.sumCongr h := by
  have hf' : ∀ y, f.symm (.inr y) = .inr (h.symm y) := fun y =>
    f.symm_apply_eq.2 (by rw [hf, h.apply_symm_apply])
  have key : ∀ {A B X Y : Type} (f : A ⊕ X ≃ B ⊕ Y) (h : X ≃ Y),
      (∀ x, f (.inr x) = .inr (h x)) → ∀ a, ∃ b, f (.inl a) = .inl b := fun f h hf a => by
    rcases hfa : f (.inl a) with b | y
    · exact ⟨b, rfl⟩
    · exact absurd (f.injective (hfa.trans (by rw [hf, h.apply_symm_apply] :
        Sum.inr y = f (.inr (h.symm y))))) (by simp)
  choose g hg using key f h hf
  choose g' hg' using key f.symm h.symm hf'
  refine ⟨⟨g, g', fun a => ?_, fun a => ?_⟩, Equiv.ext fun u => ?_⟩
  · exact Sum.inl_injective (((hg' _).symm.trans (congrArg f.symm (hg a).symm)).trans
      (f.symm_apply_apply _))
  · exact Sum.inl_injective (((hg _).symm.trans (congrArg f (hg' a).symm)).trans
      (f.apply_symm_apply _))
  · rcases u with a | x
    exacts [hg a, hf x]

open Patch in
/-- A relabelling of the tetrahedron that fixes the corners `0` and `1` carries the arched
tetrahedron to a patch equivalent to it. -/
theorem Patch.exists_twist {s : Perm (Fin 4)} (hs : s = 1 ∨ s = Equiv.swap 2 3) :
    ∃ A : Patch (Fin 3) (Fin 4),
      archedTetrahedron.IsCarriedTo A (.refl _) (fun _ => 1) s (cornerFrame s) ∧
        A.MoveEquivalent archedTetrahedron := by
  rcases hs with rfl | rfl
  · exact ⟨archedTetrahedron, by decide +kernel, fun _ _ => TetrahedralGluing.MoveEquivalent.refl _⟩
  have hT : IsTable 3 4 [307, 198, 361, 168, 126, 102, 240, 72, 30, 317, 144, 336, 13, 219, 264,
      49] := by decide +kernel
  have hU : IsTable 3 4 [306, 198, 337, 168, 126, 102, 240, 72, 30, 316, 144, 360, 18, 220, 49,
      264] := by decide +kernel
  refine ⟨ofTable 3 4 _ hT, by revert hT; decide +kernel,
    (archedTetrahedron_twist_isPath.moveEquivalent hT hU).trans fun τ C => ?_⟩
  have hB : archedTetrahedron.IsCarriedTo (ofTable 3 4 _ hU) (.refl _) (fun _ => 1)
      (.refl _) (fun _ => 1) := by revert hU; decide +kernel
  have := hB.isIso_assemble (fun _ => rfl) C (.refl τ) fun _ => 1
  rw [carryContext_refl] at this
  exact .of_isIso this.symm

open Patch in
/-- `L` is `K` with an arch inserted at the position `x`. -/
def IsArching (K : TetrahedralGluing σ) (x : σ × Fin 4 × Fin 4) (L : TetrahedralGluing σ') :
    Prop :=
  ∃ (τ : Type) (e : σ ≃ τ ⊕ Fin 1) (π : σ → Perm (Fin 4)) (C : Context τ (Fin 4)),
    K.relabel e π = tetrahedron.assemble C ∧ pairMap e π x = (.inr 0, 0, 1) ∧
      L.IsIso (archedTetrahedron.assemble C)

/-- Every position can be arched. -/
theorem exists_isArching (K : TetrahedralGluing σ) {x : σ × Fin 4 × Fin 4}
    (hx : ¬IsVertexPair x) :
    ∃ (σ' : Type) (L : TetrahedralGluing σ'), K.IsArching x L := by
  obtain ⟨t, i, j⟩ := x
  have key : ∀ i j : Fin 4, i ≠ j → ∃ ρ : Perm (Fin 4), ρ i = 0 ∧ ρ j = 1 := by decide
  obtain ⟨ρ, hi, hj⟩ := key i j hx
  obtain ⟨τ, e, π, C, hC, e0, p0, -⟩ := K.exists_relabel_eq_tetrahedron t ρ
  exact ⟨_, Patch.archedTetrahedron.assemble C, τ, e, π, C, hC,
    by simp [pairMap, e0, p0, hi, hj], IsIso.refl _⟩

/-- An arching of a finite gluing is finite. -/
theorem IsArching.finite [Finite σ] {x : σ × Fin 4 × Fin 4} (h : K.IsArching x L) : Finite σ' := by
  obtain ⟨τ, e, π, C, -, -, f, -⟩ := h
  have : Finite (τ ⊕ Fin 1) := Finite.of_equiv _ e
  have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 1))
  exact Finite.of_equiv _ f.symm

/-- An arched gluing may be replaced by an isomorphic one. -/
theorem IsArching.congr {x : σ × Fin 4 × Fin 4} (h : K.IsArching x L) (hL : L.IsIso L') :
    K.IsArching x L' := by
  obtain ⟨τ, e, π, C, hC, hx, hLC⟩ := h
  exact ⟨τ, e, π, C, hC, hx, hL.symm.trans hLC⟩

/-- Arching a relabelled gluing is arching the gluing. -/
theorem IsArching.of_relabel {x : σ × Fin 4 × Fin 4} {e : σ ≃ ρ} {π : σ → Perm (Fin 4)}
    (h : (K.relabel e π).IsArching (pairMap e π x) L) : K.IsArching x L := by
  obtain ⟨τ, e', π', C, hC, hx, hL⟩ := h
  exact ⟨τ, e.trans e', fun s => π' (e s) * π s, C, by rw [← hC, relabel_relabel],
    by rw [← hx]; rfl, hL⟩

/-- Arching at the reversed position gives the same. -/
theorem IsArching.swap {t : σ} {i j : Fin 4} (h : K.IsArching (t, i, j) L) :
    K.IsArching (t, j, i) L := by
  obtain ⟨τ, e, π, C, hC, hx, hL⟩ := h
  let s : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hT := Patch.isCarriedTo_tetrahedron s
  have hA : Patch.archedTetrahedron.IsCarriedTo Patch.archedTetrahedron
      (Equiv.swap 0 2) ![s, Equiv.swap 0 1 * Equiv.swap 2 3, s] s (Patch.cornerFrame s) := by
    decide +kernel
  let e' : τ ⊕ Fin 1 ≃ τ ⊕ Fin 1 := (Equiv.refl τ).sumCongr (.refl _)
  let π' : τ ⊕ Fin 1 → Perm (Fin 4) := Sum.elim (fun _ => 1) fun _ => s
  refine ⟨τ, e.trans e', fun u => π' (e u) * π u,
    C.carryContext (.refl τ) (fun _ => 1) s (Patch.cornerFrame s) (Patch.cornerFrame_three s),
    ?_, ?_, hL.trans (hA.isIso_assemble _ C (.refl τ) fun _ => 1)⟩
  · rw [← relabel_relabel, hC]
    exact hT.relabel_assemble _ C (.refl τ) fun _ => 1
  · simp only [pairMap, Prod.mk.injEq] at hx
    obtain ⟨h0, h1, h2⟩ := hx
    simp [pairMap, e', π', h0, h1, h2, s, swap_apply_of_ne_of_ne]

/-- Two archings of one position are equivalent. -/
theorem IsArching.moveEquivalent {x : σ × Fin 4 × Fin 4} (h : K.IsArching x L)
    (h' : K.IsArching x L') : L.MoveEquivalent L' := by
  obtain ⟨τ, e, π, C, hC, hx, hL⟩ := h
  obtain ⟨τ', e', π', C', hC', hx', hL'⟩ := h'
  simp only [pairMap, Prod.mk.injEq] at hx hx'
  obtain ⟨h0, h1, h2⟩ := hx
  obtain ⟨h0', h1', h2'⟩ := hx'
  let f := e.symm.trans e'
  have f0 : f (.inr 0) = .inr 0 := by simp [f, ← h0, h0']
  obtain ⟨g, hg⟩ := exists_eq_sumCongr f (.refl _) fun i => by rw [Subsingleton.elim i 0]; exact f0
  let ω : τ ⊕ Fin 1 → Perm (Fin 4) := fun u => π' (e.symm u) * (π (e.symm u))⁻¹
  let s := ω (.inr 0)
  have hs : s = 1 ∨ s = Equiv.swap 2 3 := by
    have key : ∀ q : Perm (Fin 4), q 0 = 0 → q 1 = 1 → q = 1 ∨ q = Equiv.swap 2 3 := by decide
    have et : e.symm (.inr 0) = x.1 := by rw [← h0, e.symm_apply_apply]
    refine key s ?_ ?_
    · simp [s, ω, et, ← h1, h1']
    · simp [s, ω, et, ← h2, h2']
  have hω : ω = Sum.elim (fun a => ω (.inl a)) fun _ => s := by
    funext u
    rcases u with a | i
    · rfl
    · simp [s, Subsingleton.elim i 0]
  have hC'' : C' = C.carryContext g (fun a => ω (.inl a)) s (Patch.cornerFrame s)
      (Patch.cornerFrame_three s) := by
    refine Patch.tetrahedron.assemble_injective ?_
    rw [← (Patch.isCarriedTo_tetrahedron s).relabel_assemble, ← hC, relabel_relabel, ← hω, ← hg,
      ← hC']
    congr 1
    · exact Equiv.ext fun u => by simp [f]
    · funext u; simp [ω]
  refine ((MoveEquivalent.of_isIso hL).trans ?_).trans (MoveEquivalent.of_isIso hL'.symm)
  rw [hC'']
  obtain ⟨A, hA, hAC⟩ := Patch.exists_twist hs
  exact (MoveEquivalent.of_isIso
    (hA.isIso_assemble (Patch.cornerFrame_three _) C g fun a => ω (.inl a))).trans (hAC _ _)

end TetrahedralGluing
