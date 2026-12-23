/-
Arching inside a patch.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Arching

/-!
# Arching inside a patch

When a patch is obtained from another by putting the arched tetrahedron in the place of one of
its tetrahedra, which is a finite check, it assembles in every surrounding to an arching of the
gluing assembled from the other.  Positions off a patch are reached by singling out their
tetrahedron, and there a replacement of the patch commutes with arching.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

variable {α α' B τ : Type}

section Substitution

variable [DecidableEq α] (P : Patch α B) (P' : Patch α' B) (s : α) (ρ : Perm (Fin 4))
  (E : {a // a ≠ s} ⊕ Fin 3 ≃ α')

/-- Where a face or port goes when the tetrahedron `s` gives way to the arched tetrahedron, with
the relabelling. -/
def archedFace : α × Fin 4 ⊕ B → (α' × Fin 4 ⊕ B) × Perm (Fin 4)
  | .inr b => (.inr b, 1)
  | .inl (a, c) =>
    if h : a = s then
      (.inl (E (.inr (archedTetrahedron.portFace (ρ c)).1), (archedTetrahedron.portFace (ρ c)).2),
        archedTetrahedron.map (.inr (ρ c)) * swap (ρ c) 3 * ρ)
    else (.inl (E (.inl ⟨a, h⟩), c), 1)

/-- `P'` is `P` with the arched tetrahedron in the place of `s`, whose corners `ρ` renames. -/
def IsArchedAt : Prop :=
  (∀ x, P'.partner (archedFace s ρ E x).1 = (archedFace s ρ E (P.partner x)).1 ∧
    P'.map (archedFace s ρ E x).1 =
      (archedFace s ρ E (P.partner x)).2 * P.map x * (archedFace (B := B) s ρ E x).2⁻¹) ∧
    ∀ g h : Fin 3 × Fin 4, archedTetrahedron.partner (.inl g) = .inl h →
      P'.partner (.inl (E (.inr g.1), g.2)) = .inl (E (.inr h.1), h.2) ∧
        P'.map (.inl (E (.inr g.1), g.2)) = archedTetrahedron.map (.inl g)

instance [Fintype α] [DecidableEq α'] [Fintype B] [DecidableEq B] :
    Decidable (P.IsArchedAt P' s ρ E) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {P P' s ρ E}

/-- A patch with an arched tetrahedron assembles to an arched gluing. -/
theorem IsArchedAt.isArching (h : P.IsArchedAt P' s ρ E) (C : Context τ B) {i j : Fin 4}
    (hi : ρ i = 0) (hj : ρ j = 1) :
    (P.assemble C).IsArching (.inr s, i, j) (P'.assemble C) := by
  obtain ⟨h1, h2⟩ := h
  let e : τ ⊕ α ≃ (τ ⊕ {a // a ≠ s}) ⊕ Fin 1 :=
    { toFun := Sum.elim (fun t => .inl (.inl t))
        fun a => if h : a = s then .inr 0 else .inl (.inr ⟨a, h⟩)
      invFun := Sum.elim (Sum.map id Subtype.val) fun _ => .inr s
      left_inv := by
        rintro (t | a)
        · rfl
        · by_cases h : a = s <;> simp [h]
      right_inv := by
        rintro ((t | ⟨a, h⟩) | k)
        · rfl
        · simp [h]
        · simp [Subsingleton.elim k 0] }
  let π : τ ⊕ α → Perm (Fin 4) := Sum.elim (fun _ => 1) fun a => if a = s then ρ else 1
  obtain ⟨D, hD⟩ := tetrahedron.exists_eq_assemble ((P.assemble C).relabel e π) fun k g hg => by
    simp [tetrahedron] at hg
  refine ⟨_, e, π, D, hD, by simp [pairMap, e, π, hi, hj], ?_⟩
  let E' : τ ⊕ α' ≃ (τ ⊕ {a // a ≠ s}) ⊕ Fin 3 :=
    ((Equiv.refl τ).sumCongr E.symm).trans (sumAssoc _ _ _).symm
  suffices (P'.assemble C).relabel E' (fun _ => 1) = archedTetrahedron.assemble D by
    exact this ▸ isIso_relabel _ _ _
  let M : (τ ⊕ α) × Fin 4 → ((τ ⊕ α') × Fin 4) × Perm (Fin 4) := fun f =>
    Sum.elim (fun t => ((Sum.inl t, f.2), 1))
      (fun a => ((Sum.inr (if h : a = s then E (.inr (archedTetrahedron.portFace (ρ f.2)).1)
          else E (.inl ⟨a, h⟩)), if a = s then (archedTetrahedron.portFace (ρ f.2)).2 else f.2),
        if a = s then archedTetrahedron.map (.inr (ρ f.2)) * swap (ρ f.2) 3 * ρ else 1)) f.1
  have hM : ∀ a c, archedFace (B := B) s ρ E (.inl (a, c)) =
      (.inl ((if h : a = s then E (.inr (archedTetrahedron.portFace (ρ c)).1)
        else E (.inl ⟨a, h⟩)), if a = s then (archedTetrahedron.portFace (ρ c)).2 else c),
        if a = s then archedTetrahedron.map (.inr (ρ c)) * swap (ρ c) 3 * ρ else 1) := fun a c => by
    by_cases h : a = s <;> simp [archedFace, h]
  have hfaces : ∀ f, (P'.assemble C).partner (M f).1 = (M ((P.assemble C).partner f)).1 ∧
      (P'.assemble C).vertexMap (M f).1 =
        (M ((P.assemble C).partner f)).2 * (P.assemble C).vertexMap f * (M f).2⁻¹ := by
    have hemb : ∀ x : τ × Fin 4 ⊕ B,
        P'.embed x = ((M (P.embed x).1).1, (M (P.embed x).1).2 * (P.embed x).2) := by
      rintro (f | b)
      · simp [embed, M]
      · obtain ⟨k1, k2⟩ := h1 (.inr b)
        rw [← P.inl_portFace, hM] at k1 k2
        have e1 : (archedFace s ρ E (.inr b : α × Fin 4 ⊕ B)).1 = .inr b := rfl
        rw [e1] at k1 k2
        have hf : P'.portFace b = _ := Sum.inl_injective ((P'.inl_portFace b).trans k1)
        simp only [embed, hf, k2, M, Sum.elim_inr]
        simp [archedFace]
    intro f
    rcases hc : P.classify f with ⟨x, p⟩ | ⟨g, p⟩
    · obtain rfl : (P.embed x).1 = f := congrArg Prod.fst (P.embed_of_classify hc)
      obtain ⟨c1, c2⟩ := P.assemble_embed C x
      obtain ⟨d1, d2⟩ := P'.assemble_embed C x
      rw [hemb, hemb] at d1 d2
      rw [c1, c2]
      exact ⟨d1, d2.trans (by simp [mul_assoc])⟩
    · obtain ⟨t | a, c⟩ := f
      · simp [classify] at hc
      cases hp : P.partner (.inl (a, c)) with
      | inr b => simp [classify, hp] at hc
      | inl k =>
        obtain ⟨k1, k2⟩ := h1 (.inl (a, c))
        rw [hp, hM, hM] at k1 k2
        obtain ⟨c1, c2⟩ := P.assemble_inner C hp
        obtain ⟨d1, d2⟩ := P'.assemble_inner C k1
        simp only at c1 c2 d1 d2
        simp only [M, Sum.elim_inr, c1, c2]
        exact ⟨d1, d2.trans k2⟩
  refine archedTetrahedron.eq_assemble D _ (fun k g hg => ?_) fun x => ?_
  · obtain ⟨k1, k2⟩ := h2 k g hg
    obtain ⟨d1, d2⟩ := P'.assemble_inner C k1
    simp only at d1 d2
    have hk : E'.symm (.inr k.1) = .inr (E (.inr k.1)) := by simp [E']
    simp only [relabel, inv_one, Perm.one_apply, hk, d1, d2]
    exact ⟨by simp [E'], by simp [k2]⟩
  · have key : ∀ x : (τ ⊕ {a // a ≠ s}) × Fin 4 ⊕ Fin 4,
        (M (e.symm (tetrahedron.embed x).1.1,
          (π (e.symm (tetrahedron.embed x).1.1))⁻¹ (tetrahedron.embed x).1.2)).1 =
            (E'.symm (archedTetrahedron.embed x).1.1, (archedTetrahedron.embed x).1.2) ∧
          (M (e.symm (tetrahedron.embed x).1.1,
            (π (e.symm (tetrahedron.embed x).1.1))⁻¹ (tetrahedron.embed x).1.2)).2 *
              (π (e.symm (tetrahedron.embed x).1.1))⁻¹ * (tetrahedron.embed x).2 =
            (archedTetrahedron.embed x).2 := by
      rintro (⟨t | ⟨a, h⟩, c⟩ | b)
      · simp [embed, e, π, M, E']
      · simp [embed, e, π, M, E', h]
      · have hf : tetrahedron.portFace b = (0, b) :=
          Sum.inl_injective (tetrahedron.inl_portFace b)
        have hm : tetrahedron.map (.inr b) = swap b 3 := rfl
        simp [embed, hf, hm, e, π, M, E', mul_assoc]
    obtain ⟨a1, a2⟩ := key x
    obtain ⟨b1, b2⟩ := key (D.partner x)
    obtain ⟨t1, t2⟩ := tetrahedron.assemble_embed D x
    rw [← hD] at t1 t2
    simp only [relabel] at t1 t2
    obtain ⟨f1, f2⟩ := hfaces (e.symm (tetrahedron.embed x).1.1,
      (π (e.symm (tetrahedron.embed x).1.1))⁻¹ (tetrahedron.embed x).1.2)
    generalize hg : (P.assemble C).partner (e.symm (tetrahedron.embed x).1.1,
      (π (e.symm (tetrahedron.embed x).1.1))⁻¹ (tetrahedron.embed x).1.2) = g at t1 t2 f1 f2
    rw [← t1] at b1 b2
    simp only [e.symm_apply_apply, Perm.inv_def, Equiv.symm_apply_apply] at b1 b2
    simp only [relabel, inv_one, Perm.one_apply, one_mul, mul_one]
    rw [← a1, f1, f2, ← b2, ← a2]
    refine ⟨by simp [b1], ?_⟩
    simp only [← Perm.inv_def] at t2 ⊢
    have t2' := mul_inv_eq_iff_eq_mul.1 t2
    rw [← eq_inv_mul_iff_mul_eq] at t2'
    rw [t2']
    simp [mul_assoc]

end Substitution

/-- The tetrahedra of a patch and an arched tetrahedron next to it. -/
def besideEquiv : {a : α ⊕ Fin 1 // a ≠ .inr 0} ⊕ Fin 3 ≃ α ⊕ Fin 3 where
  toFun
    | .inl ⟨.inl a, _⟩ => .inl a
    | .inl ⟨.inr k, h⟩ => absurd (congrArg Sum.inr (Subsingleton.elim k 0)) h
    | .inr k => .inr k
  invFun := Sum.map (fun a => ⟨.inl a, Sum.inl_ne_inr⟩) id
  left_inv := by
    rintro (⟨a | k, h⟩ | k)
    · rfl
    · exact absurd (congrArg Sum.inr (Subsingleton.elim k 0)) h
    · rfl
  right_inv := by rintro (a | k) <;> rfl

/-- A tetrahedron beside a patch gives way to an arched tetrahedron beside it. -/
theorem isArchedAt_union [DecidableEq α] (P : Patch α B) :
    (P.union tetrahedron).IsArchedAt (P.union archedTetrahedron) (.inr 0) 1 besideEquiv := by
  have hT : ∀ i, tetrahedron.portFace i = (0, i) := fun i =>
    Sum.inl_injective (tetrahedron.inl_portFace i)
  have hA : ∀ i, archedTetrahedron.partner (.inl (archedTetrahedron.portFace i)) = .inr i ∧
      archedTetrahedron.map (.inl (archedTetrahedron.portFace i)) =
        (archedTetrahedron.map (.inr i))⁻¹ := fun i => by
    rw [archedTetrahedron.inl_portFace, archedTetrahedron.partner_partner,
      archedTetrahedron.map_partner]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, fun g h hgh => ⟨by simp [union, besideEquiv, hgh], by simp [union, besideEquiv]⟩⟩
  rintro (⟨a | k, c⟩ | b | i)
  · cases hp : P.partner (.inl (a, c)) <;> simp [archedFace, union, besideEquiv, hp]
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    simp [archedFace, union, besideEquiv, tetrahedron, hA]
  · simp [archedFace, union, besideEquiv]
  · simp [archedFace, union, besideEquiv, hT]
    simp [tetrahedron]

/-- Arching a position off a patch. -/
theorem isArching_outside [DecidableEq α] [DecidableEq τ] (P : Patch α B) (C : Context τ B)
    (t : τ) {i j : Fin 4} {ρ : Perm (Fin 4)} (hi : ρ i = 0) (hj : ρ j = 1) :
    (P.assemble C).IsArching (.inl t, i, j)
      ((P.union archedTetrahedron).assemble (C.singleOut t ρ⁻¹)) := by
  refine IsArching.of_relabel (e := singleOutTetrahedra t)
    (π := Sum.elim (fun s => if s = t then (ρ⁻¹)⁻¹ else 1) fun _ => 1) ?_
  rw [P.relabel_assemble_singleOut t ρ⁻¹]
  have e : pairMap (singleOutTetrahedra (α := α) t)
      (Sum.elim (fun s => if s = t then (ρ⁻¹)⁻¹ else 1) fun _ => 1)
      (.inl t, i, j) = (.inr (.inr 0), 0, 1) := by
    simp [pairMap, singleOutTetrahedra, hi, hj]
  rw [e]
  exact (isArchedAt_union P).isArching _ rfl rfl

end Patch

/-- Archings at one position off two exchangeable patches are equivalent. -/
theorem IsArching.moveEquivalent_outside {α α' B τ σ σ' : Type} {P : Patch α B} {Q : Patch α' B}
    {C : Context τ B} {t : τ} {i j : Fin 4} (hij : i ≠ j) [DecidableEq τ]
    (h : ∀ π : Perm (Fin 4), ((P.union Patch.archedTetrahedron).assemble
      (C.singleOut t π)).MoveEquivalent ((Q.union Patch.archedTetrahedron).assemble (C.singleOut t π)))
    {L : TetrahedralGluing σ} {L' : TetrahedralGluing σ'}
    (hL : (P.assemble C).IsArching (.inl t, i, j) L)
    (hL' : (Q.assemble C).IsArching (.inl t, i, j) L') : L.MoveEquivalent L' := by
  classical
  have key : ∀ i j : Fin 4, i ≠ j → ∃ ρ : Perm (Fin 4), ρ i = 0 ∧ ρ j = 1 := by decide
  obtain ⟨ρ, hi, hj⟩ := key i j hij
  exact ((hL.moveEquivalent (P.isArching_outside C t hi hj)).trans (h _)).trans
    ((Q.isArching_outside C t hi hj).moveEquivalent hL')

end TetrahedralGluing
