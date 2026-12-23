/-
The graphs obtained by joining two 3-graphs at two deleted vertices.
-/
import Canon.Combinatorics.RibbonThreeGraph.VertexProduct
import Canon.Lemmas.RibbonThreeGraph.Model
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-!
# Joining two 3-graphs at two vertices

When a vertex without a loop is deleted from each of two 3-graphs, the half-edges that are left,
with the pairing that joins the free ends through a permutation `σ`, form a graph, whose class
in the space of 3-graphs is `glueClass`. It is the class of every 3-graph that is a vertex
gluing in the sense of `RibbonThreeGraph.IsVertexGluing`; `signedSum` is the sum over the six
permutations, with the signs of the vertex product.

## Main results

* `RibbonThreeGraph.IsVertexGluing.mk_eq`: the class of a vertex gluing.
* `RibbonThreeGraph.signedSum_comm`, `signedSum_rot`: symmetry in the two graphs, and
  independence of the half-edge from which the free ends at a vertex are numbered.
-/

open FockGoncharov

namespace RibbonThreeGraph

variable {E E₁ E₂ : Type*} [Finite E] [Finite E₁] [Finite E₂]

omit [Finite E] in
/-- The other end of the other end is the half-edge itself. -/
theorem otherEnd_invol (d : E × Bool) : otherEnd (otherEnd d) = d := by
  rcases d with ⟨e, _ | _⟩ <;> rfl

omit [Finite E] in
/-- The two half-edges of an edge are different. -/
theorem otherEnd_ne (d : E × Bool) : otherEnd d ≠ d := by
  rcases d with ⟨e, _ | _⟩ <;> exact fun h => nomatch congrArg Prod.snd h

/-- The half-edges at the vertex of `d` are the three images of `d` under powers of the
rotation. -/
theorem sameCycle_iff_exists_pow (G : RibbonThreeGraph E) (d a : E × Bool) :
    G.rot.SameCycle d a ↔ ∃ i : Fin 3, (G.rot ^ (i : ℕ)) d = a := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    have h3 : G.rot ^ 3 = 1 := Equiv.ext fun x => G.rot_rot_rot x
    refine ⟨⟨n % 3, Nat.mod_lt _ (by omega)⟩, ?_⟩
    conv_rhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, h3, one_pow, mul_one]
  · rintro ⟨i, rfl⟩
    exact G.toTrivalentRibbonGraph.sameCycle_rot_pow d i

/-- The free end number `i` left by deleting the vertex of `d`. -/
def freeEnd (G : RibbonThreeGraph E) (d : E × Bool) (i : Fin 3) : E × Bool :=
  otherEnd ((G.rot ^ (i : ℕ)) d)

/-- The free ends are different. -/
theorem freeEnd_injective (G : RibbonThreeGraph E) (d : E × Bool) :
    Function.Injective (G.freeEnd d) := fun _ _ h =>
  G.toTrivalentRibbonGraph.rot_pow_injective d (otherEnd.injective h)

/-- Numbering from the next half-edge shifts the numbers of the free ends by one. -/
theorem freeEnd_rot (G : RibbonThreeGraph E) (d : E × Bool) (i : Fin 3) :
    G.freeEnd (G.rot d) i = G.freeEnd d (i + 1) := by
  have h3 := G.rot_rot_rot d
  fin_cases i
  · rfl
  · rfl
  · change otherEnd (G.rot (G.rot (G.rot d))) = otherEnd d
    rw [h3]

/-- There is no loop at the vertex of `d`: no free end lies at this vertex. -/
def IsLoopFreeAt (G : RibbonThreeGraph E) (d : E × Bool) : Prop :=
  ∀ i : Fin 3, ¬G.rot.SameCycle d (G.freeEnd d i)

/-- Being free of loops is a property of the vertex, not of the half-edge at it. -/
theorem isLoopFreeAt_rot_iff (G : RibbonThreeGraph E) (d : E × Bool) :
    G.IsLoopFreeAt (G.rot d) ↔ G.IsLoopFreeAt d := by
  simp only [IsLoopFreeAt, freeEnd_rot, Equiv.Perm.sameCycle_apply_left]
  exact (Equiv.addRight (1 : Fin 3)).forall_congr_left.trans
    (forall_congr' fun i => by simp [Equiv.addRight])

/-- Two of three numbers leave a third one. -/
theorem exists_third_fin_three : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by
  decide

/-- A number different from the third one is one of the two others. -/
theorem eq_or_eq_of_ne_third :
    ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j → l ≠ k → l = i ∨ l = j := by
  decide

/-- A 3-graph without a bridge has no loop: the third edge at the vertex of a loop is a
bridge. -/
theorem isLoopFreeAt_of_not_hasBridge (G : RibbonThreeGraph E) (h : ¬G.HasBridge)
    (d : E × Bool) : G.IsLoopFreeAt d := by
  intro i hi
  obtain ⟨j, hj⟩ := (G.sameCycle_iff_exists_pow d _).1 hi
  have hij : i ≠ j := fun e => otherEnd_ne ((G.rot ^ (i : ℕ)) d) (by
    rw [← e] at hj
    exact hj.symm)
  obtain ⟨k, hki, hkj⟩ := exists_third_fin_three i j hij
  refine h ⟨((G.rot ^ (k : ℕ)) d).1, fun hall => ?_⟩
  have hclosed : ∀ a b, G.rot.SameCycle d a →
      (b = G.rot a ∨ (b = otherEnd a ∧ a.1 ≠ ((G.rot ^ (k : ℕ)) d).1)) → G.rot.SameCycle d b := by
    rintro a b ha (rfl | ⟨rfl, hne⟩)
    · exact ha.apply_right
    · obtain ⟨l, rfl⟩ := (G.sameCycle_iff_exists_pow d a).1 ha
      have hl := eq_or_eq_of_ne_third i j k l hij hki hkj fun e => hne (by rw [e])
      rcases hl with rfl | rfl
      · exact hi
      · rw [show (G.rot ^ (l : ℕ)) d = otherEnd ((G.rot ^ (i : ℕ)) d) from hj, otherEnd_invol]
        exact G.toTrivalentRibbonGraph.sameCycle_rot_pow d i
  have hreach := hall d (G.freeEnd d k)
  have hk : G.rot.SameCycle d (G.freeEnd d k) := by
    clear hkj hki
    generalize G.freeEnd d k = t at hreach
    induction hreach with
    | refl => exact Equiv.Perm.SameCycle.refl _ _
    | tail _ hab ih => exact hclosed _ _ ih hab
  obtain ⟨l, hl⟩ := (G.sameCycle_iff_exists_pow d _).1 hk
  have hlk : otherEnd ((G.rot ^ (l : ℕ)) d) = (G.rot ^ (k : ℕ)) d := by
    rw [hl, freeEnd, otherEnd_invol]
  have hlne : l ≠ k := fun e => otherEnd_ne _ (by rw [e] at hlk; exact hlk)
  have hl' := eq_or_eq_of_ne_third i j k l hij hki hkj hlne
  rcases hl' with rfl | rfl
  · exact hkj (G.toTrivalentRibbonGraph.rot_pow_injective d (hlk.symm.trans hj.symm))
  · apply hki
    refine G.toTrivalentRibbonGraph.rot_pow_injective d (hlk.symm.trans ?_)
    rw [hj, freeEnd, otherEnd_invol]

variable (G₁ : RibbonThreeGraph E₁) (G₂ : RibbonThreeGraph E₂) (d₁ : E₁ × Bool)
  (d₂ : E₂ × Bool)

/-- A half-edge is kept by the gluing when it lies at neither of the two deleted vertices. -/
def IsKept : (E₁ × Bool) ⊕ (E₂ × Bool) → Prop :=
  Sum.elim (fun a => ¬G₁.rot.SameCycle d₁ a) fun b => ¬G₂.rot.SameCycle d₂ b

/-- The half-edges of the glued graph. -/
abbrev Kept : Type _ :=
  {x : (E₁ × Bool) ⊕ (E₂ × Bool) // IsKept G₁ G₂ d₁ d₂ x}

/-- The rotation of the glued graph. -/
def keptRot : Equiv.Perm (Kept G₁ G₂ d₁ d₂) :=
  Equiv.subtypeEquiv (Equiv.sumCongr G₁.rot G₂.rot) fun x => by
    cases x <;> simp [IsKept]

/-- The rotation of the glued graph is that of the two graphs. -/
theorem keptRot_val (x : Kept G₁ G₂ d₁ d₂) :
    (keptRot G₁ G₂ d₁ d₂ x).1 = Sum.map G₁.rot G₂.rot x.1 :=
  rfl

open Classical in
/-- The other half-edge in the glued graph: the other end, except that the free end number `i`
of `G₁` is paired with the free end number `σ i` of `G₂`. -/
noncomputable def glueMap (σ : Equiv.Perm (Fin 3)) :
    (E₁ × Bool) ⊕ (E₂ × Bool) → (E₁ × Bool) ⊕ (E₂ × Bool) :=
  Sum.elim
    (fun a => if h : ∃ i, G₁.freeEnd d₁ i = a then .inr (G₂.freeEnd d₂ (σ h.choose))
      else .inl (otherEnd a))
    fun b => if h : ∃ i, G₂.freeEnd d₂ i = b then .inl (G₁.freeEnd d₁ (σ.symm h.choose))
      else .inr (otherEnd b)

variable {G₁ G₂ d₁ d₂}

/-- A free end of the first graph is paired with one of the second. -/
theorem glueMap_freeEnd_left (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    glueMap G₁ G₂ d₁ d₂ σ (.inl (G₁.freeEnd d₁ i)) = .inr (G₂.freeEnd d₂ (σ i)) := by
  have h : ∃ j, G₁.freeEnd d₁ j = G₁.freeEnd d₁ i := ⟨i, rfl⟩
  simp only [glueMap, Sum.elim_inl, dif_pos h]
  rw [G₁.freeEnd_injective d₁ h.choose_spec]

/-- A free end of the second graph is paired with one of the first. -/
theorem glueMap_freeEnd_right (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    glueMap G₁ G₂ d₁ d₂ σ (.inr (G₂.freeEnd d₂ i)) = .inl (G₁.freeEnd d₁ (σ.symm i)) := by
  have h : ∃ j, G₂.freeEnd d₂ j = G₂.freeEnd d₂ i := ⟨i, rfl⟩
  simp only [glueMap, Sum.elim_inr, dif_pos h]
  rw [G₂.freeEnd_injective d₂ h.choose_spec]

/-- A half-edge of the first graph whose edge does not go to the deleted vertex keeps its
partner. -/
theorem glueMap_inl (σ : Equiv.Perm (Fin 3)) {a : E₁ × Bool}
    (ha : ¬G₁.rot.SameCycle d₁ (otherEnd a)) :
    glueMap G₁ G₂ d₁ d₂ σ (.inl a) = .inl (otherEnd a) := by
  have h : ¬∃ i, G₁.freeEnd d₁ i = a := by
    rintro ⟨i, rfl⟩
    exact ha ((G₁.sameCycle_iff_exists_pow _ _).2 ⟨i, (otherEnd_invol _).symm⟩)
  simp only [glueMap, Sum.elim_inl, dif_neg h]

/-- A half-edge of the second graph whose edge does not go to the deleted vertex keeps its
partner. -/
theorem glueMap_inr (σ : Equiv.Perm (Fin 3)) {b : E₂ × Bool}
    (hb : ¬G₂.rot.SameCycle d₂ (otherEnd b)) :
    glueMap G₁ G₂ d₁ d₂ σ (.inr b) = .inr (otherEnd b) := by
  have h : ¬∃ i, G₂.freeEnd d₂ i = b := by
    rintro ⟨i, rfl⟩
    exact hb ((G₂.sameCycle_iff_exists_pow _ _).2 ⟨i, (otherEnd_invol _).symm⟩)
  simp only [glueMap, Sum.elim_inr, dif_neg h]

/-- A half-edge either is a free end or has its partner away from the deleted vertex. -/
theorem exists_freeEnd_or_not_sameCycle (G : RibbonThreeGraph E) (d a : E × Bool) :
    (∃ i, G.freeEnd d i = a) ∨ ¬G.rot.SameCycle d (otherEnd a) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨i, hi⟩ := (G.sameCycle_iff_exists_pow d _).1 (not_not.1 h)
  exact ⟨i, by rw [freeEnd, hi, otherEnd_invol]⟩

/-- At vertices without loops the gluing keeps the kept half-edges and is an involution on
them. -/
theorem glueMap_spec (h₁ : G₁.IsLoopFreeAt d₁) (h₂ : G₂.IsLoopFreeAt d₂)
    (σ : Equiv.Perm (Fin 3)) {x : (E₁ × Bool) ⊕ (E₂ × Bool)} (hx : IsKept G₁ G₂ d₁ d₂ x) :
    IsKept G₁ G₂ d₁ d₂ (glueMap G₁ G₂ d₁ d₂ σ x) ∧
      glueMap G₁ G₂ d₁ d₂ σ (glueMap G₁ G₂ d₁ d₂ σ x) = x := by
  rcases x with a | b
  · rcases G₁.exists_freeEnd_or_not_sameCycle d₁ a with ⟨i, rfl⟩ | ha
    · rw [glueMap_freeEnd_left, glueMap_freeEnd_right, Equiv.symm_apply_apply]
      exact ⟨h₂ _, rfl⟩
    · rw [glueMap_inl σ ha, glueMap_inl σ (by rwa [otherEnd_invol]), otherEnd_invol]
      exact ⟨ha, rfl⟩
  · rcases G₂.exists_freeEnd_or_not_sameCycle d₂ b with ⟨i, rfl⟩ | hb
    · rw [glueMap_freeEnd_right, glueMap_freeEnd_left, Equiv.apply_symm_apply]
      exact ⟨h₁ _, rfl⟩
    · rw [glueMap_inr σ hb, glueMap_inr σ (by rwa [otherEnd_invol]), otherEnd_invol]
      exact ⟨hb, rfl⟩

/-- The edges of the glued graph, at vertices without loops. -/
noncomputable def gluePair (h₁ : G₁.IsLoopFreeAt d₁) (h₂ : G₂.IsLoopFreeAt d₂)
    (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Kept G₁ G₂ d₁ d₂) :=
  Function.Involutive.toPerm
    (fun x => ⟨glueMap G₁ G₂ d₁ d₂ σ x.1, (glueMap_spec h₁ h₂ σ x.2).1⟩)
    fun x => Subtype.ext (glueMap_spec h₁ h₂ σ x.2).2

/-- The edges of the glued graph are given by the gluing. -/
theorem gluePair_val (h₁ : G₁.IsLoopFreeAt d₁) (h₂ : G₂.IsLoopFreeAt d₂)
    (σ : Equiv.Perm (Fin 3)) (x : Kept G₁ G₂ d₁ d₂) :
    (gluePair h₁ h₂ σ x).1 = glueMap G₁ G₂ d₁ d₂ σ x.1 :=
  rfl

variable (R : Type*) [CommRing R] (G₁ G₂ d₁ d₂)

open Classical in
/-- The class of the graph obtained by joining the free ends through `σ`; it is `0` by
definition if one of the deleted vertices has a loop. -/
noncomputable def glueClass (σ : Equiv.Perm (Fin 3)) : Space R :=
  if h : G₁.IsLoopFreeAt d₁ ∧ G₂.IsLoopFreeAt d₂ then
    modelClass R (keptRot G₁ G₂ d₁ d₂) (gluePair h.1 h.2 σ) else 0

/-- The signed sum over the six ways of joining at the vertices of `d₁` and `d₂`. -/
noncomputable def signedSum : Space R :=
  ∑ σ : Equiv.Perm (Fin 3), (vertexGluingSign σ : R) • glueClass G₁ G₂ d₁ d₂ R σ

variable {R G₁ G₂ d₁ d₂}

/-- A 3-graph obtained by joining is isomorphic to the glued graph. -/
theorem IsVertexGluing.isModel {n : ℕ} {Γ : RibbonThreeGraph (Fin n)}
    (h₁ : G₁.IsLoopFreeAt d₁) (h₂ : G₂.IsLoopFreeAt d₂) {σ : Equiv.Perm (Fin 3)}
    (h : IsVertexGluing G₁ d₁ G₂ d₂ σ Γ) :
    IsModel (keptRot G₁ G₂ d₁ d₂) (gluePair h₁ h₂ σ) Γ := by
  obtain ⟨g, hg, hl, hr, hrot, hedge⟩ := h
  have hmem : ∀ x, x ∈ Set.range g ↔ IsKept G₁ G₂ d₁ d₂ x := by
    rintro (a | b)
    exacts [hl a, hr b]
  let f : Fin n × Bool ≃ Kept G₁ G₂ d₁ d₂ :=
    Equiv.ofBijective (fun y => ⟨g y, (hmem _).1 ⟨y, rfl⟩⟩)
      ⟨fun y z e => hg (congrArg Subtype.val e),
        fun x => ((hmem _).2 x.2).imp fun _ e => Subtype.ext e⟩
  refine ⟨f.symm, fun x => ?_, fun x => ?_⟩ <;> obtain ⟨y, rfl⟩ := f.surjective x <;>
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply] <;> apply Subtype.ext
  · change glueMap G₁ G₂ d₁ d₂ σ (g y) = g (otherEnd y)
    rcases hedge y with ⟨a, h1, h2⟩ | ⟨b, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · rw [h1, h2, glueMap_inl σ]
      exact (hl _).1 ⟨_, h2⟩
    · rw [h1, h2, glueMap_inr σ]
      exact (hr _).1 ⟨_, h2⟩
    · rw [h1, h2]
      exact glueMap_freeEnd_left σ i
    · rw [h1, h2]
      exact (glueMap_freeEnd_right σ (σ i)).trans (by rw [Equiv.symm_apply_apply]; rfl)
  · exact (hrot y).symm

/-- The class of a 3-graph obtained by joining. -/
theorem IsVertexGluing.mk_eq {n : ℕ} {Γ : RibbonThreeGraph (Fin n)}
    (h₁ : G₁.IsLoopFreeAt d₁) (h₂ : G₂.IsLoopFreeAt d₂) {σ : Equiv.Perm (Fin 3)}
    (h : IsVertexGluing G₁ d₁ G₂ d₂ σ Γ) :
    Space.mk R Γ = glueClass G₁ G₂ d₁ d₂ R σ := by
  rw [glueClass, dif_pos ⟨h₁, h₂⟩, modelClass_eq (h.isModel h₁ h₂)]

/-- A 3-graph isomorphic to the glued graph is obtained by joining. -/
theorem IsModel.isVertexGluing {n : ℕ} {Γ : RibbonThreeGraph (Fin n)}
    {h₁ : G₁.IsLoopFreeAt d₁} {h₂ : G₂.IsLoopFreeAt d₂} {σ : Equiv.Perm (Fin 3)}
    (h : IsModel (keptRot G₁ G₂ d₁ d₂) (gluePair h₁ h₂ σ) Γ) :
    IsVertexGluing G₁ d₁ G₂ d₂ σ Γ := by
  obtain ⟨f, hfp, hfr⟩ := h
  have hrange : ∀ x, x ∈ Set.range (fun y => (f.symm y).1) ↔ IsKept G₁ G₂ d₁ d₂ x :=
    fun x => ⟨fun ⟨y, hy⟩ => hy ▸ (f.symm y).2, fun hx => ⟨f ⟨x, hx⟩, by simp⟩⟩
  refine ⟨fun y => (f.symm y).1, Subtype.val_injective.comp f.symm.injective,
    fun a => hrange _, fun b => hrange _, fun y => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective y
    simp [← hfr, keptRot_val]
  · obtain ⟨x, rfl⟩ := f.surjective y
    simp only [Equiv.symm_apply_apply, ← hfp, gluePair_val]
    obtain ⟨a | b, hx⟩ := x
    · rcases G₁.exists_freeEnd_or_not_sameCycle d₁ a with ⟨i, rfl⟩ | ha
      · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, glueMap_freeEnd_left σ i⟩))
      · exact Or.inl ⟨a, rfl, glueMap_inl σ ha⟩
    · rcases G₂.exists_freeEnd_or_not_sameCycle d₂ b with ⟨i, rfl⟩ | hb
      · refine Or.inr (Or.inr (Or.inr ⟨σ.symm i, ?_, glueMap_freeEnd_right σ i⟩))
        rw [Equiv.apply_symm_apply]
        rfl
      · exact Or.inr (Or.inl ⟨b, rfl, glueMap_inr σ hb⟩)

/-- Joining is symmetric in the two graphs. -/
theorem glueClass_comm (σ : Equiv.Perm (Fin 3)) :
    glueClass G₁ G₂ d₁ d₂ R σ = glueClass G₂ G₁ d₂ d₁ R σ⁻¹ := by
  rw [glueClass, glueClass]
  by_cases h : G₁.IsLoopFreeAt d₁ ∧ G₂.IsLoopFreeAt d₂
  · rw [dif_pos h, dif_pos h.symm]
    let e : Kept G₁ G₂ d₁ d₂ ≃ Kept G₂ G₁ d₂ d₁ :=
      (Equiv.sumComm _ _).subtypeEquiv fun x => by cases x <;> rfl
    refine modelClass_congr e (fun x => Subtype.ext ?_) (fun x => Subtype.ext ?_) <;>
      obtain ⟨a | b, hx⟩ := x <;>
      simp only [e, Equiv.subtypeEquiv_apply, Equiv.sumComm_apply, gluePair_val, keptRot_val,
        Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr]
    · rcases G₁.exists_freeEnd_or_not_sameCycle d₁ a with ⟨i, rfl⟩ | ha
      · rw [glueMap_freeEnd_left, glueMap_freeEnd_right]
        rfl
      · rw [glueMap_inl σ ha]
        exact (glueMap_inr σ⁻¹ ha).symm
    · rcases G₂.exists_freeEnd_or_not_sameCycle d₂ b with ⟨i, rfl⟩ | hb
      · rw [glueMap_freeEnd_right, glueMap_freeEnd_left]
        rfl
      · rw [glueMap_inr σ hb]
        exact (glueMap_inl σ⁻¹ hb).symm
  · rw [dif_neg h, dif_neg fun h' => h h'.symm]

/-- The sign of a way of joining does not change under inversion. -/
theorem vertexGluingSign_symm_eq : ∀ σ : Equiv.Perm (Fin 3),
    vertexGluingSign σ⁻¹ = vertexGluingSign σ := by
  unfold vertexGluingSign
  decide +kernel

/-- The signed sum is symmetric in the two graphs. -/
theorem signedSum_comm : signedSum G₁ G₂ d₁ d₂ R = signedSum G₂ G₁ d₂ d₁ R := by
  rw [signedSum, signedSum, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 3)))
    fun σ => (vertexGluingSign σ : R) • glueClass G₂ G₁ d₂ d₁ R σ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.inv_apply, vertexGluingSign_symm_eq, glueClass_comm]

/-- The sign of a way of joining does not change under a cyclic shift of the numbers. -/
theorem vertexGluingSign_mul_finRotate : ∀ σ : Equiv.Perm (Fin 3),
    vertexGluingSign (σ * finRotate 3) = vertexGluingSign σ := by
  unfold vertexGluingSign
  decide +kernel

/-- Numbering the free ends from the next half-edge gives the same glued graph. -/
theorem glueClass_rot (σ : Equiv.Perm (Fin 3)) :
    glueClass G₁ G₂ (G₁.rot d₁) d₂ R (σ * finRotate 3) = glueClass G₁ G₂ d₁ d₂ R σ := by
  rw [glueClass, glueClass]
  by_cases h : G₁.IsLoopFreeAt d₁ ∧ G₂.IsLoopFreeAt d₂
  · rw [dif_pos h, dif_pos ⟨(G₁.isLoopFreeAt_rot_iff d₁).2 h.1, h.2⟩]
    let e : Kept G₁ G₂ (G₁.rot d₁) d₂ ≃ Kept G₁ G₂ d₁ d₂ :=
      (Equiv.refl _).subtypeEquiv fun x => by cases x <;> simp [IsKept]
    refine modelClass_congr e (fun x => Subtype.ext ?_) fun x => rfl
    obtain ⟨a | b, hx⟩ := x <;>
      simp only [e, Equiv.subtypeEquiv_apply, Equiv.refl_apply, gluePair_val]
    · rcases G₁.exists_freeEnd_or_not_sameCycle d₁ a with ⟨i, rfl⟩ | ha
      · have hi : G₁.freeEnd d₁ i = G₁.freeEnd (G₁.rot d₁) (i - 1) := by
          rw [freeEnd_rot, sub_add_cancel]
        conv_lhs => rw [hi, glueMap_freeEnd_left]
        rw [glueMap_freeEnd_left, Equiv.Perm.mul_apply, finRotate_apply, sub_add_cancel]
      · rw [glueMap_inl σ ha, glueMap_inl]
        rwa [Equiv.Perm.sameCycle_apply_left]
    · rcases G₂.exists_freeEnd_or_not_sameCycle d₂ b with ⟨i, rfl⟩ | hb
      · rw [glueMap_freeEnd_right, glueMap_freeEnd_right, freeEnd_rot]
        congr 2
        rw [← finRotate_apply, ← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply,
          Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        rfl
      · rw [glueMap_inr σ hb, glueMap_inr _ hb]
  · rw [dif_neg h, dif_neg fun h' => h ⟨(G₁.isLoopFreeAt_rot_iff d₁).1 h'.1, h'.2⟩]

/-- The signed sum does not depend on the half-edge from which the free ends are numbered. -/
theorem signedSum_rot : signedSum G₁ G₂ (G₁.rot d₁) d₂ R = signedSum G₁ G₂ d₁ d₂ R := by
  rw [signedSum, ← Equiv.sum_comp (Equiv.mulRight (finRotate 3))
    fun σ => (vertexGluingSign σ : R) • glueClass G₁ G₂ (G₁.rot d₁) d₂ R σ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_mulRight, vertexGluingSign_mul_finRotate, glueClass_rot]

end RibbonThreeGraph
