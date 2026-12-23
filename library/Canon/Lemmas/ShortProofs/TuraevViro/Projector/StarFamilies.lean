/-
The families that absorb a loop at one vertex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipTree
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarLink
import Canon.Lemmas.StringNet.Project
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The families that absorb a loop at one vertex

For every vertex `x` and colours `c`, `c'` of the edge from `p` to `x`, morphisms
`starObj p x c ⊗ κ ⟶ starObj p x c'` with their trace duals.  They are orthogonal and complete
with the dimensions as weights.

## Main definitions

* `ShortProofs.TuraevViroExtended.starInj`, `starProj`: the two families.

## Main results

* `ShortProofs.TuraevViroExtended.sum_scalarDim_smul_starInj_comp_starProj`: completeness.
* `ShortProofs.TuraevViroExtended.starProj_comp_starInj`: orthogonality.
* `ShortProofs.TuraevViroExtended.sum_scalarDim_mul_card_starInj`: the number of members.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork StringNet

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {V : Type} [LinearOrder V] (p : V) (κ : C)

/-- The indices of the families between two colours. -/
abbrev StarIdx (x : V) (c c' : SimpleClass C) : Type :=
  Fin (Module.finrank k (starObj p x c ⊗ κ ⟶ starObj p x c'))

/-- The morphisms that absorb the loop. -/
def starInj (x : V) (c c' : SimpleClass C) :
    StarIdx k p κ x c c' → (starObj p x c ⊗ κ ⟶ starObj p x c') :=
  traceBasis k (starObj p x c ⊗ κ) (starObj p x c')

/-- The morphisms back. -/
def starProj (x : V) (c c' : SimpleClass C) :
    StarIdx k p κ x c c' → (starObj p x c' ⟶ starObj p x c ⊗ κ) :=
  traceDualBasis k (starObj p x c ⊗ κ) (starObj p x c')

omit [IsSpherical C] in
/-- The two families are a dual pair. -/
theorem isDualPair_starInj (x : V) (c c' : SimpleClass C) :
    IsDualPair (tracePairing (scalarTraceForm k) (starObj p x c ⊗ κ) (starObj p x c'))
      (starInj k p κ x c c') (starProj k p κ x c c') :=
  isDualPair_traceBasis k _ _

omit [LinearOrder V] in
/-- A dual pair indexed by as many members as the dimension is orthonormal. -/
theorem pairing_eq_ite_of_isDualPair {K X Y : Type*} [Field K] [AddCommGroup X]
    [Module K X] [AddCommGroup Y] [Module K Y] {q : X →ₗ[K] Y →ₗ[K] K} {n : ℕ}
    {b : Fin n → X} {b' : Fin n → Y} (h : IsDualPair q b b') (hn : n = Module.finrank K X)
    (i j : Fin n) : q (b i) (b' j) = if i = j then 1 else 0 := by
  have hspan : ⊤ ≤ Submodule.span K (Set.range b) := fun x _ => by
    rw [← h.1 x]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hli : LinearIndependent K b :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simpa using hn)
  have h0 : ∑ l, (q (b i) (b' l) - if i = l then 1 else 0) • b l = 0 := by
    simp [sub_smul, Finset.sum_sub_distrib, h.1 (b i)]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 j)

/-- **Completeness** of the families. -/
theorem sum_scalarDim_smul_starInj_comp_starProj [Fintype (SimpleClass C)] (x : V)
    (c : SimpleClass C) :
    ∑ c', PivotalCategoryB.scalarDim k c'.out •
      ∑ ε, starInj k p κ x c c' ε ≫ starProj k p κ x c c' ε = 𝟙 _ := by
  have h := sum_tr_id_smul_sum_comp (scalarTraceForm k) (isSplittingFamily_starObj k p x)
    (starObj p x c ⊗ κ) (fun c' => starProj k p κ x c c') (fun c' => starInj k p κ x c c')
    fun c' => (isDualPair_starInj k p κ x c c').map_flip LinearMap.id LinearMap.id
      Function.surjective_id Function.surjective_id
      fun f g => scalarTraceForm_comp_comm k g f
  simpa only [scalarTraceForm_id_starObj] using h

/-- **Orthogonality** of the families. -/
theorem starProj_comp_starInj {x : V} {c c' : SimpleClass C} (β α : StarIdx k p κ x c c') :
    starProj k p κ x c c' β ≫ starInj k p κ x c c' α =
      if β = α then (PivotalCategoryB.scalarDim k c'.out)⁻¹ • 𝟙 _ else 0 := by
  obtain ⟨a, ha⟩ := ((isSplittingFamily_starObj k p x).isSimpleObject c').exists_smul_id_eq
    (starProj k p κ x c c' β ≫ starInj k p κ x c c' α)
  have hd : PivotalCategoryB.scalarDim k c'.out ≠ 0  :=
    scalarDim_ne_zero_of_simple k ‹_› c'.out
  have h1 : a * PivotalCategoryB.scalarDim k c'.out = if α = β then 1 else 0 := by
    rw [← pairing_eq_ite_of_isDualPair (isDualPair_starInj k p κ x c c') rfl α β, tracePairing_apply,
      scalarTraceForm_comp_comm k, ← ha, map_smul, scalarTraceForm_id_starObj, smul_eq_mul]
  rw [← ha]
  by_cases h : β = α
  · rw [if_pos h, eq_inv_of_mul_eq_one_left (h1.trans (if_pos h.symm))]
  · rw [if_neg (Ne.symm h), mul_eq_zero, or_iff_left hd] at h1
    rw [if_neg h, h1, zero_smul]

omit [IsSpherical C] in
/-- Members into different colours are orthogonal. -/
theorem starProj_comp_starInj_of_ne {x : V} {c c' c'' : SimpleClass C}
    (β : StarIdx k p κ x c c') (α : StarIdx k p κ x c c'') (h : c' ≠ c'') :
    starProj k p κ x c c' β ≫ starInj k p κ x c c'' α = 0 :=
  (isSplittingFamily_starObj k p x).eq_zero_of_ne h _

/-- The number of the members, weighted by the dimensions. -/
theorem sum_scalarDim_mul_card_starInj [Fintype (SimpleClass C)] (x : V) (c : SimpleClass C) :
    ∑ c', PivotalCategoryB.scalarDim k c'.out * (Fintype.card (StarIdx k p κ x c c') : k) =
      PivotalCategoryB.scalarDim k c.out * PivotalCategoryB.scalarDim k κ := by
  have h := congrArg (scalarTraceForm k (starObj p x c ⊗ κ))
    (sum_scalarDim_smul_starInj_comp_starProj k p κ x c)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun c' _ => congrArg _ ?_
    have h1 : ∀ ε, scalarTraceForm k _ (starInj k p κ x c c' ε ≫ starProj k p κ x c c' ε) = 1 :=
      fun ε => (pairing_eq_ite_of_isDualPair (isDualPair_starInj k p κ x c c') rfl ε ε).trans
        (if_pos rfl)
    simp [h1]
  · rw [scalarTraceForm_id k (IsFusion.unit_end (k := k) (C := C)),
      PivotalCategoryB.scalarDim_tensor k (IsFusion.unit_end (k := k) (C := C)),
      ← scalarTraceForm_id_starObj k p x c, scalarTraceForm_id k (IsFusion.unit_end (k := k) (C := C))]

end ShortProofs.TuraevViroExtended
