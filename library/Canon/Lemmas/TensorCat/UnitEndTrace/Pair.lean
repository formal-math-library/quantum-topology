/-
Quantum traces in a category of pairs, and the trace of composition on the unit pair.
-/
import Canon.Lemmas.TensorCat.TensorZero
import Canon.Lemmas.TensorCat.UnitEndTrace.Basic
import Canon.Lemmas.TensorCat.UnitSubobject.Pair
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.FunctorCategory

/-!
# Quantum traces in the direct sum of a monoidal category with itself

For a monoidal category `C` with right duals, the category `Discrete WalkingPair ⥤ C` of
pairs of objects of `C` is the direct sum of `C` with itself; its unit object is the pair
`(𝟙, 𝟙)`, which is not simple, and duals, quantum traces and duals of morphisms are taken
componentwise (`TensorCat.quantumTraceB_app`, `TensorCat.rightAdjointMate_app`).

* `TensorCat.pair_trace_rightComp`: the trace of composition with an endomorphism of a pair is
  the sum of the traces of composition with its two components.
* `TensorCat.pair_trace_quantumTraceB_mul`: for a pair `X` whose component at the other index
  is zero and an isomorphism `ψ : X ≅ Xᘁᘁ`, the product of the traces of composition with the
  quantum trace of `ψ` and with the quantum trace of the dual of `ψ⁻¹` is the same product
  in `C` for the component of `ψ` at the index.
* `TensorCat.pairUnitIdempotent j`: the endomorphism of the unit pair that is the identity at
  the index `j` and zero at the other index; a pair lies in the component subcategory of two
  of these exactly when its components at the other indices are zero
  (`TensorCat.componentSubcategory_pairUnitIdempotent_iff`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

section Functor

variable {J : Type*} [Groupoid J] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The quantum trace of a morphism of functors from a groupoid to its double dual is computed
componentwise. -/
theorem quantumTraceB_app {X : J ⥤ C} (a : X ⟶ ((Xᘁ : J ⥤ C)ᘁ : J ⥤ C)) (j : J) :
    (quantumTraceB a).app j = quantumTraceB (a.app j) :=
  rfl

/-- The dual of a morphism of functors from a groupoid is computed componentwise. -/
theorem rightAdjointMate_app {X Y : J ⥤ C} (f : X ⟶ Y) (j : J) : (fᘁ).app j = (f.app j)ᘁ :=
  rfl

end Functor

section PairTrace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The endomorphisms of a pair are the pairs of endomorphisms of its two components. -/
noncomputable def pairEndLinearEquiv (F : Discrete WalkingPair ⥤ C) :
    (F ⟶ F) ≃ₗ[k] (F.obj ⟨WalkingPair.left⟩ ⟶ F.obj ⟨WalkingPair.left⟩) ×
      (F.obj ⟨WalkingPair.right⟩ ⟶ F.obj ⟨WalkingPair.right⟩) where
  toFun α := (α.app ⟨WalkingPair.left⟩, α.app ⟨WalkingPair.right⟩)
  invFun g := mapPair g.1 g.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv α := (pair_hom_eq_mapPair α).symm
  right_inv _ := rfl

/-- The trace of composition with an endomorphism of a pair is the sum of the traces of
composition with its two components. -/
theorem pair_trace_rightComp (F : Discrete WalkingPair ⥤ C)
    [Module.Finite k (F.obj ⟨WalkingPair.left⟩ ⟶ F.obj ⟨WalkingPair.left⟩)]
    [Module.Finite k (F.obj ⟨WalkingPair.right⟩ ⟶ F.obj ⟨WalkingPair.right⟩)] (f : F ⟶ F) :
    LinearMap.trace k (F ⟶ F) (Linear.rightComp k F f) =
      LinearMap.trace k _ (Linear.rightComp k (F.obj ⟨WalkingPair.left⟩)
          (f.app ⟨WalkingPair.left⟩)) +
        LinearMap.trace k _ (Linear.rightComp k (F.obj ⟨WalkingPair.right⟩)
          (f.app ⟨WalkingPair.right⟩)) := by
  have h : (pairEndLinearEquiv k F).conj (Linear.rightComp k F f) =
      (Linear.rightComp k (F.obj ⟨WalkingPair.left⟩) (f.app ⟨WalkingPair.left⟩)).prodMap
        (Linear.rightComp k (F.obj ⟨WalkingPair.right⟩) (f.app ⟨WalkingPair.right⟩)) := by
    refine LinearMap.ext fun x => ?_
    rfl
  rw [← LinearMap.trace_conj' (Linear.rightComp k F f) (pairEndLinearEquiv k F), h,
    LinearMap.trace_prodMap']

/-- The trace of composition with an endomorphism of a pair that is zero at the other index is
the trace of composition with its component at the index. -/
theorem pair_trace_rightComp_of_app_swap_eq_zero (F : Discrete WalkingPair ⥤ C)
    [Module.Finite k (F.obj ⟨WalkingPair.left⟩ ⟶ F.obj ⟨WalkingPair.left⟩)]
    [Module.Finite k (F.obj ⟨WalkingPair.right⟩ ⟶ F.obj ⟨WalkingPair.right⟩)] (f : F ⟶ F)
    (j : WalkingPair) (h0 : f.app ⟨WalkingPair.swap j⟩ = 0) :
    LinearMap.trace k (F ⟶ F) (Linear.rightComp k F f) =
      LinearMap.trace k _ (Linear.rightComp k (F.obj ⟨j⟩) (f.app ⟨j⟩)) := by
  have hz : ∀ Y : C, Linear.rightComp k Y (0 : Y ⟶ Y) = 0 := fun Y => by
    ext g
    simp
  rw [pair_trace_rightComp]
  cases j
  · have h0' : f.app ⟨WalkingPair.right⟩ = 0 := h0
    rw [h0', hz, map_zero, add_zero]
  · have h0' : f.app ⟨WalkingPair.left⟩ = 0 := h0
    rw [h0', hz, map_zero, zero_add]

end PairTrace

section PairQuantumTrace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C]

omit [Linear k C] in
/-- The quantum trace of a morphism from a pair to its double dual vanishes at an index at
which the pair is zero. -/
theorem quantumTraceB_app_eq_zero_of_isZero {X : Discrete WalkingPair ⥤ C}
    {m : Discrete WalkingPair} (hz : IsZero (X.obj m))
    (a : X ⟶ ((Xᘁ : Discrete WalkingPair ⥤ C)ᘁ : Discrete WalkingPair ⥤ C)) :
    (quantumTraceB a).app m = 0 := by
  rw [quantumTraceB_app]
  unfold quantumTraceB
  rw [(isZero_tensorObj_of_isZero_left hz _).eq_of_tgt (η_ (X.obj m) ((X.obj m)ᘁ : C)) 0,
    zero_comp]

omit [Linear k C] in
/-- The quantum trace of the dual of the inverse of an isomorphism of a pair with its double
dual vanishes at an index at which the pair is zero. -/
theorem quantumTraceB_mate_inv_app_eq_zero_of_isZero {X : Discrete WalkingPair ⥤ C}
    {m : Discrete WalkingPair} (hz : IsZero (X.obj m))
    (ψ : X ≅ ((Xᘁ : Discrete WalkingPair ⥤ C)ᘁ : Discrete WalkingPair ⥤ C)) :
    (quantumTraceB (ψ.invᘁ)).app m = 0 := by
  rw [quantumTrace_rightAdjointMate, NatTrans.comp_app, NatTrans.comp_app]
  have h0 : (ε_ X (Xᘁ : Discrete WalkingPair ⥤ C)).app m = 0 :=
    (isZero_tensorObj_of_isZero_right ((Xᘁ : Discrete WalkingPair ⥤ C).obj m) hz).eq_of_src _ _
  rw [h0, comp_zero, comp_zero]

/-- For a pair `X` whose component at the other index is zero and an isomorphism `ψ` of `X`
with its double dual, the product of the traces of composition with the quantum trace of `ψ`
and with the quantum trace of the dual of `ψ⁻¹`, on the unit pair, is the same product in `C`
for the component of `ψ` at the index. -/
theorem pair_trace_quantumTraceB_mul [Module.Finite k (𝟙_ C ⟶ 𝟙_ C)]
    {X : Discrete WalkingPair ⥤ C} {j : WalkingPair}
    (hz : IsZero (X.obj ⟨WalkingPair.swap j⟩))
    (ψ : X ≅ ((Xᘁ : Discrete WalkingPair ⥤ C)ᘁ : Discrete WalkingPair ⥤ C)) :
    LinearMap.trace k (𝟙_ (Discrete WalkingPair ⥤ C) ⟶ 𝟙_ (Discrete WalkingPair ⥤ C))
          (Linear.rightComp k (𝟙_ (Discrete WalkingPair ⥤ C)) (quantumTraceB ψ.hom)) *
        LinearMap.trace k (𝟙_ (Discrete WalkingPair ⥤ C) ⟶ 𝟙_ (Discrete WalkingPair ⥤ C))
          (Linear.rightComp k (𝟙_ (Discrete WalkingPair ⥤ C)) (quantumTraceB (ψ.invᘁ))) =
      LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
          (Linear.rightComp k (𝟙_ C) (quantumTraceB (ψ.app ⟨j⟩).hom)) *
        LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
          (Linear.rightComp k (𝟙_ C) (quantumTraceB ((ψ.app ⟨j⟩).invᘁ))) := by
  have hl : Module.Finite k ((𝟙_ (Discrete WalkingPair ⥤ C)).obj ⟨WalkingPair.left⟩ ⟶
      (𝟙_ (Discrete WalkingPair ⥤ C)).obj ⟨WalkingPair.left⟩) := ‹Module.Finite k (𝟙_ C ⟶ 𝟙_ C)›
  have hr : Module.Finite k ((𝟙_ (Discrete WalkingPair ⥤ C)).obj ⟨WalkingPair.right⟩ ⟶
      (𝟙_ (Discrete WalkingPair ⥤ C)).obj ⟨WalkingPair.right⟩) := ‹Module.Finite k (𝟙_ C ⟶ 𝟙_ C)›
  rw [pair_trace_rightComp_of_app_swap_eq_zero k _ (quantumTraceB ψ.hom) j
      (quantumTraceB_app_eq_zero_of_isZero hz ψ.hom),
    pair_trace_rightComp_of_app_swap_eq_zero k _ (quantumTraceB (ψ.invᘁ)) j
      (quantumTraceB_mate_inv_app_eq_zero_of_isZero hz ψ)]
  rfl

end PairQuantumTrace

section PairIdempotent

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The endomorphism of the unit pair `(𝟙, 𝟙)` that is the identity at the index `j` and zero
at the other index: the idempotent of the summand of the unit pair at `j`. -/
def pairUnitIdempotent :
    WalkingPair → (𝟙_ (Discrete WalkingPair ⥤ C) ⟶ 𝟙_ (Discrete WalkingPair ⥤ C))
  | .left => mapPair (𝟙 (𝟙_ C)) 0
  | .right => mapPair 0 (𝟙 (𝟙_ C))

/-- The idempotent of the unit pair at the index `j` is the identity at `j`. -/
theorem pairUnitIdempotent_app_self (j : WalkingPair) :
    (pairUnitIdempotent (C := C) j).app ⟨j⟩ = 𝟙 (𝟙_ C) := by
  cases j <;> rfl

/-- The idempotent of the unit pair at the index `j` is zero at the other index. -/
theorem pairUnitIdempotent_app_swap (j : WalkingPair) :
    (pairUnitIdempotent (C := C) j).app ⟨WalkingPair.swap j⟩ = 0 := by
  cases j <;> rfl

/-- The idempotents of the unit pair at the two indices are orthogonal. -/
theorem pairUnitIdempotent_comp_of_ne {j l : WalkingPair} (h : j ≠ l) :
    pairUnitIdempotent (C := C) j ≫ pairUnitIdempotent l = 0 := by
  cases j <;> cases l <;> first
    | exact absurd rfl h
    | exact pair_hom_ext (by simp [pairUnitIdempotent]) (by simp [pairUnitIdempotent])

/-- The idempotents of the unit pair at the two indices have sum the identity. -/
theorem sum_pairUnitIdempotent :
    ∑ j, pairUnitIdempotent (C := C) j = 𝟙 (𝟙_ (Discrete WalkingPair ⥤ C)) := by
  have hu : (Finset.univ : Finset WalkingPair) = {WalkingPair.left, WalkingPair.right} := rfl
  rw [hu, Finset.sum_pair (by decide)]
  exact pair_hom_ext (by simp [pairUnitIdempotent]) (by simp [pairUnitIdempotent])

variable [MonoidalPreadditive C]

/-- The idempotent of the unit pair at the index `j` acts from the left as the identity
exactly on the pairs whose component at the other index is zero. -/
theorem pairUnitIdempotent_whiskerRight_eq_id_iff (j : WalkingPair)
    (X : Discrete WalkingPair ⥤ C) :
    pairUnitIdempotent j ▷ X = 𝟙 (𝟙_ (Discrete WalkingPair ⥤ C) ⊗ X) ↔
      IsZero (X.obj ⟨WalkingPair.swap j⟩) := by
  constructor
  · intro h
    have h0 : 𝟙 (𝟙_ C ⊗ X.obj ⟨WalkingPair.swap j⟩) = 0 := by
      have h1 := congrArg (fun α => α.app ⟨WalkingPair.swap j⟩) h
      change (pairUnitIdempotent j).app ⟨WalkingPair.swap j⟩ ▷ X.obj ⟨WalkingPair.swap j⟩ =
        𝟙 (𝟙_ C ⊗ X.obj ⟨WalkingPair.swap j⟩) at h1
      rw [← h1, pairUnitIdempotent_app_swap, MonoidalPreadditive.zero_whiskerRight]
    exact ((IsZero.iff_id_eq_zero _).2 h0).of_iso (λ_ _).symm
  · intro hz
    refine pair_hom_ext_at j ?_ ((isZero_tensorObj_of_isZero_right (𝟙_ C) hz).eq_of_src _ _)
    change (pairUnitIdempotent j).app ⟨j⟩ ▷ X.obj ⟨j⟩ = 𝟙 (𝟙_ C ⊗ X.obj ⟨j⟩)
    rw [pairUnitIdempotent_app_self]
    exact id_whiskerRight _ _

/-- The idempotent of the unit pair at the index `j` acts from the right as the identity
exactly on the pairs whose component at the other index is zero. -/
theorem whiskerLeft_pairUnitIdempotent_eq_id_iff (j : WalkingPair)
    (X : Discrete WalkingPair ⥤ C) :
    X ◁ pairUnitIdempotent j = 𝟙 (X ⊗ 𝟙_ (Discrete WalkingPair ⥤ C)) ↔
      IsZero (X.obj ⟨WalkingPair.swap j⟩) := by
  constructor
  · intro h
    have h0 : 𝟙 (X.obj ⟨WalkingPair.swap j⟩ ⊗ 𝟙_ C) = 0 := by
      have h1 := congrArg (fun α => α.app ⟨WalkingPair.swap j⟩) h
      change X.obj ⟨WalkingPair.swap j⟩ ◁ (pairUnitIdempotent j).app ⟨WalkingPair.swap j⟩ =
        𝟙 (X.obj ⟨WalkingPair.swap j⟩ ⊗ 𝟙_ C) at h1
      rw [← h1, pairUnitIdempotent_app_swap, MonoidalPreadditive.whiskerLeft_zero]
    exact ((IsZero.iff_id_eq_zero _).2 h0).of_iso (ρ_ _).symm
  · intro hz
    refine pair_hom_ext_at j ?_ ((isZero_tensorObj_of_isZero_left hz (𝟙_ C)).eq_of_src _ _)
    change X.obj ⟨j⟩ ◁ (pairUnitIdempotent j).app ⟨j⟩ = 𝟙 (X.obj ⟨j⟩ ⊗ 𝟙_ C)
    rw [pairUnitIdempotent_app_self]
    exact MonoidalCategory.whiskerLeft_id _ _

/-- A pair lies in the component subcategory cut out by the idempotents of the unit pair at
the indices `j` and `l` exactly when its components at the other indices are zero. -/
theorem componentSubcategory_pairUnitIdempotent_iff (j l : WalkingPair)
    (X : Discrete WalkingPair ⥤ C) :
    componentSubcategory (pairUnitIdempotent j) (pairUnitIdempotent l) X ↔
      IsZero (X.obj ⟨WalkingPair.swap j⟩) ∧ IsZero (X.obj ⟨WalkingPair.swap l⟩) :=
  and_congr (pairUnitIdempotent_whiskerRight_eq_id_iff j X)
    (whiskerLeft_pairUnitIdempotent_eq_id_iff l X)

end PairIdempotent

end TensorCat
