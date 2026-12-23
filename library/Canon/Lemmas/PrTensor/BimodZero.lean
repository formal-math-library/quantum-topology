/-
The zero functor between two bimodule categories in the presentable setting.
-/
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.PrTensor.Bimodule
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# The zero bimodule functor

A bimodule category in the presentable setting has a zero object, and both actions send it
to zero objects. The constant functor at a zero object is therefore a cocontinuous bimodule
functor, with the unique morphisms between zero objects as lineators.

* `PrTensorLemmas.bimodZeroObject M`, `PrTensorLemmas.isZero_bimodZeroObject`: a zero
  object of a bimodule category.
* `PrTensorLemmas.isFinitelyPresentable_of_isZero`: a zero object is compact.
* `PrTensorLemmas.zeroBimodHom M N`: the zero functor as a cocontinuous bimodule functor.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

variable {C D : TensCat k}

/-- A bimodule category in the presentable setting has a zero object: its initial object. -/
theorem exists_isZero_bimodCat (M : BimodCatB C D) : ∃ z : M.carrier, IsZero z := by
  obtain ⟨κ, hκ, h⟩ := M.isLocallyPresentable
  have : HasColimitsOfSize.{u, u} M.carrier := h.toHasColimitsOfSize
  have : HasInitial M.carrier := inferInstance
  refine ⟨⊥_ M.carrier, (IsZero.iff_id_eq_zero _).2 ?_⟩
  exact initialIsInitial.hom_ext _ _

/-- A zero object of a bimodule category in the presentable setting. -/
noncomputable def bimodZeroObject (M : BimodCatB C D) : M.carrier :=
  (exists_isZero_bimodCat M).choose

/-- The chosen zero object is a zero object. -/
theorem isZero_bimodZeroObject (M : BimodCatB C D) : IsZero (bimodZeroObject M) :=
  (exists_isZero_bimodCat M).choose_spec

/-- The left action sends zero objects to zero objects. -/
theorem isZero_leftAction_bimodCat (M : BimodCatB C D) (c : C.carrier) {m : M.carrier}
    (hm : IsZero m) : IsZero (c ⊙ₗ m) := by
  have := (M.leftAction_bilinear.1 c).1
  exact ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c).map_isZero hm

/-- The right action sends zero objects to zero objects. -/
theorem isZero_rightAction_bimodCat (M : BimodCatB C D) {m : M.carrier} (hm : IsZero m)
    (d : D.carrier) : IsZero (m ⊙ᵣ d) := by
  have := (M.rightAction_bilinear.1 d).1
  exact ((MonoidalRightAction.curriedAction D.carrier M.carrier).obj d).map_isZero hm

/-- The constant functor at a zero object preserves all colimits. -/
theorem preservesColimitsOfSize_const_of_isZero {X Y : Type (u + 1)} [Category.{u} X]
    [Category.{u} Y] {z : Y} (hz : IsZero z) :
    PreservesColimitsOfSize.{u, u} ((Functor.const X).obj z) :=
  ⟨fun {_} _ => ⟨fun {_} => ⟨fun {_} _ => ⟨
    { desc := fun s => hz.to_ s.pt
      fac := fun _ _ => hz.eq_of_src _ _
      uniq := fun _ _ _ => hz.eq_of_src _ _ }⟩⟩⟩⟩

/-- A zero object is finitely presentable: it is the colimit of the empty diagram. -/
theorem isFinitelyPresentable_of_isZero {X : Type (u + 1)} [Category.{u} X] {z : X}
    (hz : IsZero z) : IsFinitelyPresentable.{u} z := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have hK : HasCardinalLT (Arrow (Discrete PEmpty.{1})) Cardinal.aleph0.{u} := by
    have : IsEmpty (Arrow (Discrete PEmpty.{1})) := ⟨fun f => f.left.as.elim⟩
    exact (hasCardinalLT_aleph0_iff _).2 inferInstance
  have : ∀ j : Discrete PEmpty.{1}, IsCardinalPresentable ((Functor.empty.{0} X).obj j)
      Cardinal.aleph0.{u} := fun j => j.as.elim
  exact isCardinalPresentable_of_isColimit' (asEmptyCocone z) hz.isInitial Cardinal.aleph0 hK

/-- The zero functor between two bimodule categories in the presentable setting, a
cocontinuous bimodule functor: the constant functor at a zero object, with the unique
morphisms between zero objects as lineators. -/
noncomputable def zeroBimodHom (M N : BimodCatB C D) : M ⟶ N where
  toBimoduleFunctor :=
    { toFunctor := (Functor.const _).obj (bimodZeroObject N)
      leftLinear :=
        { μₗ := fun _ _ => (isZero_bimodZeroObject N).from_ _
          μₗ_naturality_left := fun _ _ => (isZero_bimodZeroObject N).eq_of_tgt _ _
          μₗ_naturality_right := fun _ _ _ _ => (isZero_bimodZeroObject N).eq_of_tgt _ _
          μₗ_associativity := fun _ _ _ => (isZero_bimodZeroObject N).eq_of_tgt _ _
          μₗ_unitality := fun _ => (isZero_bimodZeroObject N).eq_of_tgt _ _
          δₗ := fun _ _ => (isZero_bimodZeroObject N).to_ _
          δₗ_naturality_left := fun _ _ => (isZero_bimodZeroObject N).eq_of_src _ _
          δₗ_naturality_right := fun _ _ _ _ => (isZero_bimodZeroObject N).eq_of_src _ _
          δₗ_associativity := fun _ _ _ => (isZero_bimodZeroObject N).eq_of_src _ _
          δₗ_unitality_inv := fun _ => (isZero_bimodZeroObject N).eq_of_src _ _
          μₗ_comp_δₗ := fun c _ =>
            (isZero_leftAction_bimodCat N c (isZero_bimodZeroObject N)).eq_of_src _ _
          δₗ_comp_μₗ := fun _ _ => (isZero_bimodZeroObject N).eq_of_src _ _ }
      rightLinear :=
        { μᵣ := fun _ _ => (isZero_bimodZeroObject N).from_ _
          μᵣ_naturality_left := fun _ _ => (isZero_bimodZeroObject N).eq_of_tgt _ _
          μᵣ_naturality_right := fun _ _ _ _ => (isZero_bimodZeroObject N).eq_of_tgt _ _
          μᵣ_associativity := fun _ _ _ => (isZero_bimodZeroObject N).eq_of_tgt _ _
          μᵣ_unitality := fun _ => (isZero_bimodZeroObject N).eq_of_tgt _ _
          δᵣ := fun _ _ => (isZero_bimodZeroObject N).to_ _
          δᵣ_naturality_left := fun _ _ => (isZero_bimodZeroObject N).eq_of_src _ _
          δᵣ_naturality_right := fun _ _ _ _ => (isZero_bimodZeroObject N).eq_of_src _ _
          δᵣ_associativity := fun _ _ _ => (isZero_bimodZeroObject N).eq_of_src _ _
          δᵣ_unitality_inv := fun _ => (isZero_bimodZeroObject N).eq_of_src _ _
          μᵣ_comp_δᵣ := fun _ d =>
            (isZero_rightAction_bimodCat N (isZero_bimodZeroObject N) d).eq_of_src _ _
          δᵣ_comp_μᵣ := fun _ _ => (isZero_bimodZeroObject N).eq_of_src _ _ }
      isRightExactLinear :=
        TensorCat.isRightExactLinear_const_of_isZero (isZero_bimodZeroObject N)
      middle := fun _ _ _ => (isZero_bimodZeroObject N).eq_of_src _ _ }
  preservesColimits := preservesColimitsOfSize_const_of_isZero (isZero_bimodZeroObject N)

/-- The zero functor sends every object to the chosen zero object. -/
theorem zeroBimodHom_obj (M N : BimodCatB C D) (m : M.carrier) :
    (zeroBimodHom M N).toBimoduleFunctor.toFunctor.obj m = bimodZeroObject N :=
  rfl

end PrTensorLemmas
