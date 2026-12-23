import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.UnderlyingEmKMonoidal
import Canon.Tangle.Higher.MonoidalFunctors

/-!
# The underlying monoidal structure pointed by an object

For a symmetric monoidal `C` the underlying `E_m`-monoidal structure with its unit map is levelwise
equivalent to the same structure pointed by one object: the image of any object of `C⟨0⟩`.

## Main definitions and results

* `HigherTangle.underlyingBase`, `HigherTangle.pointedComparison`.
* `HigherTangle.isWeakEquivalence_pointedComparison`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherTangle

open HigherCat

variable {k : ℕ} (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)

/-- An object of `C⟨0⟩` as an object of the diagram of the units. -/
noncomputable def unitObject (v : (C.obj (0 : ℕ)).Obj) :
    NUpleSimplicialSpace.Obj (unitIndex m k ⋙ Functor.uncurry.obj C) :=
  v

/-- The object of the underlying structure that an object of `C⟨0⟩` gives: its unit. -/
noncomputable def underlyingBase (v : (C.obj (0 : ℕ)).Obj) : (underlyingEm m C).Obj :=
  ((Functor.whiskerRight (deloopIndexUnit m k) (Functor.uncurry.obj C)).app
    (op (zeroIndex (m + k)))).app (op ⦋0⦌) (unitObject m C v)

/-- The constant maps at an object and at its unit. -/
theorem constAt_comp_unit (v : (C.obj (0 : ℕ)).Obj) :
    NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{0} (m + k)))
          (C := unitIndex m k ⋙ Functor.uncurry.obj C) (unitObject m C v) ≫
        Functor.whiskerRight (deloopIndexUnit m k) (Functor.uncurry.obj C) =
      NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{0} (m + k)))
        (C := underlyingEm m C) (underlyingBase m C v) := by
  refine NatTrans.ext (funext fun K => (SSet.const_comp _ _).trans (congrArg SSet.const ?_))
  exact (congrArg (fun g => (ConcreteCategory.hom (g.app (op ⦋0⦌))) (unitObject m C v))
    ((Functor.whiskerRight (deloopIndexUnit m k) (Functor.uncurry.obj C)).naturality
      (toZero K.unop).op))

/-- A symmetric monoidal `C` has an object over `⟨0⟩`. -/
theorem nonempty_obj_zero {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k}
    (hC : IsSymmetricMonoidal C) : Nonempty (C.obj (0 : ℕ)).Obj := by
  obtain ⟨p, -⟩ := (hC.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex k))).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
  obtain ⟨v, -⟩ := SSet.π₀.mk_surjective p
  exact ⟨v⟩

/-- The map from the structure pointed by the unit of an object of `C⟨0⟩` to the structure with
its unit map. -/
noncomputable def pointedComparison (v : (C.obj (0 : ℕ)).Obj) :
    pointedDiagram (underlyingEm m C) (underlyingBase m C v) ⟶ underlyingEm.pointed m C :=
  arrowFunctor.homMk
      (NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{0} (m + k)))
        (C := unitIndex m k ⋙ Functor.uncurry.obj C) (unitObject m C v))
      (𝟙 (underlyingEm m C))
      ((Category.comp_id _).trans (constAt_comp_unit m C v).symm) ≫
    eqToHom (arrowFunctor_comp _ _).symm

/-- The components of the comparison. -/
theorem pointedComparison_app (v : (C.obj (0 : ℕ)).Obj)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    (pointedComparison m C v).app ((0 : Fin 2), K) =
        (NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{0} (m + k)))
          (C := unitIndex m k ⋙ Functor.uncurry.obj C) (unitObject m C v)).app K ∧
      (pointedComparison m C v).app ((1 : Fin 2), K) = 𝟙 ((underlyingEm m C).obj K) := by
  constructor <;> exact (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)

/-- For symmetric monoidal `C` the comparison is a levelwise weak equivalence. -/
theorem isWeakEquivalence_pointedComparison {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k}
    (hC : IsSymmetricMonoidal C) (v : (C.obj (0 : ℕ)).Obj)
    (X : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((pointedComparison m C v).app X) := by
  obtain ⟨i, K⟩ := X
  fin_cases i
  · refine (congrArg IsWeakEquivalence (pointedComparison_app m C v K).1).mpr ?_
    refine IsWeakEquivalence.of_comp_right
      (hC.isWeakEquivalence_toUnit_obj_zero ((tailIndex m k).op.obj K)) ?_
    exact (congrArg IsWeakEquivalence (toUnit_unique _ (𝟙 (𝟙_ SSet.{0})))).mpr
      (isWeakEquivalence_id _)
  · exact (congrArg IsWeakEquivalence (pointedComparison_app m C v K).2).mpr
      (isWeakEquivalence_id _)

end HigherTangle
