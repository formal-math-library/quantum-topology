import Canon.LanglandsStatement.SatakeTorus.Convolution
import Canon.Lemmas.LanglandsStatement.Torus.Stalks
import Canon.Lemmas.RefinedNotions.SatakeTorus.ExchangeUnique

/-!
# The exchange of the factors of a convolution, multiplied by scalars

On the Satake category of a torus the exchange of the factors of `A ⋆ B` can be followed by an
endomorphism of `B ⋆ A` that is a scalar on a stalk.  If the result still takes `a ⋆ b` to `b ⋆ a`,
this scalar is one.  If two of these in succession are the identity, its square is one.

## Main results

* `RefinedNotions.SatakeTorus.not_isZero_stalks_convolve`: a stalk that is not zero.
* `RefinedNotions.SatakeTorus.eq_one_of_exchange`: the scalar of an exchange is one.
* `RefinedNotions.SatakeTorus.sq_eq_one_of_exchange`: the square of the scalar of a symmetry is one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement
open LanglandsSatake.Torus StatementNotions.SatakeTorus

namespace RefinedNotions.SatakeTorus

open scoped Classical

/-- A scalar that is the identity of a vector space other than zero is one. -/
theorem eq_one_of_smul_id {k : Type u} [Field k] {V : ModuleCat.{u} k} (hV : ¬ IsZero V) {r : k}
    (h : r • 𝟙 V = 𝟙 V) : r = 1 := by
  by_contra hr
  refine hV ((IsZero.iff_id_eq_zero V).2 ((smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hr)))
  rw [sub_smul, h, one_smul, sub_self]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The convolution of the delta modules at the base point and at `y` is not zero at `y`. -/
theorem not_isZero_stalks_convolve (y : TorusGrassmannianPoints k M) :
    ¬ IsZero ((stalks k M).obj
      (convolve ((dModuleEquivalence k M).functor.obj (TorusDModule.delta 0))
        ((dModuleEquivalence k M).functor.obj (TorusDModule.delta y))) y) := by
  let := convolutionMonoidal k M
  let i (y : TorusGrassmannianPoints k M) : (dModuleEquivalence k M).functor.obj
      (TorusDModule.delta y) ≅ TorusSatakeCat.delta y :=
    (familyEquivalence k M).functor.mapIso (rationalValuesOfFamilyIso _)
  intro h
  have := ModuleCat.subsingleton_of_isZero (h.of_iso ((GradedObject.singleObjApplyIso y
    (𝟙_ (ModuleCat.{u} k))).symm ≪≫ (GradedObject.eval y).mapIso
      ((TorusSatakeCat.stalksDeltaIso y).symm ≪≫
        (stalks k M).mapIso ((i 0 ⊗ᵢ i y) ≪≫ λ_ (TorusSatakeCat.delta y)).symm)))
  exact one_ne_zero (α := k) (Subsingleton.elim _ _)

/-- **An exchange followed by a scalar is the exchange of the elements only if the scalar is one.** -/
theorem eq_one_of_exchange (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [ConnectedSpace X.left]
    {A B : TorusDModule k M} {y : TorusGrassmannianPoints k M}
    (hy : ¬ IsZero ((stalks k M).obj (convolve ((dModuleEquivalence k M).functor.obj B)
      ((dModuleEquivalence k M).functor.obj A)) y))
    {f : convolve ((dModuleEquivalence k M).functor.obj B)
      ((dModuleEquivalence k M).functor.obj A) ⟶ convolve ((dModuleEquivalence k M).functor.obj B)
      ((dModuleEquivalence k M).functor.obj A)} {r : k}
    (hf : (stalks k M).map f y = r • 𝟙 _)
    (h : ∀ {R : CommAlgCat.{u} k} {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : DRPoint k M R} {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x) (b : B.crystal.value R y),
      Crystal.valueMap ((dModuleEquivalence k M).inverse.map ((fusionConstraint X
          ((dModuleEquivalence k M).functor.obj A) ((dModuleEquivalence k M).functor.obj B)).hom ≫
            f)).1 R z (((exists_products k M).choose A B).mul h a b) =
        ((exists_products k M).choose B A).mul h' b a) : r = 1 := by
  have h₁ := eq_of_exchange ((exists_products k M).choose A B) ((exists_products k M).choose B A) h
    ((exists_products k M).choose_spec.2.2 X)
  have h₂ := (dModuleEquivalence k M).inverse.map_injective h₁
  have h₃ : f = 𝟙 _ := by
    rw [← cancel_epi (fusionConstraint X ((dModuleEquivalence k M).functor.obj A)
      ((dModuleEquivalence k M).functor.obj B)).hom, h₂, Category.comp_id]
  refine eq_one_of_smul_id hy (hf.symm.trans ?_)
  rw [h₃, CategoryTheory.Functor.map_id]
  rfl

omit [CharZero k] in
/-- **Exchanges followed by a scalar undo each other only if the square of the scalar is one.** -/
theorem sq_eq_one_of_exchange (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [ConnectedSpace X.left]
    {A B : TorusSatakeCat k M} {y : TorusGrassmannianPoints k M}
    (hy : ¬ IsZero ((stalks k M).obj (convolve A B) y)) {f : convolve B A ⟶ convolve B A}
    {f' : convolve A B ⟶ convolve A B} {r : k} (hf : (stalks k M).map f y = r • 𝟙 _)
    (hf' : (stalks k M).map f' y = r • 𝟙 _)
    (h : ((fusionConstraint X A B).hom ≫ f) ≫ (fusionConstraint X B A).hom ≫ f' = 𝟙 _) :
    r ^ 2 = 1 := by
  let := convolutionMonoidal k M
  let := plainConvolutionSymmetric k M
  have hβ (A B : TorusSatakeCat k M) : β_ A B = fusionConstraint X A B :=
    eq_fusionConstraint X (pairToConvolution_comp_exchangeFactors A B).symm
  have h₁ : (fusionConstraint X A B).hom ≫ (fusionConstraint X B A).hom = 𝟙 _ := by
    rw [← hβ, ← hβ]
    exact SymmetricCategory.symmetry A B
  have hc {U V W : TorusSatakeCat k M} (g : U ⟶ V) (g' : V ⟶ W) :
      (stalks k M).map (g ≫ g') y = (stalks k M).map g y ≫ (stalks k M).map g' y :=
    congrFun ((stalks k M).map_comp g g') y
  refine eq_one_of_smul_id hy ?_
  have h₂ := congrArg (fun g => (stalks k M).map g y) h
  have h₃ := congrArg (fun g => (stalks k M).map g y) h₁
  rw [CategoryTheory.Functor.map_id] at h₂ h₃
  rw [hc] at h₃
  rw [hc, hc, hc, hf, hf'] at h₂
  simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, h₃, smul_smul] at h₂
  rw [sq]
  exact h₂

end RefinedNotions.SatakeTorus

end
