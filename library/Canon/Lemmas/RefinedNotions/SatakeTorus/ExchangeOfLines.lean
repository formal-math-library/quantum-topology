import Canon.LanglandsStatement.SatakeTorus.Convolution
import Canon.Lemmas.RefinedNotions.SatakeTorus.ExchangeUnique

/-!
# The exchange of a line with itself

An equivariant D-module on the affine Grassmannian of a torus whose only value at the rational
points is a line commutes with itself under convolution, element by element.  So the map that takes
each `a ⋆ b` to `b ⋆ a` is the identity of its square: the exchange has no signs.

## Main results

* `RefinedNotions.SatakeTorus.mul_comm_delta`: two elements of a delta module commute.
* `RefinedNotions.SatakeTorus.map_fusionConstraint_delta`: fusion exchanges the factors of the square
  of a delta module by the identity.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory LanglandsStatement
open StatementNotions.SatakeTorus

namespace RefinedNotions.SatakeTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The value at the rational point `y` is spanned by one element and those at the other rational
points are zero. -/
def IsLineAt (A : Crystal (loopQuotient k (AddMonoidAlgebra k M)))
    (y : TorusGrassmannianPoints k M) : Prop :=
  (∃ e : rationalValue A y, ∀ v, ∃ t : k, t • e = v) ∧
    ∀ b, b ≠ y → ∀ v : rationalValue A b, v = 0

/-- Bilinear maps of the values of a line with themselves are symmetric. -/
theorem IsLineAt.pairAt_comm {A P : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
    {y : TorusGrassmannianPoints k M} (hA : IsLineAt A y) (q : RationalBilinear A A P)
    {R : CommAlgCat.{u} k} (x x' z : DRPoint k M R) (v : A.value R x) (w : A.value R x') :
    pairAt q x x' z v w = pairAt q x' x z w v := by
  refine LinearMap.congr_fun₂ (g := (pairAt q x' x z).flip) (part_ext₂ fun a v b w => ?_) v w
  rw [LinearMap.flip_apply, pairAt_part, pairAt_part]
  by_cases ha : a = y
  · by_cases hb : b = y
    · subst hb
      subst ha
      obtain ⟨e, he⟩ := hA.1
      obtain ⟨s, rfl⟩ := he v
      obtain ⟨t, rfl⟩ := he w
      simp only [map_smul, LinearMap.smul_apply, smul_comm s t, mul_comm]
    · rw [hA.2 b hb w]
      simp
  · rw [hA.2 a ha v]
    simp

variable [IsAlgClosed k] [CharZero k] {A C : TorusDModule k M}

/-- **Two elements of a line commute under convolution.** -/
theorem IsLineAt.mul_comm {y : TorusGrassmannianPoints k M} (hA : IsLineAt A.crystal y)
    (c : ConvolutionProduct A A C) {R : CommAlgCat.{u} k}
    {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x x' z : DRPoint k M R}
    {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x x' z p) (h' : IsTwistedClass g' x' x z p')
    (v : A.crystal.value R x) (w : A.crystal.value R x') : c.mul h v w = c.mul h' w v := by
  rw [c.mul_eq, c.mul_eq, hA.pairAt_comm]

/-- **The exchange of the two factors of the square of a line is the identity.** -/
theorem IsLineAt.eq_id_of_exchange {y : TorusGrassmannianPoints k M} (hA : IsLineAt A.crystal y)
    (c : ConvolutionProduct A A C) {φ : C ⟶ C}
    (hφ : ∀ {R : CommAlgCat.{u} k} {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : DRPoint k M R} {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x) (b : A.crystal.value R y),
      Crystal.valueMap φ.1 R z (c.mul h a b) = c.mul h' b a) : φ = 𝟙 C :=
  eq_of_exchange c c hφ fun h h' a b => hA.mul_comm c h h' a b

/-- A delta module is a line at its point. -/
theorem isLineAt_delta (y : TorusGrassmannianPoints k M) :
    IsLineAt (TorusDModule.delta y).crystal y := by
  classical
  let V := (GradedObject.single y).obj (𝟙_ (ModuleCat.{u} k))
  let i : V y ≅ 𝟙_ (ModuleCat.{u} k) := GradedObject.singleObjApplyIso y _
  refine ⟨⟨familyValueEquiv V y (i.inv.hom (1 : k)), fun v =>
    ⟨i.hom.hom ((familyValueEquiv V y).symm v), ?_⟩⟩, fun b hb v => ?_⟩
  · let c : k := i.hom.hom ((familyValueEquiv V y).symm v)
    have h : c • i.inv.hom (1 : k) = (familyValueEquiv V y).symm v := by
      rw [← map_smul, smul_eq_mul, mul_one]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom i.hom_inv_id) _
    exact (map_smul (familyValueEquiv V y) c _).symm.trans
      ((congrArg (familyValueEquiv V y) h).trans ((familyValueEquiv V y).apply_symm_apply v))
  · have : Subsingleton (V b) := ModuleCat.subsingleton_of_isZero
      ((GradedObject.isInitialSingleObjApply y (𝟙_ (ModuleCat.{u} k)) b hb).isZero)
    exact (familyValueEquiv V b).symm.toEquiv.subsingleton.elim v 0

/-- **Two elements of a delta module commute under convolution.** -/
theorem mul_comm_delta (y : TorusGrassmannianPoints k M)
    (c : ConvolutionProduct (TorusDModule.delta y) (TorusDModule.delta y) C) {R : CommAlgCat.{u} k}
    {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x x' z : DRPoint k M R}
    {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x x' z p) (h' : IsTwistedClass g' x' x z p')
    (v : (TorusDModule.delta y).crystal.value R x) (w : (TorusDModule.delta y).crystal.value R x') :
    c.mul h v w = c.mul h' w v :=
  (isLineAt_delta y).mul_comm c h h' v w

/-- **Fusion exchanges the factors of the square of a delta module by the identity**, with no
sign. -/
theorem map_fusionConstraint_delta (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [ConnectedSpace X.left]
    (y : TorusGrassmannianPoints k M) :
    (dModuleEquivalence k M).inverse.map
        (fusionConstraint X ((dModuleEquivalence k M).functor.obj (TorusDModule.delta y))
          ((dModuleEquivalence k M).functor.obj (TorusDModule.delta y))).hom = 𝟙 _ :=
  (isLineAt_delta y).eq_id_of_exchange ((exists_products k M).choose _ _)
    ((exists_products k M).choose_spec.2.2 X)

end RefinedNotions.SatakeTorus

end
