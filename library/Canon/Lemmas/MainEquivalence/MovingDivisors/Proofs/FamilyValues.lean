import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.LocalVanishing
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PointSheaves
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.InverseColours
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.KernelCoefficient
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ValuePairs

/-!
# Values of kernels at products of families

The coefficients of a kernel at a family of pairs depend only on the value of the kernel there, a
sheaf on an affine scheme. They vanish if this value is a retract of a sheaf without coefficients.

## Main results

* `SatakeTheory.MainEquivalence.FamilyProduct.toSkeleton_tensorObj`: the value at a family of pairs of
  the product of a sheaf on the first points with a kernel.
* `SatakeTheory.MainEquivalence.FamilyProduct.isZero_kernelCoefficient`: vanishing.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (SheafClasses)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The class of an inverse image of a product. -/
theorem toSkeleton_colourPullback_tensorObj {Y Y' : DerivedGeometry.Prestack.{u} k} (f : Y ⟶ Y')
    (A B : sheafColours Y') :
    (toSkeleton ((colourPullback f).obj (A ⊗ B)) : SheafClasses Y) =
      toSkeleton ((colourPullback f).obj A) * toSkeleton ((colourPullback f).obj B) := by
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
    Tori.toSkeleton_colourPullback, Skeleton.toSkeleton_tensorObj, map_mul]

/-- The inverse image along the identity of an affine scheme. -/
theorem toSkeleton_colourPullback_basePoint {S : CommAlgCat.{u} k}
    (T : sheafColours (affineBase S).deRham) :
    (toSkeleton ((colourPullback (deRhamMap (pointsTo (basePoint S)))).obj T) : SheafClasses _) =
      toSkeleton T := by
  obtain ⟨α⟩ := nonempty_hom_pointsTo (z := basePoint S) (F := BasedFunctor.id _) rfl
  obtain ⟨i⟩ := nonempty_colourPullback_iso α
  exact toSkeleton_eq_toSkeleton_iff.2 ⟨(i.app T).symm ≪≫ eqToIso (colourPullback_id_obj T)⟩

namespace FamilyProduct

variable {S : CommAlgCat.{u} k} {T₁ T₂ B : ClassicalPrestack k}
  {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory} {g g' : (fiberProduct τ₁ b).obj}
  {z : (fiberProduct τ₂ b).obj}

omit [CharZero k] in
/-- The map of algebras from the second family, after a base change. -/
theorem fromRight_eq {c : FamilyProduct g z} {c' : FamilyProduct g' z} {m : c.point ⟶ c'.point}
    (h : c.right ≫ m.snd = c'.right) :
    c'.fromRight = c.fromRight ≫ (fiberProduct τ₁ b).p.map m.fst := by
  have key := (@IsHomLift.commSq _ _ _ _ (fiberProduct τ₂ b).p _ _ _ _ _ _
    (FiberProductPoint.isHomLift_snd m)).w
  refine .trans ?_ ((congrArg ((fiberProduct τ₂ b).p.map c.right ≫ ·) key).trans
    (Category.assoc _ _ _).symm)
  exact (congrArg (· ≫ eqToHom c'.point.base_eq) ((congrArg (fiberProduct τ₂ b).p.map h.symm).trans
    (Functor.map_comp _ _ _))).trans (Category.assoc _ _ _)

variable (c : FamilyProduct g z)

/-- The inverse image of a sheaf on the first points, at a family of pairs. -/
theorem toSkeleton_colourPullback_fst (A : sheafColours T₁.deRham) :
    (toSkeleton ((colourPullback (deRhamMap (pointsTo c.pair))).obj
      ((colourPullback (deRhamMap (fiberProductFst τ₁ τ₂))).obj A)) : SheafClasses _) =
    toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map c.fromLeft.op)))).obj
      ((colourPullback (deRhamMap (pointsTo g.fst))).obj A)) := by
  obtain ⟨θ, hθ⟩ := exists_pointsTo_iso c.left.fst rfl
  obtain ⟨α⟩ := nonempty_pointsTo_comp_natTrans (fiberProductFst τ₁ τ₂) (a := c.pair)
    ((ofFunctorMap (coyoneda.map c.fromLeft.op)).comp (pointsTo g.fst)) (m := θ.inv)
      (@IsHomLift.inv_lift_inv _ _ _ _ T₁.p _ _ _ _ (Iso.refl _) θ hθ)
  obtain ⟨i⟩ := nonempty_colourPullback_iso α
  have i := i.app A
  rw [colourPullback_deRhamMap_comp_obj, colourPullback_deRhamMap_comp_obj] at i
  exact toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩

/-- The value at a family of pairs of the product of a sheaf on the first points with a kernel. -/
theorem toSkeleton_tensorObj (A : sheafColours T₁.deRham)
    {Y : sheafColours (affineBase ((fiberProduct τ₁ τ₂).p.obj c.pair)).deRham}
    {N : sheafColours (affineBase (T₁.p.obj g.fst)).deRham} {κ : SheafClasses _}
    (h : toSkeleton Y =
      toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map c.fromLeft.op)))).obj N) *
        κ) :
    toSkeleton ((colourPullback (deRhamMap (pointsTo (basePoint _)))).obj
      ((colourPullback (deRhamMap (pointsTo c.pair))).obj
        ((colourPullback (deRhamMap (fiberProductFst τ₁ τ₂))).obj A) ⊗ Y)) =
    toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map c.fromLeft.op)))).obj
      ((colourPullback (deRhamMap (pointsTo g.fst))).obj A ⊗ N)) * κ := by
  rw [toSkeleton_colourPullback_basePoint, Skeleton.toSkeleton_tensorObj, h,
    c.toSkeleton_colourPullback_fst, toSkeleton_colourPullback_tensorObj]
  exact (mul_assoc _ _ _).symm

/-- **Kernels without coefficients** at a family of pairs. -/
theorem isZero_kernelCoefficient [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    [Algebra.Smooth k (T₁.p.obj g.fst)] [Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj c.pair)]
    {K : sheafColours (fiberProduct τ₁ τ₂).deRham}
    {M : sheafColours (affineBase ((fiberProduct τ₁ τ₂).p.obj c.pair)).deRham}
    (s : Retract ((colourPullback (deRhamMap (pointsTo c.pair))).obj K) M)
    {A : sheafColours T₁.deRham} {ψ : T₂.p.obj z.fst} {φ : (fiberProduct τ₁ τ₂).p.obj c.pair}
    (hφ : c.fromRight ψ = φ)
    (h : IsZero ((colourCoefficient (basePoint ((fiberProduct τ₁ τ₂).p.obj c.pair)) c.fromLeft
      φ).obj ((colourPullback (deRhamMap (pointsTo c.pair))).obj
        ((colourPullback (deRhamMap (fiberProductFst τ₁ τ₂))).obj A) ⊗ M))) :
    IsZero ((kernelCoefficient K c ψ).obj A) := by
  subst hφ
  let C := (fiberProduct τ₁ τ₂).p.obj c.pair
  obtain ⟨j⟩ := nonempty_colourPullback_colourCoefficient_iso (pointsTo c.pair) (x := basePoint C)
    (y := c.pair) (pointLiftHom c.pair (basePoint C)) (φ := 𝟙 C)
    (hφ := ((fiberProduct τ₁ τ₂).exists_lift c.pair (𝟙 C)).choose_spec.choose_spec)
    Function.bijective_id (f := c.fromLeft) (f' := c.fromLeft) (Category.comp_id _)
    (ψ := c.fromRight ψ) (ψ' := c.fromRight ψ) rfl
  exact (h.of_mono (((Retract.ofIso (Functor.Monoidal.μIso (colourPullback (deRhamMap
    (pointsTo c.pair))) _ K).symm).trans (s.map (tensorLeft _))).map
      (colourCoefficient (basePoint C) c.fromLeft (c.fromRight ψ))).i).of_iso (j.app _).symm

end FamilyProduct

end SatakeTheory.MainEquivalence

end
