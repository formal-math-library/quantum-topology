import Canon.Lemmas.Algebra.Homology.DerivedCategory.FiniteProjective
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.Div
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# The square of the affine line

The tensor square of the polynomials in one variable is the ring of polynomials in two variables.
The polynomials in one variable are its quotient by the difference of the variables, which is no
zero divisor, so they are compact in its derived category.

## Main results

* `Polynomial.isPushout_square`
* `Polynomial.factorsFiniteSums_square`
-/

universe w u

open CategoryTheory Triangulated.CompactThick
open scoped Polynomial

noncomputable section

namespace Polynomial

variable (k : Type u) [CommRing k]

/-- The polynomials in two variables are the tensor square of those in one. -/
theorem isPushout_square : IsPushout (CommAlgCat.ofHom (Algebra.ofId k k[X]))
    (CommAlgCat.ofHom (Algebra.ofId k k[X])) (CommAlgCat.ofHom (CAlgHom : k[X] →ₐ[k] k[X][X]))
    (CommAlgCat.ofHom (aeval (X : k[X][X]))) := by
  refine ⟨⟨CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k[X][X]) _ _)⟩,
    ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => CommAlgCat.ofHom
      (eval₂AlgHom s.inl.hom (s.inr.hom (X : k[X])) fun a => Commute.all _ _)) (fun s => ?_)
      (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · exact CommAlgCat.hom_ext (AlgHom.ext fun a => eval₂_C _ _)
  · refine CommAlgCat.hom_ext (algHom_ext ?_)
    change eval₂ _ _ (aeval (X : k[X][X]) (X : k[X])) = _
    rw [aeval_X, eval₂_X]
  · refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
    change m.hom a = eval₂ _ _ a
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
    | monomial n a =>
      have hC : m.hom (C a) = s.inl.hom a := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h₁) a
      have hX : m.hom (X : k[X][X]) = s.inr.hom (X : k[X]) := by
        have := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h₂) (X : k[X])
        rw [← this]
        change _ = m.hom (aeval (X : k[X][X]) (X : k[X]))
        rw [aeval_X]
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, hX, eval₂_mul, eval₂_C, eval₂_X_pow]
      rfl

/-- The product of polynomials in one variable, which sets the two variables equal. -/
def squareMul : k[X][X] →ₐ[k] k[X] := eval₂AlgHom (AlgHom.id k k[X]) X fun _ => Commute.all _ _

variable {k}

/-- The product evaluates the second variable at the first. -/
theorem squareMul_apply (p : k[X][X]) : squareMul k p = eval X p := eval₂_id

/-- The product restricts to the identity along the first map. -/
theorem squareMul_comp_C : (squareMul k).comp CAlgHom = AlgHom.id k _ :=
  AlgHom.ext fun _ => eval₂_C _ _

/-- The product restricts to the identity along the second map. -/
theorem squareMul_comp_aeval : (squareMul k).comp (aeval (X : k[X][X])) = AlgHom.id k _ :=
  algHom_ext (by
    rw [AlgHom.comp_apply, aeval_X, squareMul_apply, eval_X]
    rfl)

/-- **The polynomials in one variable are compact over those in two variables.** -/
theorem factorsFiniteSums_square [HasDerivedCategory.{w} (ModuleCat.{u} k[X][X])] :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} k[X][X]))
      ((DerivedCategory.singleFunctor _ 0).obj
        ((ModuleCat.restrictScalars (squareMul k).toRingHom).obj (ModuleCat.of k[X] k[X]))) := by
  let M := (ModuleCat.restrictScalars (squareMul k).toRingHom).obj (ModuleCat.of k[X] k[X])
  let f : k[X][X] →ₗ[k[X][X]] k[X][X] := LinearMap.mulLeft _ (X - C X)
  let g : k[X][X] →ₗ[k[X][X]] M :=
    { toFun := squareMul k
      map_add' := map_add (squareMul k)
      map_smul' := map_mul (squareMul k) }
  have hg : ∀ p : k[X][X], g p = 0 ↔ X - C X ∣ p := fun p => by
    change squareMul k p = 0 ↔ _
    rw [squareMul_apply, dvd_iff_isRoot, IsRoot.def]
  have hS : (ModuleCat.shortComplexOfCompEqZero f g
      (LinearMap.ext fun p => (hg _).2 (dvd_mul_right _ p))).ShortExact := by
    refine ModuleCat.shortComplex_shortExact _ (fun p => ⟨fun hp => ?_, ?_⟩) ?_ fun p =>
      ⟨C p, AlgHom.congr_fun squareMul_comp_C p⟩
    · obtain ⟨q, hq⟩ := (hg p).1 hp
      exact ⟨q, hq.symm⟩
    · rintro ⟨q, rfl⟩
      exact (hg _).2 (dvd_mul_right _ q)
    · exact (monic_X_sub_C (X : k[X])).isRegular.left
  exact DerivedCategory.factorsFiniteSums_single_of_shortExact hS
    DerivedCategory.factorsFiniteSums_free DerivedCategory.factorsFiniteSums_free

end Polynomial

end
