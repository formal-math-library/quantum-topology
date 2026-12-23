import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Unramified.Finite

/-!
# Étale neighbourhoods

The étale algebras over a ring `R` with a homomorphism to a fixed `R`-algebra `X` form a filtered
category, which is essentially small.
-/

universe u

open CategoryTheory Limits TensorProduct

namespace StatementNotions.EtaleCohomology

variable (R : Type u) [CommRing R]

/-- Étale algebras, as a property of the objects of the category of `R`-algebras. -/
def etaleAlgebras : ObjectProperty (CommAlgCat.{u} R) := fun A ↦ Algebra.Etale R A

variable {R} in
/-- An étale algebra as an object of the category of étale algebras. -/
abbrev etaleAlgebras.of (E : Type u) [CommRing E] [Algebra R E] [h : Algebra.Etale R E] :
    (etaleAlgebras R).FullSubcategory :=
  ⟨.of R E, h⟩

instance (A : (etaleAlgebras R).FullSubcategory) : Algebra.Etale R A.obj := A.2

instance : EssentiallySmall.{u} (etaleAlgebras R).FullSubcategory :=
  have h : etaleAlgebras R ≤ fun A : CommAlgCat.{u} R ↦ Algebra.FiniteType R A :=
    fun A (_ : Algebra.Etale R A) ↦ inferInstance
  essentiallySmall_of_fully_faithful (ObjectProperty.ιOfLE h)

variable {R} (X : CommAlgCat.{u} R)

/-- Étale neighbourhoods of `Spec X → Spec R`: étale `R`-algebras with a homomorphism to `X`. -/
abbrev Neighbourhood := CostructuredArrow (etaleAlgebras R).ι X

namespace Neighbourhood

variable {X}

/-- The neighbourhood of an étale algebra and a homomorphism. -/
abbrev of {E : Type u} [CommRing E] [Algebra R E] [Algebra.Etale R E] (φ : E →ₐ[R] X) :
    Neighbourhood X :=
  CostructuredArrow.mk (Y := etaleAlgebras.of E) (CommAlgCat.ofHom φ)

/-- A homomorphism of étale algebras over `X`. -/
abbrev homOf {N : Neighbourhood X} {E : Type u} [CommRing E] [Algebra R E] [Algebra.Etale R E]
    {φ : E →ₐ[R] X} (f : N.left.obj →ₐ[R] E) (h : φ.comp f = N.hom.hom) : N ⟶ of φ :=
  CostructuredArrow.homMk (ObjectProperty.homMk (CommAlgCat.ofHom f)) (by ext1; exact h)

lemma hom_comp {N N' : Neighbourhood X} (f : N ⟶ N') :
    N'.hom.hom.comp f.left.hom.hom = N.hom.hom :=
  congr_arg CommAlgCat.Hom.hom (CostructuredArrow.w f)

/-- A function whose value at `X` is invertible may be inverted. -/
lemma exists_away (N : Neighbourhood X) {s : N.left.obj} (hs : IsUnit (N.hom.hom s)) :
    ∃ φ : Localization.Away s →ₐ[R] X,
      φ.comp (IsScalarTower.toAlgHom R N.left.obj (Localization.Away s)) = N.hom.hom := by
  refine ⟨IsLocalization.liftAlgHom (M := .powers s) (f := N.hom.hom) ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    simpa using hs.pow n
  · ext x
    simp

end Neighbourhood

instance : EssentiallySmall.{u} (Neighbourhood X) :=
  .mk' (CostructuredArrow.pre (equivSmallModel _).inverse (etaleAlgebras R).ι X).asEquivalence.symm

instance : IsFiltered (Neighbourhood X) where
  nonempty := ⟨.of (Algebra.ofId R X)⟩
  cocone_objs N N' := by
    have : Algebra.Etale R (N.left.obj ⊗[R] N'.left.obj) :=
      .comp R N.left.obj (N.left.obj ⊗[R] N'.left.obj)
    exact ⟨.of (E := N.left.obj ⊗[R] N'.left.obj)
      (Algebra.TensorProduct.lift N.hom.hom N'.hom.hom fun _ _ ↦ .all _ _),
      Neighbourhood.homOf Algebra.TensorProduct.includeLeft (by ext; simp),
      Neighbourhood.homOf Algebra.TensorProduct.includeRight (by ext; simp), trivial⟩
  cocone_maps N N' f g := by
    let h : N.left.obj ⊗[R] N.left.obj →ₐ[R] N'.left.obj :=
      Algebra.TensorProduct.lift f.left.hom.hom g.left.hom.hom fun _ _ ↦ .all _ _
    let e := h (Algebra.FormallyUnramified.elem R N.left.obj)
    have hφ : N'.hom.hom.comp h = N.hom.hom.comp (Algebra.TensorProduct.lmul' R) := by
      ext x
      · simpa [h] using DFunLike.congr_fun (Neighbourhood.hom_comp f) x
      · simpa [h] using DFunLike.congr_fun (Neighbourhood.hom_comp g) x
    have he : N'.hom.hom e = 1 := by
      simpa [Algebra.FormallyUnramified.lmul_elem] using
        DFunLike.congr_fun hφ (Algebra.FormallyUnramified.elem R N.left.obj)
    have heq (x : N.left.obj) : f.left.hom.hom x * e = g.left.hom.hom x * e := by
      simpa [h] using (congr_arg h (Algebra.FormallyUnramified.one_tmul_mul_elem (R := R) x)).symm
    obtain ⟨φ, hφ'⟩ := N'.exists_away (he ▸ isUnit_one)
    refine ⟨.of φ, Neighbourhood.homOf _ hφ', ?_⟩
    ext x
    refine (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away e) e).mul_right_cancel ?_
    simpa using congr_arg (algebraMap N'.left.obj (Localization.Away e)) (heq x)

end StatementNotions.EtaleCohomology
