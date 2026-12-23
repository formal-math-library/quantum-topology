import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineAction

/-!
# Equivariant maps of affine schemes

For actions of an affine group on two affine schemes, the equivariant maps between them are the maps
of algebras in the other direction that commute with the coactions.

## Main results

* `SatakeTheory.DerivedFoundations.exists_hom_affineAction_equiv`

## See more

* J. C. Jantzen, *Representations of algebraic groups*, I.2.8
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra Opposite TensorProduct
open Algebra.TensorProduct (includeLeft includeRight map productMap)

namespace SatakeTheory.DerivedFoundations

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]

/-- Equivariant maps are equal when their maps of functors are. -/
theorem actedFunctor_hom_ext {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {X Y : ActedFunctor G}
    {f g : X.Hom Y} (h : f.toNatTrans = g.toNatTrans) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- A map of algebras that commutes with coactions commutes with translates. -/
theorem translate_comp_of_comp_eq {c : A →ₐ[k] H ⊗[k] A} {d : B →ₐ[k] H ⊗[k] B} {φ : B →ₐ[k] A}
    (h : c.comp φ = (map (AlgHom.id k H) φ).comp d) {R : Type*} [CommRing R] [Algebra k R]
    (g : H →ₐ[k] R) (x : A →ₐ[k] R) : (translate c g x).comp φ = translate d g (x.comp φ) := by
  refine (AlgHom.comp_assoc _ _ _).trans ((congrArg (productMap g x).comp h).trans ?_)
  refine (AlgHom.comp_assoc _ _ _).symm.trans (congrArg (AlgHom.comp · d) ?_)
  ext <;> simp

/-- An equivariant map composes points with its value at the tautological point. -/
theorem hom_app_eq {c : AffineCoaction k H A} {d : AffineCoaction k H B}
    (f : (affineAction c).Hom (affineAction d)) {R : CommAlgCat.{u} k}
    (x : CommAlgCat.of k A ⟶ R) :
    f.toNatTrans.app R x =
      (show CommAlgCat.of k B ⟶ CommAlgCat.of k A from f.toNatTrans.app _ (𝟙 _)) ≫ x := by
  have h := f.toNatTrans.naturality_apply x (𝟙 (CommAlgCat.of k A))
  exact (congrArg (f.toNatTrans.app R) (Category.id_comp x).symm).trans h

/-- The equivariant maps between affine schemes with actions of an affine group are the maps of
algebras that commute with the coactions. -/
theorem exists_hom_affineAction_equiv (c : AffineCoaction k H A) (d : AffineCoaction k H B) :
    ∃ e : (affineAction c).Hom (affineAction d) ≃
        {φ : B →ₐ[k] A // c.coact.comp φ = (map (AlgHom.id k H) φ).comp d.coact},
      ∀ (f : (affineAction c).Hom (affineAction d)) (R : CommAlgCat.{u} k)
        (x : CommAlgCat.of k A ⟶ R),
        (f.toNatTrans.app R x : CommAlgCat.of k B ⟶ R).hom = x.hom.comp (e f).1 := by
  let val (f : (affineAction c).Hom (affineAction d)) : B →ₐ[k] A :=
    (show CommAlgCat.of k B ⟶ CommAlgCat.of k A from f.toNatTrans.app _ (𝟙 _)).hom
  have hval (f : (affineAction c).Hom (affineAction d)) (R : CommAlgCat.{u} k)
      (x : CommAlgCat.of k A ⟶ R) :
      (f.toNatTrans.app R x : CommAlgCat.of k B ⟶ R).hom = x.hom.comp (val f) :=
    congrArg CommAlgCat.Hom.hom (hom_app_eq f x)
  refine ⟨⟨fun f => ⟨val f, ?_⟩, fun φ => ⟨coyoneda.map (CommAlgCat.ofHom φ.1).op, fun R g x =>
    CommAlgCat.hom_ext (translate_comp_of_comp_eq φ.2 (algHom g) x.hom)⟩, fun f => ?_,
    fun φ => Subtype.ext (AlgHom.id_comp φ.1)⟩, hval⟩
  · let x₀ : CommAlgCat.of k A ⟶ CommAlgCat.of k (H ⊗[k] A) := CommAlgCat.ofHom includeRight
    have h := (hval f _ _).symm.trans (congrArg CommAlgCat.Hom.hom (f.equivariant
      (CommAlgCat.of k (H ⊗[k] A)) (Points.ofAlgHom k H includeLeft) x₀))
    refine (congrArg (AlgHom.comp · (val f)) (translate_include c.coact).symm).trans (h.trans ?_)
    refine congrArg (AlgHom.comp · d.coact) ?_
    refine (congrArg (productMap _) (hval f _ x₀)).trans ?_
    ext <;> simp [x₀, algHom_ofAlgHom]
  · refine actedFunctor_hom_ext (NatTrans.ext (funext fun R => ?_))
    ext x
    exact (hom_app_eq f x).symm

end SatakeTheory.DerivedFoundations
