import Canon.Lemmas.MainEquivalence.Covectors.ProductPoints
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SlicePairs
import Canon.Lemmas.MainEquivalence.UniversalPoints.Proofs.ChartPush

/-!
# Initial points of products of affine schemes with slices

A point of the product of an affine scheme with the slice of a point `b` is a pair of maps of
algebras. It is initial if its algebra is the tensor product. Polynomials over the algebra of `b`
are an example, for an affine space.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_isInitial_slicePair`: initial points.
* `CommAlgCat.bijective_productMap_mvPolynomial`: polynomials.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry Opposite TensorProduct
open DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (sliceBase)

/-- Polynomials over an algebra are a tensor product. -/
theorem CommAlgCat.bijective_productMap_mvPolynomial {k : Type u} [CommRing k] (σ : Type u)
    {A B : CommAlgCat.{u} k} (j : B ⟶ A) [IsIso j] :
    Function.Bijective (Algebra.TensorProduct.productMap
      (MvPolynomial.mapAlgHom (σ := σ) (Algebra.ofId k A))
      ((IsScalarTower.toAlgHom k A (MvPolynomial σ A)).comp j.hom)) := by
  let e : MvPolynomial σ k ⊗[k] B ≃ₐ[k] MvPolynomial σ A :=
    (Algebra.TensorProduct.comm k _ _).trans ((Algebra.TensorProduct.congr
      (CommAlgCat.algEquivOfIso (asIso j)) .refl).trans
        ((MvPolynomial.algebraTensorAlgEquiv k A).restrictScalars k))
  have h : e.toAlgHom = Algebra.TensorProduct.productMap
      (MvPolynomial.mapAlgHom (σ := σ) (Algebra.ofId k A))
      ((IsScalarTower.toAlgHom k A (MvPolynomial σ A)).comp j.hom) :=
    Algebra.TensorProduct.ext' fun p b =>
      (MvPolynomial.algebraTensorAlgEquiv_tmul k A (j.hom b) p).trans
        ((Algebra.smul_def _ _).trans (mul_comm _ _))
  exact h ▸ e.bijective

/-- Products of initial points are initial. -/
def DerivedGeometry.ClassicalPrestack.IsProductPoint.isInitial {k : Type u} [CommRing k]
    {W T : ClassicalPrestack k} {w : W.obj} {u : T.obj} {P : (W.prod T).obj} {m : w ⟶ P.fst}
    {n : u ⟶ P.snd} (h : IsProductPoint m n) (hw : IsInitial w) (hu : IsInitial u) : IsInitial P :=
  .ofUniqueHom (fun _ => (h.existsUnique (hw.to _) (hu.to _)).choose) fun _ s =>
    (h.existsUnique (hw.to _) (hu.to _)).choose_spec.2 s ⟨hw.hom_ext _ _, hu.hom_ext _ _⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {B S : CommAlgCat.{u} k} {Z : ClassicalPrestack k} {b : Z.obj}

/-- The map from the initial point of a slice. -/
theorem isHomLift_chartPoint {y : (sliceBase b).obj} (h : (sliceBase b).p.obj y = S)
    {f : Z.p.obj b ⟶ S} (e : Z.p.map y.2 ≫ eqToHom h = f) :
    (sliceBase b).p.IsHomLift f (⟨y.2, Category.id_comp _⟩ : chartPoint b ⟶ y) := by
  subst h
  obtain rfl : Z.p.map y.2 = f := (Category.comp_id _).symm.trans e
  exact IsHomLift.map (sliceBase b).p (⟨y.2, Category.id_comp _⟩ : chartPoint b ⟶ y)

/-- **A pair of maps of algebras is initial** if its algebra is the tensor product. -/
theorem nonempty_isInitial_slicePair {φ : B ⟶ S} {f : Z.p.obj b ⟶ S}
    (h : Function.Bijective (Algebra.TensorProduct.productMap φ.hom f.hom)) :
    Nonempty (IsInitial (slicePair b φ f)) := by
  let u : (ofFunctor (coyoneda.obj (op B))).obj := ⟨B, 𝟙 B⟩
  let m : u ⟶ (slicePair b φ f).fst := ⟨φ, Category.id_comp φ⟩
  let n : chartPoint b ⟶ (slicePair b φ f).snd := ⟨(slicePair b φ f).snd.2, Category.id_comp _⟩
  have hP : IsProductPoint m n := (congrArg (fun g : Z.p.obj b ⟶ S => Function.Bijective
    (Algebra.TensorProduct.productMap φ.hom g.hom)) (map_slicePair b φ f)).mpr h
  exact ⟨hP.isInitial (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda _))
    (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda _))⟩

end SatakeTheory.MainEquivalence

end
