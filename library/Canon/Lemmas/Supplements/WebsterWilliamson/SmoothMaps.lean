import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Mathlib.RingTheory.Etale.Field

/-!
# Smooth maps from quotient stacks to affine spaces

Let the functions `z` on an open part of the space of a quotient stack form a smooth map to an
affine space. The group need not respect this map. So we compare a smooth point of the stack with
the affine space by a third space: the pairs of a point and an element of the group that takes it to
the open part. It is smooth over both.

## Main definitions and results

* `Supplements.WebsterWilliamson.IsSmoothMap z a`: smooth maps from the open part where `a` is
  invertible.
* `Supplements.WebsterWilliamson.IsSmoothMap.exists_section`: the third space, and its section
  over a smooth point in the open part.
-/

open CategoryTheory WebsterWilliamson QuotientStack
open scoped TensorProduct

namespace Supplements.WebsterWilliamson

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- A separable extension of fields gives an unramified extension of the polynomial rings. -/
instance {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsSeparable k F] :
    Algebra.FormallyUnramified (MvPolynomial ι k) (MvPolynomial ι F) := by
  have := Algebra.FormallyEtale.of_isSeparable k F
  refine Algebra.FormallyUnramified.iff_comp_injective.2 fun B _ _ I hI f g hfg ↦ ?_
  let : Algebra k B := ((algebraMap (MvPolynomial ι k) B).comp MvPolynomial.C).toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) B := .of_algebraMap_eq' rfl
  have h : (f.restrictScalars k).comp (IsScalarTower.toAlgHom k F (MvPolynomial ι F)) =
      (g.restrictScalars k).comp (IsScalarTower.toAlgHom k F (MvPolynomial ι F)) :=
    Algebra.FormallyUnramified.comp_injective I hI (AlgHom.ext fun x ↦ congr($hfg (.C x)))
  refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun x ↦ congr($h x)) fun i ↦ ?_)
  have h (f : MvPolynomial ι F →ₐ[MvPolynomial ι k] B) :
      f (.X i) = algebraMap (MvPolynomial ι k) B (.X i) := by
    rw [← f.commutes, MvPolynomial.algebraMap_def, MvPolynomial.map_X]
  exact (h f).trans (h g).symm

variable {k : Type} [Field k] {S : QuotientStack k}

/-- Finitely many functions on the part of the space of a quotient stack where a function `a` is
invertible form a smooth map to an affine space: points lift along ideals with square zero, with
any lift of the values of the functions. -/
structure IsSmoothMap {ι : Type} (z : ∀ (A : Type) [CommRing A] [Algebra k A], S.Points A → ι → A)
    (a : ∀ (A : Type) [CommRing A] [Algebra k A], S.Points A → A) : Prop where
  map_z {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (x : S.Points A) (i : ι) : f (z A x i) = z B (mapPoint f x) i
  map_a {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (x : S.Points A) : f (a A x) = a B (mapPoint f x)
  exists_lift {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} (hI : I ^ 2 = ⊥)
    {y : S.Points (B ⧸ I)} (hy : IsUnit (a _ y)) {w : ι → B}
    (hw : ∀ i, Ideal.Quotient.mk I (w i) = z _ y i) :
    ∃ y' : S.Points B, mapPoint (Ideal.Quotient.mkₐ k I) y' = y ∧ z _ y' = w

variable {H : CommAlgCat.{0} k} (hH : (S.group ⋙ forget GrpCat).CorepresentableBy H)
  {a : ∀ (A : Type) [CommRing A] [Algebra k A], S.Points A → A}
  (ha : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (x : S.Points A), f (a A x) = a B (mapPoint f x))
  {R : Type} [CommRing R] [Algebra k R] (x : S.Points R)

include hH ha in
/-- The pairs of a point over `R` and an element of the group that takes it to the open part of the
space where `a` is invertible are the points of a smooth `R`-algebra. -/
theorem exists_translates [Algebra.Smooth k H] :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra k E) (_ : IsScalarTower k R E)
      (t : S.Group E), Algebra.Smooth R E ∧
      IsUnit (a E (t • mapPoint (IsScalarTower.toAlgHom k R E) x)) ∧
      ∀ {B : Type} [CommRing B] [Algebra k B],
        (∀ {f f' : E →ₐ[k] B}, f.comp (IsScalarTower.toAlgHom k R E) =
          f'.comp (IsScalarTower.toAlgHom k R E) → mapGroup f t = mapGroup f' t → f = f') ∧
        ∀ (f : R →ₐ[k] B) (g : S.Group B), IsUnit (a B (g • mapPoint f x)) →
          ∃ f' : E →ₐ[k] B, f'.comp (IsScalarTower.toAlgHom k R E) = f ∧ mapGroup f' t = g := by
  let E₀ := R ⊗[k] H
  let u : S.Group E₀ := hH.homEquiv (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
  let y : S.Points E₀ := u • mapPoint (IsScalarTower.toAlgHom k R E₀) x
  have hy {B : Type} [CommRing B] [Algebra k B] (f : E₀ →ₐ[k] B) : f (a E₀ y) =
      a B (mapGroup f u • mapPoint (f.comp (IsScalarTower.toAlgHom k R E₀)) x) := by
    rw [ha, mapPoint_smul, mapPoint_comp]
  have hu {B : Type} [CommRing B] [Algebra k B] (f : E₀ →ₐ[k] B) : hH.homEquiv
      (CommAlgCat.ofHom (f.comp Algebra.TensorProduct.includeRight)) = mapGroup f u :=
    hH.homEquiv_comp (CommAlgCat.ofHom f) _
  let E := Localization.Away (a E₀ y)
  let i : E₀ →ₐ[k] E := IsScalarTower.toAlgHom k E₀ E
  have : Algebra.Smooth E₀ E := .of_isLocalization_Away (a E₀ y)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, mapGroup i u,
    .comp R E₀ E, ?_, fun {B _ _} ↦ ⟨fun {f f'} h h' ↦ ?_, fun f g h ↦ ?_⟩⟩
  · exact hy i ▸ IsLocalization.Away.algebraMap_isUnit (a E₀ y)
  · rw [← mapGroup_comp, ← mapGroup_comp, ← hu, ← hu] at h'
    have h₁ : f.comp i = f'.comp i := Algebra.TensorProduct.ext h
      congr(($(hH.homEquiv.injective h')).hom)
    exact AlgHom.coe_ringHom_injective
      (IsLocalization.ringHom_ext (.powers (a E₀ y)) congr(RingHomClass.toRingHom $h₁))
  · let g₀ : H →ₐ[k] B := (hH.homEquiv.symm g).hom
    let f₀ : E₀ →ₐ[k] B := Algebra.TensorProduct.lift f g₀ fun _ _ ↦ .all _ _
    have h₁ : f₀.comp (IsScalarTower.toAlgHom k R E₀) = f :=
      Algebra.TensorProduct.lift_comp_includeLeft ..
    have h₀ : f₀.comp Algebra.TensorProduct.includeRight = g₀ :=
      Algebra.TensorProduct.lift_comp_includeRight f g₀ fun _ _ ↦ .all _ _
    have h₂ : mapGroup f₀ u = g := (hu f₀).symm.trans
      ((congr_arg (hH.homEquiv <| CommAlgCat.ofHom ·) h₀).trans (hH.homEquiv.apply_symm_apply g))
    have h₃ : IsUnit (f₀ (a E₀ y)) := by rwa [hy, h₁, h₂]
    let f' : E →ₐ[k] B := IsLocalization.liftAlgHom (M := .powers (a E₀ y)) (f := f₀)
      (by rintro ⟨_, n, rfl⟩; simpa using h₃.pow n)
    have h₄ : f'.comp i = f₀ := AlgHom.ext fun x ↦ IsLocalization.lift_eq _ x
    exact ⟨f', h₁ ▸ h₄ ▸ rfl, by rw [← mapGroup_comp, h₄, h₂]⟩

variable {x} {ι : Type} [Finite ι] {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F]
  [Algebra F R] [IsScalarTower k F R] [Algebra.FiniteType F R]
  {z : ∀ (A : Type) [CommRing A] [Algebra k A], S.Points A → ι → A}

include hH in
attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- A smooth map from the open part of the space where `a` is invertible to an affine space gives a
smooth algebra over the affine space and over the ring `R` of a smooth point of the open part, with
a section over `R`. -/
theorem IsSmoothMap.exists_section [Algebra.Smooth k H] (hz : IsSmoothMap z a) (hx : IsSmooth x)
    (hax : IsUnit (a R x)) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra (MvPolynomial ι F) E) (_ : Algebra R E)
      (_ : Algebra F E) (_ : Algebra k E) (_ : IsScalarTower F (MvPolynomial ι F) E)
      (_ : IsScalarTower F R E) (_ : IsScalarTower k R E) (σ : E →ₐ[R] R) (t : S.Group E),
      Algebra.Smooth (MvPolynomial ι F) E ∧ Algebra.Smooth R E ∧
        IsUnit (a E (t • mapPoint (IsScalarTower.toAlgHom k R E) x)) ∧
        (∀ i, algebraMap (MvPolynomial ι F) E (.X i) =
          z E (t • mapPoint (IsScalarTower.toAlgHom k R E) x) i) ∧
        ∀ i, σ (algebraMap (MvPolynomial ι F) E (.X i)) = z R x i := by
  obtain ⟨E, _, _, _, _, t, _, hat, hE⟩ := exists_translates hH hz.map_a x
  let : Algebra F E := ((algebraMap R E).comp (algebraMap F R)).toAlgebra
  have : IsScalarTower F R E := .of_algebraMap_eq' rfl
  have : IsScalarTower k F E := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k R E, IsScalarTower.algebraMap_apply k F R]
    rfl
  let y : S.Points E := t • mapPoint (IsScalarTower.toAlgHom k R E) x
  let α : MvPolynomial ι F →ₐ[F] E := MvPolynomial.aeval (z E y)
  let : Algebra (MvPolynomial ι F) E := α.toRingHom.toAlgebra
  have : IsScalarTower F (MvPolynomial ι F) E := .of_algebraMap_eq fun c ↦ (α.commutes c).symm
  have hα (i : ι) : algebraMap (MvPolynomial ι F) E (.X i) = z E y i := MvPolynomial.aeval_X _ i
  obtain ⟨σ, hσ, hσ'⟩ := hE.2 (.id k R) 1 (by rwa [one_smul, mapPoint_id])
  let σ' : E →ₐ[R] R := { σ with commutes' := fun r ↦ congr($hσ r) }
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, σ', t, ?_, inferInstance, hat, hα, fun i ↦ ?_⟩
  · let P := MvPolynomial ι k
    let : Algebra P E := (α.toRingHom.comp (algebraMap P (MvPolynomial ι F))).toAlgebra
    have : IsScalarTower P (MvPolynomial ι F) E := .of_algebraMap_eq' rfl
    have : IsScalarTower k P E := .of_algebraMap_eq fun c ↦ by
      change _ = α (MvPolynomial.map _ (.C c))
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
    have hP (i : ι) : algebraMap P E (.X i) = z E y i := by
      rw [IsScalarTower.algebraMap_apply P (MvPolynomial ι F) E, MvPolynomial.algebraMap_def,
        MvPolynomial.map_X, hα]
    have : Algebra.FormallySmooth P E := .of_comp_surjective fun B _ _ I hI f ↦ by
      let : Algebra k B := ((algebraMap P B).comp MvPolynomial.C).toAlgebra
      have : IsScalarTower k P B := .of_algebraMap_eq' rfl
      let f₀ : E →ₐ[k] B ⧸ I := f.restrictScalars k
      have h₁ : mapPoint f₀ y = mapGroup f₀ t •
          mapPoint (f₀.comp (IsScalarTower.toAlgHom k R E)) x := by
        rw [mapPoint_smul, mapPoint_comp]
      obtain ⟨y', hy', hy''⟩ := hz.exists_lift hI (y := mapPoint f₀ y)
        (w := fun i ↦ algebraMap P B (.X i)) (hz.map_a f₀ y ▸ hat.map f₀) fun i ↦ by
          rw [← hz.map_z, ← hP]
          exact (f.commutes _).symm
      obtain ⟨g, t', hg, ht', h₂⟩ := hx B I hI y' _ (mapGroup f₀ t) (h₁.symm.trans hy'.symm)
      have h₃ : IsUnit (a B (t' • mapPoint g x)) := by
        rw [h₂]
        refine (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 ?_
        have h₄ := hz.map_a (Ideal.Quotient.mkₐ k I) y'
        exact h₄ ▸ hy' ▸ hz.map_a f₀ y ▸ hat.map f₀
      obtain ⟨g', hg', hgt⟩ := hE.2 g t' h₃
      have h₄ : (Ideal.Quotient.mkₐ k I).comp g' = f₀ := hE.1 (by rw [AlgHom.comp_assoc, hg', hg])
        (by rw [mapGroup_comp, hgt, ht'])
      have h₅ : g'.toRingHom.comp (algebraMap P E) = algebraMap P B :=
        MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
      · exact ⟨{ g' with commutes' := fun p ↦ congr($h₅ p) }, AlgHom.ext fun e ↦ congr($h₄ e)⟩
      · exact (congr_arg g' (IsScalarTower.algebraMap_apply k P E c).symm).trans (g'.commutes c)
      · rw [RingHom.comp_apply, hP]
        refine (hz.map_z g' y i).trans ?_
        rw [mapPoint_smul, ← mapPoint_comp, hg', hgt, h₂, hy'']
    have : Algebra.FormallySmooth (MvPolynomial ι F) E := .of_restrictScalars P _ _
    have : Algebra.FinitePresentation (MvPolynomial ι F) E := by
      have : Algebra.FiniteType F E := .trans (S := R) inferInstance inferInstance
      exact Algebra.FinitePresentation.of_finiteType.1 (.of_restrictScalars_finiteType F _ _)
    exact ⟨inferInstance, inferInstance⟩
  · have h : mapPoint σ y = x := by
      rw [mapPoint_smul, ← mapPoint_comp, hσ, hσ', one_smul, mapPoint_id]
    rw [hα]
    exact (hz.map_z σ y i).trans (h ▸ rfl)

end Supplements.WebsterWilliamson
