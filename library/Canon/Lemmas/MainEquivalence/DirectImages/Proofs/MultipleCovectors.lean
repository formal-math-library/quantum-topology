import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.DirectImageCovectors
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ImageMultiples

/-!
# Covectors of multiples of an inverse image

Let `D` be smooth over the product of the smooth affine schemes `Spec R` and `Spec S`.  The
covectors of an inverse image along `Spec D ⟶ Spec R`, multiplied with one along `Spec D ⟶ Spec S`,
come from covectors of `Spec R`, up to covectors of `Spec S`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isCharacteristic_of_affineInverse`: inverse images.
* `SatakeTheory.MainEquivalence.exists_isCharacteristic_of_isMultiple`: multiples.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TensorProduct
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.SmoothCrystals (inverseImage isCharacteristic_action_inverseImage_iff)
open LanglandsStatement (testHom)
open Algebra.TensorProduct (productMap productMap_left productMap_right includeLeft includeRight)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {R S D : Type u} [CommRing R] [CommRing S] [CommRing D]
  [Algebra k R] [Algebra k S] [Algebra k D]

theorem deRhamSpecMap_comp (φ : R →ₐ[k] S) (ψ : S →ₐ[k] D) {χ : R →ₐ[k] D} (h : ψ.comp φ = χ) :
    deRhamSpecMap ψ ≫ deRhamSpecMap φ = deRhamSpecMap χ := by
  subst h
  exact ((deRhamSpec k).map_comp (CommAlgCat.ofHom ψ).op (CommAlgCat.ofHom φ).op).symm

variable [CharZero k]

/-- Inverse images of crystals on affine schemes. -/
abbrev affineInverse (φ : R →ₐ[k] D) : AffineCrystals k R ⥤ AffineCrystals k D :=
  schemeInverse (testHom (CommAlgCat.ofHom φ))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k R] [Algebra.Smooth k S] [Algebra.Smooth k D]

/-- The sections of an inverse image along a flat map, in all degrees. -/
theorem nonempty_shift_sectionModule_iso (f : R →ₐ[k] D) (hf : f.toRingHom.Flat) (l : ℤ) :
    letI := f.toRingHom.toAlgebra
    haveI : IsScalarTower k R D := .of_algebraMap_eq fun c => (f.commutes c).symm
    Nonempty ((shiftFunctor _ l ⋙ sectionModule k R) ⋙ inverseImage k R D ≅
      affineInverse f ⋙ shiftFunctor _ l ⋙ sectionModule k D) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R D := .of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨e⟩ := nonempty_sectionModule_iso f hf
  obtain ⟨_, _⟩ := exists_isTriangulated_inverse ((Scheme.schemePoints (CommRingCat.of k)).map
    ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op))
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (shiftFunctor _ l) e ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((affineInverse f).commShiftIso l) (sectionModule k D) ≪≫
        Functor.associator _ _ _⟩

variable {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {n m p : ℕ}
  (c : CoordinateSystem k R (Fin n)) (e : CoordinateSystem k S (Fin m))
  (d : CoordinateSystem k D (Fin p)) {K : Type*} [CommRing K] [IsDomain K] [Algebra k K]
  {χ : A →ₐ[k] K} {π : D →ₐ[k] K} {ζ : Fin p → K} {l : ℤ}

include c in
/-- **Covectors of an inverse image** along a smooth homomorphism. -/
theorem exists_isCharacteristic_of_affineInverse {f : R →ₐ[k] D} (hf : f.toRingHom.Smooth)
    {F : AffineCrystals k R} {α : A →ₐ[k] End F} {G : AffineCrystals k D} {δ : A →ₐ[k] End G}
    (i : G ≅ (affineInverse f).obj F) (hi : ∀ a, δ a ≫ i.hom = i.hom ≫ (affineInverse f).map (α a))
    (hζ : d.IsCharacteristic (sectionAction δ l) (productMap χ π).toRingHom ζ) :
    ∃ η : Fin n → K, c.IsCharacteristic (sectionAction α l)
        (productMap χ (π.comp f)).toRingHom η ∧
      ∀ i, ζ i = ∑ l, π (d.deriv i (f (c.coord l))) * η l := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R D := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Algebra.Smooth R D := hf
  have : IsNoetherianRing (A ⊗[k] D) := Algebra.FiniteType.isNoetherianRing A _
  obtain ⟨t⟩ := nonempty_shift_sectionModule_iso f hf.flat l
  let H := shiftFunctor (AffineCrystals k D) l ⋙ sectionModule k D
  have h₁ := (CoordinateSystem.isCharacteristic_iff_of_iso
    (β' := ((inverseImage k R D).mapEndAlgHom _).comp (sectionAction α l))
    (H.mapIso i ≪≫ (t.app F).symm) fun a => ?_).1 hζ
  · obtain ⟨η, h, h'⟩ := (isCharacteristic_action_inverseImage_iff c d (sectionAction α l) _
      (fun _ => rfl) (productMap χ π).toRingHom ζ).1 h₁
    have h₂ : (productMap χ π).comp (Algebra.TensorProduct.map (AlgHom.id k A)
        (IsScalarTower.toAlgHom k R D)) = productMap χ (π.comp f) :=
      Algebra.TensorProduct.ext' fun a r => rfl
    have h₃ (s : D) : (productMap χ π).toRingHom (1 ⊗ₜ s) = π s := by
      change χ 1 * π s = _
      rw [map_one, one_mul]
    refine ⟨η, ?_, fun i => ?_⟩
    · rw [← h₂]
      exact h'
    · simp only [h, h₃]
      rfl
  · have h₁ : H.map (δ a) ≫ H.map i.hom = H.map i.hom ≫ H.map ((affineInverse f).map (α a)) := by
      rw [← H.map_comp, hi, H.map_comp]
    have h₂ : H.map ((affineInverse f).map (α a)) ≫ t.inv.app F =
        t.inv.app F ≫ (inverseImage k R D).map (sectionAction α l a) :=
      t.inv.naturality (α a)
    change H.map (δ a) ≫ H.map i.hom ≫ t.inv.app F =
      (H.map i.hom ≫ t.inv.app F) ≫ (inverseImage k R D).map (sectionAction α l a)
    rw [reassoc_of% h₁, h₂, Category.assoc]

include c e in
/-- **Covectors of multiples of an inverse image** over a smooth scheme over a product. -/
theorem exists_isCharacteristic_of_isMultiple {φ : R →ₐ[k] D} {ψ : S →ₐ[k] D}
    (h : (productMap φ ψ).toRingHom.Smooth) {F : AffineCrystals k R} {α : A →ₐ[k] End F}
    {N : AffineCrystals k S} {G : AffineCrystals k D} {δ : A →ₐ[k] End G}
    (hG : IsMultiple ((affineInverse ψ).obj N) (((affineInverse φ).mapEndAlgHom F).comp α) δ)
    (hζ : d.IsCharacteristic (sectionAction δ l) (productMap χ π).toRingHom ζ) :
    ∃ (j : ℤ) (η : Fin n → K), c.IsCharacteristic (sectionAction α j)
        (productMap χ (π.comp φ)).toRingHom η ∧ ∀ v ∈ tangentVectors π, (∀ s, v (ψ s) = 0) →
          ∑ i, v (d.coord i) * ζ i = ∑ l, v (φ (c.coord l)) * η l := by
  let i₁ : R →ₐ[k] R ⊗[k] S := includeLeft
  let i₂ : S →ₐ[k] R ⊗[k] S := includeRight
  have hE : Algebra.Smooth k (R ⊗[k] S) := .comp k R _
  have hb : Function.Bijective (productMap i₁ i₂) := by
    have h₁ : productMap i₁ i₂ = AlgHom.id k _ := Algebra.TensorProduct.ext' fun r s => by
      simp [i₁, i₂]
    rw [h₁]
    exact Function.bijective_id
  let c' := (CoordinateSystem.prod hb c e).reindex finSumFinEquiv
  let δ' := (((affineExterior i₁ i₂).flip.obj N).mapEndAlgHom F).comp α
  have h₁ := (isMultiple_exteriorFunctor (deRhamSpecMap i₁) (deRhamSpecMap i₂) α N).comp_pullback
    (deRhamSpecMap (productMap φ ψ)) (deRhamSpecMap_comp i₁ (productMap φ ψ) (productMap_left _ _))
      (deRhamSpecMap_comp i₂ (productMap φ ψ) (productMap_right _ _))
  obtain ⟨i, hi⟩ := hG.exists_iso h₁
  obtain ⟨η, h₂, h₃⟩ := exists_isCharacteristic_of_affineInverse c' d h (α := δ') i hi hζ
  have := Algebra.FiniteType.isNoetherianRing A (A ⊗[k] (R ⊗[k] S))
  have hd (l : Fin n) (r : R) : c'.deriv (Fin.castAdd m l) (i₁ r) = i₁ (c.deriv l r) := by
    rw [CoordinateSystem.deriv_reindex, finSumFinEquiv_symm_apply_castAdd]
    exact CoordinateSystem.prod_deriv_inl_left hb c e l r
  have hd' (l : Fin n) (s : S) : c'.deriv (Fin.castAdd m l) (i₂ s) = 0 := by
    rw [CoordinateSystem.deriv_reindex, finSumFinEquiv_symm_apply_castAdd]
    exact CoordinateSystem.prod_deriv_inl_right hb c e l s
  obtain ⟨j, hj⟩ := exists_isCharacteristic_of_affineExterior (σ := Fin.castAdd m) c e hb hd hd'
    (α := α) (N := N) (δ := δ') (Iso.refl _)
      (fun a => (Category.comp_id _).trans (Category.id_comp _).symm) h₂
  refine ⟨j, η ∘ Fin.castAdd m, ?_, fun v hv hv' => ?_⟩
  · have h₄ : (productMap χ (π.comp (productMap φ ψ))).comp (Algebra.TensorProduct.map
        (AlgHom.id k A) i₁) = productMap χ (π.comp φ) := by
      refine Algebra.TensorProduct.ext' fun a r => ?_
      simp [i₁]
    rw [← h₄]
    exact hj
  · have h₄ (y : D) : v y = ∑ i, v (d.coord i) * π (d.deriv i y) := by
      refine (congrArg (fun w : tangentVectors π => w.1 y)
        (d.eq_sum_tangentVector π ⟨v, hv⟩)).trans ?_
      simp [LinearMap.sum_apply, CoordinateSystem.tangentVector]
    have h₅ : ∑ i, v (d.coord i) * ζ i = ∑ l, v (productMap φ ψ (c'.coord l)) * η l := by
      simp_rw [h₃, Finset.mul_sum, h₄ (productMap φ ψ _), Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [h₅, Fin.sum_univ_add]
    simp [c', i₁, i₂, hv']

end SatakeTheory.MainEquivalence

end
