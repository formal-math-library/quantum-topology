import Canon.Lemmas.MainEquivalence.Covectors.TangentVectors
import Canon.Lemmas.MainEquivalence.SmoothLifts.ProductLift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalBasis

/-!
# Charts of correspondences at points with values in fields

Near a point with values in a field smooth algebras have coordinates, and a correspondence over a
closed subscheme extends to the ambient scheme.

## Main results

* `DerivedGeometry.exists_coordinates_factor`: coordinates on the source and the target of a
  homomorphism.
* `DerivedGeometry.exists_product_chart`: correspondences over a closed subscheme.
-/

noncomputable section

universe u

open TensorProduct
open Algebra.TensorProduct (productMap)

namespace DerivedGeometry

/-- **Smoothness over a localisation**: if homomorphisms from `B` are determined by their values on
`A`, then an algebra over `B` that is smooth over `A` is smooth over `B`. -/
theorem smooth_of_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B}
    {g : B →+* C} (hf : ∀ ⦃D : Type u⦄ [CommRing D] (u v : B →+* D), u.comp f = v.comp f → u = v)
    (hf' : f.FiniteType) (h : (g.comp f).Smooth) : g.Smooth := by
  algebraize [f, g, g.comp f]
  have : Algebra.FormallyUnramified A B := by
    refine Algebra.FormallyUnramified.iff_comp_injective.2 fun D _ _ I _ u v _ => ?_
    refine AlgHom.coe_ringHom_injective (hf _ _ (RingHom.ext fun a => ?_))
    exact (u.commutes a).trans (v.commutes a).symm
  have : Algebra.FormallySmooth B C := .of_restrictScalars A B C
  have : Algebra.FinitePresentation B C := .of_restrict_scalars_finitePresentation A B C
  exact RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩

/-- Formally smooth homomorphisms of algebras of finite type over a field are smooth. -/
theorem smooth_of_formallySmooth {k R S : Type*} [Field k] [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] [Algebra.FiniteType k R] [Algebra.FiniteType k S] {f : R →ₐ[k] S}
    (h : f.toRingHom.FormallySmooth) : f.toRingHom.Smooth := by
  have := Algebra.FiniteType.isNoetherianRing k R
  refine RingHom.smooth_def.2 ⟨h, RingHom.FinitePresentation.of_finiteType.1
    (RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R) ?_)⟩
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
  exact RingHom.finiteType_algebraMap.2 inferInstance

variable {k K : Type u} [Field k] [CommRing K] [Algebra k K] (hK : IsField K)

include hK

/-- Coordinates near a point with values in a field. -/
theorem exists_coordinates_away {D : Type u} [CommRing D] [Algebra k D] [Algebra.Smooth k D]
    (κ : D →ₐ[k] K) : ∃ g : D, IsUnit (κ g) ∧
      ∃ n : ℕ, Nonempty (CoordinateSystem k (Localization.Away g) (Fin n)) := by
  let := hK.toField
  obtain ⟨s, hs, hc⟩ := SatakeTheory.CoarseFunctor.Presentation.exists_finset_coordinates (k := k)
    (A := D) D
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ s, κ g ≠ 0 := by
    by_contra! h
    have h1 : Ideal.span (s : Set D) ≤ RingHom.ker κ.toRingHom := Ideal.span_le.2 h
    rw [hs] at h1
    exact one_ne_zero ((map_one κ).symm.trans (h1 (x := 1) trivial))
  exact ⟨g, isUnit_iff_ne_zero.2 hg0, (hc g hg (Localization.Away g)).1⟩

/-- **Coordinates on the source and the target of a homomorphism** near a point with values in a
field. -/
theorem exists_coordinates_factor {P D : Type u} [CommRing P] [CommRing D] [Algebra k P]
    [Algebra k D] [Algebra.Smooth k P] [Algebra.Smooth k D] (φ : P →ₐ[k] D) (κ : D →ₐ[k] K) :
    ∃ (P' D' : Type u) (_ : CommRing P') (_ : CommRing D') (_ : Algebra k P') (_ : Algebra k D')
      (m n : ℕ) (_ : CoordinateSystem k P' (Fin m)) (_ : CoordinateSystem k D' (Fin n))
      (i : P →ₐ[k] P') (φ' : P' →ₐ[k] D') (j : D →ₐ[k] D') (κ' : D' →ₐ[k] K),
        Algebra.Smooth k P' ∧ Algebra.Smooth k D' ∧ φ'.comp i = j.comp φ ∧ κ'.comp j = κ ∧
          j.toRingHom.Smooth ∧ (∀ v ∈ tangentVectors (κ'.comp φ'), (∀ p, v (i p) = 0) → v = 0) ∧
            ∀ ⦃R : Type u⦄ [CommRing R] [Algebra k R] (b : R →ₐ[k] D),
              (productMap b φ).toRingHom.Smooth → (productMap (j.comp b) φ').toRingHom.Smooth := by
  obtain ⟨f, hf, m, ⟨e⟩⟩ := exists_coordinates_away hK (κ.comp φ)
  let κ₁ : Localization.Away (φ f) →ₐ[k] K := IsLocalization.Away.liftAlgHom (φ f) hf
  have hP : Algebra.Smooth k (Localization.Away f) := .comp k P _
  have hD₁ : Algebra.Smooth k (Localization.Away (φ f)) := .comp k D _
  obtain ⟨g, hg, n, ⟨d⟩⟩ := exists_coordinates_away hK κ₁
  let κ₂ : Localization.Away g →ₐ[k] K := IsLocalization.Away.liftAlgHom g hg
  have hD₂ : Algebra.Smooth k (Localization.Away g) := .comp k (Localization.Away (φ f)) _
  let j₁ := IsScalarTower.toAlgHom k D (Localization.Away (φ f))
  let j₂ := IsScalarTower.toAlgHom k (Localization.Away (φ f)) (Localization.Away g)
  let j := j₂.comp j₁
  let i := IsScalarTower.toAlgHom k P (Localization.Away f)
  have hj₁ : j₁.toRingHom.Smooth := RingHom.smooth_algebraMap.2 inferInstance
  have hj₂ : j₂.toRingHom.Smooth := RingHom.smooth_algebraMap.2 inferInstance
  have hj : j.toRingHom.Smooth := hj₁.comp hj₂
  let φ' : Localization.Away f →ₐ[k] Localization.Away g :=
    IsLocalization.Away.liftAlgHom (f := j.comp φ) f
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (φ f)) (φ f)).map j₂)
  have hφ' : φ'.comp i = j.comp φ := AlgHom.ext fun r => IsLocalization.lift_eq _ r
  refine ⟨_, _, _, _, _, _, m, n, e, d, i, φ', j, κ₂, hP, hD₂, hφ', AlgHom.ext fun r =>
    (IsLocalization.lift_eq _ (j₁ r)).trans (IsLocalization.lift_eq _ r), hj, fun v hv hv' => ?_,
      fun R _ _ b h => ?_⟩
  · refine LinearMap.ext fun x => ?_
    obtain ⟨⟨p, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers f) x
    have h₃ := (congrArg v ht).trans (hv' p)
    rw [hv] at h₃
    have h₄ : v (algebraMap P (Localization.Away f) t) = 0 := hv' t
    rw [h₄, mul_zero, zero_add] at h₃
    exact ((IsLocalization.map_units (Localization.Away f) t).map
      (κ₂.comp φ')).mul_right_eq_zero.1 h₃
  · have h₃ : (productMap (j.comp b) φ').comp (Algebra.TensorProduct.map (AlgHom.id k R) i) =
        j.comp (productMap b φ) := Algebra.TensorProduct.ext' fun r p => by
      simpa using congrArg (j (b r) * ·) (AlgHom.congr_fun hφ' p)
    refine smooth_of_comp (f := (Algebra.TensorProduct.map (AlgHom.id k R) i).toRingHom)
      (fun E _ u v huv => ?_) ?_ ?_
    · have h₄ (t : R ⊗[k] P) : u (Algebra.TensorProduct.map (AlgHom.id k R) i t) =
          v (Algebra.TensorProduct.map (AlgHom.id k R) i t) := RingHom.congr_fun huv t
      refine Algebra.TensorProduct.ringHom_ext (RingHom.ext fun r => ?_)
        (IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun p => ?_))
      · simpa using h₄ (r ⊗ₜ 1)
      · exact (congrArg u (by simp [i])).trans ((h₄ (1 ⊗ₜ p)).trans (congrArg v (by simp [i])))
    · refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap R (R ⊗[k] P)) ?_
      have h₄ : Algebra.FiniteType R (R ⊗[k] Localization.Away f) := inferInstance
      have h₅ : (Algebra.TensorProduct.map (AlgHom.id k R) i).toRingHom.comp
          (algebraMap R (R ⊗[k] P)) = algebraMap R (R ⊗[k] Localization.Away f) :=
        RingHom.ext fun r => by simp
      rw [h₅]
      exact RingHom.finiteType_algebraMap.2 h₄
    · exact (congrArg (fun f => f.toRingHom.Smooth) h₃).mpr (h.comp hj)

/-- **A correspondence over a closed subscheme extends near a point** to one that is smooth over the
products with the ambient scheme. -/
theorem exists_product_chart {P B R R₁ S : Type u} [CommRing P] [CommRing B] [CommRing R]
    [CommRing R₁] [CommRing S] [Algebra k P] [Algebra k B] [Algebra k R] [Algebra k R₁]
    [Algebra k S] [Algebra.Smooth k P] [Algebra.Smooth k R] [Algebra.Smooth k R₁] {q : P →ₐ[k] B}
    (hq : Function.Surjective q) {ρ : B →ₐ[k] S} {σ : R →ₐ[k] S} {σ₁ : R₁ →ₐ[k] S}
    (h : (productMap ρ σ).toRingHom.Smooth) (h₁ : (productMap ρ σ₁).toRingHom.Smooth)
    (κ : S →ₐ[k] K) :
    ∃ (D S' : Type u) (_ : CommRing D) (_ : CommRing S') (_ : Algebra k D) (_ : Algebra k S')
      (φ : P →ₐ[k] D) (a : R →ₐ[k] D) (b : R₁ →ₐ[k] D) (l : S →ₐ[k] S') (π : D →ₐ[k] S')
      (κ' : S' →ₐ[k] K), Algebra.Smooth k D ∧ (productMap φ a).toRingHom.Smooth ∧
        (productMap b φ).toRingHom.Smooth ∧ Function.Surjective π ∧
          RingHom.ker π = (RingHom.ker q).map φ ∧ π.comp φ = l.comp (ρ.comp q) ∧
            π.comp a = l.comp σ ∧ π.comp b = l.comp σ₁ ∧ κ'.comp l = κ ∧
              l.toRingHom.Smooth := by
  have := hK.isDomain
  have := RingHom.ker_isPrime κ.toRingHom
  let e : (P ⧸ RingHom.ker q) ≃ₐ[k] B := Ideal.quotientKerAlgEquivOfSurjective hq
  have he {R : Type u} [CommRing R] [Algebra k R] {σ : R →ₐ[k] S}
      (h : (productMap ρ σ).toRingHom.Smooth) :
      (productMap (ρ.comp e.toAlgHom) σ).toRingHom.Smooth := by
    have h₂ : productMap (ρ.comp e.toAlgHom) σ =
        (productMap ρ σ).comp (Algebra.TensorProduct.congr e AlgEquiv.refl).toAlgHom :=
      Algebra.TensorProduct.ext' fun _ _ => by simp
    rw [h₂]
    exact (RingHom.Smooth.of_bijective
      (Algebra.TensorProduct.congr e (AlgEquiv.refl (A₁ := R))).bijective).comp h
  obtain ⟨s, hs, D, _, _, α', β', π, hα, hβ, hαβ, hπ, hker, hπα, hπβ⟩ :=
    Algebra.exists_product_lift (he h) (he h₁) (fun x => by simp) (RingHom.ker κ.toRingHom)
  have hs' : IsUnit (κ s) := by
    let := hK.toField
    exact isUnit_iff_ne_zero.2 hs
  let l := IsScalarTower.toAlgHom k S (Localization.Away s)
  let φ : P →ₐ[k] D := α'.comp Algebra.TensorProduct.includeLeft
  let a : R →ₐ[k] D := α'.comp Algebra.TensorProduct.includeRight
  let b : R₁ →ₐ[k] D := β'.comp Algebra.TensorProduct.includeRight
  have h₂ : productMap φ a = α' := Algebra.TensorProduct.ext' fun p r => by
    simp [φ, a, ← map_mul]
  have h₃ : productMap b φ = β'.comp (Algebra.TensorProduct.comm k R₁ P).toAlgHom :=
    Algebra.TensorProduct.ext' fun r p => by simp [φ, b, hαβ, ← map_mul]
  refine ⟨D, Localization.Away s, _, _, _, _, φ, a, b, l, π, IsLocalization.Away.liftAlgHom s hs',
    ?_, h₂ ▸ hα, ?_, hπ, hker, AlgHom.ext fun p => ?_, AlgHom.ext fun r => ?_,
      AlgHom.ext fun r => ?_, AlgHom.ext fun r => IsLocalization.lift_eq _ r,
        RingHom.smooth_algebraMap.2 inferInstance⟩
  · have h₄ : Algebra.Smooth k (P ⊗[k] R) := .comp k P _
    have h₅ := (RingHom.smooth_algebraMap.2 h₄).comp hα
    exact RingHom.smooth_algebraMap.1 (α'.comp_algebraMap ▸ h₅)
  · rw [h₃]
    exact (RingHom.Smooth.of_bijective (Algebra.TensorProduct.comm k R₁ P).bijective).comp hβ
  · refine (hπα p 1).trans ?_
    simp [l, e]
  · refine (hπα 1 r).trans ?_
    simp [l]
  · refine (hπβ 1 r).trans ?_
    simp [l]

end DerivedGeometry

end
