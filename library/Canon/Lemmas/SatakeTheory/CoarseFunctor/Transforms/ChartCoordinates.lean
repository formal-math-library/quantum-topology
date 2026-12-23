import Canon.Lemmas.ClassicalLanglands.LocalFrame.ChartExtension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates

/-!
# Extension of a chart with coordinates

Let `C` be an algebra that is smooth over `(R ⧸ I) ⊗ O` and over `(R ⧸ I) ⊗ A`, with `R`, `O` and
`A` smooth.  Near each point with values in a field `C` is `E ⧸ I E` with `E` smooth over `R ⊗ O`
and over `A`, and with coordinates.

## Main results

* `SatakeTheory.Transforms.formallySmooth_of_derivation`
* `SatakeTheory.Transforms.exists_chart_extension`
-/

open TensorProduct DerivedGeometry KaehlerDifferential

universe u

namespace SatakeTheory.Transforms

/-- **Smooth maps**: an algebra is formally smooth over one with coordinates, if the coordinates
have dual derivations. -/
theorem formallySmooth_of_derivation {k A E : Type u} [CommRing k] [CommRing A] [CommRing E]
    [Algebra k A] [Algebra k E] [Algebra A E] [IsScalarTower k A E] [Algebra.FormallySmooth k E]
    {n : ℕ} (a : CoordinateSystem k A (Fin n)) (D : Fin n → Derivation k E E)
    (hD : ∀ i j, D i (algebraMap A E (a.coord j)) = if i = j then 1 else 0) :
    Algebra.FormallySmooth A E := by
  let ρ : Ω[E⁄k] →ₗ[E] E ⊗[A] Ω[A⁄k] :=
    ∑ i, (D i).liftKaehlerDifferential.smulRight (1 ⊗ₜ[A] KaehlerDifferential.D k A (a.coord i))
  have h1 : ρ ∘ₗ mapBaseChange k A E = LinearMap.id := by
    refine (a.basis.baseChange E).ext fun j => ?_
    simp [ρ, a.basis_apply, mapBaseChange_tmul, hD]
  have h2 : Function.Injective (mapBaseChange k A E) :=
    Function.LeftInverse.injective (LinearMap.congr_fun h1)
  refine ⟨?_, ⟨fun x y => ?_⟩⟩
  · obtain ⟨-, s, hs⟩ := ((exact_mapBaseChange_map k A E).split_tfae'.out 1 0 rfl rfl).1
      ⟨map_surjective k A E, ρ, h1⟩
    exact Module.Projective.of_split s (map k A E E) hs
  · have h3 (x : Algebra.H1Cotangent A E) : x = 0 := by
      have h4 := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A E).apply_apply_eq_zero x
      obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ k A E x).1
        (h2 (h4.trans (map_zero _).symm))
      rw [Subsingleton.elim y 0, map_zero]
    rw [h3 x, h3 y]

/-- A derivation is determined by its values on the coordinates. -/
theorem existsUnique_derivation {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
    (a : CoordinateSystem k A (Fin n)) (d : Fin n → A) :
    ∃! D : Derivation k A A, ∀ i, D (a.coord i) = d i := by
  have h1 (j : Fin n) : (∑ i, d i • a.deriv i) (a.coord j) = d j := by
    change Derivation.coeFnAddMonoidHom (∑ i, d i • a.deriv i) (a.coord j) = _
    simp [Derivation.coeFnAddMonoidHom]
  exact ⟨_, h1, fun D hD => a.derivation_ext fun j => (hD j).trans (h1 j).symm⟩

variable {k R O A C K : Type u} [Field k] [CommRing R] [Algebra k R]
  [Algebra.Smooth k R] [CommRing O] [Algebra k O] [Algebra.Smooth k O] [CommRing A] [Algebra k A]
  [Algebra.Smooth k A] [CommRing C] [Algebra k C] [Field K] [Algebra k K] {I : Ideal R} {n : ℕ}

/-- **Extension of a chart with coordinates.** -/
theorem exists_chart_extension (a : CoordinateSystem k A (Fin n)) {φ : (R ⧸ I) ⊗[k] O →ₐ[k] C}
    {ψ : (R ⧸ I) ⊗[k] A →ₐ[k] C} (h : φ.comp Algebra.TensorProduct.includeLeft =
      ψ.comp Algebra.TensorProduct.includeLeft) (hφ : φ.toRingHom.Smooth)
    (hψ : ψ.toRingHom.Smooth) (κ : C →ₐ[k] K) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra k E) (Φ : R ⊗[k] O →ₐ[k] E) (Ψ : A →ₐ[k] E)
      (ω : C →ₐ[k] E ⧸ I.map (Φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
      (κ' : (E ⧸ I.map (Φ.comp Algebra.TensorProduct.includeLeft).toRingHom) →ₐ[k] K),
      Algebra.Smooth k E ∧ Φ.toRingHom.Smooth ∧ Ψ.toRingHom.Smooth ∧
      ω.toRingHom.FormallySmooth ∧ κ'.comp ω = κ ∧
      (∃ m : ℕ, Nonempty (CoordinateSystem k E (Fin m))) ∧
      (∀ s t, ω (φ (Ideal.Quotient.mk I s ⊗ₜ t)) = Ideal.Quotient.mk _ (Φ (s ⊗ₜ t))) ∧
      (∀ x, ω (ψ (1 ⊗ₜ x)) = Ideal.Quotient.mk _ (Ψ x)) ∧
      ∃ D : Fin n → Derivation k E E, (∀ i s, D i (Φ (s ⊗ₜ 1)) = 0) ∧
        ∀ i j, D i (Ψ (a.coord j)) = if i = j then 1 else 0 := by
  have hP : (RingHom.ker κ).IsPrime := RingHom.ker_isPrime κ
  obtain ⟨f, hf, E₀, _, _, Φ₀, Ψ₀, π₀, hΦ₀, hπ₀, hker, hπΦ, hπΨ, D₀, hD₀, hD₀'⟩ :=
    ClassicalLanglands.ChartExtension.exists_smooth_extension a.coord (existsUnique_derivation a)
      φ ψ h hφ hψ ⟨RingHom.ker κ, hP⟩
  have hE₀ : Algebra.Smooth k E₀ := by
    have h1 : (algebraMap k (R ⊗[k] O)).Smooth := by
      rw [IsScalarTower.algebraMap_eq k R (R ⊗[k] O)]
      exact (RingHom.smooth_algebraMap.2 inferInstance).comp
        (RingHom.smooth_algebraMap.2 inferInstance)
    rw [← RingHom.smooth_algebraMap, ← Φ₀.comp_algebraMap]
    exact h1.comp hΦ₀
  -- the point
  have hu (y : Submonoid.powers f) : IsUnit (κ y) := by
    obtain ⟨_, n, rfl⟩ := y
    exact (map_pow κ f n).symm ▸ (IsUnit.mk0 (κ f) hf).pow n
  let κ₁ : Localization.Away f →ₐ[k] K := IsLocalization.liftAlgHom hu
  have hκ₁ (x : C) : κ₁ (algebraMap C _ x) = κ x := IsLocalization.lift_eq _ _
  have hQ : (RingHom.ker (κ₁.comp π₀)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, hg, m, hB⟩ : ∃ g ∉ RingHom.ker (κ₁.comp π₀), ∃ m : ℕ,
      Nonempty (CoordinateSystem k (Localization.Away g) (Fin m)) := by
    obtain ⟨g, hg, hB⟩ := exists_coordinateSystem_away (k := k) (RingHom.ker (κ₁.comp π₀))
    exact ⟨g, hg, hB _⟩
  let E := Localization.Away g
  let L := Localization.Away (π₀ g)
  let π : E →ₐ[k] L := IsLocalization.Away.mapₐ E L π₀ g
  have hv (y : Submonoid.powers (π₀ g)) : IsUnit (κ₁ y) := by
    obtain ⟨_, n, rfl⟩ := y
    exact (map_pow κ₁ (π₀ g) n).symm ▸ (IsUnit.mk0 (κ₁ (π₀ g)) hg).pow n
  let κ₂ : L →ₐ[k] K := IsLocalization.liftAlgHom hv
  have hκ₂ (x : Localization.Away f) : κ₂ (algebraMap _ _ x) = κ₁ x := IsLocalization.lift_eq _ _
  have hπ : Function.Surjective π := IsLocalization.Away.mapₐ_surjective_of_surjective _ hπ₀
  have hπ' (x : E₀) : π (algebraMap E₀ E x) = algebraMap _ L (π₀ x) :=
    IsLocalization.map_eq (Submonoid.map_le_iff_le_comap.1
      (Submonoid.map_powers π₀.toRingHom g).le) x
  let ι : E₀ →ₐ[k] E := IsScalarTower.toAlgHom k E₀ E
  have hJ : I.map ((ι.comp Φ₀).comp Algebra.TensorProduct.includeLeft).toRingHom =
      RingHom.ker π := by
    have h1 := IsLocalization.ker_map (S := E) L π₀.toRingHom (Submonoid.map_powers π₀.toRingHom g)
    refine Eq.trans ?_ h1.symm
    change _ = (RingHom.ker π₀).map (algebraMap E₀ E)
    rw [hker, Ideal.map_map]
    rfl
  let e : (E ⧸ I.map ((ι.comp Φ₀).comp Algebra.TensorProduct.includeLeft).toRingHom) ≃ₐ[k] L :=
    (Ideal.quotientEquivAlgOfEq k hJ).trans (Ideal.quotientKerAlgEquivOfSurjective hπ)
  have he (x : E) : e (Ideal.Quotient.mk _ x) = π x := rfl
  let j : C →ₐ[k] L := (IsScalarTower.toAlgHom k (Localization.Away f) L).comp
    (IsScalarTower.toAlgHom k C _)
  choose D hD using fun i => exists_derivation_algebraMap (B := E) (D₀ i)
  have hDΨ (i j : Fin n) : D i (ι (Ψ₀ (a.coord j))) = if i = j then 1 else 0 := by
    refine (hD i _).trans ?_
    rw [hD₀', apply_ite (algebraMap E₀ E), map_one, map_zero]
  refine ⟨E, inferInstance, inferInstance, ι.comp Φ₀, ι.comp Ψ₀, e.symm.toAlgHom.comp j,
    κ₂.comp e.toAlgHom, Algebra.Smooth.comp k E₀ E, ?_, ?_, ?_, ?_, ⟨m, hB⟩, fun s t => ?_,
    fun x => ?_, D, fun i s => ?_, fun i j => ?_⟩
  · exact hΦ₀.comp (RingHom.smooth_algebraMap.2 (inferInstance : Algebra.Smooth E₀ E))
  · let _ : Algebra A E := (ι.comp Ψ₀).toRingHom.toAlgebra
    have : IsScalarTower k A E := .of_algebraMap_eq' (ι.comp Ψ₀).comp_algebraMap.symm
    have hE : Algebra.Smooth k E := Algebra.Smooth.comp k E₀ E
    exact ⟨formallySmooth_of_derivation a D hDΨ, .of_restrict_scalars_finitePresentation k A E⟩
  · exact ((RingHom.formallySmooth_algebraMap.2 inferInstance).comp
      (RingHom.formallySmooth_algebraMap.2 inferInstance)).comp (.of_bijective e.symm.bijective)
  · refine AlgHom.ext fun x => (congrArg κ₂ (e.apply_symm_apply (j x))).trans ?_
    exact (hκ₂ _).trans (hκ₁ x)
  · exact e.injective ((e.apply_symm_apply _).trans
      ((congrArg (algebraMap _ L) (hπΦ s t)).symm.trans (hπ' _).symm))
  · exact e.injective ((e.apply_symm_apply _).trans
      ((congrArg (algebraMap _ L) (hπΨ x)).symm.trans (hπ' _).symm))
  · exact (hD i _).trans ((congrArg (algebraMap E₀ E) (hD₀ i s)).trans (map_zero _))
  · exact hDΨ i j

end SatakeTheory.Transforms
