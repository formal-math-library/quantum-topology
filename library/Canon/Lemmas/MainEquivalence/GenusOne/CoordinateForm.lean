import Canon.Lemmas.MainEquivalence.Connected.Genus
import Canon.Lemmas.MainEquivalence.CurveBundle.CanonicalTwist
import Canon.Lemmas.MainEquivalence.GenusOne.Forms
import Canon.Lemmas.MainEquivalence.Higgs.Derivations

/-!
# The form without zeros in coordinates

Vector fields with an étale coordinate on the two charts of a curve are a derivation of its field of
functions. If the genus is one, they differ from the field without zeros by units.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_derivation`
* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_ratio_of_genus_eq_one`
* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_units_of_genus_eq_one`
-/

noncomputable section

open AlgebraicSet CurveField TensorProduct
open ClassicalLanglands.BunG.TwoChartTorsor (exists_eq_div_of_pow)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open scoped KaehlerDifferential

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField

variable {k K F : Type u} [Field k] {C : TwoChartCurve k} [Field K] [Algebra k K] [Field F]
  [Algebra K F] {ψ : K ⊗[k] C.A →ₐ[K] F} [IsAlgClosed k] [CharZero k]
  [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
  {E : C.CoordinateFields}

variable (E) in
/-- The coordinate fields as a derivation of the field of functions. -/
theorem exists_derivation (hψ : IsFunctionField ψ) :
    ∃ δ : Derivation K F F, (∀ s, δ (ψ s) = ψ (baseDerivation K E.D s)) ∧ ∀ x : Place K F,
      ((ψ (C.coord K))⁻¹ ∈ x.ring → ∀ z ∈ x.ring, δ z ∈ x.ring) ∧
      (ψ (C.coord K) ∈ x.ring → ∀ z ∈ x.ring, (ψ (1 ⊗ₜ E.g))⁻¹ * δ z ∈ x.ring) := by
  have := hψ.isCurveField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hg : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  obtain ⟨δ, hδ⟩ : ∃ δ : Derivation K F F, ∀ s, δ (ψ s) = ψ (baseDerivation K E.D s) :=
    ψ.exists_derivation_extend (ψ.toLinearMap ∘ₗ (E.D : C.A →ₗ[k] C.A).baseChange K)
      (fun s t ↦ (congrArg ψ ((baseDerivation K E.D).leibniz s t)).trans
        ((map_add ψ _ _).trans (congrArg₂ (· + ·) (map_mul ψ _ _) (map_mul ψ _ _))))
      fun s hs ↦ by
        have : s = 0 := hψ.injective (hs.trans (map_zero ψ).symm)
        rw [this, map_zero]
  refine ⟨δ, hδ, fun x ↦ ⟨fun hx z hz ↦ ?_, fun hx z hz ↦ ?_⟩⟩
  · have hO (b) : ψ (C.res₁ K b) ∈ x.ring := (hψ.mem_range_iff₁ _).1 ⟨b, rfl⟩ x hx
    refine x.ring.derivation_mem (φ := (ψ.comp (C.res₁ K)).toRingHom) (δ := δ.restrictScalars ℤ)
      (hψ.injective.comp (C.res₁_injective K)) (fun z ↦ ?_) hO (fun b ↦ ?_) hz
    · obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
      exact exists_eq_div_of_pow (C.res₁ K).toRingHom ψ.toRingHom (C.coord K)⁻¹
        ⟨_, C.res₁_tmul_s K⟩ (C.exists_pow_res₁ K) a b
    · exact Set.mem_of_eq_of_mem ((hδ _).trans (congrArg ψ ((E.baseDerivation_res₁ K b).trans
        (one_mul _)))) (hO _)
  · have hO (b) : ψ (C.res₀ K b) ∈ x.ring := (hψ.mem_range_iff₀ _).1 ⟨b, rfl⟩ x hx
    refine x.ring.derivation_mem (φ := (ψ.comp (C.res₀ K)).toRingHom)
      (δ := ((ψ (1 ⊗ₜ E.g))⁻¹ • δ).restrictScalars ℤ)
      (hψ.injective.comp (C.res₀_injective K)) (fun z ↦ ?_) hO (fun b ↦ ?_) hz
    · obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
      exact exists_eq_div_of_pow (C.res₀ K).toRingHom ψ.toRingHom (C.coord K)
        ⟨_, C.res₀_tmul_t K⟩ (C.exists_pow_res₀ K) a b
    · exact Set.mem_of_eq_of_mem ((inv_mul_eq_iff_eq_mul₀ hg).2 ((hδ _).trans
        ((congrArg ψ (E.baseDerivation_res₀ K b)).trans (map_mul ψ _ _)))) (hO _)

/-- **The ratio of the coordinate fields and the field without zeros** on a curve of genus one. -/
theorem exists_ratio_of_genus_eq_one [IsCurveField K F] (hψ : IsFunctionField ψ)
    (hg : genus K F = 1) {y₀ : C.A₀} {y₁ : C.A₁} (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1)
    {δ : Derivation K F F} (hδ : ∀ s, δ (ψ s) = ψ (baseDerivation K E.D s))
    (hδ' : ∀ x : Place K F, ((ψ (C.coord K))⁻¹ ∈ x.ring → ∀ z ∈ x.ring, δ z ∈ x.ring) ∧
      (ψ (C.coord K) ∈ x.ring → ∀ z ∈ x.ring, (ψ (1 ⊗ₜ E.g))⁻¹ * δ z ∈ x.ring)) :
    ∃ (η : Ω[F⁄K]) (r : F), η ≠ 0 ∧
      (∀ (x : Place K F) f, f • η ∈ regularForms x ↔ f ∈ x.ring) ∧ r ≠ 0 ∧
      (∀ f, (r • δ) f • η = KaehlerDifferential.D K F f) ∧ ∀ (x : Place K F) (f : F),
        ((ψ (C.coord K))⁻¹ ∈ x.ring → (f * r ∈ x.ring ↔ f ∈ x.ring)) ∧
        (ψ (C.coord K) ∈ x.ring → (f * ψ (1 ⊗ₜ E.g) * r ∈ x.ring ↔ f ∈ x.ring)) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hg' : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  have hδ₁ : δ (ψ (C.res₁ K (1 ⊗ₜ y₁))) = 1 := by
    refine (hδ _).trans ((congrArg ψ ((E.baseDerivation_res₁ K _).trans (one_mul _))).trans ?_)
    rw [baseDerivation_tmul, hy₁]
    exact (congrArg ψ (map_one (C.res₁ K))).trans (map_one ψ)
  have hδ₀ : δ (ψ (C.res₀ K (1 ⊗ₜ y₀))) = ψ (1 ⊗ₜ E.g) := by
    refine (hδ _).trans ((congrArg ψ (E.baseDerivation_res₀ K _)).trans ?_)
    rw [baseDerivation_tmul, hy₀]
    exact congrArg ψ ((congrArg (_ * ·) (map_one (C.res₀ K))).trans (mul_one _))
  obtain ⟨η, hη0, hη⟩ := exists_form_of_genus_eq_one hg
  obtain ⟨r, hr⟩ := exists_smul_eq_of_ne_zero hη0
    (KaehlerDifferential.D K F (ψ (C.res₁ K (1 ⊗ₜ y₁))))
  refine ⟨η, r, hη0, hη, fun h0 ↦ D_ne_zero_of_derivation hδ₁ (by rw [← hr, h0, zero_smul]),
    fun f ↦ ?_, fun x f ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rw [← derivation_smul_D hδ₁ f, ← hr, smul_smul, mul_comm]
    rfl
  · rw [← hη, mul_smul, hr, smul_D_mem_regularForms_iff_of_derivation ((hδ' x).1 hx)
      ((hψ.mem_range_iff₁ _).1 ⟨_, rfl⟩ x hx) hδ₁]
  · rw [← hη, mul_smul, hr, mul_smul, ← hδ₀, derivation_smul_D hδ₁,
      smul_D_mem_regularForms_iff_of_derivation (δ := (ψ (1 ⊗ₜ E.g))⁻¹ • δ) ((hδ' x).2 hx)
      ((hψ.mem_range_iff₀ _).1 ⟨_, rfl⟩ x hx)]
    exact (congrArg _ hδ₀).trans (inv_mul_cancel₀ hg')

/-- **The coordinate fields of a curve of genus one** become one field after multiplication by
units. -/
theorem exists_units_of_genus_eq_one (hψ : IsFunctionField ψ) (hg : genus K F = 1) {y₀ : C.A₀}
    {y₁ : C.A₁} (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) :
    ∃ (u₀ : (K ⊗[k] C.A₀)ˣ) (u₁ : (K ⊗[k] C.A₁)ˣ),
      C.res₀ K u₀ = (1 ⊗ₜ (E.g : C.A)) * C.res₁ K u₁ := by
  have := hψ.isCurveField
  obtain ⟨δ, hδ, hδ'⟩ := hψ.exists_derivation E
  obtain ⟨η, r, -, -, hr0, -, hr⟩ := hψ.exists_ratio_of_genus_eq_one hg hy₀ hy₁ hδ hδ'
  have hg' : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  obtain ⟨u₁, hu₁⟩ := (hψ.mem_range_iff₁ r).2 fun x hx ↦ by
    simpa using ((hr x 1).1 hx).2 (one_mem _)
  obtain ⟨v₁, hv₁⟩ := (hψ.mem_range_iff₁ r⁻¹).2 fun x hx ↦ ((hr x _).1 hx).1 (by
    rw [inv_mul_cancel₀ hr0]
    exact one_mem _)
  obtain ⟨u₀, hu₀⟩ := (hψ.mem_range_iff₀ (ψ (1 ⊗ₜ E.g) * r)).2 fun x hx ↦ by
    simpa using ((hr x 1).2 hx).2 (one_mem _)
  obtain ⟨v₀, hv₀⟩ := (hψ.mem_range_iff₀ (ψ (1 ⊗ₜ E.g) * r)⁻¹).2 fun x hx ↦ ((hr x _).2 hx).1 (by
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hg' hr0)]
    exact one_mem _)
  refine ⟨.mkOfMulEqOne u₀ v₀ ((hψ.injective.comp (C.res₀_injective K)) ?_),
    .mkOfMulEqOne u₁ v₁ ((hψ.injective.comp (C.res₁_injective K)) ?_), hψ.injective ?_⟩
  · simp only [Function.comp_apply, map_mul, map_one] at hu₀ hv₀ ⊢
    rw [hu₀, hv₀, mul_inv_cancel₀ (mul_ne_zero hg' hr0)]
  · simp only [Function.comp_apply, map_mul, map_one] at hu₁ hv₁ ⊢
    rw [hu₁, hv₁, mul_inv_cancel₀ hr0]
  · exact hu₀.trans ((congrArg (_ * ·) hu₁.symm).trans (map_mul ψ _ _).symm)

end ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField
