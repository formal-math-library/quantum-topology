/-
The quantum representation of the torus on the modular group: the matrices that are not `±1`
modulo `4` are detected by the linking functional.
-/
import Canon.Lemmas.QuantumRep.TorusRank
import Canon.Lemmas.Skein.LinkingFunctional
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The quantum representation of the torus on the modular group

The diffeomorphism of the torus attached to a matrix `M` of `SL(2, ℤ)` maps the band over the
curve of slope `(p, q)` onto the band over the curve whose slope is the image of `(p, q)` under
`M`.  Seen in `ℝ³` through the embedding `Skein.TorusChart.thickTorusEmbedding`, the band over
the curve of a coprime slope `(p, q)` has one component and total self-linking number `pq` modulo
`4`.  So a linear functional on the skein module of `ℝ³` with the values `δ ^ c * κ ^ σ` of
`Skein.linkingValue`, where `κ = -A³` has order `4` when `A ^ 12 = 1` and `A ^ 6 ≠ 1`, shows:
if the quantum representation sends the class of `M` to the identity, then `M` preserves the
product `pq` modulo `4` on all coprime slopes
(`QuantumRep.cast_mul_eq_of_rep_slDiffeo_eq_one`).  On the slopes `(1, 0)`, `(0, 1)` and `(1, 1)`
this forces `M` to be `1` or `-1` modulo `4`: the quantum representation does not send the class
of any matrix outside `±Γ(4)` to the identity
(`QuantumRep.rep_torus_slDiffeo_ne_one_of_linkingValue`).
-/

open Set Function
open scoped Manifold ContDiff MatrixGroups

namespace QuantumRep

/-- The powers of a complex number `κ` with `κ ^ 4 = 1` and `κ ^ 2 ≠ 1` by the representatives
`0`, `1`, `2`, `3` of the integers modulo `4` are different. -/
theorem pow_val_injective {κ : ℂ} (h4 : κ ^ 4 = 1) (h2 : κ ^ 2 ≠ 1) :
    Injective fun x : ZMod 4 => κ ^ x.val := by
  have hprim : IsPrimitiveRoot κ 4 := by
    refine IsPrimitiveRoot.mk_of_lt κ (by norm_num) h4 fun l hl0 hl4 hl => ?_
    interval_cases l
    · exact h2 (by rw [pow_one] at hl; rw [hl]; norm_num)
    · exact h2 hl
    · have e : κ ^ 4 = κ ^ 3 * κ := by ring
      rw [e, hl, one_mul] at h4
      exact h2 (by rw [h4]; norm_num)
  intro x y hxy
  exact ZMod.val_injective 4 (hprim.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) hxy)

/-- The value `δ = -A² - A⁻²` of the trivial knot is not zero when `A ^ 12 = 1`. -/
theorem loopValue_ne_zero_of_pow_twelve {A : ℂˣ} (hA : A ^ 12 = 1) :
    -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
  have hab : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have ha12 : (A : ℂ) ^ 12 = 1 := by
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) hA
    simpa using h
  intro h0
  have h4 : (A : ℂ) ^ 4 = -1 := by
    linear_combination (-(A : ℂ) ^ 2) * h0 - ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * hab
  have h12 : (A : ℂ) ^ 12 = -1 := by
    have e : (A : ℂ) ^ 12 = ((A : ℂ) ^ 4) ^ 3 := by ring
    rw [e, h4]
    norm_num
  rw [ha12] at h12
  norm_num at h12

variable {A : ℂˣ}
  (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
  (d : Circle × Circle → ℕ)
  (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)

/-- The linking value of the image in `ℝ³` of the band over the curve of a coprime slope `(p, q)`
of the torus: `δ * κ ^ (pq)`, with `δ = -A² - A⁻²` and `κ = -A³`. -/
theorem linkingValue_of_coe_eq_torusCurve {p q : ℤ} (hpq : IsCoprime p q)
    {N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hN : (N : Set (EuclideanSpace ℝ (Fin 3))) =
      Skein.TorusChart.thickTorusEmbedding '' (Skein.torusCurve p q ×ˢ Icc (-1 : ℝ) 1)) :
    Skein.linkingValue ℂ A 1 N =
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * (-(A : ℂ) ^ 3) ^ ((p * q : ℤ) : ZMod 4).val := by
  unfold Skein.linkingValue
  rw [Skein.numComponents_of_coe_eq_torusCurve hpq hN,
    Skein.selfLinking_of_coe_eq_torusCurve hpq hN, pow_one]
  simp [Skein.linkingUnit]

/-- **A matrix in the kernel preserves `pq` modulo `4`.**  Let `A ^ 12 = 1` and `A ^ 6 ≠ 1`, and
let `Λ` be a linear functional on the skein module of `ℝ³` with the values of
`Skein.linkingValue`.  If the quantum representation of the torus sends the class of the
diffeomorphism of a matrix `M` of `SL(2, ℤ)` to the identity, then for every coprime slope
`(p, q)`, with image `(p', q')` under `M`, the products `p'q'` and `pq` agree modulo `4`. -/
theorem cast_mul_eq_of_rep_slDiffeo_eq_one (hA : A ^ 12 = 1) (hA6 : (A : ℂ) ^ 6 ≠ 1)
    (hΛ : ∀ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) =
        Skein.linkingValue ℂ A 1 N)
    {M : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hM : rep Surface.torusOrientation ∅ A c d
      (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation M)) = 1)
    {p q : ℤ} (hpq : IsCoprime p q) :
    (((M.1 0 0 * p + M.1 0 1 * q) * (M.1 1 0 * p + M.1 1 1 * q) : ℤ) : ZMod 4) =
      ((p * q : ℤ) : ZMod 4) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have h := M.2
    rwa [Matrix.det_fin_two] at h
  have hpq' : IsCoprime (M.1 0 0 * p + M.1 0 1 * q) (M.1 1 0 * p + M.1 1 1 * q) := by
    obtain ⟨u, v, huv⟩ := hpq
    refine ⟨u * M.1 1 1 - v * M.1 1 0, v * M.1 0 0 - u * M.1 0 1, ?_⟩
    linear_combination (u * p + v * q) * hdet + huv
  have ha12 : (A : ℂ) ^ 12 = 1 := by
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) hA
    simpa using h
  have hκ4 : (-(A : ℂ) ^ 3) ^ 4 = 1 := by linear_combination ha12
  have hκ2 : (-(A : ℂ) ^ 3) ^ 2 ≠ 1 := fun h => hA6 (by linear_combination h)
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc hpq
    (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨N, hN⟩ := exists_framedLink_coe_eq_image_shadow
    Skein.TorusChart.contMDiff_thickTorusEmbedding Skein.TorusChart.injective_thickTorusEmbedding
    Skein.TorusChart.preserves_thickTorusEmbedding K
  have h1 := embeddingFunctional_rep_slDiffeo_mk c d Λ M hK rfl
    (v := (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * (-(A : ℂ) ^ 3) ^
      (((M.1 0 0 * p + M.1 0 1 * q) * (M.1 1 0 * p + M.1 1 1 * q) : ℤ) : ZMod 4).val)
    (fun N' hN' => by rw [hΛ, linkingValue_of_coe_eq_torusCurve hpq' hN'])
  have h2 := OperatorSpace.embeddingFunctional_mk c d
    Skein.TorusChart.contMDiff_thickTorusEmbedding Skein.TorusChart.injective_thickTorusEmbedding
    Skein.TorusChart.preserves_thickTorusEmbedding Λ K hN
  rw [hM, LinearEquiv.coe_one, id_eq, h2, hΛ,
    linkingValue_of_coe_eq_torusCurve hpq (hN.trans (by rw [hK]))] at h1
  exact (pow_val_injective hκ4 hκ2 (mul_left_cancel₀ (loopValue_ne_zero_of_pow_twelve hA) h1)).symm

/-- **The modular group at a twelfth root of unity.**  Let `A ^ 12 = 1` and `A ^ 6 ≠ 1`, and let
`Λ` be a linear functional on the skein module of `ℝ³` with the values of `Skein.linkingValue`.
Then the quantum representation of the torus does not send to the identity the class of the
diffeomorphism of any matrix `M` of `SL(2, ℤ)` that is neither `1` nor `-1` modulo `4`: neither
`M` nor `-M` lies in the principal congruence subgroup `Γ(4)`. -/
theorem rep_torus_slDiffeo_ne_one_of_linkingValue (hA : A ^ 12 = 1) (hA6 : (A : ℂ) ^ 6 ≠ 1)
    (hΛ : ∀ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) =
        Skein.linkingValue ℂ A 1 N)
    {M : SL(2, ℤ)} (hM : M ∉ CongruenceSubgroup.Gamma 4)
    (hM' : -M ∉ CongruenceSubgroup.Gamma 4) :
    rep Surface.torusOrientation ∅ A c d
      (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation M)) ≠ 1 := by
  intro h
  have h10 := cast_mul_eq_of_rep_slDiffeo_eq_one c d Λ hA hA6 hΛ h (p := 1) (q := 0)
    isCoprime_one_left
  have h01 := cast_mul_eq_of_rep_slDiffeo_eq_one c d Λ hA hA6 hΛ h (p := 0) (q := 1)
    isCoprime_one_right
  have h11 := cast_mul_eq_of_rep_slDiffeo_eq_one c d Λ hA hA6 hΛ h (p := 1) (q := 1)
    isCoprime_one_left
  have hdet : ((M.1 0 0 : ℤ) : ZMod 4) * ((M.1 1 1 : ℤ) : ZMod 4) -
      ((M.1 0 1 : ℤ) : ZMod 4) * ((M.1 1 0 : ℤ) : ZMod 4) = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h10 h01 h11
  simp only [mul_one, mul_zero, add_zero, zero_add] at h10 h01 h11
  have hcases : ∀ a b c d : ZMod 4, a * d - b * c = 1 → a * c = 0 → b * d = 0 →
      (a + b) * (c + d) = 1 →
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) := by decide
  rcases hcases _ _ _ _ hdet h10 h01 h11 with h' | h'
  · exact hM (CongruenceSubgroup.Gamma_mem.2 h')
  · refine hM' (CongruenceSubgroup.Gamma_mem.2 ?_)
    simp [Matrix.SpecialLinearGroup.coe_neg, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

end QuantumRep
