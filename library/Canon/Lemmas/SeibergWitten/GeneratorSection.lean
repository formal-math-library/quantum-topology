/-
The class of a field with a section off balls about the trajectories of a generator.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.QuaternionExtension
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.ConjugationHomologous

/-!
# Sections off balls

A field without zeros on a three-manifold with a Heegaard diagram has the class of a generator if,
off balls about the trajectories of the generator, its direction is conjugate to a direction which
is nowhere opposite to the gradient-like field: the conjugating map extends over the balls.

## Main results

* `SeibergWitten.isGeneratorSpinClass_of_section`
-/

open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold Matrix Quaternion Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {u w : (x : M) → TangentSpace (𝓡 3) x}
  {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M} {x : Fin g → M}

/-- **A section off the balls decides the class** of a field. -/
theorem isGeneratorSpinClass_of_section
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hw : IsCompatibleField H₁ H₂ α β w) {B₀ : Set M} {B : Fin g → Set M} {γ₀ : ℝ → M}
    {γ : Fin g → ℝ → M} (hB₀ : IsChartBall B₀) (hB : ∀ k, IsChartBall (B k))
    (h₀ : ∀ k, Disjoint B₀ (B k)) (hd : Pairwise fun k l => Disjoint (B k) (B l))
    (hγ₀ : IsMIntegralCurve γ₀ w ∧ γ₀ 0 = z ∧ closure (range γ₀) ⊆ interior B₀)
    (hγ : ∀ k, IsMIntegralCurve (γ k) w ∧ γ k 0 = x k ∧ closure (range (γ k)) ⊆ interior (B k))
    {U : Set M} (hU : IsOpen U) (hBU : (interior B₀ ∪ ⋃ k, interior (B k))ᶜ ⊆ U)
    (hw0 : ∀ y ∈ U, w y ≠ 0) {m : M → Fin 3 → ℝ} {σ : M → ℍ[ℝ]}
    (hm : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m U) (hmw : ∀ y ∈ U, m y ≠ -direction he w y)
    (hσ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ U) (hσ0 : ∀ y ∈ U, σ y ≠ 0)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) (h : ∀ y ∈ U, imQ (m y) * σ y = σ y * imQ (direction he u y)) :
    IsGeneratorSpinClass H₁ H₂ α β z x
      (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0)) := by
  classical
  set W : Set M := interior B₀ ∪ ⋃ k, interior (B k)
  have hW : IsOpen W := isOpen_interior.union (isOpen_iUnion fun k => isOpen_interior)
  have hn (y : M) : direction he u y ⬝ᵥ direction he u y = 1 :=
    dotProduct_direction_self he u (hu0 y)
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y j => he.coeff j y (w y) :=
    fun y => contMDiff_frame_coeff he hw.1 y
  have hS : ∀ y, w y ≠ 0 → 0 < ∑ j, he.coeff j y (w y) ^ 2 := fun y hy =>
    (Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne (sum_sq_coeff_ne_zero he hy).symm
  have hl : ∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he w) y := fun y hy =>
    (contDiffAt_inv_sqrt_smul (hS y (hw0 y hy)).ne').comp_contMDiffAt (hc y)
  have hl1 : ∀ y ∈ U, direction he w y ⬝ᵥ direction he w y = 1 := fun y hy =>
    dotProduct_direction_self he w (hw0 y hy)
  -- the section turned into the direction of `w`
  set τ : M → ℍ[ℝ] := fun y => (1 - imQ (direction he w y) * imQ (m y)) * σ y
  have hm1 : ∀ y ∈ U, m y ⬝ᵥ m y = 1 := fun y hy => by
    have h1 : imQ (m y) * imQ (m y) * σ y = -σ y := by
      rw [mul_assoc, h y hy, ← mul_assoc, h y hy, mul_assoc, imQ_mul_self_of_dotProduct_self (hn y),
        mul_neg, mul_one]
    have h2 : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
    rw [imQ_mul_imQ_eq, cross_self, h2, add_zero, coe_mul_eq_smul, neg_smul, neg_inj] at h1
    exact smul_left_injective ℝ (hσ0 y hy) (h1.trans (one_smul ℝ _).symm)
  have hτ : ∀ y ∈ U, imQ (direction he w y) * τ y = τ y * imQ (direction he u y) := fun y hy => by
    have h1 : imQ (direction he w y) * (1 - imQ (direction he w y) * imQ (m y)) =
        (1 - imQ (direction he w y) * imQ (m y)) * imQ (m y) := by
      rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc,
        imQ_mul_self_of_dotProduct_self (hl1 y hy), mul_assoc,
        imQ_mul_self_of_dotProduct_self (hm1 y hy)]
      noncomm_ring
    simp only [τ]
    rw [mul_assoc (1 - _), ← h y hy, ← mul_assoc, ← mul_assoc, h1]
  have hτ0 : ∀ y ∈ U, τ y ≠ 0 := fun y hy => by
    refine mul_ne_zero (fun h0 => hmw y hy ?_) (hσ0 y hy)
    have h1 := normSq_one_sub_imQ_mul_imQ (hl1 y hy) (hm1 y hy)
    rw [h0, map_zero] at h1
    refine eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.1 ?_)
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hm1 y hy, hl1 y hy,
      dotProduct_comm (m y)]
    linarith
  have hmul : ContDiff ℝ ∞ fun p : ℍ[ℝ] × ℍ[ℝ] => p.1 * p.2 := contDiff_fst.mul contDiff_snd
  have hτs : ∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ τ y := fun y hy =>
    have h1 := hU.mem_nhds hy
    hmul.contDiffAt.comp_contMDiffAt ((contMDiffAt_const.sub (hmul.contDiffAt.comp_contMDiffAt
      ((imQCLM.contDiff.contDiffAt.comp_contMDiffAt (hl y hy)).prodMk_space
        (imQCLM.contDiff.contDiffAt.comp_contMDiffAt (hm.contMDiffAt h1))))).prodMk_space
          (hσ.contMDiffAt h1))
  have hWi : ⋃ k : Option (Fin g), interior (k.elim B₀ B) = W := iUnion_option _
  obtain ⟨G, hG, hG1, hGτ⟩ := FloerAnalysis.SpinClass.exists_unit_eq_off_balls
    (B := fun k : Option (Fin g) => k.elim B₀ B) (by rintro (_ | k); exacts [hB₀, hB k])
    (by
      rintro (_ | k) (_ | l) hkl
      exacts [absurd rfl hkl, h₀ l, (h₀ k).symm, hd fun h => hkl (congrArg some h)]) hU
    (by rw [hWi]; exact hBU) (g := fun y => ‖τ y‖⁻¹ • τ y)
    (fun y hy => ContMDiffAt.contMDiffWithinAt (((contDiffAt_norm ℝ (hτ0 y hy)).inv
      (norm_ne_zero_iff.2 (hτ0 y hy))).smul contDiffAt_id |>.comp_contMDiffAt (hτs y hy)))
    fun y hy => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hτ0 y hy))]
  rw [hWi] at hGτ
  -- the lengths
  have hw0c : IsClosed {y | w y = 0} := by
    convert isClosed_eq hc.continuous (continuous_const (y := (0 : Fin 3 → ℝ))) using 3 with y
    refine ⟨fun h1 => funext fun j => by rw [h1, map_zero]; rfl, fun h1 => ?_⟩
    rw [he.coeff_sum_eq w (mem_univ y)]
    exact Finset.sum_eq_zero fun j _ => by rw [congrFun h1 j, Pi.zero_apply, zero_smul]
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    (s := Wᶜ) (t := {y | w y = 0}) hW.isClosed_compl hw0c
    (disjoint_left.2 fun y hy hy' => hw0 y (hBU hy) hy')
  set N : M → ℝ := fun y => √(∑ j, he.coeff j y (w y) ^ 2 + f y ^ 2)
  have hN0 : ∀ y, 0 < ∑ j, he.coeff j y (w y) ^ 2 + f y ^ 2 := fun y => by
    obtain h1 | h1 := eq_or_ne (w y) 0
    · rw [hf1 h1]
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => sq_nonneg _) (by simp)
    · exact add_pos_of_pos_of_nonneg (hS y h1) (sq_nonneg _)
  have hsq : ContDiff ℝ ∞ fun v : Fin 3 → ℝ => ∑ j, v j ^ 2 :=
    ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2
  have hsq' : ContDiff ℝ ∞ fun t : ℝ => t ^ 2 := contDiff_id.pow 2
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ N := fun y =>
    (Real.contDiffAt_sqrt (hN0 y).ne').comp_contMDiffAt
      (f := fun y => ∑ j, he.coeff j y (w y) ^ 2 + f y ^ 2)
        ((hsq.contDiffAt.comp_contMDiffAt (hc y)).add
          (hsq'.contDiffAt.comp_contMDiffAt (f.contMDiff y)))
  -- the field
  set k : M → Fin 3 → ℝ := fun y => conjVec (star (G y)) (direction he u y)
  have hGs := contMDiff_star_quaternion hG
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ k := imVecCLM.contMDiff.comp
    (hmul.comp_contMDiff ((hmul.comp_contMDiff ((contMDiff_star_quaternion hGs).prodMk_space
      (imQCLM.contMDiff.comp (contMDiff_direction he u hu hu0)))).prodMk_space hGs))
  have hGn (y : M) : normSq (star (G y)) = 1 := by
    rw [normSq_star, normSq_eq_norm_mul_self, hG1, mul_one]
  have hk1 (y : M) : ∑ j, k y j ^ 2 = 1 := by
    have h1 := conjVec_dotProduct_conjVec (star (G y)) (direction he u y) (direction he u y)
    rw [hGn, hn, one_pow, one_mul] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => sq _
  set v : (y : M) → TangentSpace (𝓡 3) y := fun y => ∑ j, (N y * k y j) • e j y
  have hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) M) :=
    ContMDiff.sum_section fun j _ => (hN.mul (contMDiff_pi_space.1 hk j)).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn he j)
  have hvc (y : M) (j : Fin 3) : he.coeff j y (v y) = N y * k y j :=
    he.coeff_sum_smul (mem_univ y) _ j
  have hNpos (y : M) : 0 < N y := Real.sqrt_pos.2 (hN0 y)
  have hvd (y : M) : direction he v y = k y := funext fun j => by
    simp only [direction, hvc, mul_pow, ← Finset.mul_sum, hk1, mul_one, Real.sqrt_sq (hNpos y).le,
      Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (hNpos y).ne', one_mul]
  have hv0 (y : M) : v y ≠ 0 := fun h1 => by
    have h2 := hk1 y
    rw [← hvd y] at h2
    simp [direction, h1] at h2
  have hvw : ∀ y ∉ W, v y = w y := fun y hy => by
    have hyU := hBU hy
    have h1 : k y = direction he w y := by
      have h2 : imQ (direction he w y) * G y = G y * imQ (direction he u y) := by
        rw [hGτ y hy, mul_smul_comm, smul_mul_assoc, hτ y hyU]
      have h3 : imQ (k y) = imQ (direction he w y) := by
        rw [imQ_conjVec, star_star, ← h2, mul_assoc, self_mul_star, ← normSq_star, hGn, coe_one,
          mul_one]
      rw [← imVec_imQ (k y), h3, imVec_imQ]
    simp only [v, N, h1, hf0 hy, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    conv_rhs => rw [he.coeff_sum_eq w (mem_univ y)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [direction, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (hS y (hw0 y hyU))).ne', one_mul]
  exact ⟨w, hw, B₀, B, γ₀, γ, hB₀, hB, h₀, hd, hγ₀, hγ, v,
    isRelativeVectorField_of_contMDiff hv hv0, fun q hq => hvw q fun h1 => hq (h1.imp
      (fun h2 => interior_subset h2) fun h2 => iUnion_mono (fun k => interior_subset) h2),
    Quotient.sound (homologous_of_conjugation he hu hu0 hv hv0 hGs.continuous hGn fun y => by
      rw [hvd, imQ_conjVec])⟩

end SeibergWitten
