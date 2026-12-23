/-
The explicit normal section near the rays of the handles is not small off the rays.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisSpinor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LongRay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayTube
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# The explicit section off the rays

Near the ray of a handle there is an explicit normal section, which is zero on the ray. It has no
other zeros near the long ray of a fine handle. So where it is small we are near the ray.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_le_norm_axisSection`: **the bound.**
* `SeibergWitten.HeegaardPlug.AlignedField.exists_forall_mem_rayTube`: small values of the section.
-/

open Metric FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The length of the part `α` of a spinor that belongs to `β` for the direction `a`. -/
private theorem norm_alphaPart_sq {v a n : Fin 3 → ℝ} {w : ℍ[ℝ]} (hv : v ⬝ᵥ v = 1)
    (ha : a ⬝ᵥ a = 1) (h : imQ a * w = -(w * imQ n)) :
    ‖alphaPart v n w‖ ^ 2 = (1 - v ⬝ᵥ a) / 2 * ‖w‖ ^ 2 := by
  have h1 : alphaPart v n w = (1 / 2 : ℝ) • ((1 + imQ v * imQ a) * w) := by
    rw [alphaPart, mul_assoc, ← neg_neg (w * imQ n), ← h]
    noncomm_ring
  have h2 : ‖1 + imQ v * imQ a‖ ^ 2 = 2 * (1 - v ⬝ᵥ a) := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [dotProduct, Fin.sum_univ_three] at hv ha
    simp [dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * hv + ha
  rw [h1, norm_smul, norm_mul, mul_pow, mul_pow, h2]
  norm_num
  ring

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {n : M → Fin 3 → ℝ} {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)}

variable (hn : ∀ y, n y ⬝ᵥ n y = 1) (hn₀ : ∀ j, ∃ n₀, ∀ y ∈ (N.handle j).target, n y = n₀)

include hn hn₀

/-- The length of this component. -/
private theorem norm_axisSection_sq (hp : p ∈ ball 0 B) (h0 : p ≠ 0) :
    ‖N.axisSection n j (N.handle j p)‖ ^ 2 =
      (1 - H.field p 0 / √(H.field p ⬝ᵥ H.field p)) / 2 := by
  have hB : 0 < B := (norm_nonneg p).trans_lt (mem_ball_zero_iff.1 hp)
  have hσ : (zeroSign j * zeroSign j : ℝ) = 1 := by cases j <;> simp [zeroSign]
  obtain ⟨n₀, hn₀⟩ := hn₀ j
  have hs {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ ball 0 B) : q ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ hq
  obtain ⟨h1, h2⟩ := N.axisSpinor_spec (hn (N.handle j 0))
  rw [hn₀ _ ((N.handle j).map_source (hs (by simpa using hB))), ←
    hn₀ _ ((N.handle j).map_source (hs hp))] at h2
  have h3 : 0 < H.field p ⬝ᵥ H.field p := by
    refine (Finset.sum_nonneg fun i _ => mul_self_nonneg (H.field p i)).lt_of_ne fun h => h0 ?_
    exact H.eq_zero (dotProduct_self_eq_zero.1 h.symm)
  have h4 : N.field (N.handle j p) ⬝ᵥ N.field (N.handle j p) = H.field p ⬝ᵥ H.field p := by
    rw [(N.isScaled j).field_apply p hp, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hσ, one_mul]
  have h5 := Real.mul_self_sqrt h3.le
  have h6 := (Real.sqrt_pos.2 h3).ne'
  rw [axisSection, norm_alphaPart_sq (a := ![zeroSign j, 0, 0]) _ (by simpa using hσ) h2, h1, h4,
    (N.isScaled j).field_apply p hp]
  · have h7 : ((√(H.field p ⬝ᵥ H.field p))⁻¹ • (zeroSign j : ℝ) • H.field p) ⬝ᵥ
        ![zeroSign j, 0, 0] = H.field p 0 / √(H.field p ⬝ᵥ H.field p) := by
      generalize √(H.field p ⬝ᵥ H.field p) = q
      simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (q⁻¹ * H.field p 0) * hσ
    rw [h7]
    ring
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, h4, ← mul_assoc, ← mul_inv, h5, inv_mul_cancel₀ h3.ne']

variable {s : FineScale w d} (hB : s.right + s.room ≤ B)
  (hH : s.handle.IsRaised H s.left s.right) (hw : 1 / 4 < s.handle.tubeWidth)

include hB hH hw

/-- **The explicit section is not small off the rays.** -/
theorem exists_le_norm_axisSection {r : ℝ} (hr : 0 < r) : ∃ c > 0, ∀ j,
    ∀ p : EuclideanSpace ℝ (Fin 3), p 0 ∈ Icc (-1 / 2) (s.right + 3 / 4 * s.room + 1 / 4) →
      p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 16 → (p 0 ≤ -r ∨ r ^ 2 ≤ p 1 ^ 2 + p 2 ^ 2) →
        c ≤ ‖N.axisSection n j (N.handle j p)‖ := by
  have hroom := s.hasLongRay.nine_le
  have hright : 0 < s.right := by
    linarith [s.hasLongRay.one_le, s.hasLongRay.add_le, s.hasLongRay.lt]
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {p |
    p 0 ∈ Icc (-1 / 2) (s.right + 3 / 4 * s.room + 1 / 4) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 16 ∧
      (p 0 ≤ -r ∨ r ^ 2 ≤ p 1 ^ 2 + p 2 ^ 2)}
  have hKB : K ⊆ ball 0 (s.right + s.room) := fun p hp => by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg p) (by linarith),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h1 := hp.2.1
    rcases le_total 0 (p 0) with h6 | h6 <;> nlinarith [hp.1.1, hp.1.2]
  have hK : IsCompact K := by
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 := by fun_prop
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 ^ 2 + p 2 ^ 2 := by fun_prop
    refine (isCompact_closedBall 0 (s.right + s.room)).of_isClosed_subset ?_
      (hKB.trans ball_subset_closedBall)
    exact (isClosed_Icc.preimage h1).inter ((isClosed_Iic.preimage h2).inter
      ((isClosed_Iic.preimage h1).union (isClosed_Ici.preimage h2)))
  have h0 {p} (hp : p ∈ K) (h1 : 0 ≤ p 0) (h2 : p 1 = 0) (h3 : p 2 = 0) : False := by
    rcases hp.2.2 with h4 | h4
    · linarith
    · nlinarith
  have hne {p} (hp : p ∈ K) : p ≠ 0 := by
    rintro rfl
    exact h0 hp le_rfl rfl rfl
  have hpos {p} (hp : p ∈ K) : 0 < H.field p ⬝ᵥ H.field p :=
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (H.field p i)).lt_of_ne fun h1 => hne hp
      (H.eq_zero (dotProduct_self_eq_zero.1 h1.symm))
  have hcont : ContinuousOn (fun p => (1 - H.field p 0 / √(H.field p ⬝ᵥ H.field p)) / 2) K := by
    have h1 : Continuous H.field := H.contMDiff.continuous
    have h2 (i : Fin 3) : Continuous fun p => H.field p i := (continuous_apply i).comp h1
    exact (continuousOn_const.sub ((h2 0).continuousOn.div (h1.dotProduct h1).sqrt.continuousOn
      fun p hp => (Real.sqrt_pos.2 (hpos hp)).ne')).div_const 2
  obtain ⟨c, hc, h1⟩ := hK.exists_forall_le' hcont (a := 0) fun p hp => by
    have h2 := Real.sqrt_pos.2 (hpos hp)
    suffices h3 : H.field p 0 < √(H.field p ⬝ᵥ H.field p) by
      rw [← div_lt_one h2] at h3
      linarith
    by_contra! h3
    have h4 := mul_self_le_mul_self h2.le h3
    rw [Real.mul_self_sqrt (hpos hp).le] at h4
    simp only [dotProduct, Fin.sum_univ_three] at h4
    have h5 : H.field p 1 = 0 := by nlinarith [mul_self_nonneg (H.field p 2)]
    have h6 : H.field p 2 = 0 := by nlinarith [mul_self_nonneg (H.field p 1)]
    have h7 : spacePoint (⟨p 0, p 1⟩, p 2) = p := by
      ext k
      fin_cases k <;> rfl
    obtain ⟨h8, h9, h10⟩ := s.hasLongRay.eq_zero_of_field hH hw (p := (⟨p 0, p 1⟩, p 2))
      ⟨hp.1.1, by linarith [hp.1.2]⟩ hp.2.1 (by rw [h7]; exact h2.trans_le h3)
        (by rw [h7]; exact h5) (by rw [h7]; exact h6)
    exact h0 hp h8 h9 h10
  refine ⟨√c, Real.sqrt_pos.2 hc, fun j p hp hp' hp'' => Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩⟩
  rw [norm_axisSection_sq hn hn₀ (ball_subset_ball hB (hKB ⟨hp, hp', hp''⟩)) (hne ⟨hp, hp', hp''⟩)]
  exact h1 p ⟨hp, hp', hp''⟩

/-- **Where the normal section is small** we are near the rays of the handles. -/
theorem exists_forall_mem_rayTube (hμ : 0 < μ) {r : ℝ} (hr : 0 < r) : ∃ c > 0, ∀ l ≥ -1 / 2,
    ∀ l' ≤ s.right + 3 / 4 * s.room + 1 / 4, ∀ y ∈ N.rayTube l l' (1 / 8),
      ‖N.raySection (N.axisSpinor n) n (fun _ y => (√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y) 0
        y‖ < c → y ∈ N.rayTube l l' r := by
  have hroom := s.hasLongRay.nine_le
  have hright : 0 < s.right := by
    linarith [s.hasLongRay.one_le, s.hasLongRay.add_le, s.hasLongRay.lt]
  have hpos (t : ℝ) (ht : t ≤ s.right + s.room) : 0 < H.rate t := by
    linarith [hH.rate_le t, s.hasLongRay.rate_eq_of_le t ht]
  obtain ⟨c, hc, h1⟩ := exists_le_norm_axisSection hn hn₀ hB hH hw hr
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := -1 / 2)
    (b := s.right + 3 / 4 * s.room + 1 / 4)).bddAbove_image
      H.isRayProfile.contDiff_rate.continuous.continuousOn
  have hR0 : 0 < R := (hpos 0 (by linarith)).trans_le
    (hR ⟨0, ⟨by norm_num, by linarith⟩, rfl⟩)
  refine ⟨2 * μ / R * c, by positivity, fun l hl l' hl' y hy hy' => ?_⟩
  obtain ⟨j, p, ⟨hp, hp'⟩, rfl⟩ := mem_iUnion.1 hy
  refine mem_iUnion.2 ⟨j, p, ⟨hp, not_lt.1 fun h2 => hy'.not_ge ?_⟩, rfl⟩
  have h3 : p 0 ∈ Icc (-1 / 2) (s.right + 3 / 4 * s.room + 1 / 4) :=
    ⟨hl.trans hp.1, hp.2.trans hl'⟩
  have h4 : p ∈ ball 0 B := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg p) (by linarith),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rcases le_total 0 (p 0) with h6 | h6 <;> nlinarith [h3.1, h3.2]
  rw [N.raySection_handle j h4, norm_smul, Real.norm_of_nonneg
    (div_nonneg (by positivity) (hpos _ (by linarith [h3.2])).le)]
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (hpos _ (by linarith [h3.2]))
    (hR ⟨_, h3, rfl⟩)) (h1 j p h3 (hp'.trans (by norm_num)) (.inr h2.le)) hc.le
      (div_nonneg (by positivity) (hpos _ (by linarith [h3.2])).le)

end AlignedField

end SeibergWitten.HeegaardPlug
