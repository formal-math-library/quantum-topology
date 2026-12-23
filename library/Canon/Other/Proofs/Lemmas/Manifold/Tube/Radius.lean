import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# Changing the radius of a tube

Tubes of different radii cut from one open embedding of `S¹ × ℂ` differ by a homeomorphism of the
ambient space, so that their exteriors are homeomorphic. A homeomorphism of the ambient space
carries the exterior of a tube to that of the image tube.
-/

noncomputable section

open Topology Set Metric

namespace Canon

/-- A homeomorphism of the plane that multiplies by `r` on the unit disc and is the identity
outside the disc of radius two. -/
theorem exists_homeomorph_smul_disc {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ w, ‖w‖ ≤ 1 → g w = r * w) ∧ ∀ w, 2 ≤ ‖w‖ → g w = w := by
  let h : ℝ → ℝ := fun t => max r (min 1 ((r + (2 - r) * (t - 1)) / max t (1 / 2)))
  let k : ℝ → ℝ := fun s => min (1 / r) (max 1 (max 1 (1 + (s - r) / (2 - r)) / max s r))
  have hd : ∀ t : ℝ, max t (1 / 2 : ℝ) ≠ 0 := fun t =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hd' : ∀ s : ℝ, max s r ≠ 0 := fun s => ne_of_gt (hr.trans_le (le_max_right _ _))
  have hc : Continuous h :=
    continuous_const.max (continuous_const.min ((by fun_prop : Continuous fun t : ℝ =>
      r + (2 - r) * (t - 1)).div (by fun_prop) hd))
  have kc : Continuous k :=
    continuous_const.min (continuous_const.max ((by fun_prop : Continuous fun s : ℝ =>
      max 1 (1 + (s - r) / (2 - r))).div (by fun_prop) hd'))
  have h2 : 0 < 2 - r := by linarith
  have hlow : ∀ t : ℝ, t ≤ 1 → h t = r := fun t ht => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (le_max_right _ _))]
    rcases le_total t (1 / 2) with h' | h' <;> [rw [max_eq_right h']; rw [max_eq_left h']] <;>
      nlinarith
  have hmid : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → h t = (r + (2 - r) * (t - 1)) / t := fun t ht ht' => by
    simp only [h]
    rw [max_eq_left (by linarith : (1 / 2 : ℝ) ≤ t), min_eq_right, max_eq_right]
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  have hhigh : ∀ t : ℝ, 2 ≤ t → h t = 1 := fun t ht => by
    simp only [h]
    rw [max_eq_left (by linarith : (1 / 2 : ℝ) ≤ t), min_eq_left, max_eq_right hr1]
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have klow : ∀ s : ℝ, s ≤ r → k s = 1 / r := fun s hs => by
    have h0 : (s - r) / (2 - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
    simp only [k]
    rw [max_eq_right hs, max_eq_left (by linarith : 1 + (s - r) / (2 - r) ≤ 1),
      max_eq_right ((one_le_div hr).2 hr1), min_self]
  have kmid : ∀ s : ℝ, r ≤ s → s ≤ 2 → k s = (1 + (s - r) / (2 - r)) / s := fun s hs hs' => by
    have h0 : 0 ≤ (s - r) / (2 - r) := div_nonneg (by linarith) h2.le
    have h1 : (s - r) / (2 - r) * (2 - r) = s - r := div_mul_cancel₀ _ h2.ne'
    simp only [k]
    rw [max_eq_left hs, max_eq_right (by linarith : (1 : ℝ) ≤ 1 + (s - r) / (2 - r)),
      max_eq_right, min_eq_right]
    · rw [div_le_div_iff₀ (by linarith) hr]; nlinarith
    · rw [one_le_div (by linarith)]; nlinarith
  have khigh : ∀ s : ℝ, 2 ≤ s → k s = 1 := fun s hs => by
    have h0 : 0 ≤ (s - r) / (2 - r) := div_nonneg (by linarith) h2.le
    have h1 : (s - r) / (2 - r) * (2 - r) = s - r := div_mul_cancel₀ _ h2.ne'
    simp only [k]
    rw [max_eq_left (by linarith : r ≤ s),
      max_eq_right (by linarith : (1 : ℝ) ≤ 1 + (s - r) / (2 - r)), max_eq_left, min_eq_right]
    · exact (one_le_div hr).2 hr1
    · rw [div_le_one (by linarith)]; nlinarith
  have hpos : ∀ t, 0 < h t := fun t => hr.trans_le (le_max_left _ _)
  have kpos : ∀ s, 0 < k s := fun s =>
    lt_min (by positivity) (lt_of_lt_of_le one_pos (le_max_left _ _))
  have norm_map : ∀ (a : ℝ → ℝ), (∀ t, 0 < a t) → ∀ w : ℂ,
      ‖(a ‖w‖ : ℂ) * w‖ = a ‖w‖ * ‖w‖ := fun a ha w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha _)]
  have kh : ∀ t, 0 ≤ t → k (h t * t) * h t = 1 := fun t ht => by
    rcases le_total t 1 with h' | h'
    · rw [hlow t h', klow _ (by nlinarith)]
      field_simp
    rcases le_total t 2 with h'' | h''
    · have e : h t * t = r + (2 - r) * (t - 1) := by
        rw [hmid t h' h'']; field_simp
      rw [e, kmid _ (by nlinarith) (by nlinarith), hmid t h' h'']
      have : 0 < r + (2 - r) * (t - 1) := by nlinarith
      field_simp
      ring
    · rw [hhigh t h'', one_mul, khigh t h'', one_mul]
  have hk : ∀ s, 0 ≤ s → h (k s * s) * k s = 1 := fun s hs => by
    rcases le_total s r with h' | h'
    · rw [klow s h', hlow _ (by rw [div_mul_eq_mul_div, one_mul]; exact (div_le_one hr).2 h')]
      field_simp
    rcases le_total s 2 with h'' | h''
    · have hs0 : 0 < s := hr.trans_le h'
      have e : k s * s = 1 + (s - r) / (2 - r) := by
        rw [kmid s h' h'']; field_simp
      have b0 : 0 ≤ (s - r) / (2 - r) := div_nonneg (by linarith) h2.le
      have b1 : (s - r) / (2 - r) ≤ 1 := (div_le_one h2).2 (by linarith)
      rw [e, hmid _ (by linarith) (by linarith), kmid s h' h'']
      have : 0 < 1 + (s - r) / (2 - r) := by linarith
      field_simp
      ring
    · rw [khigh s h'', one_mul, hhigh s h'', one_mul]
  refine ⟨{ toFun := fun w => (h ‖w‖ : ℂ) * w, invFun := fun w => (k ‖w‖ : ℂ) * w,
            left_inv := fun w => ?_, right_inv := fun w => ?_,
            continuous_toFun := by fun_prop, continuous_invFun := by fun_prop },
    fun w hw => ?_, fun w hw => ?_⟩
  · change (k ‖(h ‖w‖ : ℂ) * w‖ : ℂ) * ((h ‖w‖ : ℂ) * w) = w
    rw [norm_map h hpos, ← mul_assoc, ← Complex.ofReal_mul, kh _ (norm_nonneg w),
      Complex.ofReal_one, one_mul]
  · change (h ‖(k ‖w‖ : ℂ) * w‖ : ℂ) * ((k ‖w‖ : ℂ) * w) = w
    rw [norm_map k kpos, ← mul_assoc, ← Complex.ofReal_mul, hk _ (norm_nonneg w),
      Complex.ofReal_one, one_mul]
  · change (h ‖w‖ : ℂ) * w = r * w
    rw [hlow _ hw]
  · change (h ‖w‖ : ℂ) * w = w
    rw [hhigh _ hw, Complex.ofReal_one, one_mul]

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- A homeomorphism of the ambient space carries the exterior of a family of tubes to the exterior
of the image family. -/
theorem image_tubeExterior {Y : Type*} [TopologicalSpace Y] (ψ : X ≃ₜ Y)
    (τ : ι → SolidTorus → X) : ψ '' tubeExterior τ = tubeExterior fun i => ψ ∘ τ i := by
  simp only [tubeExterior, image_compl_eq ψ.bijective, image_iUnion, image_comp]

/-- Two tubes cut from one open embedding `f` of `S¹ × ℂ`, of radii `1` and `r ≤ 1`, differ by a
homeomorphism of the ambient space, which carries one exterior onto the other. -/
theorem exists_homeomorph_knotExterior_radius [T2Space X] {f : Circle × ℂ → X}
    (hf : IsOpenEmbedding f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ ψ : X ≃ₜ X, (∀ p : SolidTorus, ψ (f (p.1, p.2)) = f (p.1, r * p.2)) ∧
      ψ '' knotExterior (fun p : SolidTorus => f (p.1, p.2)) =
        knotExterior fun p : SolidTorus => f (p.1, r * p.2) := by
  obtain ⟨g, hg, hg'⟩ := exists_homeomorph_smul_disc hr hr1
  obtain ⟨ψ, hψ, -⟩ := exists_homeomorph_extend hf ((Homeomorph.refl Circle).prodCongr g)
    (K := univ ×ˢ closedBall (0 : ℂ) 2) (isCompact_univ.prod (isCompact_closedBall 0 2))
    fun x hx => Prod.ext rfl (hg' x.2 (not_le.1 fun h =>
      hx ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩).le)
  have e : ∀ p : SolidTorus, ψ (f (p.1, p.2)) = f (p.1, r * p.2) := fun p =>
    (hψ _).trans (congrArg f (Prod.ext rfl (hg _ (mem_closedBall_zero_iff.1 p.2.2))))
  refine ⟨ψ, e, ?_⟩
  rw [knotExterior, image_tubeExterior]
  exact congrArg tubeExterior (funext fun _ => funext e)

end Canon
