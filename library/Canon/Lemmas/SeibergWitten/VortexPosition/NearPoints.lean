/-
Distances on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.BoxFunction
import Canon.Lemmas.SeibergWitten.VortexPosition.PhaseNear
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalScale
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# Near points

The distance of two points of the product of the line with a three-manifold `Y` is measured by
functions with bounded derivatives. In coordinates it is comparable to the distance in `ℂ × ℂ`.

## Main results

* `SeibergWitten.VortexPosition.fderiv_comp_eq_pathDeriv`: derivatives in coordinates.
* `SeibergWitten.VortexPosition.isWithin_of_chart`: near points in coordinates are near.
* `SeibergWitten.VortexPosition.exists_norm_sub_le_of_isWithin`: near points are near in
  coordinates.
* `SeibergWitten.VortexPosition.localScale_le_of_isWithin`: the local scale at near points.
-/

open EmbeddedContact Manifold Metric SeibergWitten.LargeField Set
open FurtherProofs.MonopoleKnot (pathDeriv)
open SeibergWitten.VortexSurface (localScale localScale_pos localScale_pow_four
  le_localScale_pow_three)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ρ : ℝ} {p q : ℝ × Y}

theorem IsWithin.nonneg (h : IsWithin e ρ p q) : 0 ≤ ρ := by
  simpa using h (fun _ _ => 0) contMDiff_const fun t y w => by
    simp [VortexSurface.pathDeriv, FrameHodge.frameDeriv_constant]

/-- A function with bounded derivatives at near points. -/
theorem IsWithin.abs_sub_le (h : IsWithin e ρ p q) {f : ℝ → Y → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2) {C : ℝ}
    (hC : 0 ≤ C) (hfC : ∀ t y h, |VortexSurface.pathDeriv e f t y h| ≤ C * ‖h‖) :
    |f q.1 q.2 - f p.1 p.2| ≤ C * ρ := by
  have h1 {D : ℝ} (hD : C < D) : |f q.1 q.2 - f p.1 p.2| ≤ D * ρ := by
    have hD0 := hC.trans_lt hD
    have h2 := h (fun t y => D⁻¹ * f t y) (contMDiff_const.mul hf) fun t y w => by
      rw [VortexSurface.pathDeriv_comp (g := fun x => D⁻¹ * x)
        (hf.mdifferentiableAt (x := (t, y)) (by simp)) (by fun_prop),
        fderiv_const_mul differentiableAt_fun_id, fderiv_fun_id, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hD0,
        inv_mul_le_iff₀ hD0]
      exact (hfC t y w).trans (by gcongr)
    rwa [← mul_sub, abs_mul, abs_inv, abs_of_pos hD0, inv_mul_le_iff₀ hD0] at h2
  have h2 := h.nonneg
  refine le_of_forall_pos_le_add fun ε hε => (h1 (D := C + ε / (ρ + 1)) ?_).trans ?_
  · linarith [show 0 < ε / (ρ + 1) by positivity]
  · have h3 : ε / (ρ + 1) * ρ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- The derivative of a function along the vector with components `w`. -/
theorem abs_pathDeriv_le_of_sum_le {f : ℝ → Y → ℝ} {t : ℝ} {y : Y}
    (h : ∑ i, pathDeriv e i f t y ^ 2 ≤ 1) (w : ℍ[ℝ]) :
    |VortexSurface.pathDeriv e f t y w| ≤ ‖w‖ := by
  let D : ℍ[ℝ] := ⟨pathDeriv e none f t y, pathDeriv e (some 0) f t y, pathDeriv e (some 1) f t y,
    pathDeriv e (some 2) f t y⟩
  have h1 : ‖D‖ ≤ 1 := by
    rw [← abs_norm, ← sq_le_one_iff_abs_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    simpa [Fintype.sum_option, Fin.sum_univ_three, add_assoc] using h
  have h2 : VortexSurface.pathDeriv e f t y w = inner ℝ w D := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, mul_neg, sub_neg_eq_add]
    rfl
  rw [h2]
  exact (abs_real_inner_le_norm w D).trans (mul_le_of_le_one_right (norm_nonneg w) h1)

/-- **The local scale** is comparable at near points. -/
theorem localScale_le_of_isWithin {W : ℝ → Y → Fin 3 → ℝ} {r K L : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hL : 0 ≤ L)
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => W p.1 p.2)
    (h : ∀ t y h, ‖VortexSurface.pathDeriv e W t y h‖ ≤ K * r * ‖h‖) {p q : ℝ × Y}
    (hpq : IsWithin e (L / localScale W r p.1 p.2) p q) :
    localScale W r q.1 q.2 ≤ (3 + 3 * K * L) * localScale W r p.1 p.2 ∧
      localScale W r p.1 p.2 ≤ (3 + 3 * K * L) * localScale W r q.1 q.2 := by
  have hs (p : ℝ × Y) : 0 < localScale W r p.1 p.2 := localScale_pos hr
  have hx : 0 ≤ K * L := by positivity
  have h1 {p q : ℝ × Y}
      (h0 : ∀ i, |W q.1 q.2 i - W p.1 p.2 i| ≤ K * L * localScale W r p.1 p.2 ^ 2) :
      localScale W r q.1 q.2 ≤ (3 + 3 * K * L) * localScale W r p.1 p.2 := by
    have hp := hs p
    have h2 := localScale_pow_four (w := W) (t := p.1) (y := p.2) hr.le
    have h3 := localScale_pow_four (w := W) (t := q.1) (y := q.2) hr.le
    set s := localScale W r p.1 p.2
    have h4 (i : Fin 3) : |W p.1 p.2 i| ≤ s ^ 2 := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h5 := Finset.single_le_sum (f := fun i => W p.1 p.2 i * W p.1 p.2 i)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
      have h6 : 0 ≤ r ^ (4 / 3 : ℝ) := by positivity
      simp only [dotProduct] at h2
      nlinarith
    have h5 (i : Fin 3) : W q.1 q.2 i * W q.1 q.2 i ≤
        W p.1 p.2 i * W p.1 p.2 i + (2 * (K * L) + (K * L) ^ 2) * s ^ 4 := by
      have h6 := mul_le_mul (h4 i) (h0 i) (abs_nonneg _) (by positivity)
      have h7 := mul_le_mul (h0 i) (h0 i) (abs_nonneg _) (by positivity)
      rw [abs_mul_abs_self] at h7
      rw [← abs_mul] at h6
      nlinarith [le_abs_self (W p.1 p.2 i * (W q.1 q.2 i - W p.1 p.2 i))]
    refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
    rw [h3, mul_pow]
    simp only [dotProduct, Fin.sum_univ_three] at h2 ⊢
    have h6 : 1 + 3 * (2 * (K * L) + (K * L) ^ 2) ≤ (3 + 3 * K * L) ^ 4 := by
      rw [mul_assoc]
      nlinarith [pow_nonneg hx 3, pow_nonneg hx 4]
    nlinarith [h5 0, h5 1, h5 2, mul_le_mul_of_nonneg_right h6 (show 0 ≤ s ^ 4 by positivity)]
  have h2 (i : Fin 3) : |W q.1 q.2 i - W p.1 p.2 i| ≤ K * r * (L / localScale W r p.1 p.2) := by
    refine hpq.abs_sub_le (f := fun t y => W t y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contMDiff.comp hW)
      (by positivity) fun t y w => ?_
    have h3 := VortexSurface.pathDeriv_comp (e := e) (g := fun a : Fin 3 → ℝ => a i)
      (hW.mdifferentiableAt (x := (t, y)) (by simp)) (by fun_prop) w
    rw [h3, (hasFDerivAt_apply i _).fderiv]
    exact (norm_le_pi_norm _ i).trans (h t y w)
  have h3 {s s' : ℝ} (hs : 0 < s') (hs' : s' ≤ s) (h : r ≤ s' ^ 3) :
      K * r * (L / s) ≤ K * L * s' ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (hs.trans_le hs')]
    have h4 : r ≤ s' ^ 2 * s := h.trans (by nlinarith [pow_pos hs 2])
    nlinarith
  refine ⟨h1 fun i => (h2 i).trans (h3 (hs p) le_rfl (le_localScale_pow_three hr.le)), ?_⟩
  obtain h4 | h4 := le_total (localScale W r p.1 p.2) (localScale W r q.1 q.2)
  · nlinarith [hs q]
  · refine h1 fun i => ?_
    rw [abs_sub_comm]
    exact (h2 i).trans (h3 (hs q) h4 (le_localScale_pow_three hr.le))

variable [IsManifold (𝓡 3) ∞ Y]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {Φ : ℂ × ℂ → ℝ × Y}

/-- The derivative of a function in coordinates. -/
theorem fderiv_comp_eq_pathDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    {x : ℂ × ℂ} (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ x) (w : ℂ × ℂ) :
    fderiv ℝ (fun q => f (Φ q).1 (Φ q).2) x w =
      VortexSurface.pathDeriv e f (Φ x).1 (Φ x).2 (boxQuaternion he Φ x w) := by
  have h1 : boxQuaternion he Φ x w = ⟨boxComponent he Φ x none w, boxComponent he Φ x (some 0) w,
      boxComponent he Φ x (some 1) w, boxComponent he Φ x (some 2) w⟩ := by
    ext <;> simp [boxQuaternion, Fintype.sum_option, pathUnit, Fin.sum_univ_three,
      SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
  rw [(hasFDerivAt_comp_box he hf hΦ).fderiv, h1]
  simp [Fintype.sum_option, Fin.sum_univ_three, VortexSurface.pathDeriv, add_assoc, pathDeriv]

/-- Near points in coordinates are near. -/
theorem isWithin_of_chart {B V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V) (hB : Convex ℝ B) (hBV : B ⊆ V)
    {C : ℝ} (hC : ∀ x ∈ B, ∀ w, ‖boxQuaternion he Φ x w‖ ≤ C * ‖w‖) {x x' : ℂ × ℂ} (hx : x ∈ B)
    (hx' : x' ∈ B) : IsWithin e (C * ‖x' - x‖) (Φ x) (Φ x') := by
  intro f hf h
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC x hx (1, 0))
  have h1 {y} (hy : y ∈ B) := (hΦ.contMDiffAt (hV.mem_nhds (hBV hy))).mdifferentiableAt (by simp)
  refine hB.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun q => f (Φ q).1 (Φ q).2)
    (fun y hy => (hasFDerivAt_comp_box he hf (h1 hy)).differentiableAt) (fun y hy =>
      ContinuousLinearMap.opNorm_le_bound _ hC0 fun w => ?_) hx hx'
  rw [fderiv_comp_eq_pathDeriv (he := he) hf (h1 hy)]
  exact (h _ _ _).trans (hC y hy w)

/-- **Near points are near in coordinates.** -/
theorem exists_norm_sub_le_of_isWithin [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {K V : Set (ℂ × ℂ)}
    (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V) (hi : InjOn Φ V)
    (hd : ∀ p ∈ V, Function.Injective (boxDeriv Φ p)) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a, ∀ x ∈ K, ∀ ρ ≤ c, ∀ q, IsWithin e ρ (raise a (Φ x)) q →
      ∃ y ∈ V, ‖y - x‖ ≤ C * ρ ∧ raise a (Φ y) = q := by
  have hbox : IsBox (fun _ : Y => 0) V Φ fun _ => 0 :=
    ⟨hΦ, hi, hd, contDiffOn_const, fun _ _ _ => map_zero _⟩
  obtain ⟨d, hd0, hd⟩ := hK.exists_cthickening_subset_open hV hKV
  obtain ⟨c, hc, H⟩ := exists_barrier he hbox hV (U := cthickening d K)
    (by rw [isClosed_cthickening.closure_eq]; exact hK.cthickening)
    (by rwa [isClosed_cthickening.closure_eq])
  have hd1 : 0 < min d 1 := lt_min hd0 one_pos
  refine ⟨1 / c, c * min d 1 / 2, by positivity, by positivity, fun a x hx ρ hρ q hq => ?_⟩
  have h0 {s : ℝ} (hs : s ≤ min d 1) : closedBall x s ⊆ cthickening d K :=
    (closedBall_subset_cthickening hx s).trans (cthickening_mono (hs.trans (min_le_left _ _)) K)
  have h1 {s : ℝ} (hs : 1 / c * ρ < s) (hs1 : s ≤ min d 1) :
      ∃ y ∈ closedBall x s, raise a (Φ y) = q := by
    have hs0 : 0 < s := (mul_nonneg (by positivity) hq.nonneg).trans_lt hs
    obtain ⟨h, h2, h3, -, h4, h5⟩ := H x s hs0 (hs1.trans (min_le_right _ _)) (h0 hs1)
    have h6 := hq (fun t => h (-a + t)) (ContMDiff.comp (g := fun p : ℝ × Y => h p.1 p.2)
      (f := fun p : ℝ × Y => (-a + p.1, p.2)) h2
      ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)) fun t y w => by
        rw [VortexSurface.pathDeriv_comp_add]
        exact abs_pathDeriv_le_of_sum_le (h3 _ _) w
    obtain ⟨y, hy, h7⟩ := h5 (-a + q.1) q.2 (by
      have h7 : -a + ((Φ x).1 + a) = (Φ x).1 := by ring
      simp only [raise, h7, h4] at h6
      have h8 : ρ < c * s := by rwa [one_div, inv_mul_lt_iff₀ hc] at hs
      linarith [(abs_le.1 h6).1])
    refine ⟨y, hy, ?_⟩
    rw [h7]
    exact Prod.ext (by simp [raise]) rfl
  obtain ⟨y, hy, rfl⟩ := h1 (s := min d 1)
    (by rw [one_div, inv_mul_lt_iff₀ hc]; nlinarith [mul_pos hc hd1]) le_rfl
  have hyV := hd (h0 le_rfl hy)
  refine ⟨y, hyV, le_of_forall_gt_imp_ge_of_dense fun s hs => ?_, rfl⟩
  obtain hs1 | hs1 := le_total s (min d 1)
  · obtain ⟨y', hy', h2⟩ := h1 hs hs1
    have h3 : Φ y' = Φ y :=
      Prod.ext (add_right_cancel (congrArg Prod.fst h2)) (congrArg Prod.snd h2 :)
    exact hi (hd (h0 hs1 hy')) hyV h3 ▸ mem_closedBall_iff_norm.1 hy'
  · exact (mem_closedBall_iff_norm.1 hy).trans hs1

end SeibergWitten.VortexPosition
