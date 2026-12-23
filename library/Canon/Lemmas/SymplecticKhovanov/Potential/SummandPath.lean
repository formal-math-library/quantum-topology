import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.SlowPath
import Canon.Lemmas.SymplecticKhovanov.Potential.Order

/-!
# The path of summands

A summand of an asymptotically homogeneous potential is joined to the flat potential `|z| ^ 2 / 4`
by a path on which first the exponent changes and which then is a segment.  It is slow: Moser's
vector field for it has solutions for all times.

## Main definition and result

* `SymplecticKhovanov.summandPath`
* `SymplecticKhovanov.IsSummand.exists_isSlowPath`
-/

open Filter Set Topology SeidelSmith
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

theorem deriv_smoothTransition_of_neg {x : ℝ} (h : x < 0) : deriv Real.smoothTransition x = 0 := by
  have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
    (gt_mem_nhds h).mono fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

/-- The smooth transition has a bounded derivative. -/
theorem exists_abs_deriv_smoothTransition_le : ∃ M, ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, fun x => ?_⟩
  by_cases hx : x ∈ Icc 0 1
  · exact hM x hx
  have h : deriv Real.smoothTransition x = 0 := by
    rcases lt_or_ge x 0 with h0 | h0
    · exact deriv_smoothTransition_of_neg h0
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
        (lt_mem_nhds (not_le.1 fun h1 => hx ⟨h0, h1⟩)).mono fun y hy =>
          Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  rwa [h, abs_zero]

/-- The exponent of the path of summands: from `1` to `β / 2`. -/
def pathExponent (β r : ℝ) : ℝ :=
  1 + (β / 2 - 1) * Real.smoothTransition (2 * r)

/-- A path of functions of positive Laplacian from `|z| ^ 2 / 4` to the summand `φ` with the
exponent `β`: first the exponent changes. -/
def summandPath (β : ℝ) (φ : ℂ → ℝ) (r : ℝ) (z : ℂ) : ℝ :=
  (1 - Real.smoothTransition (2 * r - 1)) * (((1 + ‖z‖ ^ 2) ^ pathExponent β r - 1) / 4) +
    Real.smoothTransition (2 * r - 1) * φ z

variable {β : ℝ} {φ : ℂ → ℝ} {r : ℝ}

theorem summandPath_of_nonpos (hr : r ≤ 0) (z : ℂ) : summandPath β φ r z = ‖z‖ ^ 2 / 4 := by
  rw [summandPath, pathExponent, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem summandPath_of_one_le (hr : 1 ≤ r) (z : ℂ) : summandPath β φ r z = φ z := by
  rw [summandPath, Real.smoothTransition.one_of_one_le (by linarith)]
  simp

theorem contDiff_summandPath (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (Function.uncurry (summandPath β φ)) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => Real.smoothTransition (2 * q.1 - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => pathExponent β q.1 :=
    contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)))
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℂ => 1 + ‖q.2‖ ^ 2 :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  exact ((contDiff_const.sub h1).mul (((h3.rpow h2 fun q => by positivity).sub
    contDiff_const).div_const 4)).add (h1.mul (hφ.comp contDiff_snd))

theorem half_le_pathExponent (hβ : 1 < β) (r : ℝ) : 1 / 2 ≤ pathExponent β r := by
  have h0 := Real.smoothTransition.nonneg (2 * r)
  have h1 := Real.smoothTransition.le_one (2 * r)
  rw [pathExponent]
  nlinarith

theorem pathExponent_le (hβ : 1 < β) (r : ℝ) : pathExponent β r ≤ 1 + β / 2 := by
  have h0 := Real.smoothTransition.nonneg (2 * r)
  have h1 := Real.smoothTransition.le_one (2 * r)
  rw [pathExponent]
  nlinarith

theorem pathExponent_of_half_le (hr : 1 / 2 ≤ r) : pathExponent β r = β / 2 := by
  rw [pathExponent, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The members of the path have the order given by the exponent. -/
theorem IsSummand.exists_isOfOrder_path (h : IsSummand β φ) :
    ∃ k > 0, ∃ K, ∀ r, IsOfOrder (pathExponent β r) k K (summandPath β φ r) := by
  obtain ⟨k, hk, K, hK⟩ := h.exists_isOfOrder
  refine ⟨min k (1 / 4), lt_min hk (by norm_num), max K (1 + β / 2 + 1), fun r => ?_⟩
  have h1 := (isOfOrder_one_add_rpow (half_le_pathExponent h.one_lt r)
    (pathExponent_le h.one_lt r)).mono (min_le_right k _) (le_max_right K _)
  rcases le_total r (1 / 2) with hr | hr
  · have e : summandPath β φ r = fun z => ((1 + ‖z‖ ^ 2) ^ pathExponent β r - 1) / 4 :=
      funext fun z => by
        rw [summandPath, Real.smoothTransition.zero_of_nonpos (by linarith)]
        simp
    rwa [e]
  · refine h1.convex ?_ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    rw [pathExponent_of_half_le hr]
    exact hK.mono (min_le_left _ _) (le_max_left _ _)

/-- The speed of the path. -/
theorem hasDerivAt_summandPath (β : ℝ) (φ : ℂ → ℝ) (r : ℝ) (z : ℂ) :
    HasDerivAt (fun r => summandPath β φ r z)
      (2 * deriv Real.smoothTransition (2 * r - 1) * φ z +
        (-(2 * deriv Real.smoothTransition (2 * r - 1)) *
            (((1 + ‖z‖ ^ 2) ^ pathExponent β r - 1) / 4) +
          (1 - Real.smoothTransition (2 * r - 1)) * ((β / 2 - 1) *
            (2 * deriv Real.smoothTransition (2 * r))) / 4 *
              (Real.log (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ pathExponent β r))) r := by
  have hs : ∀ x, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := fun x =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  have h1 : HasDerivAt (fun r => Real.smoothTransition (2 * r - 1))
      (deriv Real.smoothTransition (2 * r - 1) * (2 * 1)) r :=
    HasDerivAt.comp (h₂ := Real.smoothTransition) r (hs _)
      (((hasDerivAt_id r).const_mul 2).sub_const 1)
  have h2 : HasDerivAt (pathExponent β)
      ((β / 2 - 1) * (deriv Real.smoothTransition (2 * r) * (2 * 1))) r :=
    (((hs (2 * r)).comp r ((hasDerivAt_id r).const_mul 2)).const_mul (β / 2 - 1)).const_add 1
  have h3 : HasDerivAt (fun r => (1 + ‖z‖ ^ 2) ^ pathExponent β r) _ r :=
    h2.const_rpow (a := 1 + ‖z‖ ^ 2) (by positivity)
  refine (((h1.const_sub 1).mul ((h3.sub_const 1).div_const 4)).add
    (h1.mul_const (φ z))).congr_deriv ?_
  ring

/-- The speed of the path is dominated by its members, up to a logarithm. -/
theorem IsSummand.exists_isDominated_path (h : IsSummand β φ) : ∃ K, ∀ r,
    IsDominated (pathExponent β r) K fun z => deriv (fun r => summandPath β φ r z) r := by
  obtain ⟨k, hk, K, hK⟩ := h.exists_isOfOrder
  obtain ⟨M, hM⟩ := exists_abs_deriv_smoothTransition_le
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK.abs_le 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hβ := h.one_lt
  refine ⟨2 * M * K + (2 * M * (1 + β / 2 + 1) +
    |β / 2 - 1| * (2 * M) / 4 * (2 * (1 + β / 2) + 2)), fun r => ?_⟩
  simp only [(hasDerivAt_summandPath β φ r _).deriv]
  have hM2 : ∀ x, |2 * deriv Real.smoothTransition x| ≤ 2 * M := fun x => by
    rw [abs_mul, abs_two]
    linarith [hM x]
  have h1 := isOfOrder_one_add_rpow (half_le_pathExponent h.one_lt r) (pathExponent_le h.one_lt r)
  refine IsDominated.add ?_ (IsDominated.add ((h1.isDominated.const_mul _).mono ?_)
    (((isDominated_log_mul (half_le_pathExponent h.one_lt r)
      (pathExponent_le h.one_lt r)).const_mul _).mono ?_))
  · rcases lt_or_ge r (1 / 2) with hr | hr
    · have h2 := (h1.isDominated.const_mul 0).mono (K' := 2 * M * K) (by simp; positivity)
      simpa [deriv_smoothTransition_of_neg (by linarith : 2 * r - 1 < 0)] using h2
    · rw [pathExponent_of_half_le hr]
      exact (hK.isDominated.const_mul _).mono (mul_le_mul_of_nonneg_right (hM2 _) hK0)
  · rw [abs_neg]
    exact mul_le_mul_of_nonneg_right (hM2 _) (by linarith)
  · refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have h2 := Real.smoothTransition.nonneg (2 * r - 1)
    have h3 := Real.smoothTransition.le_one (2 * r - 1)
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4),
      abs_of_nonneg (by linarith : 0 ≤ 1 - Real.smoothTransition (2 * r - 1))]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc _ ≤ 1 * (|β / 2 - 1| * (2 * M)) := by
          gcongr
          · linarith
          · exact hM2 _
      _ = _ := one_mul _

/-- Derivatives by the time and in space commute. -/
theorem deriv_fderiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℝ → E → ℝ}
    (h : ContDiff ℝ 2 (Function.uncurry Φ)) (t : ℝ) (y v : E) :
    deriv (fun s => fderiv ℝ (Φ s) y v) t = fderiv ℝ (fun z => deriv (fun s => Φ s z) t) y v := by
  have d := h.differentiable (by simp)
  have d' : Differentiable ℝ (fderiv ℝ (Function.uncurry Φ)) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have i1 : ∀ s z, HasFDerivAt (fun z => (s, z)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
    fun s z => hasFDerivAt_prodMk_right s z
  have i2 : ∀ (s : ℝ) z, HasDerivAt (fun s => (s, z)) ((1, 0) : ℝ × E) s := fun s z =>
    (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
  have e1 : ∀ s z w, fderiv ℝ (Φ s) z w = fderiv ℝ (Function.uncurry Φ) (s, z) (0, w) :=
    fun s z w => by
      have h1 : HasFDerivAt (Φ s) _ z := (d (s, z)).hasFDerivAt.comp z (i1 s z)
      rw [h1.fderiv]
      simp
  have e2 : ∀ s z, deriv (fun s => Φ s z) s = fderiv ℝ (Function.uncurry Φ) (s, z) (1, 0) :=
    fun s z => (HasFDerivAt.comp_hasDerivAt (l := Function.uncurry Φ) s (d (s, z)).hasFDerivAt
      (i2 s z)).deriv
  have h0 : HasDerivAt (fun s => fderiv ℝ (Function.uncurry Φ) (s, y))
      (fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (t, y) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (Function.uncurry Φ)) t (d' (t, y)).hasFDerivAt
      (i2 t y)
  have h1 : HasDerivAt (fun s => fderiv ℝ (Function.uncurry Φ) (s, y) (0, v))
      (fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (t, y) (1, 0) (0, v)) t := by
    simpa using h0.clm_apply (hasDerivAt_const t ((0 : ℝ), v))
  have h2 : HasFDerivAt (fun z => fderiv ℝ (Function.uncurry Φ) (t, z) (1, 0)) _ y :=
    ((d' (t, y)).hasFDerivAt.comp y (i1 t y)).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) y)
  simp only [e1, e2]
  rw [h1.deriv, h2.fderiv, (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq]
  simp

/-- **The path of summands is slow**, up to a constant. -/
theorem IsSummand.exists_isSlowPath (h : IsSummand β φ) :
    ∃ C, IsSlowPath fun r z => summandPath β φ r z + C := by
  obtain ⟨k, hk, K, hK⟩ := h.exists_isOfOrder_path
  obtain ⟨D, hD⟩ := h.exists_isDominated_path
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans ((hK 0).abs_le 0)
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans ((hD 0).abs_le 0)
  have hγ := half_le_pathExponent h.one_lt
  have hE : ∀ r z, k * (1 + ‖z‖ ^ 2) ^ pathExponent β r + 1 ≤ summandPath β φ r z + (K + 1) :=
    fun r z => by linarith [(hK r).le z]
  have hl : ∀ r z v, levi (fun z => summandPath β φ r z + (K + 1)) z v =
      levi (summandPath β φ r) z v := fun r z v => by
    rw [← levi_sub_const (u := summandPath β φ r) (-(K + 1))]
    simp only [sub_neg_eq_add]
  refine ⟨K + 1, (contDiff_summandPath h.contDiff).add contDiff_const, fun r z v hv => ?_,
    fun r z => ?_, fun a => ⟨a / k, fun r z hz => ?_⟩, ?_⟩
  · have := norm_pos_iff.2 hv
    rw [hl]
    exact lt_of_lt_of_le (by positivity) ((hK r).le_levi z v)
  · have : 0 ≤ k * (1 + ‖z‖ ^ 2) ^ pathExponent β r := by positivity
    linarith [hE r z]
  · have h1 : ‖z‖ ≤ (1 + ‖z‖ ^ 2) ^ pathExponent β r := (norm_le_rpow z).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖z‖]) (hγ r))
    rw [le_div_iff₀ hk]
    nlinarith [hE r z]
  -- the three bounds, by the order of the summand
  let c := 3 + 2 * |Real.log k|
  have hc : 0 < c := by positivity
  refine ⟨D * c / k + K ^ 2 / k ^ 2 + D ^ 2 * c ^ 2 / k ^ 2, fun r z => ?_⟩
  set q := (1 + ‖z‖ ^ 2) ^ pathExponent β r with hq
  set A := summandPath β φ r z + (K + 1) with hA
  set ℓ := Real.log (1 + ‖z‖ ^ 2) with hℓ
  have hℓ0 : 0 ≤ ℓ := IsDominated.log_nonneg z
  have hq0 : 0 < q := by positivity
  have hA1 : 1 ≤ A := by nlinarith [hE r z]
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hqA : q ≤ A / k := by
    rw [le_div_iff₀ hk]
    linarith [hE r z]
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hℓA : 1 + ℓ ≤ c * (1 + Real.log A) := by
    have h1 : Real.log q = pathExponent β r * ℓ := Real.log_rpow (by positivity) _
    have h2 : Real.log q ≤ Real.log A - Real.log k := by
      rw [← Real.log_div hA0.ne' hk.ne']
      exact Real.log_le_log hq0 hqA
    have h3 := mul_le_mul_of_nonneg_right (hγ r) hℓ0
    have h4 := neg_abs_le (Real.log k)
    have h5 := mul_nonneg (abs_nonneg (Real.log k)) hlog
    simp only [c]
    linarith
  have hL : ∀ v, 0 ≤ levi (summandPath β φ r) z v := fun v =>
    le_trans (by positivity) ((hK r).le_levi z v)
  -- the square of a differential of the order of the summand
  have hsq : ∀ v a b, |a| ≤ b * ((1 + ‖z‖ ^ 2) ^ (pathExponent β r - 1 / 2) * ‖v‖) →
      a ^ 2 ≤ b ^ 2 / k ^ 2 * A * levi (summandPath β φ r) z v := fun v a b hab => by
    have h1 : ((1 + ‖z‖ ^ 2) ^ (pathExponent β r - 1 / 2)) ^ 2 =
        q * (1 + ‖z‖ ^ 2) ^ (pathExponent β r - 1) := by
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
      congr 1
      push_cast
      ring
    have h2 : (1 + ‖z‖ ^ 2) ^ (pathExponent β r - 1) * ‖v‖ ^ 2 ≤
        levi (summandPath β φ r) z v / k := by
      rw [le_div_iff₀ hk]
      linarith [(hK r).le_levi z v]
    calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      _ ≤ (b * ((1 + ‖z‖ ^ 2) ^ (pathExponent β r - 1 / 2) * ‖v‖)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg a) hab 2
      _ = b ^ 2 * (q * ((1 + ‖z‖ ^ 2) ^ (pathExponent β r - 1) * ‖v‖ ^ 2)) := by
        rw [mul_pow, mul_pow, h1]
        ring
      _ ≤ b ^ 2 * (A / k * (levi (summandPath β φ r) z v / k)) := by gcongr
      _ = _ := by ring
  have hT : ∀ x ≤ D * c / k + K ^ 2 / k ^ 2 + D ^ 2 * c ^ 2 / k ^ 2, ∀ y, 0 ≤ y →
      x * y ≤ (D * c / k + K ^ 2 / k ^ 2 + D ^ 2 * c ^ 2 / k ^ 2) * y := fun x hx y hy =>
    mul_le_mul_of_nonneg_right hx hy
  have p1 : 0 ≤ D * c / k := by positivity
  have p2 : 0 ≤ K ^ 2 / k ^ 2 := by positivity
  have p3 : 0 ≤ D ^ 2 * c ^ 2 / k ^ 2 := by positivity
  simp only [deriv_add_const, fderiv_add_const, hl]
  refine ⟨?_, fun v => ⟨?_, ?_⟩⟩
  · calc _ ≤ D * ((1 + ℓ) * q) := (hD r).abs_le z
      _ ≤ D * (c * (1 + Real.log A) * (A / k)) := by gcongr
      _ = D * c / k * (A * (1 + Real.log A)) := by ring
      _ ≤ _ := (hT _ (by linarith) _ (by positivity)).trans_eq (by ring)
  · calc _ ≤ K ^ 2 / k ^ 2 * A * levi (summandPath β φ r) z v :=
          hsq v _ K (by simpa only [mul_assoc] using (hK r).abs_fderiv_le z v)
      _ = K ^ 2 / k ^ 2 * (A * levi (summandPath β φ r) z v) := by ring
      _ ≤ _ := (hT _ (by linarith) _ (mul_nonneg hA0.le (hL v))).trans_eq (by ring)
  · rw [deriv_fderiv_comm (contDiff_infty.1 (contDiff_summandPath h.contDiff) 2)]
    calc _ ≤ (D * (1 + ℓ)) ^ 2 / k ^ 2 * A * levi (summandPath β φ r) z v :=
          hsq v _ (D * (1 + ℓ)) (by simpa only [mul_assoc] using (hD r).abs_fderiv_le z v)
      _ ≤ (D * (c * (1 + Real.log A))) ^ 2 / k ^ 2 * A * levi (summandPath β φ r) z v := by
        have := hL v
        gcongr
      _ = D ^ 2 * c ^ 2 / k ^ 2 * (A * (1 + Real.log A) ^ 2 * levi (summandPath β φ r) z v) := by
        ring
      _ ≤ _ := (hT _ (by linarith) _ (by have := hL v; positivity)).trans_eq (by ring)

end SymplecticKhovanov
