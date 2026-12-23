import Canon.Other.Proofs.Lemmas.Manifold.DiscColumn
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stretching space away from the vertical axis

Scaling the horizontal coordinates by a factor that is one near the axis and far away, and large
in between, is isotopic to the identity off the axis when the factor falls off slowly enough.

## Main results

* `Canon.exists_radialStretch`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A cut-off of the squared radius which is one from `b` to `R`, vanishes near the axis and far
away, and falls off slowly in proportion to the radius. -/
lemma exists_radialCutoff {a b R ε : ℝ} (ha : 0 ≤ a) (hab : a < b) (hε : 0 < ε) :
    ∃ (χ : ℝ → ℝ) (L : ℝ), ContDiff ℝ ∞ χ ∧ (∀ u, χ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, u ≤ a ∨ L ≤ u → χ u = 0) ∧ (∀ u, b ≤ u → u ≤ R → χ u = 1) ∧
      ∀ u, 0 ≤ u → -ε ≤ u * deriv χ u := by
  set σ := Real.smoothTransition
  obtain ⟨C, -, hC⟩ := exists_bound_deriv_smoothTransition
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set W := 2 * C / ε + 1
  have hW : 0 < W := by positivity
  set M := W + Real.log (1 + R ^ 2)
  set p : ℝ → ℝ := fun u => σ ((u - a) / (b - a))
  set q : ℝ → ℝ := fun u => σ ((M - Real.log (1 + u ^ 2)) / W)
  have hpos : ∀ u : ℝ, 0 < 1 + u ^ 2 := fun u => by positivity
  have hps : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hqs : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff.comp ((contDiff_const.sub
    ((contDiff_const.add (contDiff_id.pow 2)).log fun u => (hpos u).ne')).div_const _)
  refine ⟨fun u => p u * q u, max 1 (Real.exp M), hps.mul hqs, fun u => ⟨mul_nonneg
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), mul_le_one₀
    (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)⟩, fun u hu => ?_, fun u hbu huR => ?_, fun u hu => ?_⟩
  · rcases hu with h | h
    · refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) _
    · refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((Real.le_log_iff_exp_le (hpos u)).2 ?_))
          hW.le))
      nlinarith [le_max_left 1 (Real.exp M), le_max_right 1 (Real.exp M)]
  · have hlog : Real.log (1 + u ^ 2) ≤ Real.log (1 + R ^ 2) :=
      Real.log_le_log (hpos u) (by nlinarith)
    simp only [p, q, σ]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hW]; linarith), one_mul]
  have hσd : ∀ y, HasDerivAt σ (deriv σ y) y := fun y =>
    (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)) y).hasDerivAt
  have hq : HasDerivAt q (deriv σ ((M - Real.log (1 + u ^ 2)) / W) * (-(2 * u / (1 + u ^ 2)) / W))
      u := by
    have hl : HasDerivAt (fun v : ℝ => Real.log (1 + v ^ 2)) (2 * u / (1 + u ^ 2)) u := by
      simpa using (((hasDerivAt_id' u).fun_pow 2).const_add 1).log (hpos u).ne'
    exact (hσd _).comp u ((hl.const_sub M).div_const W)
  rw [((hps.differentiable (by simp) u).hasDerivAt.fun_mul hq).deriv]
  have h1 : 0 ≤ u * (deriv p u * q u) := by
    refine mul_nonneg hu (mul_nonneg ?_ (Real.smoothTransition.nonneg _))
    exact (Real.smoothTransition.monotone.comp
      (fun x y h => div_le_div_of_nonneg_right (by linarith) (by linarith))).deriv_nonneg
  have h2 : |u * (p u * (deriv σ ((M - Real.log (1 + u ^ 2)) / W) *
      (-(2 * u / (1 + u ^ 2)) / W)))| ≤ 2 * C / W := by
    have hu2 : 2 * u ^ 2 / (1 + u ^ 2) ≤ 2 := by rw [div_le_iff₀ (hpos u)]; nlinarith
    rw [show u * (p u * (deriv σ ((M - Real.log (1 + u ^ 2)) / W) *
        (-(2 * u / (1 + u ^ 2)) / W))) =
        -(p u * deriv σ ((M - Real.log (1 + u ^ 2)) / W) * (2 * u ^ 2 / (1 + u ^ 2)) / W) by ring,
      abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos hW,
      abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ 2 * u ^ 2 / (1 + u ^ 2))]
    refine div_le_div_of_nonneg_right ?_ hW.le
    rw [mul_comm 2 C]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _)
      (Real.smoothTransition.le_one _)).trans (hC _)) hu2 (by positivity) hC0
  have h3 : 2 * C / W ≤ ε := by
    rw [div_le_iff₀ hW, mul_add, mul_div_cancel₀ _ hε.ne']
    linarith
  linarith [(abs_le.1 h2).1]



/-- An isotopy off the axis, fixing the cylinder of squared radius `a` and every height, takes
the part of the layer up to height `H` beyond squared radius `b` to squared radii at least `R`. -/
theorem exists_radialStretch {a b R H : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : 1 ≤ b) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) {x : EuclideanSpace ℝ (Fin 3) | a ≤ x 0 ^ 2 + x 1 ^ 2} h ∧
      (∀ x, h x 2 = x 2) ∧ (∀ x, x 0 ^ 2 + x 1 ^ 2 ≤ a → h x = x) ∧
      ∀ x, |x 2| ≤ H → b ≤ x 0 ^ 2 + x 1 ^ 2 → R ≤ h x 0 ^ 2 + h x 1 ^ 2 := by
  set K := max R 1
  have hK : 1 ≤ K := le_max_right _ _
  obtain ⟨χ, L, hχ, hχ01, hχ0, hχ1, hχd⟩ :=
    exists_radialCutoff (R := R) ha hab (show 0 < 1 / (4 * K) by positivity)
  set ψ : ℝ → ℝ := fun z =>
    Real.smoothTransition (z + |H| + 1) * Real.smoothTransition (|H| + 1 - z)
  set σ := Real.smoothTransition
  set φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun τ x => σ τ * ψ (x 2)
  set μ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun τ x =>
    1 + (K - 1) * φ τ x * χ (x 0 ^ 2 + x 1 ^ 2)
  set g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun τ x =>
    !₂[μ τ x * x 0, μ τ x * x 1, x 2]
  have hφ01 : ∀ τ x, φ τ x ∈ Icc (0 : ℝ) 1 := fun τ x =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _)), mul_le_one₀ (Real.smoothTransition.le_one _)
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _))⟩
  have hμ1 : ∀ τ x, 1 ≤ μ τ x := fun τ x => le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by linarith) (hφ01 τ x).1) (hχ01 _).1)
  -- the scaled squared radius increases with the squared radius
  have hslope : ∀ w u : ℝ, w ∈ Icc (0 : ℝ) 1 → 0 ≤ u →
      0 < 1 + (K - 1) * w * χ u + 2 * u * ((K - 1) * w * deriv χ u) := fun w u hw hu => by
    have h1 : 0 ≤ (K - 1) * w * χ u :=
      mul_nonneg (mul_nonneg (by linarith) hw.1) (hχ01 u).1
    have h2 : (K - 1) * w ≤ K :=
      (mul_le_of_le_one_right (by linarith) hw.2).trans (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (hχd u hu) (mul_nonneg (sub_nonneg.2 hK) hw.1)
    have h4 : (K - 1) * w * (1 / (4 * K)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    nlinarith
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    contDiff_piLp_apply (p := 2)
  have hψs : ContDiff ℝ ∞ ψ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hμs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => μ p.1 p.2 :=
    contDiff_const.add ((contDiff_const.mul ((Real.smoothTransition.contDiff.comp
      contDiff_fst).mul (hψs.comp ((hc 2).comp contDiff_snd)))).mul
        (hχ.comp ((((hc 0).comp contDiff_snd).pow 2).add (((hc 1).comp contDiff_snd).pow 2))))
  have hgs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [g] using hμs.mul ((hc 0).comp contDiff_snd)
    · simpa [g] using hμs.mul ((hc 1).comp contDiff_snd)
    · simpa [g, comp_def] using (hc 2).comp contDiff_snd
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | (a ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ L) ∧ |x 2| ≤ |H| + 1}
  have hC : IsCompact C := by
    have hr := (((hc 0).pow 2).add ((hc 1).pow 2)).continuous
    refine Metric.isCompact_of_isClosed_isBounded (((isClosed_le continuous_const hr).inter
      (isClosed_le hr continuous_const)).inter
        (isClosed_le (hc 2).continuous.abs continuous_const))
      ((Metric.isBounded_closedBall (x := 0) (r := |L| + 1 + (|H| + 1))).subset fun x hx => ?_)
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_iff]
    simp only [Real.norm_eq_abs, sq_abs]
    exact ⟨by positivity, by
      nlinarith [hx.1.2, le_abs_self L, abs_nonneg L, abs_nonneg H,
        pow_le_pow_left₀ (abs_nonneg (x 2)) hx.2 2, sq_abs (x 2)]⟩
  have hout : ∀ τ x, x ∉ C → g τ x = x := fun τ x hx => by
    have hm : μ τ x = 1 := by
      by_cases hr : a ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ L
      · have hz : |H| + 1 < |x 2| := not_le.1 fun h => hx ⟨hr, h⟩
        rcases lt_abs.1 hz with h | h
        · simp [μ, φ, ψ, Real.smoothTransition.zero_of_nonpos
            (show |H| + 1 - x 2 ≤ 0 by linarith)]
        · simp [μ, φ, ψ, Real.smoothTransition.zero_of_nonpos
            (show x 2 + |H| + 1 ≤ 0 by linarith)]
      · rcases not_and_or.1 hr with h | h
        · simp [μ, hχ0 _ (.inl (not_le.1 h).le)]
        · simp [μ, hχ0 _ (.inr (not_le.1 h).le)]
    ext i; fin_cases i <;> simp [g, hm]
  have hinj : ∀ τ, Injective (g τ) := fun τ x y hxy => by
    have hi : ∀ i, g τ x i = g τ y i := fun i => by rw [hxy]
    have h0 : μ τ x * x 0 = μ τ y * y 0 := by simpa [g] using hi 0
    have h1 : μ τ x * x 1 = μ τ y * y 1 := by simpa [g] using hi 1
    have h2 : x 2 = y 2 := by simpa [g] using hi 2
    set w := φ τ x
    have hw : φ τ y = w := by simp [w, φ, h2]
    have hF : StrictMonoOn (fun u => u * (1 + (K - 1) * w * χ u) ^ 2) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        ((continuous_id.mul ((continuous_const.add
          (continuous_const.mul hχ.continuous)).pow 2)).continuousOn) fun u hu => ?_
      rw [interior_Ici] at hu
      have hd := (hasDerivAt_id' u).fun_mul
        ((((hχ.differentiable (by simp) u).hasDerivAt.const_mul ((K - 1) * w)).const_add 1).fun_pow
          2)
      rw [hd.deriv]
      have hpos : 0 < 1 + (K - 1) * w * χ u :=
        add_pos_of_pos_of_nonneg one_pos
          (mul_nonneg (mul_nonneg (by linarith) (hφ01 τ x).1) (hχ01 u).1)
      have := mul_pos hpos (hslope w u (hφ01 τ x) (le_of_lt hu))
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul]
      nlinarith
    have hu : x 0 ^ 2 + x 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      refine hF.injOn (show (0 : ℝ) ≤ _ by positivity) (show (0 : ℝ) ≤ _ by positivity) ?_
      show (x 0 ^ 2 + x 1 ^ 2) * μ τ x ^ 2 = (y 0 ^ 2 + y 1 ^ 2) * (1 + (K - 1) * w * _) ^ 2
      rw [← hw]
      show _ = (y 0 ^ 2 + y 1 ^ 2) * μ τ y ^ 2
      linear_combination (μ τ x * x 0 + μ τ y * y 0) * h0 + (μ τ x * x 1 + μ τ y * y 1) * h1
    have hm : μ τ x = μ τ y := by simp only [μ, hw, hu]; rfl
    have hne : μ τ y ≠ 0 := (zero_lt_one.trans_le (hμ1 τ y)).ne'
    rw [hm] at h0 h1
    ext i
    fin_cases i
    exacts [mul_left_cancel₀ hne h0, mul_left_cancel₀ hne h1, h2]
  have hd : ∀ τ x, Injective (fderiv ℝ (g τ) x) := fun τ x => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hgd : DifferentiableAt ℝ (g τ) x :=
      (hgs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    have hl := hgd.hasFDerivAt.hasLineDerivAt v
    rw [hv] at hl
    have hli : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => g τ (x + s • v) i) 0 0 := fun i => by
      simpa [comp_def] using ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl :)
    have hx : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => (x + s • v) i) (v i) 0 := fun i => by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)
    have h2 : v 2 = 0 := (hx 2).unique (by simpa [g] using hli 2)
    set w := φ τ x
    have hμd : HasDerivAt (fun s : ℝ => μ τ (x + s • v))
        ((K - 1) * w * (deriv χ (x 0 ^ 2 + x 1 ^ 2) * (2 * (x 0 * v 0 + x 1 * v 1)))) 0 := by
      have hu : HasDerivAt (fun s : ℝ => (x + s • v) 0 ^ 2 + (x + s • v) 1 ^ 2)
          (2 * (x 0 * v 0 + x 1 * v 1)) 0 := by
        refine (((hx 0).fun_pow 2).add ((hx 1).fun_pow 2)).congr_deriv ?_
        simp
        ring
      refine ((((hχ.differentiable (by simp) _).hasDerivAt.comp_of_eq 0 hu (by simp)).const_mul
        ((K - 1) * w)).const_add 1).congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp [μ, w, φ, h2]
    set d := (K - 1) * w * (deriv χ (x 0 ^ 2 + x 1 ^ 2) * (2 * (x 0 * v 0 + x 1 * v 1)))
    have e0 : d * x 0 + μ τ x * v 0 = 0 := by
      simpa using (hμd.fun_mul (hx 0)).unique (by simpa [g] using hli 0)
    have e1 : d * x 1 + μ τ x * v 1 = 0 := by
      simpa using (hμd.fun_mul (hx 1)).unique (by simpa [g] using hli 1)
    have hs : x 0 * v 0 + x 1 * v 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : (x 0 * v 0 + x 1 * v 1) * (1 + (K - 1) * w *
        χ (x 0 ^ 2 + x 1 ^ 2) + 2 * (x 0 ^ 2 + x 1 ^ 2) *
        ((K - 1) * w * deriv χ (x 0 ^ 2 + x 1 ^ 2))) = 0)).resolve_right
        (hslope w _ (hφ01 τ x) (by positivity)).ne'
      simp only [μ, w, d] at e0 e1 ⊢
      linear_combination x 0 * e0 + x 1 * e1
    have hd0 : d = 0 := by simp [d, hs]
    have hne := (zero_lt_one.trans_le (hμ1 τ x)).ne'
    rw [hd0, zero_mul, zero_add] at e0 e1
    ext i
    fin_cases i
    exacts [(mul_eq_zero.1 e0).resolve_left hne, (mul_eq_zero.1 e1).resolve_left hne, h2]
  have hg0 : ∀ x, g 0 x = x := fun x => by
    ext i; fin_cases i <;> simp [g, μ, φ, σ, Real.smoothTransition.zero]
  have hgt : ∀ τ, ContDiff ℝ ∞ (g τ) := fun τ => hgs.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ι, hι, hιg, hgι⟩ := exists_inverse_family hgs
    (fun τ => ⟨hinj τ, surjective_of_eq_id_outside (hgt τ) (hd τ) hC (hout τ)⟩) hd
  have hiso := isIsotopicToIdIn_extendById
    (e := (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (U := {x | a ≤ x 0 ^ 2 + x 1 ^ 2})
    (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph (C := C)
    (by rwa [image_id]) hgs hι hιg hgι hg0 (fun τ x y h => by rw [show x = y from h])
    (fun τ x y h => by rw [show x = y from h]) hout (by rw [image_id]; exact fun x hx => hx.1.1)
  rw [show extendById id (g 1) = g 1 from funext (extendById_apply injective_id (g 1))] at hiso
  refine ⟨g 1, hiso, fun x => by simp [g], fun x hx => ?_, fun x hxH hbx => ?_⟩
  · ext i; fin_cases i <;> simp [g, μ, hχ0 _ (.inl hx)]
  rcases le_total (x 0 ^ 2 + x 1 ^ 2) R with hxR | hxR
  · have hψ : ψ (x 2) = 1 := by
      obtain ⟨h1, h2⟩ := abs_le.1 hxH
      simp only [ψ]
      rw [Real.smoothTransition.one_of_one_le (by linarith [le_abs_self H]),
        Real.smoothTransition.one_of_one_le (by linarith [le_abs_self H]), one_mul]
    have hm : μ 1 x = K := by
      simp [μ, φ, σ, hψ, hχ1 _ hbx hxR, Real.smoothTransition.one]
    rw [show g 1 x 0 ^ 2 + g 1 x 1 ^ 2 = K ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by simp [g, hm]; ring]
    nlinarith [le_max_left R 1]
  · refine hxR.trans ?_
    rw [show g 1 x 0 ^ 2 + g 1 x 1 ^ 2 = μ 1 x ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by simp [g]; ring]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (hμ1 1 x))

end Canon
