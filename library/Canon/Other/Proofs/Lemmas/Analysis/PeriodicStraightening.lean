import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Analysis.PointMoves
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Straightening graphs on a strip of an annulus

Motions of the plane that commute with the unit translation along the first axis are motions of an
annulus. Finitely many graphs over the second axis, disjoint modulo this translation, are carried
near the first axis to straight lines at given positions in the same cyclic order.

## Main results

* `Canon.exists_periodic_interpolation`: a periodic increasing change of the line through given
  points.
* `Canon.exists_periodic_straightening`: the straightening.
* `Canon.exists_height_motion`: a change of the second coordinate as a motion.
-/

noncomputable section

open Set Function Filter Real
open scoped Real
open scoped Topology ContDiff

namespace Canon

/-- A map of the plane that keeps the horizontal lines as a family is an injective immersion if
it increases along them and moves them increasingly. -/
theorem injective_skew {a : ℝ × ℝ → ℝ} {c : ℝ → ℝ} (ha : Differentiable ℝ a)
    (hc : Differentiable ℝ c) (ha' : ∀ q, 0 < fderiv ℝ a q (1, 0)) (hc' : ∀ y, 0 < deriv c y) :
    Injective (fun q : ℝ × ℝ => (a q, c q.2)) ∧
      ∀ q, Injective (fderiv ℝ (fun q : ℝ × ℝ => (a q, c q.2)) q) := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have e : p.2 = q.2 := (strictMono_of_deriv_pos hc').injective h2
    have hm : StrictMono fun x => a (x, p.2) := by
      refine strictMono_of_hasDerivAt_pos (f' := fun x => fderiv ℝ a (x, p.2) (1, 0))
        (fun x => ?_) fun x => ha' _
      exact (ha _).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x _))
    refine Prod.ext (hm.injective ?_) e
    show a (p.1, p.2) = a (q.1, p.2)
    rwa [show (q.1, p.2) = q from Prod.ext rfl e]
  · have hd := (ha q).hasFDerivAt.prodMk ((hc q.2).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_snd)
    rw [(show HasFDerivAt (fun q : ℝ × ℝ => (a q, c q.2)) _ q from hd).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv
    change v.2 * deriv c q.2 = 0 at h2
    rw [mul_eq_zero] at h2
    have hv2 : v.2 = 0 := h2.resolve_right (hc' q.2).ne'
    have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp [hv2]
    change fderiv ℝ a q v = 0 at h1
    rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at h1
    rw [hv', h1.resolve_right (ha' q).ne', zero_smul]

/-- Finitely many points of a period move to others in the same order by a smooth increasing map
of the line that commutes with the unit translation. -/
theorem exists_periodic_interpolation {n : ℕ} {c x : Fin n → ℝ} (hc : StrictMono c)
    (hx : StrictMono x) (hc1 : ∀ i j, c j < c i + 1) (hx1 : ∀ i j, x j < x i + 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, φ (t + 1) = φ t + 1) ∧
      ∀ j, φ (c j) = x j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨id, contDiff_id, fun t => by simp, fun t => rfl, fun j => j.elim0⟩
  let j₀ : Fin n := ⟨0, hn⟩
  let j₁ : Fin n := ⟨n - 1, by omega⟩
  have h0 : ∀ j, j₀ ≤ j ∧ j ≤ j₁ := fun j =>
    ⟨Fin.le_def.2 (Nat.zero_le _), Fin.le_def.2 (by show (j : ℕ) ≤ n - 1; omega)⟩
  set p := (c j₁ - 1 + c j₀) / 2 with hp
  set r := p - (x j₁ - 1 + x j₀) / 2 with hr
  set η := min (c j₀ + 1 - c j₁) (x j₀ + 1 - x j₁) / 4 with hη
  have hη0 : 0 < η := by
    have := hc1 j₀ j₁
    have := hx1 j₀ j₁
    have : 0 < min (c j₀ + 1 - c j₁) (x j₀ + 1 - x j₁) := lt_min (by linarith) (by linarith)
    positivity
  have hη1 := min_le_left (c j₀ + 1 - c j₁) (x j₀ + 1 - x j₁)
  have hη2 := min_le_right (c j₀ + 1 - c j₁) (x j₀ + 1 - x j₁)
  have hcI : ∀ j, c j ∈ Ioo (p + η) (p + 1 - η) := fun j => by
    constructor <;> linarith [hc.monotone (h0 j).1, hc.monotone (h0 j).2]
  have hxI : ∀ j, x j + r ∈ Ioo (p + η) (p + 1 - η) := fun j => by
    constructor <;> linarith [hx.monotone (h0 j).1, hx.monotone (h0 j).2]
  have hcard : ∀ {f : Fin n → ℝ}, StrictMono f → (Finset.univ.image f).card = n := fun hf => by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hxr : StrictMono fun j => x j + r := hx.add_const r
  obtain ⟨ψ, hψ, hψd, hψfix, himg⟩ := exists_move_finset n (hcard hc) (hcard hxr)
    (p := p + η) (q := p + 1 - η) (by simpa using hcI) (by simpa using hxI)
  have hψc : ψ ∘ c = fun j => x j + r := by
    refine ((strictMono_of_deriv_pos hψd).comp hc).range_inj hxr |>.1 ?_
    have h := congrArg (fun s : Finset ℝ => (s : Set ℝ)) himg
    simpa [range_comp] using h
  -- the displacement over the period, continued periodically
  let D : ℝ → ℝ := fun t => ψ (t + p) - (t + p)
  have hD : ContDiff ℝ ∞ D :=
    (hψ.comp (contDiff_id.add contDiff_const)).sub (contDiff_id.add contDiff_const)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), D (t + 1) = D t := by
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ψ (t + p) = t + p ∧ ψ (t + 1 + p) = t + 1 + p := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hη0) hη0] with t ht
      exact ⟨hψfix _ fun h => by linarith [h.1, ht.2], hψfix _ fun h => by linarith [h.2, ht.1]⟩
    filter_upwards [hnear] with t ht
    simp only [D, ht.1, ht.2, sub_self]
  set Dp := periodicContinuation one_pos D with hDp
  have hDps : ContDiff ℝ ∞ Dp := contDiff_periodicContinuation one_pos hD hev
  have hDper := periodicContinuation_periodic one_pos D
  refine ⟨fun t => t + Dp (t - p) - r, (contDiff_id.add (hDps.comp
    (contDiff_id.sub contDiff_const))).sub contDiff_const, fun t => ?_, fun t => ?_, fun j => ?_⟩
  · set k := toIcoDiv one_pos 0 (t - p)
    have hmem : t - p - k • (1 : ℝ) ∈ Ico (0 : ℝ) 1 := by
      have e := toIcoMod_mem_Ico one_pos 0 (t - p)
      rw [zero_add] at e
      rwa [← self_sub_toIcoDiv_zsmul one_pos 0 (t - p)] at e
    have he : (fun t => t + Dp (t - p) - r) =ᶠ[𝓝 t] fun u =>
        ψ (u - k • (1 : ℝ)) + k • (1 : ℝ) - r := by
      have hc' : Tendsto (fun u => u - p - k • (1 : ℝ)) (𝓝 t) (𝓝 (t - p - k • (1 : ℝ))) :=
        ((continuous_id.sub continuous_const).sub continuous_const).tendsto t
      filter_upwards [hc'.eventually (periodicContinuation_eventuallyEq one_pos hev hmem)] with u hu
      have e : Dp (u - p) = Dp (u - p - k • (1 : ℝ)) := ((hDper.zsmul k).sub_eq _).symm
      rw [e, hDp, hu]
      simp only [D]
      rw [show u - p - k • (1 : ℝ) + p = u - k • (1 : ℝ) by ring]
      ring
    rw [he.deriv_eq, deriv_sub_const, deriv_add_const, deriv_comp_sub_const]
    exact hψd _
  · show t + 1 + Dp (t + 1 - p) - r = t + Dp (t - p) - r + 1
    rw [show t + 1 - p = t - p + 1 by ring, show Dp (t - p + 1) = Dp (t - p) from hDper _]
    ring
  · have hcj := hcI j
    show c j + Dp (c j - p) - r = x j
    rw [hDp, periodicContinuation_eq one_pos D ⟨by linarith [hcj.1], by linarith [hcj.2]⟩]
    simp only [D, sub_add_cancel]
    have := congrFun hψc j
    simp only [comp_apply] at this
    linarith

/-- A periodic bump, one near the integers. -/
def periodicBump (C d : ℝ) (y : ℝ) : ℝ := smoothTransition ((cos (2 * π * y) - C) / d)

lemma contDiff_periodicBump (C d : ℝ) : ContDiff ℝ ∞ (periodicBump C d) :=
  smoothTransition.contDiff.comp
    (((contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const d)

lemma periodicBump_add_one (C d y : ℝ) : periodicBump C d (y + 1) = periodicBump C d y := by
  unfold periodicBump
  rw [mul_add, mul_one, cos_add_two_pi]

/-- **Straightening.** Graphs over the second axis through points of one period are carried near
the axis to vertical lines at given positions of one period in the same order. -/
theorem exists_periodic_straightening {n : ℕ} {f : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hf0 : StrictMono fun j => f j 0)
    (hf1 : ∀ i j, f j 0 < f i 0 + 1) (hx : StrictMono x) (hx1 : ∀ i j, x j < x i + 1)
    {a : ℝ} (ha : 0 < a) :
    ∃ g : ℝ → ℝ × ℝ → ℝ × ℝ, ∃ ε : ℝ, 0 < ε ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) ∧
      (∀ s t y, g s (t + 1, y) = g s (t, y) + (1, 0)) ∧ (∀ s, Injective (g s)) ∧
      (∀ s q, Injective (fderiv ℝ (g s) q)) ∧ (∀ q, g 0 q = q) ∧
      (∀ s q, (g s q).2 = q.2) ∧ (∀ s q, a < |q.2| → g s q = q) ∧
      ∀ j y, |y| ≤ ε → g 1 (f j y, y) = (x j, y) := by
  obtain ⟨φ, hφ, hφd, hφper, hφx⟩ := exists_periodic_interpolation hf0 hx hf1 hx1
  -- the bumps round the positions
  obtain ⟨C, hC1, hC⟩ : ∃ C < (1 : ℝ), ∀ i j, i ≠ j → cos (2 * π * (x j - x i)) < C := by
    have hlt : ∀ i j, i ≠ j → cos (2 * π * (x j - x i)) < 1 := fun i j hij =>
      lt_of_le_of_ne (cos_le_one _) fun h => by
        obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 h
        have hm' : x j - x i = m := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
        have h1 : -1 < (m : ℝ) := by linarith [hx1 j i]
        have h2 : (m : ℝ) < 1 := by linarith [hx1 i j]
        have h1' : -1 < m := by exact_mod_cast h1
        have h2' : m < 1 := by exact_mod_cast h2
        obtain rfl : m = 0 := by omega
        exact hij (hx.injective (by rw [Int.cast_zero] at hm'; linarith))
    have := (Eventually.and (eventually_mem_nhdsWithin (α := ℝ) (a := 1) (s := Iio 1))
      ((Finset.univ : Finset (Fin n × Fin n)).eventually_all.2 fun p _ => show ∀ᶠ C in 𝓝[<] (1 : ℝ),
        p.1 ≠ p.2 → cos (2 * π * (x p.2 - x p.1)) < C from by
        by_cases h : p.1 = p.2
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (hlt _ _ h))).mono
            fun _ h' _ => h')).exists
    obtain ⟨C, hC1, hC⟩ := this
    exact ⟨C, hC1, fun i j h => hC (i, j) (Finset.mem_univ _) h⟩
  set χ := periodicBump C ((1 - C) / 2) with hχ
  have hχs : ContDiff ℝ ∞ χ := contDiff_periodicBump _ _
  let T : ℝ × ℝ → ℝ := fun q => φ q.1 + ∑ j, χ (φ q.1 - x j) * (x j - φ (f j q.2))
  have hT : ContDiff ℝ ∞ T := (hφ.comp contDiff_fst).add (ContDiff.sum fun j _ =>
    (hχs.comp ((hφ.comp contDiff_fst).sub contDiff_const)).mul
      (contDiff_const.sub (hφ.comp ((hf j).comp contDiff_snd))))
  have hTper : ∀ t y, T (t + 1, y) = T (t, y) + 1 := fun t y => by
    simp only [T, hφper]
    rw [add_right_comm]
    refine congrArg (fun u => φ t + u + 1) (Finset.sum_congr rfl fun j _ => ?_)
    rw [add_sub_right_comm, hχ, periodicBump_add_one]
  -- the slope along the axis is positive near it
  let G : ℝ × ℝ → ℝ := fun q => fderiv ℝ T q (1, 0)
  have hGc : Continuous G := (hT.continuous_fderiv (by simp)).clm_apply continuous_const
  have hG0 : ∀ t, 0 < G (t, 0) := fun t => by
    have h1 : HasDerivAt (fun u => T (u, 0)) (G (t, 0)) t :=
      ((hT.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t _))
    have h2 : (fun u => T (u, 0)) = φ := funext fun u => by simp [T, hφx]
    rw [h2] at h1
    rw [← h1.deriv]
    exact hφd t
  obtain ⟨η, hη, hηG⟩ : ∃ η > 0, ∀ t y, |y| ≤ η → 0 < G (t, y) := by
    obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_singleton (x := (0 : ℝ))) (isOpen_lt continuous_const hGc)
      (fun ⟨q, y⟩ hq => by obtain ⟨-, rfl⟩ : q ∈ Icc (0 : ℝ) 1 ∧ y = 0 := hq; exact hG0 q)
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
    refine ⟨η / 2, by linarith, fun t y hy => ?_⟩
    have hper : G (t, y) = G (Int.fract t, y) := by
      have hs : ∀ m : ℤ, ∀ u : ℝ, T (u + m, y) = T (u, y) + m := fun m u => by
        induction m with
        | zero => simp
        | succ k ih => push_cast; rw [← add_assoc, hTper]; push_cast at ih; rw [ih]; ring
        | pred k ih =>
          have h := hTper (u + ((-(k : ℤ) - 1 : ℤ) : ℝ)) y
          push_cast at h ih ⊢
          rw [show u + (-(k : ℝ) - 1) + 1 = u + -(k : ℝ) by ring, ih] at h
          linarith
      have hd : ∀ u, HasDerivAt (fun v => T (v, y)) (G (u, y)) u := fun u =>
        ((hT.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id' u).prodMk (hasDerivAt_const u _))
      have h1 := (hd (Int.fract t + ⌊t⌋)).comp_add_const (Int.fract t) (⌊t⌋ : ℝ)
      rw [show (fun v => T (v + ⌊t⌋, y)) = fun v => T (v, y) + ⌊t⌋ from funext (hs _)] at h1
      have h2 := (hd (Int.fract t)).add_const (⌊t⌋ : ℝ)
      rw [Int.fract_add_floor] at h1
      exact h1.unique h2
    rw [hper]
    exact huv (a := (Int.fract t, y)) ⟨hu ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      hball (by rw [mem_ball_zero_iff, norm_eq_abs]; linarith)⟩
  -- the motion
  set a' := min a η with ha'
  have ha'0 : 0 < a' := lt_min ha hη
  let ρ : ContDiffBump (0 : ℝ) := ⟨a' / 2, a', by linarith, by linarith⟩
  let A : ℝ → ℝ × ℝ → ℝ := fun s q => q.1 + smoothTransition s * ρ q.2 * (T q - q.1)
  have hA : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => A p.1 p.2 :=
    (contDiff_fst.comp contDiff_snd).add (((smoothTransition.contDiff.comp contDiff_fst).mul
      (ρ.contDiff.comp (contDiff_snd.comp contDiff_snd))).mul
        ((hT.comp contDiff_snd).sub (contDiff_fst.comp contDiff_snd)))
  have hAs : ∀ s, Differentiable ℝ (A s) := fun s =>
    (hA.comp (contDiff_prodMk_right s)).differentiable (by simp)
  have hAd : ∀ s q, 0 < fderiv ℝ (A s) q (1, 0) := fun s q => by
    have hline : HasDerivAt (fun u : ℝ => (u, q.2)) ((1, 0) : ℝ × ℝ) q.1 :=
      (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    have h1 : HasDerivAt (fun u => A s (u, q.2)) (fderiv ℝ (A s) q (1, 0)) q.1 :=
      HasFDerivAt.comp_hasDerivAt (l := A s) (f := fun u : ℝ => (u, q.2)) q.1
        ((hAs s) q).hasFDerivAt hline
    have hTd : HasDerivAt (fun u => T (u, q.2)) (G q) q.1 :=
      HasFDerivAt.comp_hasDerivAt (l := T) (f := fun u : ℝ => (u, q.2)) q.1
        ((hT.differentiable (by simp)) q).hasFDerivAt hline
    have h2 : HasDerivAt (fun u => A s (u, q.2))
        (1 + smoothTransition s * ρ q.2 * (G q - 1)) q.1 :=
      (hasDerivAt_id' q.1).fun_add
        ((hTd.fun_sub (hasDerivAt_id' q.1)).const_mul (smoothTransition s * ρ q.2))
    rw [h1.unique h2]
    have hl0 : 0 ≤ smoothTransition s * ρ q.2 := mul_nonneg (smoothTransition.nonneg s) ρ.nonneg
    have hl1 : smoothTransition s * ρ q.2 ≤ 1 :=
      mul_le_one₀ (smoothTransition.le_one s) ρ.nonneg ρ.le_one
    by_cases hq : |q.2| ≤ η
    · have := hηG q.1 q.2 hq
      rcases hl1.lt_or_eq with h | h
      · nlinarith
      · rw [h]; linarith
    · rw [ρ.zero_of_le_dist (by
        rw [dist_zero_right, norm_eq_abs]; linarith [min_le_right a η, not_le.1 hq])]
      norm_num
  -- the graphs end on the lines
  have hend : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ j, T (f j y, y) = x j := by
    refine eventually_all.2 fun j => ?_
    have hcont : ∀ i, Tendsto (fun y => cos (2 * π * (φ (f j y) - x i))) (𝓝 0)
        (𝓝 (cos (2 * π * (x j - x i)))) := fun i => by
      have h : Continuous fun y => cos (2 * π * (φ (f j y) - x i)) :=
        continuous_cos.comp (continuous_const.mul
          ((hφ.continuous.comp (hf j).continuous).sub continuous_const))
      have h0 := h.tendsto 0
      simpa only [hφx] using h0
    have hjj : ∀ᶠ y in 𝓝 (0 : ℝ), (1 + C) / 2 < cos (2 * π * (φ (f j y) - x j)) :=
      (hcont j).eventually_const_lt (by rw [sub_self, mul_zero, cos_zero]; linarith)
    have hij : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ i, i ≠ j → cos (2 * π * (φ (f j y) - x i)) < C := by
      refine eventually_all.2 fun i => ?_
      by_cases h : i = j
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact ((hcont i).eventually_lt_const (hC i j h)).mono fun _ h' _ => h'
    filter_upwards [hjj, hij] with y h1 h2
    show φ (f j y) + ∑ i, χ (φ (f j y) - x i) * (x i - φ (f i y)) = x j
    rw [Finset.sum_eq_single j (fun i _ hi => by
        rw [hχ, periodicBump, smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [h2 i hi]) (by linarith)), zero_mul])
      (fun h => absurd (Finset.mem_univ j) h),
      hχ, periodicBump, smoothTransition.one_of_one_le
        ((one_le_div (by linarith)).2 (by linarith)), one_mul, add_sub_cancel]
  obtain ⟨ε, hε, hεend⟩ := Metric.eventually_nhds_iff.1 hend
  refine ⟨fun s q => (A s q, q.2), min (ε / 2) (a' / 2), by positivity,
    hA.prodMk (contDiff_snd.comp contDiff_snd), fun s t y => ?_,
    fun s => (injective_skew (hAs s) differentiable_id (hAd s) (fun y => by simp)).1,
    fun s => (injective_skew (hAs s) differentiable_id (hAd s) (fun y => by simp)).2,
    fun q => by simp [A, smoothTransition.zero_of_nonpos le_rfl], fun _ _ => rfl, fun s q hq => ?_, fun j y hy => ?_⟩
  · simp only [A, hTper, Prod.mk_add_mk, add_zero]
    exact Prod.ext (by ring) rfl
  · simp only [A]
    rw [ρ.zero_of_le_dist (by
      rw [dist_zero_right, norm_eq_abs]; linarith [min_le_left a η])]
    simp
  · simp only [A]
    rw [smoothTransition.one, ρ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_eq_abs]
      exact hy.trans (min_le_right _ _)),
      hεend (by rw [dist_zero_right, norm_eq_abs]; linarith [min_le_left (ε / 2) (a' / 2)]) j]
    simp

/-- An increasing change of the second coordinate is the end of a motion of the plane along it
that commutes with the unit translation of the first. -/
theorem exists_height_motion {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ t, 0 < deriv ψ t)
    {a : ℝ} (hfix : ∀ t, a < |t| → ψ t = t) :
    ∃ g : ℝ → ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) ∧
      (∀ s t y, g s (t + 1, y) = g s (t, y) + (1, 0)) ∧ (∀ s, Injective (g s)) ∧
      (∀ s q, Injective (fderiv ℝ (g s) q)) ∧ (∀ q, g 0 q = q) ∧
      (∀ s q, a < |q.2| → g s q = q) ∧ ∀ q, g 1 q = (q.1, ψ q.2) := by
  let c : ℝ → ℝ → ℝ := fun s t => t + smoothTransition s * (ψ t - t)
  have hc : ∀ s, ContDiff ℝ ∞ (c s) := fun s =>
    contDiff_id.add (contDiff_const.mul (hψ.sub contDiff_id))
  have h := fun s => injective_skew (a := Prod.fst) (c := c s) differentiable_fst
    ((hc s).differentiable (by simp)) (fun q => by rw [fderiv_fst]; exact one_pos)
    (strictMono_squeeze_family hψ hd s).2
  refine ⟨fun s q => (q.1, c s q.2), (contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).add ((smoothTransition.contDiff.comp contDiff_fst).mul
      ((hψ.comp (contDiff_snd.comp contDiff_snd)).sub (contDiff_snd.comp contDiff_snd)))),
    fun s t y => by simp, fun s => (h s).1, fun s => (h s).2,
    fun q => by simp [c, smoothTransition.zero_of_nonpos le_rfl],
    fun s q hq => by simp [c, hfix _ hq], fun q => by simp [c]⟩

end Canon

end
