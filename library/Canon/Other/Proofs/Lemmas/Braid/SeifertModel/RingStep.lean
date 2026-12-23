import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.Finger

/-!
# A ring round one strand of a closed pure braid

A meridian of one component of a closure of a product of squared bands is a new component of the
closure of the product with the square of one more band put in, from the position of the component
to a new position after it. In the polar graphs the new strand is a flat circle through whose disc
the other strand makes a finger, and meridians of one component are carried to one another.

## Main results

* `Canon.BraidGroup.IsClosureOn.exists_ring`.
-/

noncomputable section

open Function Set Metric Complex Canon.BraidGroup Canon.BraidSchedule
open scoped Real ContDiff

namespace Canon

namespace BraidSchedule

variable {m : ℕ} {x : Fin m → ℝ × ℝ} {t : Fin m} {R : ℝ}

/-- The plane at the height `h`. -/
private def levelPoint (h : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[w.re, w.im, h]

private lemma levelPoint_injective (h : ℝ) : Injective (levelPoint h) := fun v w e =>
  Complex.ext (by simpa [levelPoint] using congrArg (· 0) e)
    (by simpa [levelPoint] using congrArg (· 1) e)

private lemma contDiff_levelPoint (h : ℝ) : ContDiff ℝ ∞ (levelPoint h) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · show ContDiff ℝ ∞ fun v : ℂ => v.re
    exact reCLM.contDiff
  · show ContDiff ℝ ∞ fun v : ℂ => v.im
    exact imCLM.contDiff
  · simpa [levelPoint] using contDiff_const

private lemma spaceCurve_eq {G : BraidedGraphs m} (i : Fin m) (s : ℝ) :
    G.spaceCurve i s = levelPoint (G.height i s) ((G.radius i s : ℂ) * rimPoint s) := by
  rw [rimPoint_eq]
  simp only [BraidedGraphs.spaceCurve, levelPoint, polarPoint, mul_re, mul_im, ofReal_re,
    ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]

/-- The flat disc inside the ring with its centre moved to `c`. -/
private def flatDisc (R : ℝ) (c : ℂ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  levelPoint (-1) (R * z + c * (1 - ‖z‖ ^ 2 : ℝ))

private lemma flatDisc_spec {R : ℝ} {c : ℂ} (hR : 0 < R) (hc : ‖c‖ = R / 3) :
    ContDiff ℝ ∞ (flatDisc R c) ∧ InjOn (flatDisc R c) (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ (flatDisc R c) z)) ∧
      (∀ z v, fderiv ℝ (flatDisc R c) z v 2 = 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ∃ w, flatDisc R c z = levelPoint (-1) w ∧ ‖w‖ ≤ R := by
  have hg : ContDiff ℝ ∞ fun z : ℂ => (R : ℂ) * z + c * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul
      (ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))))
  have hs : ContDiff ℝ ∞ (flatDisc R c) := (contDiff_levelPoint _).comp hg
  refine ⟨hs, fun z hz z' hz' e => ?_, fun z hz v v' e => ?_, fun z v => ?_, fun z hz => ?_⟩
  · rw [mem_closedBall_zero_iff] at hz hz'
    have h1 := levelPoint_injective _ e
    have h2 : (R : ℂ) * (z - z') = c * ((‖z‖ ^ 2 - ‖z'‖ ^ 2 : ℝ) : ℂ) := by
      push_cast at h1 ⊢; linear_combination h1
    have h3 := congrArg norm h2
    simp only [norm_mul, norm_real, Real.norm_eq_abs, hc, abs_of_pos hR] at h3
    have h4 : |‖z‖ ^ 2 - ‖z'‖ ^ 2| ≤ 2 * ‖z - z'‖ := by
      rw [sq_sub_sq, abs_mul]
      refine mul_le_mul ?_ (abs_norm_sub_norm_le z z') (abs_nonneg _) zero_le_two
      rw [abs_of_nonneg (by positivity)]
      linarith
    by_contra hne
    nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne)]
  · rw [mem_closedBall_zero_iff] at hz
    have hd : HasFDerivAt (fun z : ℂ => (R : ℂ) * z + c * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) _ z :=
      ((hasFDerivAt_id z).const_mul (R : ℂ)).add
        ((ofRealCLM.hasFDerivAt.comp z
          ((hasFDerivAt_id z).norm_sq.const_sub (1 : ℝ))).const_mul c)
    have hE := ((contDiff_levelPoint (-1)).differentiable (by simp) _).hasFDerivAt.comp z hd
    have hp : ∀ (w : ℂ) (i : Fin 2) (u : ℂ), fderiv ℝ (levelPoint (-1)) w u (i.castSucc) =
        ![u.re, u.im] i := fun w i u => by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).hasFDerivAt.comp w
        ((contDiff_levelPoint (-1)).differentiable (by simp) w).hasFDerivAt)
      fin_cases i
      · exact DFunLike.congr_fun (h1.unique (reCLM.hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q => by simp [levelPoint]))) u
      · exact DFunLike.congr_fun (h1.unique (imCLM.hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q => by simp [levelPoint]))) u
    rw [show flatDisc R c = levelPoint (-1) ∘ _ from rfl, hE.fderiv] at e
    simp only [ContinuousLinearMap.comp_apply] at e
    have e0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y (0 : Fin 2).castSucc) e
    have e1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y (1 : Fin 2).castSucc) e
    simp only [hp, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have h1 := Complex.ext e0 e1
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, _root_.neg_apply,
      ofRealCLM_apply, innerSL_apply_apply, id, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h1
    push_cast at h1
    have h2 : (R : ℂ) * (v - v') = c * ((2 * @inner ℝ ℂ _ z (v - v') : ℝ) : ℂ) := by
      rw [inner_sub_right]; push_cast; linear_combination h1
    have h3 := congrArg norm h2
    simp only [norm_mul, norm_real, Real.norm_eq_abs, hc, abs_of_pos hR, abs_two] at h3
    by_contra hne
    have h4 := abs_real_inner_le_norm z (v - v')
    have hpos := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith [mul_le_mul_of_nonneg_right hz hpos.le]
  · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp z
      (hs.differentiable (by simp) z).hasFDerivAt
    have h2 : HasFDerivAt (fun _ : ℂ => (-1 : ℝ))
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ (flatDisc R c) z)) z :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
        simp [flatDisc, levelPoint])
    exact DFunLike.congr_fun (h2.unique (hasFDerivAt_const _ _)) v
  · rw [mem_closedBall_zero_iff] at hz
    refine ⟨_, rfl, (norm_add_le _ _).trans ?_⟩
    simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hR, hc]
    rw [abs_of_nonneg (by nlinarith [norm_nonneg z])]
    nlinarith [norm_nonneg z, mul_nonneg (mul_nonneg hR.le (sub_nonneg.2 hz))
      (show 0 ≤ 2 - ‖z‖ by linarith)]

/-- In graphs whose strands keep off the disc of radius `R` at height minus one, but for one that
rises through it at a third of the radius, that disc is a meridian disc of this one. -/
private lemma exists_flatDisc {G : BraidedGraphs m} (hR : 0 < R) (hz : ∀ i, (x i).2 = 0)
    (hoff : ∀ s i, OffDisc x t R (Int.fract s) i (G.radius i s, G.height i s))
    (hrise : ∀ u ∈ Icc (3 / 8 : ℝ) (5 / 8),
      G.radius t u = R / 3 ∧ G.height t u = -2 + 3 * Real.smoothTransition (16 * u - 7)) :
    ∃ η, G.link.IsMeridianDisc t η ∧
      η '' sphere 0 1 = range fun s => levelPoint (-1) ((R : ℂ) * rimPoint s) := by
  -- the time of the crossing
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Ioo zero_le_one
    Real.smoothTransition.continuous.continuousOn
    (show (1 / 3 : ℝ) ∈ Ioo (Real.smoothTransition 0) (Real.smoothTransition 1) by
      rw [Real.smoothTransition.zero, Real.smoothTransition.one]; norm_num)
  set u₀ : ℝ := (v + 7) / 16 with hu₀
  have hu : u₀ ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
    constructor <;> rw [hu₀] <;> linarith [hv.1, hv.2]
  obtain ⟨hr0, hh0⟩ := hrise u₀ (Ioo_subset_Icc_self hu)
  rw [show 16 * u₀ - 7 = v by rw [hu₀]; ring, hv'] at hh0
  norm_num at hh0
  set c : ℂ := (R / 3 : ℝ) * rimPoint u₀
  have hc : ‖c‖ = R / 3 := by
    simp [c, norm_rimPoint, hR.le]
  obtain ⟨hs, hinj, himm, hflat, hnorm⟩ := flatDisc_spec hR hc
  have h0 : flatDisc R c 0 = G.spaceCurve t u₀ := by
    rw [spaceCurve_eq, hr0, hh0]
    simp [flatDisc, c]
  refine ⟨flatDisc R c, ⟨hs, himm, hinj, ⟨u₀, h0, fun z e => ?_⟩, fun z hz' hz0 hm => ?_⟩, ?_⟩
  · have hder : HasDerivAt (fun u => G.height t u) (48 * deriv Real.smoothTransition v) u₀ := by
      have h1 : HasDerivAt (fun u : ℝ => 16 * u - 7) 16 u₀ := by
        simpa using ((hasDerivAt_id u₀).const_mul (16 : ℝ)).sub_const 7
      have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition v)
          (16 * u₀ - 7) := by
        rw [show 16 * u₀ - 7 = v by rw [hu₀]; ring]
        exact (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) v).hasDerivAt
      have h3 := ((h2.comp u₀ h1).const_mul (3 : ℝ)).const_add (-2)
      refine (h3.congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u hu'
      exact (hrise u (Ioo_subset_Icc_self hu')).2
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt u₀
      ((G.contDiff_spaceCurve t).differentiable (by simp) u₀).hasDerivAt
    have h4 : deriv (G.spaceCurve t) u₀ 2 = 48 * deriv Real.smoothTransition v :=
      hL.unique (hder.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
        simp [BraidedGraphs.spaceCurve]))
    have h5 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) e
    simp only [hflat] at h5
    have h6 : deriv (G.link.curve t) u₀ 2 = 48 * deriv Real.smoothTransition v := h4
    linarith [deriv_smoothTransition_pos hv.1 hv.2]
  · obtain ⟨i, s, hs'⟩ := mem_iUnion.1 hm
    change Fin m at i
    obtain ⟨w, hw, hwR⟩ := hnorm z hz'
    have hs'' : G.spaceCurve i s = flatDisc R c z := hs'
    rw [hw, spaceCurve_eq] at hs''
    have hh : G.height i s = -1 := by simpa [levelPoint] using congrArg (· 2) hs''
    rw [hh] at hs''
    have hrw := levelPoint_injective _ hs''
    have hrR : G.radius i s ≤ R := by
      rw [← hrw] at hwR
      simpa [norm_rimPoint, abs_of_pos (G.radius_pos i s)] using hwR
    obtain ⟨rfl, hr, hsI⟩ := hoff s i (hz i) hh hrR
    simp only at hr
    obtain ⟨hr', hh'⟩ := hrise _ hsI
    rw [show G.height i (Int.fract s) = G.height i s from by
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, G.height_add_int], hh] at hh'
    have hst : Real.smoothTransition (16 * Int.fract s - 7) = Real.smoothTransition v := by
      rw [hv']; linarith
    have hfr : Int.fract s = u₀ := by
      have hmem : 16 * Int.fract s - 7 ∈ Icc (0 : ℝ) 1 := by
        constructor
        · by_contra hlt
          rw [Real.smoothTransition.zero_of_nonpos (not_le.1 hlt).le, hv'] at hst
          norm_num at hst
        · by_contra hlt
          rw [Real.smoothTransition.one_of_one_le (not_le.1 hlt).le, hv'] at hst
          norm_num at hst
      have := smoothTransition_strictMonoOn.injOn hmem (Ioo_subset_Icc_self hv) hst
      rw [hu₀]; linarith
    refine hz0 (hinj hz' (by simp) ?_)
    rw [h0, spaceCurve_eq, hr0, hh0, hw, ← hrw, hr, ← hfr,
      show rimPoint (Int.fract s) = rimPoint s by
        have := periodic_rimPoint.sub_int_mul_eq ⌊s⌋ (x := s)
        rwa [mul_one] at this]
  · rw [← range_rimPoint, ← range_comp]
    refine congrArg range (funext fun s => ?_)
    simp [flatDisc, norm_rimPoint]

end BraidSchedule

namespace BraidGroup

/-- A meridian of the component at `p` of a closure of bands is a new component at the position
`k` after `p` of the closure of the bands with the square of the band from `p` to `k` put in. -/
theorem IsClosureOn.exists_ring {n : ℕ} {k : Fin (n + 1)} {p : Fin n} (hpk : (p : ℕ) < k)
    {pre post : List (Fin n × Fin n × Bool)} (hpre : ∀ d ∈ pre, d.1 < d.2.1)
    (hpost : ∀ d ∈ post, d.1 < d.2.1) {S : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
    (h : (bandsProd (pre ++ post)).IsClosureOn S) {M : Link} (e : Fin n ≃ Fin M.numComponents)
    (hM : ∀ q, range (M.curve (e q)) = S q) {η : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hη : M.IsMeridianDisc (e p) η) :
    (bandsProd (pre.map (renameBand k.succAbove)) * natBand (n + 1) p k ^ 2 *
      bandsProd (post.map (renameBand k.succAbove))).IsClosureOn
        (k.insertNth (η '' sphere 0 1) S) := by
  classical
  set x : Fin (n + 1) → ℝ × ℝ := fun q => ((4⁻¹ : ℝ) ^ (q : ℕ), if q = k then -1 else 0) with hxdef
  set x' := x ∘ k.succAbove with hx'def
  set R := (x k).1
  have hsp : Spaced x := ⟨fun i => by simp [hxdef], fun i j hij => by
    obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = i + 1 + d := ⟨(j : ℕ) - (i + 1), by omega⟩
    simp only [hxdef, hd, pow_add, pow_one]
    have h1 : ((4⁻¹ : ℝ)) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) < 4⁻¹ ^ (i : ℕ) := by positivity
    nlinarith⟩
  have hlev : IsLevel x := ⟨hsp, fun i => by simp only [hxdef]; split_ifs <;> simp⟩
  have hsp' : Spaced x' := ⟨fun i => hsp.pos _, fun i j hij =>
    hsp.mul_le _ _ (Fin.strictMono_succAbove k hij)⟩
  have hz' : ∀ i, (x' i).2 = 0 := fun i => by simp [hx'def, hxdef, Fin.succAbove_ne]
  have hR : 0 < R := hsp.pos k
  have hcast : k.succAbove p = p.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by
    simpa [Fin.lt_def] using hpk)
  set t := k.succAbove p
  have htk : (t : ℕ) < k := by rw [hcast]; simpa using hpk
  have ht0 : (x t).2 = 0 := hz' p
  have hren : ∀ {bs : List (Fin n × Fin n × Bool)}, (∀ d ∈ bs, d.1 < d.2.1) →
      ∀ d ∈ bs.map (renameBand k.succAbove),
        d.1 < d.2.1 ∧ (x d.1).2 = 0 ∧ (x d.2.1).2 = 0 := fun hbs d hd => by
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
    exact ⟨Fin.strictMono_succAbove k (hbs d hd'), hz' _, hz' _⟩
  -- with the ring
  obtain ⟨w, hw, hwlt, -, hwprod⟩ := exists_isStretch_fingerMoves (R := R) hlev ht0 htk
    (Nat.le_succ (k : ℕ)) k.isLt (hsp.inGap_two_mul t k)
    (hsp.inGap_div t k (by norm_num) (by norm_num))
    (fun j h1 h2 => by
      obtain rfl : j = k := Fin.ext (by omega)
      simp [hxdef]) (hren hpre) (hren hpost)
  -- without the ring
  have hgap : ∀ {ρ : ℝ}, R / 4 < ρ → ρ < 4 * R → InGap x' p ρ k := fun {ρ} h1 h2 =>
    hsp'.inGap p (by linarith) (fun j _ hj => by
      have := hsp.mul_le (k.succAbove j) k (by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hj)]
        simpa [Fin.lt_def] using hj)
      show ρ < (x _).1
      linarith) fun j _ hj => by
      have := hsp.mul_le k (k.succAbove j) (by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using hj)]
        simp [Fin.lt_def]; omega)
      show (x _).1 < ρ
      linarith
  obtain ⟨w', hw', hwlt', hrise, hwprod'⟩ := exists_isStretch_fingerMoves (R := R)
    (x := x') (t := p) ⟨hsp', fun i => .inl (hz' i)⟩ (hz' p) hpk le_rfl
    (by omega : (k : ℕ) ≤ n) (hgap (by linarith) (by linarith)) (hgap (by linarith) (by linarith))
    (fun j h1 h2 => by omega) (fun d hd => ⟨hpre d hd, hz' _, hz' _⟩)
    (fun d hd => ⟨hpost d hd, hz' _, hz' _⟩)
  set G := graphs (hw.valid_schedule (by norm_num) hsp.injective hsp.pos) hw.final_eq
  set G' := graphs (hw'.valid_schedule (by norm_num) hsp'.injective hsp'.pos) hw'.final_eq
  have hG' : (bandsProd (pre ++ post)).IsClosureOn fun q => range (G'.spaceCurve q) :=
    isClosureOn_of_stretch hw' (by norm_num) hsp' hwlt' (by
      rw [hwprod', bandsProd_append, Nat.sub_self, levelProd_upRun]
      simp [upRun, downRun])
  have hG : (bandsProd (pre.map (renameBand k.succAbove)) * natBand (n + 1) p k ^ 2 *
      bandsProd (post.map (renameBand k.succAbove))).IsClosureOn
        fun q => range (G.spaceCurve q) :=
    isClosureOn_of_stretch hw (by norm_num) hsp hwlt (by
      obtain ⟨d, hd⟩ : ∃ d, (k : ℕ) = t + 1 + d := ⟨(k : ℕ) - (t + 1), by omega⟩
      rw [hwprod, show (k : ℕ) + 1 - k = 1 by omega, show ((p : ℕ)) = t by rw [hcast]; simp,
        show (k : ℕ) - 1 - t = d by omega, show (k : ℕ) - 1 = t + d by omega, hd,
        natBand_eq_levelProd' (n + 1) (by omega : (t : ℕ) + 1 + d < n + 1), levelProd_upRun]
      simp [upRun, downRun, pow_two, mul_assoc])
  -- the strands away from the ring are those without it
  have hpos : ∀ q s, (G.radius (k.succAbove q) s, G.height (k.succAbove q) s) =
      (G'.radius q s, G'.height q s) := fun q s => by
    rw [graphs_position, graphs_position, path_apply, path_apply,
      track_fingerMoves_rename Fin.succAbove_right_injective]
    rfl
  have hringpos : ∀ s, (G.radius k s, G.height k s) = (R, -1) := fun s => by
    rw [graphs_position, path_apply, track_fingerMoves_eq_nil]
    · simp [follow, hxdef, R]
    · exact fun e => Fin.succAbove_ne k p e.symm
    all_goals
      intro d hd
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hd
      exact Fin.succAbove_ne k _
  -- the flat disc
  have hoff : ∀ s i, OffDisc x' p R (Int.fract s) i (G'.radius i s, G'.height i s) := fun s i => by
    rw [graphs_position, ← List.append_nil (fingerMoves x' p R pre post)]
    have hr : Valid (7 / 8) x' [] := ⟨by norm_num, hsp'.injective, hsp'.pos⟩
    rcases le_or_gt (Int.fract s) (7 / 8) with hs | hs
    · exact hw'.path_mem hr _ ⟨Int.fract_nonneg s, hs⟩ i
    · rw [hw'.path_of_ge hr _ hs.le]
      intro h0 h1
      rw [show path x' [] (Int.fract s) i = x' i from rfl, h0] at h1
      norm_num at h1
  obtain ⟨η₀, hη₀, hedge⟩ := exists_flatDisc hR hz' hoff fun u hu => by
    have h1 : (G'.radius p u, G'.height p u) =
        (R / 3, -2 + 3 * Real.smoothTransition (16 * u - 7)) := by
      rw [graphs_position, Int.fract_eq_self.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      exact hrise u hu
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  obtain ⟨ψ, hψ⟩ := hG'.exists_isotopy h
  obtain ⟨χ, hχ, hχc⟩ := hη₀.exists_isotopy (M' := M) ψ e
    (fun q => (hψ q).trans (hM q).symm) hη
  refine (hG.map χ).congr fun q => ?_
  induction q using Fin.succAboveCases k with
  | x =>
    rw [Fin.insertNth_apply_same, ← hχc, hedge]
    refine congrArg _ (congrArg range (funext fun s => ?_))
    obtain ⟨hr, hh⟩ := Prod.ext_iff.1 (hringpos s)
    simp only at hr hh
    rw [BraidSchedule.spaceCurve_eq, hr, hh]
  | p q =>
    rw [Fin.insertNth_apply_succAbove]
    refine Eq.trans ?_ ((hχ q).trans (hM q))
    refine congrArg _ (congrArg range (funext fun s => ?_))
    obtain ⟨hr, hh⟩ := Prod.ext_iff.1 (hpos q s)
    simp only at hr hh
    rw [BraidSchedule.spaceCurve_eq, hr, hh, ← BraidSchedule.spaceCurve_eq]
    rfl

end BraidGroup

end Canon

end
