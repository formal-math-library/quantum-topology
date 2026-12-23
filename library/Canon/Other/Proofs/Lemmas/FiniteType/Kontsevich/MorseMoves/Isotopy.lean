import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Charts
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Window
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseRepresentative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Isotopic Morse links are connected by Morse moves

Two Morse families of curves close to the curves of a link are connected through steps supported
in single charts, made Morse by one small shear of the height. So along an isotopy the class under
any relation invariant under Morse deformations and insertions of zigzags is constant.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function MeasureTheory
open Canon.HeightShear

namespace Canon.Kontsevich

variable {n : ℕ}

/-- Curves with the height sheared. -/
def shearedCurves (v : ℝ × ℝ) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun i t => shear v (γ i t)

variable {γ γ₀ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}

/-- Sheared curves of a link are curves of a link. -/
lemma IsLinkCurves.sheared (h : IsLinkCurves γ) (v : ℝ × ℝ) :
    IsLinkCurves (shearedCurves v γ) :=
  isLinkCurves_curve (shearLink h.toLink v)

/-- The shear by zero changes nothing. -/
@[simp] lemma shearedCurves_zero : shearedCurves (0 : ℝ × ℝ) γ = γ := by
  funext i t; exact shear_zero _

/-- Arbitrarily small shears make finitely many links Morse at once. -/
theorem exists_shear_isMorseCurves {ι : Type*} [Countable ι]
    (K : ι → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (hK : ∀ l, IsLinkCurves (K l))
    {δ : ℝ} (hδ : 0 < δ) : ∃ v : ℝ × ℝ, ‖v‖ < δ ∧ ∀ l, IsMorseCurves (shearedCurves v (K l)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  by_contra h
  push Not at h
  refine (Metric.isOpen_ball.measure_pos (volume : Measure (ℝ × ℝ))
    ⟨0, Metric.mem_ball_self hδ⟩).ne' (measure_mono_null (fun v hv => ?_)
      (measure_iUnion_null fun l => volume_not_isMorse_shearLink (hK l).toLink))
  obtain ⟨l, hl⟩ := h v (by simpa using hv)
  exact mem_iUnion.2 ⟨l, fun hm => hl (isMorseCurves_curve hm)⟩

/-- The derivative of sheared curves. -/
lemma deriv_sheared {i : Fin n} (hγ : ContDiff ℝ ∞ (γ i)) (v : ℝ × ℝ) (t : ℝ) :
    deriv (shearedCurves v γ i) t = shear v (deriv (γ i) t) :=
  ((shear v).hasFDerivAt.comp_hasDerivAt t (hγ.differentiable (by simp) t).hasDerivAt).deriv

/-- A shear moves a point by at most twice the product of the norms. -/
lemma norm_shear_sub_le (v : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖shear v x - x‖ ≤ 2 * ‖v‖ * ‖x‖ := by
  have e : ‖shear v x - x‖ = |v.1 * x 0 + v.2 * x 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, ← Real.sqrt_sq_eq_abs]
    congr 1
    simp [shear_apply]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h₂ : |v.2| ≤ ‖v‖ := norm_snd_le v
  nlinarith [mul_le_mul h₁ (abs_coord_le x 0) (abs_nonneg _) (norm_nonneg v),
    mul_le_mul h₂ (abs_coord_le x 1) (abs_nonneg _) (norm_nonneg v)]

/-- Periodic continuous functions are bounded. -/
lemma exists_norm_le {E : Type*} [NormedAddCommGroup E] {f : Fin n → ℝ → E}
    (hc : ∀ i, Continuous (f i)) (hp : ∀ i, Periodic (f i) 1) :
    ∃ B, 0 ≤ B ∧ ∀ i t, ‖f i t‖ ≤ B := by
  choose B hB using fun i => isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hc i).continuousOn
  refine ⟨∑ i, |B i|, by positivity, fun i t => ?_⟩
  obtain ⟨u, hu, e⟩ := (hp i).exists_mem_Ico₀ one_pos t
  rw [e]
  exact (hB i u (Ico_subset_Icc_self hu)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))

/-- The derivative of a periodic function is periodic. -/
lemma periodic_deriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Periodic f 1) : Periodic (deriv f) 1 := fun t => by
  rw [← deriv_comp_add_const, funext hf]

/-- A shear of close curves is close, with a bound linear in the shear. -/
lemma IsCloseTo.sheared {B : ℝ} (h : IsCloseTo γ₀ ε γ) (hB : ∀ i t, ‖γ₀ i t‖ ≤ B)
    (hB' : ∀ i t, ‖deriv (γ₀ i) t‖ ≤ B) (v : ℝ × ℝ) :
    IsCloseTo γ₀ (ε + 2 * ‖v‖ * (B + ε)) (shearedCurves v γ) := by
  have key : ∀ {x z : EuclideanSpace ℝ (Fin 3)}, ‖x - z‖ < ε → ‖z‖ ≤ B →
      ‖shear v x - z‖ < ε + 2 * ‖v‖ * (B + ε) := fun {x z} hx hz => by
    have h1 := norm_shear_sub_le v x
    have h2 : ‖x‖ ≤ B + ε := by linarith [norm_le_norm_add_norm_sub' x z]
    nlinarith [norm_sub_le_norm_sub_add_norm_sub (shear v x) x z,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * ‖v‖ by positivity)]
  refine ⟨fun i => (shear v).contDiff.comp (h.smooth i),
    fun i t => congrArg (shear v) (h.periodic i t), fun i t => key (h.dist_lt i t) (hB i t),
    fun i t => ?_⟩
  rw [deriv_sheared (h.smooth i)]
  exact key (h.deriv_dist_lt i t) (hB' i t)

/-- Small shears of Morse curves are Morse deformations of them. -/
theorem IsMorseCurves.exists_deformation_sheared (hγ : IsMorseCurves γ) :
    ∃ δ > 0, ∀ v : ℝ × ℝ, ‖v‖ < δ → MorseDeformation γ (shearedCurves v γ) := by
  have hd : ∀ i, ContDiff ℝ ∞ (deriv (γ i)) := fun i => (contDiff_infty_iff_deriv.1 (hγ.smooth i)).2
  obtain ⟨B, hB0, hB⟩ := exists_norm_le (f := fun i => deriv (γ i))
    (fun i => (hd i).continuous) fun i => periodic_deriv_one (hγ.periodic i)
  obtain ⟨B', hB'0, hB'⟩ := exists_norm_le (f := fun i => deriv (deriv (γ i)))
    (fun i => (hd i).continuous_deriv (by simp))
    fun i => periodic_deriv_one (periodic_deriv_one (hγ.periodic i))
  have e₁ : ∀ i, deriv (height ∘ γ i) = fun t => deriv (γ i) t 2 := fun i =>
    funext fun t => deriv_coord (hγ.smooth i) 2 t
  -- the slope and the curvature of the height are never small together
  have hm : ∀ i, ∃ m > 0, ∀ t, m ≤ |deriv (γ i) t 2| + |deriv (deriv (γ i)) t 2| := by
    intro i
    obtain ⟨m, hm, hle⟩ := isCompact_Icc.exists_forall_le' (s := Icc (0 : ℝ) 1) (a := 0)
      (f := fun t => |deriv (γ i) t 2| + |deriv (deriv (γ i)) t 2|)
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (hd i).continuous).abs.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          ((hd i).continuous_deriv (by simp))).abs).continuousOn fun t _ => by
      by_cases h0 : deriv (γ i) t 2 = 0
      · have := hγ.morse i t (by rw [e₁]; exact h0)
        rw [e₁, deriv_coord (hd i)] at this
        exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 this)
      · exact add_pos_of_pos_of_nonneg (abs_pos.2 h0) (abs_nonneg _)
    refine ⟨m, hm, fun t => ?_⟩
    obtain ⟨u, hu, e⟩ := (periodic_deriv_one (hγ.periodic i)).exists_mem_Ico₀ one_pos t
    obtain ⟨u', hu', e'⟩ : ∃ u ∈ Ico (0 : ℝ) 1, (deriv (γ i) t, deriv (deriv (γ i)) t) =
        (deriv (γ i) u, deriv (deriv (γ i)) u) :=
      Periodic.exists_mem_Ico₀ (f := fun t => (deriv (γ i) t, deriv (deriv (γ i)) t))
        (fun t => Prod.ext (periodic_deriv_one (hγ.periodic i) t)
          (periodic_deriv_one (periodic_deriv_one (hγ.periodic i)) t)) one_pos t
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e'
    simp only at h₁ h₂
    rw [h₁, h₂]
    exact hle u' (Ico_subset_Icc_self hu')
  choose m hm hle using hm
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ i, 2 * δ * (B + B') < m i := by
    have := fun i => (show Continuous fun δ => 2 * δ * (B + B') by fun_prop).continuousAt
      (x := (0 : ℝ)) |>.eventually (eventually_lt_nhds (show 2 * 0 * (B + B') < m i by simp [hm i]))
    obtain ⟨δ, h1, h2⟩ := (((eventually_all.2 this).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨δ, h2, h1⟩
  refine ⟨δ, hδ, fun v hv => ⟨fun i u => shearedCurves (u • v) γ i, fun i => ?_, fun u hu => ?_,
    fun i => ⟨by simp, by simp⟩⟩⟩
  · refine contDiff_euclidean.2 fun l => ?_
    have hc : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => γ i p.2 k := fun k =>
      (contDiff_euclidean.1 (hγ.smooth i) k).comp contDiff_snd
    have := hc 0
    have := hc 1
    have := hc 2
    fin_cases l <;> simp [Function.uncurry_def, shearedCurves, shear_apply] <;> fun_prop
  refine ⟨hγ.toIsLinkCurves.sheared _, fun i s h0 h0' => ?_⟩
  have hp : ContDiff ℝ ∞ (shearedCurves (u • v) γ i) := (shear _).contDiff.comp (hγ.smooth i)
  have e₂ : deriv (height ∘ shearedCurves (u • v) γ i) =
      fun t => shearedCurves (u • v) (fun i => deriv (γ i)) i t 2 := funext fun t => by
    rw [show deriv (height ∘ shearedCurves (u • v) γ i) t = _ from deriv_coord hp 2 t,
      deriv_sheared (hγ.smooth i)]
    rfl
  rw [e₂] at h0 h0'
  rw [show deriv (fun t => shearedCurves (u • v) (fun i => deriv (γ i)) i t 2) s = _ from
    deriv_coord (p := shearedCurves (u • v) (fun i => deriv (γ i)) i)
      ((shear _).contDiff.comp (hd i)) 2 s,
    deriv_sheared (γ := fun i => deriv (γ i)) (hd i)] at h0'
  change shear (u • v) (deriv (γ i) s) 2 = 0 at h0
  have b₁ := (abs_coord_le _ 2).trans (norm_shear_sub_le (u • v) (deriv (γ i) s))
  have b₂ := (abs_coord_le _ 2).trans (norm_shear_sub_le (u • v) (deriv (deriv (γ i)) s))
  simp only [PiLp.sub_apply, h0, h0', zero_sub, abs_neg] at b₁ b₂
  have huv : ‖u • v‖ ≤ δ := by
    rw [norm_smul, Real.norm_of_nonneg hu.1]
    nlinarith [norm_nonneg v, hu.2]
  nlinarith [hle i s, hsmall i, mul_le_mul huv (hB i s) (norm_nonneg _) hδ.le,
    mul_le_mul huv (hB' i s) (norm_nonneg _) hδ.le]

/-- A parameter between two margins stays away from all integers by that margin. -/
lemma le_abs_add_int {r d : ℝ} (h₁ : r ≤ d) (h₂ : d ≤ 1 - r) (m : ℤ) : r ≤ |d + m| := by
  rcases le_or_gt 0 m with h | h
  · have : (0 : ℝ) ≤ m := by exact_mod_cast h
    exact (le_abs_self _).trans' (by linarith)
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    exact (neg_le_abs _).trans' (by linarith)

variable {R : (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) →
    (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) → Prop}

/-- Close Morse curves that differ in one chart only are related. -/
theorem rel_of_chart (hR : IsMoveInvariant R) {i : Fin n} {c r : ℝ}
    (hlink : ∀ γ, IsCloseTo γ₀ ε γ → IsLinkCurves γ) (hch : IsChart γ₀ ε i c r)
    {P Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hP : IsCloseTo γ₀ ε P) (hP' : IsMorseCurves P)
    (hQ : IsCloseTo γ₀ ε Q) (hQ' : IsMorseCurves Q)
    (heq : ∀ j t, P j t ≠ Q j t → j = i ∧ ∃ m : ℤ, |t + m - c| < r / 2) : R P Q := by
  have hr := hch.pos
  rcases hch.window_or_monotone with ⟨J, hJ⟩ | hmono
  · -- end the window at ordinary points
    have hd : Differentiable ℝ (deriv (height ∘ P i)) :=
      (contDiff_infty_iff_deriv.1 (show ContDiff ℝ ∞ (height ∘ P i) from
        contDiff_euclidean.1 (hP.smooth i) 2)).2.differentiable (by simp)
    have hfin := finite_zeros (a := c - r) (b := c + r) hd fun s _ => hP'.morse i s
    obtain ⟨a, ha, ha0⟩ := ((Ioo_infinite (show c - r < c - r / 2 by linarith)).sdiff hfin).nonempty
    obtain ⟨b, hb, hb0⟩ := ((Ioo_infinite (show c + r / 2 < c + r by linarith)).sdiff hfin).nonempty
    have hab : a < b := by linarith [ha.2, hb.1]
    have hW : ∀ γ, IsCloseTo γ₀ ε γ → IsWindow γ i a b J := fun γ hγ =>
      (hJ γ hγ).mono ha.1.le hab hb.2.le
    have hout : EqOn (P i) (Q i) (Icc b (a + 1)) := fun t ht => by
      by_contra h
      obtain ⟨-, m, hm⟩ := heq i t h
      have := le_abs_add_int (r := r / 2) (d := t - c) (by linarith [ht.1, hb.1])
        (by linarith [ht.2, ha.2]) m
      rw [show t - c + (m : ℝ) = t + m - c by ring] at this
      linarith
    have hother : ∀ j, j ≠ i → P j = Q j := fun j hj => funext fun t =>
      by_contra fun h => hj (heq j t h).1
    have sQ : ContDiff ℝ ∞ (height ∘ Q i) := contDiff_euclidean.1 (hQ.smooth i) 2
    have hQh : ∀ γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3), EqOn (γ i) (Q i) (Icc b (a + 1)) →
        IsWindowHeight γ i a b J (height ∘ Q i) := fun γ he =>
      ⟨sQ, fun t => congrArg height (hQ.periodic i t), fun t ht => congrArg height (he ht).symm,
        fun t ht => (hW Q hQ).mem t ht⟩
    have hmid := (hW P hP).isMorseCurves_replaceHeight hP' (hQh P hout) fun s _ => hQ'.morse i s
    have ha' : deriv (height ∘ P i) a ≠ 0 :=
      fun h => ha0 ⟨⟨ha.1.le, by linarith [ha.2]⟩, h⟩
    have hb' : deriv (height ∘ P i) b ≠ 0 :=
      fun h => hb0 ⟨⟨by linarith [hb.1], hb.2.le⟩, h⟩
    have h₁ : R P (replaceHeight P i (height ∘ Q i)) := by
      have := rel_of_window hP' (hW P hP) ha' hb' hR
        ((hW P hP).isWindowHeight_self hP'.toIsLinkCurves) (by rwa [replaceHeight_height])
        (hQh P hout) hmid
      rwa [replaceHeight_height] at this
    refine hR.equivalence.trans h₁ (hR.deformation _ _
      (.of_segment hmid.smooth hQ.smooth fun u hu => ?_))
    set seg := fun j t => (1 - u) • P j t + u • Q j t with hseg
    have hs : IsCloseTo γ₀ ε seg := hP.segment hQ hu
    have e : (fun j t => (1 - u) • replaceHeight P i (height ∘ Q i) j t + u • Q j t) =
        replaceHeight seg i (height ∘ Q i) := by
      funext j t
      rcases eq_or_ne j i with rfl | hj
      · simp only [replaceHeight_self]
        ext k
        fin_cases k <;> simp [withHeight, height, hseg]
        ring
      · simp only [replaceHeight_of_ne _ hj, hseg]
    rw [e]
    refine ⟨(hW seg hs).isLinkCurves_replaceHeight (hlink seg hs) (hQh seg fun t ht => ?_),
      fun j s => ?_⟩
    · simp only [hseg, hout ht]
      rw [← add_smul, sub_add_cancel, one_smul]
    · rcases eq_or_ne j i with rfl | hj
      · simpa using hQ'.morse j s
      · rw [replaceHeight_of_ne _ hj, show seg j = Q j by
          funext t; simp only [hseg, hother j hj]; rw [← add_smul, sub_add_cancel, one_smul]]
        exact hQ'.morse j s
  · refine hR.deformation _ _ (.of_segment hP.smooth hQ.smooth fun u hu => ?_)
    have hs := hP.segment hQ hu
    refine ⟨hlink _ hs, fun j s => ?_⟩
    set seg := fun j t => (1 - u) • P j t + u • Q j t with hseg
    by_cases hin : j = i ∧ ∃ m : ℤ, |s + m - c| < r
    · obtain ⟨rfl, m, hm⟩ := hin
      intro h0
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hm
      refine absurd ?_ (hmono seg hs (s + m) ⟨by linarith, by linarith⟩)
      rw [← h0, ← deriv_comp_add_const]
      refine congrArg (deriv · s) (funext fun x => congrArg height ?_)
      simpa using (hs.periodic j).int_mul m x
    · have he : height ∘ seg j =ᶠ[𝓝 s] height ∘ P j := by
        filter_upwards [Metric.ball_mem_nhds s (half_pos hr)] with t ht
        have : P j t = Q j t := by
          by_contra h
          obtain ⟨rfl, m, hm⟩ := heq j t h
          refine hin ⟨rfl, m, ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at ht
          have := abs_add_le (s - t) (t + m - c)
          rw [show s - t + (t + m - c) = s + m - c by ring] at this
          linarith
        simp only [comp, hseg, ← this]
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [he.deriv_eq, he.deriv.deriv_eq]
      exact hP'.morse j s

/-- Morse curves close to the curves of one link are related. -/
theorem exists_rel_of_close (hR : IsMoveInvariant R) (hγ₀ : IsLinkCurves γ₀) :
    ∃ ε > 0, ∀ γ γ', IsCloseTo γ₀ ε γ → IsMorseCurves γ → IsCloseTo γ₀ ε γ' → IsMorseCurves γ' →
      R γ γ' := by
  obtain ⟨ε, hε, N, i, c, r, hch, hcov⟩ := exists_charts hγ₀
  have hlink : ∀ γ, IsCloseTo γ₀ ε γ → IsLinkCurves γ := fun γ h => h.isLinkCurves hch hcov
  obtain ⟨S, M, hM, hS, hSb, hS01, hsupp⟩ := exists_cutoff i c (fun l => r l / 2)
    (fun l => ⟨(half_pos (hch l).pos).le, by linarith [(hch l).lt_quarter]⟩) hcov
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_le (fun i => (hγ₀.smooth i).continuous) hγ₀.periodic
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_norm_le (f := fun i => deriv (γ₀ i))
    (fun i => (hγ₀.smooth i).continuous_deriv (by simp))
    fun i => periodic_deriv_one (hγ₀.periodic i)
  set B := B₁ + B₂
  have hBa : ∀ i t, ‖γ₀ i t‖ ≤ B := fun i t => (hB₁ i t).trans (by simp [B, hB₂0])
  have hBb : ∀ i t, ‖deriv (γ₀ i) t‖ ≤ B := fun i t => (hB₂ i t).trans (by simp [B, hB₁0])
  set ε₀ := ε / (4 * (1 + 2 * M)) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀M : ε₀ * (1 + 2 * M) = ε / 4 := by rw [hε₀def]; field_simp
  refine ⟨ε₀, hε₀, fun γ γ' h hm h' hm' => ?_⟩
  set K : ℕ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p j t => γ j t + S p j t • (γ' j t - γ j t) with hKdef
  have hK : ∀ p ≤ N, IsCloseTo γ₀ (ε / 4) (K p) := fun p hp => by
    refine ⟨fun j => (h.smooth j).add ((hS p j).1.smul ((h'.smooth j).sub (h.smooth j))),
      fun j t => by simp only [hKdef, h.periodic j t, h'.periodic j t, (hS p j).2 t],
      fun j t => ?_, fun j t => ?_⟩
    all_goals obtain ⟨⟨hs0, hs1⟩, hsd⟩ := hSb p hp j t
    · have := convex_ball (γ₀ j t) ε₀ (mem_ball_iff_norm.2 (h.dist_lt j t))
        (mem_ball_iff_norm.2 (h'.dist_lt j t))
        (sub_nonneg.2 hs1) hs0 (sub_add_cancel 1 _)
      rw [mem_ball_iff_norm] at this
      calc ‖K p j t - γ₀ j t‖
          = ‖(1 - S p j t) • γ j t + S p j t • γ' j t - γ₀ j t‖ := by
            simp only [hKdef]; congr 1; module
        _ < ε / 4 := this.trans_le (by rw [← hε₀M]; nlinarith)
    · have hd : deriv (K p j) t = deriv (γ j) t + (S p j t • (deriv (γ' j) t - deriv (γ j) t) +
          deriv (S p j) t • (γ' j t - γ j t)) :=
        (((h.smooth j).differentiable (by simp) t).hasDerivAt.add
          (((hS p j).1.differentiable (by simp) t).hasDerivAt.smul
            (((h'.smooth j).differentiable (by simp) t).hasDerivAt.sub
              ((h.smooth j).differentiable (by simp) t).hasDerivAt))).deriv
      have := convex_ball (deriv (γ₀ j) t) ε₀ (mem_ball_iff_norm.2 (h.deriv_dist_lt j t))
        (mem_ball_iff_norm.2 (h'.deriv_dist_lt j t))
        (sub_nonneg.2 hs1) hs0 (sub_add_cancel 1 _)
      rw [mem_ball_iff_norm] at this
      have hdiff : ‖γ' j t - γ j t‖ ≤ 2 * ε₀ := by
        have := norm_sub_le_norm_sub_add_norm_sub (γ' j t) (γ₀ j t) (γ j t)
        rw [norm_sub_rev (γ₀ j t)] at this
        linarith [h.dist_lt j t, h'.dist_lt j t]
      have hsmul : ‖deriv (S p j) t • (γ' j t - γ j t)‖ ≤ M * (2 * ε₀) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hsd hdiff (norm_nonneg _) hM
      calc ‖deriv (K p j) t - deriv (γ₀ j) t‖
          = ‖((1 - S p j t) • deriv (γ j) t + S p j t • deriv (γ' j) t - deriv (γ₀ j) t) +
              deriv (S p j) t • (γ' j t - γ j t)‖ := by rw [hd]; congr 1; module
        _ ≤ _ := norm_add_le _ _
        _ < ε₀ + M * (2 * ε₀) := add_lt_add_of_lt_of_le this hsmul
        _ = ε / 4 := by rw [← hε₀M]; ring
  obtain ⟨δ, hδ, hdef⟩ := hm.exists_deformation_sheared
  obtain ⟨δ', hδ', hdef'⟩ := hm'.exists_deformation_sheared
  obtain ⟨v, hv, hvM⟩ := exists_shear_isMorseCurves (fun l : Fin (N + 1) => K l)
    (fun l => hlink _ ((hK l (Nat.le_of_lt_succ l.2)).mono (by linarith)))
    (show 0 < min (min δ δ') (ε / (8 * (B + ε))) from lt_min (lt_min hδ hδ') (by positivity))
  simp only [lt_min_iff] at hv
  have hvB : 2 * ‖v‖ * (B + ε / 4) ≤ ε / 4 := by
    have h8 : ‖v‖ * (8 * (B + ε)) < ε := (lt_div_iff₀ (by positivity)).1 hv.2
    nlinarith [norm_nonneg v]
  have hP : ∀ p ≤ N, IsCloseTo γ₀ ε (shearedCurves v (K p)) := fun p hp =>
    ((hK p hp).sheared hBa hBb v).mono (by linarith)
  have hP' : ∀ p ≤ N, IsMorseCurves (shearedCurves v (K p)) := fun p hp =>
    hvM ⟨p, Nat.lt_succ_of_le hp⟩
  have hchain : ∀ p ≤ N, R (shearedCurves v (K 0)) (shearedCurves v (K p)) := by
    intro p
    induction p with
    | zero => exact fun _ => hR.equivalence.refl _
    | succ p ih =>
      intro hp
      refine hR.equivalence.trans (ih (by omega)) (rel_of_chart hR hlink (hch ⟨p, hp⟩)
        (hP p (by omega)) (hP' p (by omega)) (hP _ hp) (hP' _ hp) fun j t hne => ?_)
      refine hsupp ⟨p, hp⟩ j t fun e => hne ?_
      simp only [shearedCurves, hKdef, e]
  have e0 : K 0 = γ := by funext j t; simp [hKdef, (hS01 j t).1]
  have eN : K N = γ' := by funext j t; simp [hKdef, (hS01 j t).2]
  have := hchain N le_rfl
  rw [e0, eN] at this
  exact hR.equivalence.trans (hR.deformation _ _ (hdef v hv.1.1))
    (hR.equivalence.trans this (hR.equivalence.symm (hR.deformation _ _ (hdef' v hv.1.2))))

/-- In a smooth family the members near a given one are close to it. -/
theorem eventually_isCloseTo {H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) (hper : ∀ i u, u ∈ Icc (0 : ℝ) 1 → Periodic (H i u) 1)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] u₀, IsCloseTo (fun i => H i u₀) ε fun i => H i u := by
  have hsm : ∀ i u, ContDiff ℝ ∞ (H i u) := fun i u =>
    (hH i).comp (contDiff_const.prodMk contDiff_id)
  have key : ∀ i, ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖H i u t - H i u₀ t‖ < ε ∧ ‖deriv (H i u) t - deriv (H i u₀) t‖ < ε := fun i => by
    have hdd : Continuous fun p : ℝ × ℝ => deriv (H i p.1) p.2 := by
      have : (fun p : ℝ × ℝ => deriv (H i p.1) p.2) =
          fun p => fderiv ℝ (uncurry (H i)) p ((0 : ℝ), (1 : ℝ)) := funext fun p =>
        (HasFDerivAt.comp_hasDerivAt (l := uncurry (H i)) (f := fun t : ℝ => (p.1, t)) p.2
          (((hH i).differentiable (by simp) p).hasFDerivAt :
            HasFDerivAt (uncurry (H i)) (fderiv ℝ (uncurry (H i)) p) (p.1, p.2))
          (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).deriv
      rw [this]
      exact ((hH i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hc : Continuous fun p : ℝ × ℝ => H i p.1 p.2 := (hH i).continuous
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    refine ContinuousAt.eventually_lt
      (g := fun _ => ε) ?_ continuousAt_const (by simpa using hε) |>.and
      (ContinuousAt.eventually_lt (g := fun _ => ε) ?_ continuousAt_const (by simpa using hε))
    · exact (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm.continuousAt
    · exact (hdd.sub (hdd.comp (continuous_const.prodMk continuous_snd))).norm.continuousAt
  filter_upwards [(eventually_all.2 key).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u hu humem
  have main : ∀ i t, ‖H i u t - H i u₀ t‖ < ε ∧
      ‖deriv (H i u) t - deriv (H i u₀) t‖ < ε := by
    intro i t
    obtain ⟨w, hw, e⟩ := Periodic.exists_mem_Ico₀
      (f := fun t => (‖H i u t - H i u₀ t‖, ‖deriv (H i u) t - deriv (H i u₀) t‖))
      (fun t => by simp only [hper i u humem t, hper i u₀ hu₀ t,
        periodic_deriv_one (hper i u humem) t, periodic_deriv_one (hper i u₀ hu₀) t]) one_pos t
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
    simp only at h₁ h₂
    rw [h₁, h₂]
    exact hu i w (Ico_subset_Icc_self hw)
  exact ⟨fun i => hsm i u, fun i => hper i u humem, fun i t => (main i t).1, fun i t =>
      (main i t).2⟩

/-- The two Morse ends of a smooth family of links are related. -/
theorem rel_of_family (hR : IsMoveInvariant R) {H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i)))
    (hlink : ∀ u ∈ Icc (0 : ℝ) 1, IsLinkCurves fun i => H i u)
    (h₀ : IsMorseCurves fun i => H i 0) (h₁ : IsMorseCurves fun i => H i 1) :
    R (fun i => H i 0) fun i => H i 1 := by
  have hper : ∀ i u, u ∈ Icc (0 : ℝ) 1 → Periodic (H i u) 1 := fun i u hu => (hlink u hu).periodic i
  let good : Icc (0 : ℝ) 1 → Prop := fun u => ∃ δ > 0, ∀ v : ℝ × ℝ, ‖v‖ < δ →
    IsMorseCurves (shearedCurves v fun i => H i u) →
      R (fun i => H i 0) (shearedCurves v fun i => H i u)
  have hloc : IsLocallyConstant good := by
    refine (IsLocallyConstant.iff_eventually_eq good).2 fun u₀ => ?_
    obtain ⟨ε, hε, hrel⟩ := exists_rel_of_close hR (hlink u₀ u₀.2)
    obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_le (f := fun i => H i u₀)
      (fun i => ((hlink u₀ u₀.2).smooth i).continuous) fun i => hper i u₀ u₀.2
    obtain ⟨B₂, hB₂0, hB₂⟩ := exists_norm_le (f := fun i => deriv (H i u₀))
      (fun i => ((hlink u₀ u₀.2).smooth i).continuous_deriv (by simp))
      fun i => periodic_deriv_one (hper i u₀ u₀.2)
    set B := B₁ + B₂ + ε
    set δ₀ := ε / (4 * B) with hδ₀def
    have hB : 0 < B := by positivity
    have hδ₀ : 0 < δ₀ := by positivity
    have hnear : ∀ᶠ u : Icc (0 : ℝ) 1 in 𝓝 u₀, ∀ v : ℝ × ℝ, ‖v‖ < δ₀ →
        IsCloseTo (fun i => H i u₀) ε (shearedCurves v fun i => H i u) := by
      have := (eventually_isCloseTo hH hper u₀.2 (half_pos hε))
      rw [nhdsWithin_eq_map_subtype_coe u₀.2, eventually_map] at this
      filter_upwards [this] with u hu v hv
      refine (hu.sheared (B := B₁ + B₂) (fun i t => (hB₁ i t).trans (by linarith))
        (fun i t => (hB₂ i t).trans (by linarith)) v).mono ?_
      rw [hδ₀def, lt_div_iff₀ (by positivity)] at hv
      simp only [B] at hv
      nlinarith [norm_nonneg v]
    have hstep : ∀ u u' : Icc (0 : ℝ) 1,
        (∀ v : ℝ × ℝ, ‖v‖ < δ₀ → IsCloseTo (fun i => H i u₀) ε (shearedCurves v fun i => H i u)) →
        (∀ v : ℝ × ℝ, ‖v‖ < δ₀ → IsCloseTo (fun i => H i u₀) ε (shearedCurves v fun i => H i u')) →
        good u → good u' := by
      rintro u u' hu hu' ⟨δ, hδ, hg⟩
      obtain ⟨w, hw, hwM⟩ := exists_shear_isMorseCurves (fun _ : Unit => fun i => H i u)
        (fun _ => hlink u u.2) (lt_min hδ hδ₀)
      rw [lt_min_iff] at hw
      exact ⟨δ₀, hδ₀, fun v hv hvM => hR.equivalence.trans (hg w hw.1 (hwM ()))
        (hrel _ _ (hu w hw.2) (hwM ()) (hu' v hv) hvM)⟩
    filter_upwards [hnear] with u hu
    exact propext ⟨hstep u u₀ hu hnear.self_of_nhds, hstep u₀ u hnear.self_of_nhds hu⟩
  have hpre : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hstart : good ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
    obtain ⟨δ, hδ, hd⟩ := h₀.exists_deformation_sheared
    exact ⟨δ, hδ, fun v hv _ => hR.deformation _ _ (hd v hv)⟩
  obtain ⟨δ, hδ, hend⟩ := (hloc.apply_eq_of_preconnectedSpace _
    (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)).mp hstart
  simpa using hend 0 (by simpa using hδ) (by simpa using h₁)

/-- A change of parameter on each component is a Morse deformation. -/
theorem deformation_reparam (hγ : IsMorseCurves γ) (h : Fin n → CircleReparam) :
    MorseDeformation γ fun i => γ i ∘ (h i).toFun := by
  refine ⟨fun i u t => γ i ((1 - u) * t + u * (h i).toFun t), fun i => ?_, fun u hu => ?_,
    fun i => ⟨by funext t; simp, by funext t; simp⟩⟩
  · exact (hγ.smooth i).comp (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((h i).smooth.comp contDiff_snd)))
  have hd : ∀ i t, HasDerivAt (fun t => (1 - u) * t + u * (h i).toFun t)
      ((1 - u) * 1 + u * deriv (h i).toFun t) t := fun i t =>
    ((hasDerivAt_id t).const_mul (1 - u)).add
      (((h i).differentiable t).hasDerivAt.const_mul u)
  have hpos : ∀ i t, 0 < (1 - u) * 1 + u * deriv (h i).toFun t := fun i t => by
    rcases hu.1.eq_or_lt with rfl | h'
    · simp
    · nlinarith [hu.2, mul_pos h' ((h i).deriv_pos t)]
  let ψ : Fin n → CircleReparam := fun i =>
    { toFun := fun t => (1 - u) * t + u * (h i).toFun t
      smooth := (contDiff_const.mul contDiff_id).add (contDiff_const.mul (h i).smooth)
      deriv_pos := fun t => by rw [(hd i t).deriv]; exact hpos i t
      map_add_one := fun t => by simp only [(h i).map_add_one]; ring }
  refine ⟨⟨fun i => (hγ.smooth i).comp (ψ i).smooth,
    fun i t => show γ i ((ψ i).toFun (t + 1)) = _ by rw [(ψ i).map_add_one]; exact hγ.periodic i _,
    fun i t => ?_, fun i j s t e => ?_⟩, fun i s h0 => ?_⟩
  · rw [show deriv (fun t => γ i ((ψ i).toFun t)) t = _ from
      (((hγ.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
        ((ψ i).differentiable t).hasDerivAt).deriv]
    exact smul_ne_zero ((ψ i).deriv_pos t).ne' (hγ.deriv_ne_zero i _)
  · obtain ⟨rfl, k, hk⟩ := hγ.eq_imp i j ((ψ i).toFun s) ((ψ j).toFun t) e
    refine ⟨rfl, k, (ψ i).strictMono.injective ?_⟩
    rw [hk, (ψ i).map_add_int]
  · have hg : Differentiable ℝ (height ∘ γ i) :=
      (show ContDiff ℝ ∞ (height ∘ γ i) from
        contDiff_euclidean.1 (hγ.smooth i) 2).differentiable (by simp)
    have e : deriv (height ∘ fun t => γ i ((ψ i).toFun t)) =
        fun t => deriv (height ∘ γ i) ((ψ i).toFun t) * deriv (ψ i).toFun t := funext fun t =>
      ((hg _).hasDerivAt.comp t ((ψ i).differentiable t).hasDerivAt).deriv
    change deriv (height ∘ fun t => γ i ((ψ i).toFun t)) s = 0 at h0
    change deriv (deriv (height ∘ fun t => γ i ((ψ i).toFun t))) s ≠ 0
    rw [e] at h0 ⊢
    have z := (mul_eq_zero.1 h0).resolve_right ((ψ i).deriv_pos s).ne'
    have h2 : Differentiable ℝ (deriv (height ∘ γ i)) := (contDiff_infty_iff_deriv.1
      (show ContDiff ℝ ∞ (height ∘ γ i) from
        contDiff_euclidean.1 (hγ.smooth i) 2)).2.differentiable (by simp)
    have hd2 := ((((h2 _).hasDerivAt.comp s ((ψ i).differentiable s).hasDerivAt)).fun_mul
      ((contDiff_infty_iff_deriv.1 (ψ i).smooth).2.differentiable (by simp) s).hasDerivAt).deriv
    simp only [comp] at hd2
    rw [hd2]
    simp only [z, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (hγ.morse i _ z) ((ψ i).deriv_pos s).ne')
      ((ψ i).deriv_pos s).ne'

/-- Morse links carried onto one another by an ambient isotopy are related, with the components
matched as the isotopy matches them, by every relation invariant under Morse deformations and
insertions of zigzags. -/
theorem rel_of_ambientIsotopy {L L' : Link} (hL : L.IsMorse) (hL' : L'.IsMorse)
    {R : (Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)) →
      (Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)) → Prop}
    (hR : IsMoveInvariant R) (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy)
    (h : Fin L.numComponents → CircleReparam)
    (hψ : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((h i).toFun t)) :
    R L.curve fun i => L'.curve (e i) := by
  have hM' : IsMorseCurves fun i => L'.curve (e i) :=
    ⟨⟨fun i => L'.smooth _, fun i => L'.periodic _, fun i => L'.deriv_ne_zero _,
      fun i j s t he => (L'.eq_imp _ _ s t he).imp_left fun h => e.injective h⟩,
      fun i => hL' _⟩
  have hrep := deformation_reparam hM' h
  have e0 : (fun i => fun t => ψ.toFun 0 (L.curve i t)) = L.curve :=
    funext fun i => funext fun t => ψ.map_zero _
  have e1 : (fun i => fun t => ψ.toFun 1 (L.curve i t)) =
      fun i => L'.curve (e i) ∘ (h i).toFun := funext fun i => funext fun t => hψ i t
  have hfam := rel_of_family hR (H := fun i u t => ψ.toFun u (L.curve i t))
    (fun i => ψ.smooth.comp (contDiff_fst.prodMk ((L.smooth i).comp contDiff_snd)))
    (fun u _ => by
      have := isLinkCurves_curve (L.move
        { toFun := fun s => ψ.toFun (s * u)
          invFun := fun s => ψ.invFun (s * u)
          smooth := ψ.smooth.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
          smooth_inv :=
            ψ.smooth_inv.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
          left_inv := fun s x => ψ.left_inv _ x
          right_inv := fun s x => ψ.right_inv _ x
          map_zero := fun x => by simpa using ψ.map_zero x })
      simpa [Link.move] using this)
    (by rw [e0]; exact isMorseCurves_curve hL) (by rw [e1]; exact hrep.right)
  rw [e0, e1] at hfam
  exact hR.equivalence.trans hfam (hR.equivalence.symm (hR.deformation _ _ hrep))

/-- Isotopic Morse links are related by every relation invariant under Morse deformations and
insertions of zigzags, with the components matched by the isotopy. -/
theorem exists_equiv_rel_of_isIsotopic {L L' : Link} (hL : L.IsMorse) (hL' : L'.IsMorse)
    {R : (Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)) →
      (Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)) → Prop}
    (hR : IsMoveInvariant R) (hiso : L.IsIsotopic L') :
    ∃ e : Fin L.numComponents ≃ Fin L'.numComponents, R L.curve fun i => L'.curve (e i) :=
  let ⟨e, ψ, h, hψ⟩ := hiso
  ⟨e, rel_of_ambientIsotopy hL hL' hR e ψ h hψ⟩

end Canon.Kontsevich
