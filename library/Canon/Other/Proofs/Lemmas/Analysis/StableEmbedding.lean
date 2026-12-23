import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Curves close to embedded ones are embedded

Finitely many lifts of closed immersed curves, pairwise disjoint and simple modulo a discrete
group of translations, keep these properties under perturbations that are small together with
their derivatives.
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ W] in
/-- A curve of period one up to a translation takes its translates at shifted times. -/
lemma apply_add_intCast_of_period {V : ℝ → W} {w : W} (h : ∀ t, V (t + 1) = V t + w) (t : ℝ)
    (k : ℤ) : V (t + k) = V t + k • w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h, ih, add_smul, one_smul, add_assoc]
  | pred k ih =>
    push_cast at ih ⊢
    have h' := h (t + (-(k : ℝ) - 1))
    rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, ih] at h'
    rw [sub_smul, one_smul, ← add_sub_assoc t, add_sub_assoc t, ← add_sub_assoc (V t)]
    exact eq_sub_of_add_eq h'.symm

/-- A curve of period one up to a translation has a periodic derivative. -/
lemma deriv_periodic_of_period {V : ℝ → W} {w : W} (h : ∀ t, V (t + 1) = V t + w) :
    Function.Periodic (deriv V) 1 := fun t => by
  rw [← deriv_comp_add_const, show (fun x => V (x + 1)) = fun x => V x + w from funext h,
    deriv_add_const]

/-- A velocity that is nearly constant keeps a curve near its tangent line. -/
lemma norm_sub_sub_smul_le {V : ℝ → W} (hV : Differentiable ℝ V) {s t b : ℝ} {v : W}
    (hb : ∀ u ∈ uIcc s t, ‖deriv V u - v‖ ≤ b) : ‖V t - V s - (t - s) • v‖ ≤ b * |t - s| := by
  have h := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => V u - u • v) (f' := fun u => deriv V u - (1 : ℝ) • v)
    (fun u _ => ((hV u).hasDerivAt.sub ((hasDerivAt_id u).smul_const v)).hasDerivWithinAt)
    (fun u hu => by simpa using hb u hu) left_mem_uIcc right_mem_uIcc
  rw [show V t - V s - (t - s) • v = V t - t • v - (V s - s • v) by module, ← Real.norm_eq_abs]
  exact h

variable {n : ℕ} {C : Fin n → ℝ → W} {w : Fin n → W}

/-- Immersed closed curves stay locally embedded, uniformly, under perturbations small in the
first derivative. -/
lemma exists_pos_locally_injective (hC : ∀ i, ContDiff ℝ 1 (C i))
    (hper : ∀ i t, C i (t + 1) = C i t + w i) (himm : ∀ i t, deriv (C i) t ≠ 0) {r : ℝ}
    (hr : 0 < r) :
    ∃ ε > 0, ∃ η > 0, η ≤ 1 / 2 ∧ ∀ V : Fin n → ℝ → W, (∀ i, Differentiable ℝ (V i)) →
      (∀ i t, ‖deriv (V i) t - deriv (C i) t‖ ≤ ε) → ∀ i s t, |t - s| ≤ η →
        ‖V i t - V i s‖ < r ∧ (V i t = V i s → t = s) := by
  have hd : ∀ i, Continuous (deriv (C i)) := fun i => (hC i).continuous_deriv le_rfl
  have hp : ∀ i, Function.Periodic (deriv (C i)) 1 := fun i => deriv_periodic_of_period (hper i)
  obtain ⟨m, hm, hmC⟩ : ∃ m > 0, ∀ i, ∀ t, m ≤ ‖deriv (C i) t‖ := by
    have hK : ∀ i, ∃ m > 0, ∀ t, m ≤ ‖deriv (C i) t‖ := fun i => by
      obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
        (nonempty_Icc.2 zero_le_one) (hd i).norm.continuousOn
      refine ⟨_, norm_pos_iff.2 (himm i t₀), fun t => ?_⟩
      obtain ⟨y, hy, hy'⟩ := (hp i).exists_mem_Ico₀ one_pos t
      rw [hy']
      exact ht₀ ⟨hy.1, hy.2.le⟩
    choose m hm hmC using hK
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty m,
        (Finset.lt_inf'_iff _).2 fun i _ => hm i,
        fun i t => (Finset.inf'_le _ (Finset.mem_univ i)).trans (hmC i t)⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ i t, ‖deriv (C i) t‖ ≤ M := by
    obtain ⟨M, hM⟩ := ((finite_univ (α := Fin n)).isCompact_biUnion fun i _ =>
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (hd i))).isBounded.exists_norm_le
    refine ⟨M, fun i t => ?_⟩
    obtain ⟨y, hy, hy'⟩ := (hp i).exists_mem_Ico₀ one_pos t
    rw [hy']
    exact hM _ (mem_iUnion₂.2 ⟨i, mem_univ i, y, ⟨hy.1, hy.2.le⟩, rfl⟩)
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ i, ∀ u v, |u - v| < δ → ‖deriv (C i) u - deriv (C i) v‖ ≤
    m / 4 :=
      by
    have hK : ∀ i, ∃ δ > 0, ∀ u v, |u - v| < δ → ‖deriv (C i) u - deriv (C i) v‖ ≤ m / 4 :=
        fun i => by
      obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
        ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
          (hd i).continuousOn) (m / 4) (by positivity)
      refine ⟨min δ 1, lt_min hδ one_pos, fun u v huv => ?_⟩
      have h1 := abs_lt.1 (huv.trans_le (min_le_right _ _))
      have a := Int.floor_le v
      have b := Int.lt_floor_add_one v
      rw [← (hp i).sub_int_mul_eq ⌊v⌋ (x := u), ← (hp i).sub_int_mul_eq ⌊v⌋ (x := v), mul_one]
      rw [← dist_eq_norm]
      refine (hu _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ ?_).le
      rw [Real.dist_eq, show u - ⌊v⌋ - (v - ⌊v⌋) = u - v by ring]
      exact huv.trans_le (min_le_left _ _)
    choose δ hδ hδC using hK
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ,
        (Finset.lt_inf'_iff _).2 fun i _ => hδ i,
        fun i u v huv => hδC i u v (huv.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))⟩
  set η := min (min (δ / 2) (1 / 2)) (r / (|M| + m + 1)) with hη
  have hη0 : 0 < η := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  refine ⟨m / 4, by positivity, η, hη0, (min_le_left _ _).trans (min_le_right _ _),
    fun V hV hVC i s t hst => ?_⟩
  have hb : ∀ u ∈ uIcc s t, ‖deriv (V i) u - deriv (C i) s‖ ≤ m / 2 := fun u hu => by
    have hus : |u - s| < δ := by
      have : η ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : |u - s| ≤ |t - s| := abs_sub_left_of_mem_uIcc hu
      linarith
    calc _ = ‖deriv (V i) u - deriv (C i) u + (deriv (C i) u - deriv (C i) s)‖ := by abel_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hVC i u, hδC i u s hus])
  have hlin := norm_sub_sub_smul_le (hV i) hb
  refine ⟨?_, fun he => ?_⟩
  · have hts : ‖(t - s) • deriv (C i) s‖ ≤ |t - s| * |M| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hM i s).trans (le_abs_self M)) (abs_nonneg _)
    calc ‖V i t - V i s‖ = ‖V i t - V i s - (t - s) • deriv (C i) s + (t - s) • deriv (C i) s‖ := by
          rw [sub_add_cancel]
      _ ≤ (|M| + m / 2) * |t - s| := (norm_add_le _ _).trans (by linarith)
      _ ≤ (|M| + m / 2) * η := mul_le_mul_of_nonneg_left hst (by positivity)
      _ < (|M| + m + 1) * η := by
          exact mul_lt_mul_of_pos_right (by linarith) hη0
      _ ≤ r := by
          rw [← le_div_iff₀' (by positivity)]
          exact min_le_right _ _
  · rw [he, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at hlin
    by_contra hne
    have hpos : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hne)
    nlinarith [hmC i s]

/-- Curves that are immersed and, modulo a discrete group of translations, simple and disjoint
stay so under perturbations small with their first derivative. -/
theorem exists_pos_forall_injective {Γ : AddSubgroup W} (hΓ : IsClosed (Γ : Set W)) {r : ℝ}
    (hr : 0 < r) (hsep : ∀ g ∈ Γ, ‖g‖ < r → g = 0) (hC : ∀ i, ContDiff ℝ 1 (C i))
    (hw : ∀ i, w i ∈ Γ) (hper : ∀ i t, C i (t + 1) = C i t + w i)
    (himm : ∀ i t, deriv (C i) t ≠ 0)
    (hinj : ∀ i j s t, C j t - C i s ∈ Γ → i = j ∧ ∃ k : ℤ, t = s + k) :
    ∃ ε > 0, ∀ V : Fin n → ℝ → W, (∀ i, Differentiable ℝ (V i)) →
      (∀ i t, V i (t + 1) = V i t + w i) →
      (∀ i t, ‖V i t - C i t‖ ≤ ε ∧ ‖deriv (V i) t - deriv (C i) t‖ ≤ ε) →
      ∀ i j s t, V j t - V i s ∈ Γ → i = j ∧ ∃ k : ℤ, t = s + k := by
  obtain ⟨ε₁, hε₁, η, hη, hη2, hloc⟩ := exists_pos_locally_injective hC hper himm hr
  obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ > 0, ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (i ≠ j ∨ η ≤ |t - s| ∧ |t - s| ≤ 1 - η) → ρ ≤ infDist (C j t - C i s) Γ := by
    let K : Fin n × Fin n → Set (ℝ × ℝ) := fun p => Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
      {q | p.1 ≠ p.2 ∨ η ≤ |q.2 - q.1| ∧ |q.2 - q.1| ≤ 1 - η}
    let f : Fin n × Fin n → ℝ × ℝ → ℝ := fun p q => infDist (C p.2 q.2 - C p.1 q.1) Γ
    have hKc : ∀ p, IsCompact (K p) := fun p =>
      (isCompact_Icc.prod isCompact_Icc).inter_right <| by
        by_cases hp : p.1 = p.2
        · simp only [hp, ne_eq, not_true_eq_false, false_or]
          exact (isClosed_le (g := fun q : ℝ × ℝ => |q.2 - q.1|) continuous_const
            (by fun_prop)).inter
            (isClosed_le (f := fun q : ℝ × ℝ => |q.2 - q.1|) (by fun_prop) continuous_const)
        · simp [hp]
    have hpos : ∀ p, ∀ q ∈ K p, 0 < f p q := fun p q hq => by
      refine (hΓ.notMem_iff_infDist_pos ⟨0, Γ.zero_mem⟩).1 fun hmem => ?_
      obtain ⟨hpeq, k, hk⟩ := hinj _ _ _ _ hmem
      rcases hq.2 with h | ⟨h1, h2⟩
      · exact h hpeq
      · rw [show q.2 - q.1 = (k : ℝ) by linarith, ← Int.cast_abs] at h1 h2
        have h3 : |k| < 1 := mod_cast (lt_of_le_of_lt h2 (by linarith) : ((|k| : ℤ) : ℝ) < 1)
        have h4 : 0 < |k| := mod_cast (lt_of_lt_of_le hη h1 : (0 : ℝ) < ((|k| : ℤ) : ℝ))
        omega
    have hf : ∀ p, Continuous (f p) := fun p => (continuous_infDist_pt _).comp
      (((hC p.2).continuous.comp continuous_snd).sub ((hC p.1).continuous.comp continuous_fst))
    have hb : ∀ p, ∃ ρ > 0, ∀ q ∈ K p, ρ ≤ f p q := fun p => by
      obtain ⟨ρ, hρ, h⟩ := (hKc p).exists_forall_le' (hf p).continuousOn (hpos p)
      exact ⟨ρ, hρ, h⟩
    choose ρ hρ hρf using hb
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρ,
        (Finset.lt_inf'_iff _).2 fun p _ => hρ p,
        fun i j s hs t ht hcase => (Finset.inf'_le _ (Finset.mem_univ (i, j))).trans
          (hρf (i, j) (s, t) ⟨⟨hs, ht⟩, hcase⟩)⟩
  refine ⟨min ε₁ (ρ / 3), lt_min hε₁ (by positivity), fun V hV hVper hVC => ?_⟩
  have hnear := hloc V hV fun i t => (hVC i t).2.trans (min_le_left _ _)
  have hclose : ∀ i (t : ℝ) (k : ℤ) (u : ℝ), |u - t - k| ≤ η → V i u - V i t ∈ Γ → u = t + k :=
    fun i t k u hk hmem => by
      have hu : V i (u - k) = V i u - k • w i := by
        have := apply_add_intCast_of_period (hVper i) (u - k) k
        rw [sub_add_cancel] at this
        exact eq_sub_of_add_eq this.symm
      obtain ⟨hsmall, hzero⟩ := hnear i t (u - k) (by rwa [show u - k - t = u - t - k by ring])
      have hmem' : V i (u - k) - V i t ∈ Γ := by
        rw [hu, sub_right_comm]
        exact Γ.sub_mem hmem (Γ.zsmul_mem (hw i) k)
      linarith [hzero (sub_eq_zero.1 (hsep _ hmem' hsmall))]
  intro i j s t hmem
  by_cases h : i = j ∧ ∃ k : ℤ, |t - s - k| ≤ η
  · obtain ⟨rfl, k, hk⟩ := h
    exact ⟨rfl, k, hclose i s k t hk hmem⟩
  · exfalso
    set a := ⌊s⌋
    set b := ⌊t⌋
    set s₀ := s - a
    set t₀ := t - b
    have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩
    have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have es : V i s = V i s₀ + a • w i := by
      rw [← apply_add_intCast_of_period (hVper i), sub_add_cancel]
    have et : V j t = V j t₀ + b • w j := by
      rw [← apply_add_intCast_of_period (hVper j), sub_add_cancel]
    have hmem₀ : V j t₀ - V i s₀ ∈ Γ := by
      rw [show V j t₀ - V i s₀ = V j t - V i s - (b • w j - a • w i) by rw [es, et]; abel]
      exact Γ.sub_mem hmem (Γ.sub_mem (Γ.zsmul_mem (hw j) b) (Γ.zsmul_mem (hw i) a))
    have hcase : i ≠ j ∨ η ≤ |t₀ - s₀| ∧ |t₀ - s₀| ≤ 1 - η := by
      by_contra hc
      push Not at hc
      obtain ⟨hij, hc⟩ := hc
      refine h ⟨hij, ?_⟩
      by_cases h1 : η ≤ |t₀ - s₀|
      · have h2 := hc h1
        rcases le_total 0 (t₀ - s₀) with h3 | h3
        · rw [abs_of_nonneg h3] at h2
          refine ⟨b - a + 1, abs_le.2 ?_⟩
          push_cast
          constructor <;> linarith [hs₀.1, ht₀.2]
        · rw [abs_of_nonpos h3] at h2
          refine ⟨b - a - 1, abs_le.2 ?_⟩
          push_cast
          constructor <;> linarith [hs₀.2, ht₀.1]
      · refine ⟨b - a, ?_⟩
        push_cast
        rw [show t - s - ((b : ℝ) - a) = t₀ - s₀ by ring]
        exact (not_le.1 h1).le
    have hd := infDist_le_dist_of_mem (x := C j t₀ - C i s₀) hmem₀
    have hle : dist (C j t₀ - C i s₀) (V j t₀ - V i s₀) ≤ 2 * (ρ / 3) := by
      rw [dist_eq_norm, sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_sub_rev, norm_sub_rev (C i s₀)]
      linarith [(hVC j t₀).1, (hVC i s₀).1, min_le_right ε₁ (ρ / 3)]
    linarith [hfar i j s₀ hs₀ t₀ ht₀ hcase]

end Canon
