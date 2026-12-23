/-
Hills which suit two data of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.MonopoleFloer.Push.Hill
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteClasses

/-!
# Hills which suit a datum

The critical points of a regular datum have finitely many bounded rates, so countably many rates.
So there are hills of any height and depth such that no critical point on the boundary becomes
degenerate or lies at the top or the end of the inner slope, and the same hill does for two data.
If the hill is low, then no rate of an unstable critical point lies on its outer slope.

## Main results

* `MonopoleFloer.finite_rate`, `MonopoleFloer.countable_rate`: the rates.
* `MonopoleFloer.exists_isHillProfile_notMem`: hills whose levels avoid a countable set.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isHillFor`: the hill.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isLowHill`: a low hill.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace MonopoleFloer

section Rates

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)

include hu hu0 hq hc

/-- Critical points have finitely many bounded rates if they are non-degenerate. -/
theorem finite_rate (κ : ℝ) :
    (rate he u q '' {c | IsCriticalPoint he u q c} ∩ Icc (-κ) κ).Finite := by
  let f (s : CriticalClass he u q) : ℝ := rate he u q (Quot.out s).1
  refine ((finite_criticalClass hu hu0 hq hc κ).image f).subset ?_
  rintro _ ⟨⟨c, h, rfl⟩, h1⟩
  exact ⟨Quot.mk _ ⟨c, h⟩, ⟨c, ⟨h, rfl⟩, abs_le.2 h1⟩,
    (CriticalClass.IsRepresentedBy.rate_eq hu hu0 hq ⟨h, rfl⟩ ⟨_, Quot.out_eq _⟩).2⟩

/-- **Critical points have countably many rates** if they are non-degenerate. -/
theorem countable_rate : (rate he u q '' {c | IsCriticalPoint he u q c}).Countable := by
  refine (countable_iUnion fun n : ℕ => (finite_rate hu hu0 hq hc n).countable).mono fun x hx => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact mem_iUnion.2 ⟨n, hx, abs_le.1 hn⟩

/-- The negative rates are bounded away from zero. -/
theorem eventually_rate_notMem : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ c, IsCriticalPoint he u q c →
    rate he u q c ∉ Ioo (-κ) 0 := by
  have h1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ x ∈ rate he u q '' {c | IsCriticalPoint he u q c} ∩ Icc (-1) 1,
      x < 0 → κ < -x := (eventually_all_finite (finite_rate hu hu0 hq hc 1)).2 fun x _ => by
    by_cases hx : x < 0
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (neg_pos.2 hx))).mono
        fun _ h _ => h
    · exact .of_forall fun _ h => absurd h hx
  filter_upwards [h1, eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)] with κ
    h1 h2 c hc h3
  linarith [h3.1, h1 _ ⟨⟨c, hc, rfl⟩, by linarith [h3.1], by linarith [h3.2]⟩ h3.2]

end Rates

/-- The value of a hill at zero can be changed. -/
theorem IsHillProfile.lower {k : ℝ → ℝ} {C K : ℝ} (h : IsHillProfile k C K) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ k', IsHillProfile k' C K ∧ k' 0 = k 0 - ε := by
  let g (x : ℝ) : ℝ := ε * Real.smoothTransition (8 * x) - ε
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).sub
      contDiff_const
  have h0 (x : ℝ) (hx : 1 / 8 ≤ x) : g x = 0 := by
    simp only [g]
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, sub_self]
  have h1 : Monotone g := fun x y hxy => sub_le_sub_right
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) hε) ε
  have h2 (x : ℝ) : deriv (k + g) x = deriv k x + deriv g x :=
    deriv_add (h.contDiff.differentiable (by simp) x) (hg.differentiable (by simp) x)
  refine ⟨k + g, ⟨h.contDiff.add hg, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩, ?_⟩
  · rw [Pi.add_apply, h.eq_zero x hx, h0 x (by linarith), add_zero]
  · have h3 : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ici_mem_nhds (show 1 / 8 < x by linarith [hx.1])] with y hy using h0 y hy
    rw [h2, h3.deriv_eq, deriv_const, add_zero]
    exact h.deriv_neg x hx
  · exact (h2 x).symm ▸ add_pos_of_pos_of_nonneg (h.deriv_pos x hx) h1.deriv_nonneg
  · rw [Pi.add_apply, h.apply_half, h0 _ (by norm_num), add_zero]
  · rw [Pi.add_apply, h.apply_quarter, h0 _ (by norm_num), add_zero]
  · simp only [Pi.add_apply, g]
    rw [mul_zero, Real.smoothTransition.zero, mul_zero, zero_sub, sub_eq_add_neg]

/-- **Hills whose levels avoid a countable set**, with heights in a given interval. -/
theorem exists_isHillProfile_notMem {S : Set ℝ} (hS : S.Countable) (R : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : ∃ k C, ∃ K ∈ Ioo a b, R ≤ C ∧ IsHillProfile k C K ∧
      ∀ x ∈ ({0, 1 / 4, 1 / 2} : Set ℝ), -k x ∉ S := by
  obtain ⟨C, hC, hRC⟩ := (hS.dense_compl ℝ).exists_gt (max R 0)
  obtain ⟨K, hK, hKb, hKa⟩ := (hS.dense_compl ℝ).exists_between (neg_lt_neg hab)
  obtain ⟨hRC, hC0⟩ := max_lt_iff.1 hRC
  obtain ⟨k₀, hk₀⟩ := exists_isHillProfile hC0 (ha.trans_lt (lt_neg_of_lt_neg hKa))
  obtain ⟨z, hz, hkz⟩ := (hS.dense_compl ℝ).exists_gt (-k₀ 0)
  obtain ⟨k, hk, h1⟩ := hk₀.lower (ε := z + k₀ 0) (by linarith)
  refine ⟨k, C, -K, ⟨lt_neg_of_lt_neg hKa, neg_lt_of_neg_lt hKb⟩, hRC.le, hk, ?_⟩
  rintro x (rfl | rfl | rfl)
  · rwa [h1, sub_add_cancel_right, neg_neg]
  · rwa [hk.apply_quarter, neg_neg]
  · rwa [hk.apply_half, neg_neg]

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D D' : SliceDatum} (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (ha' : IsAdmissiblePerturbation D'.isLocalFrameOn D'.field D'.perturbation) (R : ℝ)

include ha ha'

/-- There are hills for two data of any depth, with heights in any interval. -/
private theorem exists_isHillFor_mem_Ioo {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) :
    ∃ k C, ∃ K ∈ Ioo a b, R ≤ C ∧ IsHillProfile k C K ∧
      ∀ r ≤ min C K, D.IsHillFor r k ∧ D'.IsHillFor r k := by
  obtain ⟨k, C, K, hK, hC, hk, h⟩ := exists_isHillProfile_notMem
    ((countable_rate D.contMDiff_field D.field_ne_zero D.isTame ha.1).union
      (countable_rate D'.contMDiff_field D'.field_ne_zero D'.isTame ha'.1)) R h0 hab
  refine ⟨k, C, K, hK, hC, hk, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.1 hr
  exact ⟨⟨⟨C, K, h1, h2, hk⟩, fun c hc _ x hx h1 => h x hx (Or.inl ⟨c, hc, h1⟩)⟩,
    ⟨C, K, h1, h2, hk⟩, fun c hc _ x hx h1 => h x hx (Or.inr ⟨c, hc, h1⟩)⟩

/-- **There are hills for two data** of any height and depth. -/
theorem exists_isHillFor : ∃ k, D.IsHillFor R k ∧ D'.IsHillFor R k := by
  obtain ⟨k, C, K, hK, hC, -, h⟩ :=
    exists_isHillFor_mem_Ioo ha ha' R (le_max_right R 0) (lt_add_one _)
  exact ⟨k, h R (le_min hC ((le_max_left _ _).trans hK.1.le))⟩

/-- **There are low hills for two data** of any depth: their heights are less than the absolute
values of all negative rates. -/
theorem exists_isLowHill : ∃ k C K, R ≤ C ∧ IsHillProfile k C K ∧ D.IsHillFor 0 k ∧
    D'.IsHillFor 0 k ∧
      (∀ c, IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c →
        rate D.isLocalFrameOn D.field D.perturbation c ∉ Ioo (-K) 0) ∧
      ∀ c, IsCriticalPoint D'.isLocalFrameOn D'.field D'.perturbation c →
        rate D'.isLocalFrameOn D'.field D'.perturbation c ∉ Ioo (-K) 0 := by
  obtain ⟨κ, ⟨h1, h2⟩, hκ⟩ :=
    (((eventually_rate_notMem D.contMDiff_field D.field_ne_zero D.isTame ha.1).and
      (eventually_rate_notMem D'.contMDiff_field D'.field_ne_zero D'.isTame ha'.1)).and
        self_mem_nhdsWithin).exists
  obtain ⟨k, C, K, hK, hC, hk, h⟩ := exists_isHillFor_mem_Ioo ha ha' (max R 0) le_rfl hκ
  obtain ⟨h3, h4⟩ := h 0 (le_min ((le_max_right _ _).trans hC) hK.1.le)
  exact ⟨k, C, K, (le_max_left _ _).trans hC, hk, h3, h4,
    fun c hc h5 => h1 c hc ⟨(neg_lt_neg hK.2).trans h5.1, h5.2⟩,
    fun c hc h5 => h2 c hc ⟨(neg_lt_neg hK.2).trans h5.1, h5.2⟩⟩

end FurtherProofs.MonopoleKnot.SliceDatum
