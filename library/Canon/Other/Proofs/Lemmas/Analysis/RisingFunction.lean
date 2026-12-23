import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Functions rising along a direction

A function rises at a point along a vector `v` when, nearby, every short step in a direction near
`v` raises it at a positive rate. No derivative is needed: the notion applies to piecewise smooth
functions, passes through strictly differentiable maps, is a convex condition on `v`, and survives
mollification, which turns it into a positive directional derivative.

## Main results

* `RisesWithinAt.of_cover`: rising on each closed piece of a finite cover gives rising;
* `convex_setOf_risesWithinAt`: the directions along which a function rises form a convex set;
* `RisesWithinAt.comp_hasStrictFDerivAt`: composition with a strictly differentiable map;
* `RisesWithinAt.exists_contDiff_near`: smooth functions near a rising one increase along `v`.
-/

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Convolution

noncomputable section

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → ℝ} {v : E} {s : Set E} {x : E}

/-- Near `x`, every step within `s` in a direction near `v` raises `g` at a positive rate. -/
def RisesWithinAt (g : E → ℝ) (v : E) (s : Set E) (x : E) : Prop :=
  ∃ ε > 0, ∃ κ > 0, ∀ (a : ℝ) (y u : E), 0 ≤ a → y ∈ s → y + a • u ∈ s →
    dist y x < ε → dist (y + a • u) x < ε → dist u v ≤ ε → g y + κ * a ≤ g (y + a • u)

/-- Rising is inherited by smaller sets. -/
theorem RisesWithinAt.mono (h : RisesWithinAt g v s x) {t : Set E} (hts : t ⊆ s) :
    RisesWithinAt g v t x := by
  obtain ⟨ε, hε, κ, hκ, h⟩ := h
  exact ⟨ε, hε, κ, hκ, fun a y u ha hy hy' => h a y u ha (hts hy) (hts hy')⟩

/-- Rising depends only on the function near the point. -/
theorem RisesWithinAt.congr (h : RisesWithinAt g v s x) {f : E → ℝ}
    (hf : f =ᶠ[𝓝[s] x] g) : RisesWithinAt f v s x := by
  obtain ⟨ε, hε, κ, hκ, h⟩ := h
  obtain ⟨δ, hδ, hδf⟩ := Metric.mem_nhdsWithin_iff.1 hf
  refine ⟨min ε δ, lt_min hε hδ, κ, hκ, fun a y u ha hy hy' hd hd' hu => ?_⟩
  rw [show f y = g y from hδf ⟨hd.trans_le (min_le_right _ _), hy⟩,
    show f (y + a • u) = g (y + a • u) from hδf ⟨hd'.trans_le (min_le_right _ _), hy'⟩]
  exact h a y u ha hy hy' (hd.trans_le (min_le_left _ _)) (hd'.trans_le (min_le_left _ _))
    (hu.trans (min_le_left _ _))

/-- Rising at a point along a vector is an open condition on both. -/
theorem RisesWithinAt.eventually (h : RisesWithinAt g v s x) :
    ∀ᶠ p in 𝓝 (x, v), RisesWithinAt g p.2 s p.1 := by
  obtain ⟨ε, hε, κ, hκ, h⟩ := h
  filter_upwards [prod_mem_nhds (ball_mem_nhds x (half_pos hε)) (ball_mem_nhds v (half_pos hε))]
    with p hp
  refine ⟨ε / 2, half_pos hε, κ, hκ, fun a y u ha hy hy' hd hd' hu => h a y u ha hy hy' ?_ ?_ ?_⟩
  · linarith [dist_triangle y p.1 x, show dist p.1 x < ε / 2 from hp.1]
  · linarith [dist_triangle (y + a • u) p.1 x, show dist p.1 x < ε / 2 from hp.1]
  · linarith [dist_triangle u p.2 v, show dist p.2 v < ε / 2 from hp.2]

/-- A continuous function of an interval which rises at a rate `κ` between points of one member
of a finite closed cover rises at that rate throughout. -/
theorem add_mul_le_of_closed_cover {ι : Type*} [Finite ι] {a b κ : ℝ} {φ : ℝ → ℝ} {T : ι → Set ℝ}
    (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b)) (hT : ∀ i, IsClosed (T i))
    (hcov : Icc a b ⊆ ⋃ i, T i)
    (h : ∀ i, ∀ t ∈ T i ∩ Icc a b, ∀ t' ∈ T i ∩ Icc a b, t ≤ t' → φ t + κ * (t' - t) ≤ φ t') :
    φ a + κ * (b - a) ≤ φ b := by
  set S : Set ℝ := {t | t ∈ Icc a b ∧ φ a + κ * (t - a) ≤ φ t}
  have hS : IsClosed (S ∩ Icc a b) := by
    have : S ∩ Icc a b = Icc a b ∩ (fun t => φ t - κ * (t - a)) ⁻¹' Ici (φ a) :=
      Set.ext fun t => by
        simp only [S, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici, le_sub_iff_add_le]
        tauto
    rw [this]
    exact (hφ.sub (Continuous.continuousOn (by fun_prop))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  refine (hS.Icc_subset_of_forall_mem_nhdsWithin ⟨left_mem_Icc.2 hab, by simp⟩ ?_
    (right_mem_Icc.2 hab)).2
  rintro t ⟨⟨-, ht⟩, hta, htb⟩
  have hnear : ∀ᶠ t' in 𝓝 t, ∀ i, t' ∈ T i → t ∈ T i :=
    eventually_all.2 fun i => by
      by_cases hi : t ∈ T i
      · exact Eventually.of_forall fun _ _ => hi
      · filter_upwards [(hT i).isOpen_compl.mem_nhds hi] with t' ht' h' using absurd h' ht'
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, Ioc_mem_nhdsGT htb] with t' ht' hmem
  have hI : t' ∈ Icc a b := ⟨hta.trans hmem.1.le, hmem.2⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hI)
  have hstep := h i t ⟨ht' i hi, hta, htb.le⟩ t' ⟨hi, hI⟩ hmem.1.le
  refine ⟨hI, ?_⟩
  nlinarith

/-- A continuous function rises at a point if it rises there on each of finitely many closed sets
which cover a neighbourhood of it and contain it. -/
theorem RisesWithinAt.of_cover {ι : Type*} [Finite ι] {A : ι → Set E} {O : Set E}
    (hO : O ∈ 𝓝 x) (hg : ContinuousOn g O) (hA : ∀ i, IsClosed (A i)) (hcov : O ⊆ ⋃ i, A i)
    (h : ∀ i, x ∈ A i → RisesWithinAt g v (A i) x) : RisesWithinAt g v univ x := by
  classical
  have := Fintype.ofFinite ι
  have h' : ∀ i, ∃ ε > 0, ∃ κ > 0, ∀ (a : ℝ) (y u : E), 0 ≤ a → y ∈ A i → y + a • u ∈ A i →
      dist y x < ε → dist (y + a • u) x < ε → dist u v ≤ ε → g y + κ * a ≤ g (y + a • u) := by
    intro i
    by_cases hi : x ∈ A i
    · exact h i hi
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hA i).isOpen_compl x hi
      exact ⟨ε, hε, 1, one_pos, fun a y u _ hy _ hd _ _ => absurd hy (hball hd)⟩
  choose ε hε κ hκ hstep using h'
  obtain ⟨δ₀, hδ₀, hδO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨δ, hδ, hδle, hδ₀'⟩ : ∃ δ > 0, (∀ i, δ ≤ ε i) ∧ δ ≤ δ₀ := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨δ₀, hδ₀, fun i => isEmptyElim i, le_rfl⟩
    · refine ⟨min δ₀ (Finset.univ.inf' Finset.univ_nonempty ε), lt_min hδ₀ ?_, fun i => ?_,
        min_le_left _ _⟩
      · exact (Finset.lt_inf'_iff _).2 fun i _ => hε i
      · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  obtain ⟨K, hK, hKle⟩ : ∃ K > 0, ∀ i, K ≤ κ i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty κ, (Finset.lt_inf'_iff _).2 fun i _ => hκ i,
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  refine ⟨δ, hδ, K, hK, fun a y u ha _ _ hd hd' hu => ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp
  have hseg : ∀ t ∈ Icc (0 : ℝ) a, dist (y + t • u) x < δ := fun t ht => by
    have : y + t • u = (1 - t / a) • y + (t / a) • (y + a • u) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ ha.ne', ← add_assoc, ← add_smul]
      simp
    rw [this]
    exact (convex_ball x δ) (mem_ball.2 hd) (mem_ball.2 hd')
      (sub_nonneg.2 ((div_le_one ha).2 ht.2)) (div_nonneg ht.1 ha.le) (by ring)
  have hmaps : MapsTo (fun t : ℝ => y + t • u) (Icc 0 a) O := fun t ht =>
    hδO (mem_ball.2 ((hseg t ht).trans_le hδ₀'))
  have key := add_mul_le_of_closed_cover (κ := K) (φ := fun t => g (y + t • u))
    (T := fun i => (fun t : ℝ => y + t • u) ⁻¹' A i) ha.le
    (hg.comp (Continuous.continuousOn (by fun_prop)) hmaps)
    (fun i => (hA i).preimage (by fun_prop)) (fun t ht => by
      simpa [mem_iUnion] using hcov (hmaps ht)) fun i t ht t' ht' htt' => by
        have heq : y + t • u + (t' - t) • u = y + t' • u := by
          rw [add_assoc, ← add_smul, add_sub_cancel]
        have := hstep i (t' - t) (y + t • u) u (sub_nonneg.2 htt') ht.1 (heq ▸ ht'.1)
          ((hseg t ht.2).trans_le (hδle i)) (heq ▸ (hseg t' ht'.2).trans_le (hδle i))
          (hu.trans (hδle i))
        rw [heq] at this
        refine le_trans ?_ this
        gcongr
        exact hKle i
  simpa using key

/-- The directions along which a function rises at a point form a convex set. -/
theorem convex_setOf_risesWithinAt (g : E → ℝ) (x : E) :
    Convex ℝ {v | RisesWithinAt g v univ x} := by
  rintro v ⟨ε₁, hε₁, κ₁, hκ₁, h₁⟩ w ⟨ε₂, hε₂, κ₂, hκ₂, h₂⟩ α β hα hβ hαβ
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set κ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  refine ⟨ε / 2, half_pos hε, κ, hκ, fun a y u ha _ _ hd hd' hu => ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp
  set d := u - (α • v + β • w)
  have hdn : ‖d‖ ≤ ε / 2 := by rwa [dist_eq_norm] at hu
  obtain ⟨n, hn⟩ := exists_nat_gt (a * (‖v‖ + ε) / (ε / 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  set h := a / n
  have hh : 0 < h := div_pos ha hn0
  have hsmall : h * (‖v‖ + ε) < ε / 2 := by
    rw [div_lt_iff₀ (half_pos hε)] at hn
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn0]
    linarith
  have hin : ∀ t ∈ Icc (0 : ℝ) a, dist (y + t • u) x < ε / 2 := fun t ht => by
    have : y + t • u = (1 - t / a) • y + (t / a) • (y + a • u) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ ha.ne', ← add_assoc, ← add_smul]
      simp
    rw [this]
    exact (convex_ball x (ε / 2)) (mem_ball.2 hd) (mem_ball.2 hd')
      (sub_nonneg.2 ((div_le_one ha).2 ht.2)) (div_nonneg ht.1 ha.le) (by ring)
  have hαh : 0 ≤ α * h := by positivity
  have hstep : ∀ t, 0 ≤ t → t + h ≤ a → g (y + t • u) + κ * h ≤ g (y + (t + h) • u) := by
    intro t ht hta
    have hmid : dist (y + t • u + (α * h) • (v + d)) x < ε := by
      have h1 : dist (y + t • u + (α * h) • (v + d)) (y + t • u) ≤ h * (‖v‖ + ε) := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hαh]
        have : ‖v + d‖ ≤ ‖v‖ + ε := (norm_add_le _ _).trans (by linarith)
        exact mul_le_mul (mul_le_of_le_one_left hh.le (by linarith)) this (norm_nonneg _) hh.le
      linarith [dist_triangle (y + t • u + (α * h) • (v + d)) (y + t • u) x,
        hin t ⟨ht, by linarith⟩]
    have hend : y + t • u + (α * h) • (v + d) + (β * h) • (w + d) = y + (t + h) • u := by
      have : (α * h) • (v + d) + (β * h) • (w + d) = h • u := by
        have hu' : u = α • (v + d) + β • (w + d) := by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hαβ, one_smul]
          simp [d]
        conv_rhs => rw [hu']
        simp only [smul_add, smul_smul, mul_comm h]
      rw [add_assoc, this, add_assoc, ← add_smul]
    have hεle₁ : ε ≤ ε₁ := min_le_left _ _
    have hεle₂ : ε ≤ ε₂ := min_le_right _ _
    have ha1 := h₁ (α * h) (y + t • u) (v + d) hαh trivial trivial
      (by linarith [hin t ⟨ht, by linarith⟩]) (hmid.trans_le hεle₁)
      (by rw [dist_eq_norm, add_sub_cancel_left]; linarith)
    have ha2 := h₂ (β * h) (y + t • u + (α * h) • (v + d)) (w + d) (by positivity) trivial trivial
      (hmid.trans_le hεle₂) (by rw [hend]; linarith [hin (t + h) ⟨by linarith, hta⟩])
      (by rw [dist_eq_norm, add_sub_cancel_left]; linarith)
    rw [hend] at ha2
    have hk1 : κ * (α * h) ≤ κ₁ * (α * h) := mul_le_mul_of_nonneg_right (min_le_left _ _) hαh
    have hk2 : κ * (β * h) ≤ κ₂ * (β * h) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have : κ * (α * h) + κ * (β * h) = κ * h := by rw [← mul_add, ← add_mul, hαβ, one_mul]
    linarith
  have hnh : (n : ℝ) * h = a := mul_div_cancel₀ _ hn0.ne'
  have hiter : ∀ k : ℕ, k ≤ n → g y + κ * (k * h) ≤ g (y + ((k : ℝ) * h) • u) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hk' : ((k : ℝ) + 1) * h ≤ a := hnh ▸ by gcongr; exact_mod_cast hk
      have := hstep ((k : ℝ) * h) (by positivity) (by linarith)
      have := ih (Nat.le_of_succ_le hk)
      push_cast
      rw [add_mul, one_mul, mul_add κ]
      linarith
  simpa [hnh] using hiter n le_rfl

/-- Rising passes through a strictly differentiable map. -/
theorem RisesWithinAt.comp_hasStrictFDerivAt {φ : F → E} {L : F →L[ℝ] E} {z w : F}
    (h : RisesWithinAt g (L w) s (φ z)) (hφ : HasStrictFDerivAt φ L z) :
    RisesWithinAt (g ∘ φ) w (φ ⁻¹' s) z := by
  obtain ⟨ε, hε, κ, hκ, h⟩ := h
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, η * (‖L‖ + ‖w‖ + 2) ≤ ε := by
    refine ⟨ε / (‖L‖ + ‖w‖ + 2), by positivity, le_of_eq ?_⟩
    field_simp
  have h1 : ∀ᶠ p in 𝓝 (z, z), ‖φ p.1 - φ p.2 - L (p.1 - p.2)‖ ≤ η * ‖p.1 - p.2‖ :=
    hφ.isLittleO.def hη
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 hφ.continuousAt ε hε
  refine ⟨min (min δ₁ δ₂) (min η 1), by positivity, κ, hκ,
    fun a y u ha hy hy' hd hd' hu => ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp
  have hdy : dist y z < δ₁ ∧ dist y z < δ₂ :=
    ⟨hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hdy' : dist (y + a • u) z < δ₁ ∧ dist (y + a • u) z < δ₂ :=
    ⟨hd'.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      hd'.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hu1 : ‖u - w‖ ≤ η := by
    rw [← dist_eq_norm]; exact hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu2 : ‖u - w‖ ≤ 1 := by
    rw [← dist_eq_norm]; exact hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  set u' := a⁻¹ • (φ (y + a • u) - φ y)
  have heq : φ y + a • u' = φ (y + a • u) := by simp [u', smul_smul, ha.ne']
  have herr : ‖u' - L u‖ ≤ η * ‖u‖ := by
    have := h1 (y := (y + a • u, y)) (by simpa [Prod.dist_eq] using ⟨hdy'.1, hdy.1⟩)
    simp only [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ha.le] at this
    have e : u' - L u = a⁻¹ • (φ (y + a • u) - φ y - a • L u) := by
      simp only [u', smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), inv_mul_le_iff₀ ha]
    linarith
  have hu' : dist u' (L w) ≤ ε := by
    rw [dist_eq_norm]
    calc ‖u' - L w‖ ≤ ‖u' - L u‖ + ‖L (u - w)‖ := by
          rw [map_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η * (‖w‖ + 1) + ‖L‖ * η := by
          refine add_le_add (herr.trans ?_) ((L.le_opNorm _).trans ?_)
          · gcongr
            linarith [norm_sub_norm_le u w]
          · gcongr
      _ ≤ ε := by nlinarith
  have := h a (φ y) u' ha.le hy (heq ▸ hy') (h2 hdy.2) (heq ▸ h2 hdy'.2) hu'
  rwa [heq] at this

/-- A continuous function of an interval which rises at each of its points in the positive
direction is strictly increasing. -/
theorem strictMonoOn_of_risesWithinAt {φ : ℝ → ℝ} {a b : ℝ} (hφ : ContinuousOn φ (Icc a b))
    (h : ∀ t ∈ Icc a b, RisesWithinAt φ 1 (Icc a b) t) : StrictMonoOn φ (Icc a b) := by
  have hright : ∀ t ∈ Ico a b, ∀ᶠ t' in 𝓝[>] t, φ t < φ t' := by
    intro t ht
    obtain ⟨ε, hε, κ, hκ, hstep⟩ := h t (Ico_subset_Icc_self ht)
    filter_upwards [Ioo_mem_nhdsGT (lt_min ht.2 (lt_add_of_pos_right t hε))] with t' ht'
    obtain ⟨htb, htε⟩ := lt_min_iff.1 ht'.2
    have h2 := hstep (t' - t) t 1 (by linarith [ht'.1]) (Ico_subset_Icc_self ht)
      (by rw [smul_eq_mul, mul_one, add_sub_cancel]; exact ⟨by linarith [ht.1, ht'.1], htb.le⟩)
      (by simpa using hε)
      (by rw [smul_eq_mul, mul_one, add_sub_cancel, Real.dist_eq, abs_lt]
          constructor <;> linarith [ht'.1])
      (by simp [hε.le])
    rw [smul_eq_mul, mul_one, add_sub_cancel] at h2
    nlinarith [ht'.1]
  have hmono : ∀ c ∈ Icc a b, ∀ d ∈ Icc a b, c ≤ d → φ c ≤ φ d := by
    intro c hc d hd hcd
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc.1 hd.2
    have hS : IsClosed ({t | φ c ≤ φ t} ∩ Icc c d) := by
      rw [inter_comm]
      exact (hφ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact hS.Icc_subset_of_forall_mem_nhdsWithin (show φ c ≤ φ c from le_rfl) (fun t ht => by
      filter_upwards [hright t ⟨(hc.1.trans ht.2.1), ht.2.2.trans_le hd.2⟩] with t' ht'
      exact le_trans ht.1 ht'.le) (right_mem_Icc.2 hcd)
  intro c hc d hd hcd
  obtain ⟨t, ht, hct, htd⟩ := ((hright c ⟨hc.1, hcd.trans_le hd.2⟩).and
    (Ioo_mem_nhdsGT hcd)).exists
  exact ht.trans_le (hmono t ⟨hc.1.trans hct.le, htd.le.trans hd.2⟩ d hd htd.le)

/-- Near a point where a continuous function rises along `v` there are smooth functions as near
to it as wished which increase at a fixed positive rate along every vector near `v`. -/
theorem RisesWithinAt.exists_contDiff_near [FiniteDimensional ℝ E] (hg : Continuous g)
    (h : RisesWithinAt g v univ x) :
    ∃ r > 0, ∃ κ > 0, ∀ η > 0, ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      ∀ y ∈ ball x r, |f y - g y| ≤ η ∧ ∀ u ∈ ball v r, κ ≤ fderiv ℝ f y u := by
  obtain ⟨ε, hε, κ, hκ, hstep⟩ := h
  refine ⟨ε / 2, half_pos hε, κ, hκ, fun η hη => ?_⟩
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let b := Module.finBasis ℝ E
  let μ : Measure E := b.addHaar
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall x (ε + 1)).uniformContinuousOn_of_continuous hg.continuousOn) η hη
  let ρ := min (min δ (ε / 2)) 1
  have hρ : 0 < ρ := by positivity
  let φ : ContDiffBump (0 : E) := ⟨ρ / 2, ρ, half_pos hρ, by linarith⟩
  let f : E → ℝ := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hf : ContDiff ℝ ∞ f :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hg.locallyIntegrable
  refine ⟨f, hf, fun y hy => ⟨?_, fun u hu => ?_⟩⟩
  · rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hg.aestronglyMeasurable fun z hz => ?_
    have hz' : dist z y < ρ := hz
    refine hδu z ?_ y ?_ (hz'.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    · rw [mem_closedBall]
      linarith [dist_triangle z y x, mem_ball.1 hy, min_le_right (min δ (ε / 2)) 1]
    · rw [mem_closedBall]; linarith [mem_ball.1 hy]
  · have hinc : ∀ a ≥ 0, dist (y + a • u) x < ε / 2 → f y + κ * a ≤ f (y + a • u) := by
      intro a ha hd'
      have hexp : ∀ p, f p = ∫ t, φ.normed μ t • g (p - t) ∂μ := fun p => rfl
      have hint : ∀ p, Integrable (fun t => φ.normed μ t • g (p - t)) μ := fun p =>
        ((φ.contDiff_normed (n := 0)).continuous.smul
          (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          φ.hasCompactSupport_normed.smul_right
      have hint1 : Integrable (fun t => φ.normed μ t * (κ * a)) μ :=
        φ.integrable_normed.mul_const _
      have hle : ∀ t, φ.normed μ t • g (y - t) + φ.normed μ t * (κ * a) ≤
          φ.normed μ t • g (y + a • u - t) := by
        intro t
        by_cases ht : φ.normed μ t = 0
        · simp [ht]
        have ht' : ‖t‖ < ρ := by
          have : t ∈ Function.support (φ.normed μ) := ht
          rw [φ.support_normed_eq, mem_ball_zero_iff] at this
          exact this
        have hρε : ρ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have key := hstep a (y - t) u ha trivial trivial
          (by
            have : dist (y - t) y = ‖t‖ := by rw [dist_eq_norm]; simp
            linarith [dist_triangle (y - t) y x, mem_ball.1 hy])
          (by
            have : dist (y - t + a • u) (y + a • u) = ‖t‖ := by
              rw [dist_eq_norm, show y - t + a • u - (y + a • u) = -t by abel, norm_neg]
            linarith [dist_triangle (y - t + a • u) (y + a • u) x])
          (by linarith [mem_ball.1 hu])
        rw [show y - t + a • u = y + a • u - t by abel] at key
        simp only [smul_eq_mul, ← mul_add]
        exact mul_le_mul_of_nonneg_left key (φ.nonneg_normed t)
      have h2 := integral_mono ((hint y).add hint1) (hint (y + a • u)) hle
      simp only [Pi.add_apply] at h2
      rw [integral_add (hint y) hint1, integral_mul_const, φ.integral_normed, one_mul] at h2
      rw [hexp, hexp]
      exact h2
    have hd : HasDerivAt (fun a : ℝ => f (y + a • u)) (fderiv ℝ f y u) 0 := by
      have h0 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • u) := by
        simpa using ((hf.differentiable (by simp)) y).hasFDerivAt
      have h1 : HasDerivAt (fun a : ℝ => y + a • u) u 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y
      exact h0.comp_hasDerivAt (x := (0 : ℝ)) h1
    have hlim := hd.tendsto_slope_zero_right
    simp only [zero_add, zero_smul, add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    have hnear : ∀ᶠ a in 𝓝[>] (0 : ℝ), dist (y + a • u) x < ε / 2 := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      have hc : Tendsto (fun a : ℝ => y + a • u) (𝓝 0) (𝓝 y) := by
        have hc : Continuous fun a : ℝ => y + a • u := by fun_prop
        simpa using hc.tendsto 0
      exact hc.eventually (isOpen_ball.mem_nhds hy)
    filter_upwards [hnear, self_mem_nhdsWithin] with a ha hpos
    have hpos' : (0 : ℝ) < a := hpos
    rw [smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hpos']
    linarith [hinc a hpos'.le ha]

end Canon
