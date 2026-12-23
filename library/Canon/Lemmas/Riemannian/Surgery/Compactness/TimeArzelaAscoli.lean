/-
Subsequences of families in time that converge with all space derivatives.
-/
import Canon.Lemmas.Riemannian.Geometrisation.SmoothArzelaAscoli
import Canon.Lemmas.Riemannian.Surgery.Compactness.SliceDerivatives
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Smooth Arzelà-Ascoli for families depending on time

* `SmoothLimit.exists_Icc_mem_nhdsWithin`: a point of an interval has a neighbourhood in it that
  is a closed interval of positive length.
* `SmoothLimit.exists_subseq_tendsto_time`: families on `I × U` whose space derivatives of every
  order are eventually bounded and Lipschitz in time on compact subsets have a subsequence
  converging, with all space derivatives and uniformly on compact subsets, to a family that is
  smooth in space with jointly continuous derivatives.
-/

open Set Filter Metric Topology
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace SmoothLimit

/-- A point of an interval with more than one point has a closed interval of positive length as a
neighbourhood in the interval. -/
theorem exists_Icc_mem_nhdsWithin {I : Set ℝ} (hI : I.OrdConnected) (hI' : I.Nontrivial) {t : ℝ}
    (ht : t ∈ I) : ∃ b T, b < T ∧ t ∈ Icc b T ∧ Icc b T ⊆ I ∧ Icc b T ∈ 𝓝[I] t := by
  obtain ⟨b, hb, hbI, hbn⟩ : ∃ b, b ≤ t ∧ b ∈ I ∧ (b = t → ∀ x ∈ I, t ≤ x) := by
    by_cases h : ∀ x ∈ I, t ≤ x
    · exact ⟨t, le_rfl, ht, fun _ => h⟩
    · push Not at h
      obtain ⟨x, hx, hxt⟩ := h
      exact ⟨x, hxt.le, hx, fun e => absurd e hxt.ne⟩
  obtain ⟨T, hT, hTI, hTn⟩ : ∃ T, t ≤ T ∧ T ∈ I ∧ (T = t → ∀ x ∈ I, x ≤ t) := by
    by_cases h : ∀ x ∈ I, x ≤ t
    · exact ⟨t, le_rfl, ht, fun _ => h⟩
    · push Not at h
      obtain ⟨x, hx, hxt⟩ := h
      exact ⟨x, hxt.le, hx, fun e => absurd e hxt.ne'⟩
  have hbT : b < T := by
    refine lt_of_le_of_ne (hb.trans hT) fun e => ?_
    obtain ⟨x, hx, hxt⟩ := hI'.exists_ne t
    exact hxt (le_antisymm (hTn (by linarith) x hx) (hbn (by linarith) x hx))
  refine ⟨b, T, hbT, ⟨hb, hT⟩, hI.out hbI hTI, ?_⟩
  have hlo : ∀ᶠ x in 𝓝[I] t, b ≤ x := by
    rcases hb.lt_or_eq with h | h
    · exact Eventually.filter_mono nhdsWithin_le_nhds (Ici_mem_nhds h)
    · exact eventually_of_mem self_mem_nhdsWithin fun x hx => hb.trans (hbn h x hx)
  have hhi : ∀ᶠ x in 𝓝[I] t, x ≤ T := by
    rcases hT.lt_or_eq with h | h
    · exact Eventually.filter_mono nhdsWithin_le_nhds (Iic_mem_nhds h)
    · exact eventually_of_mem self_mem_nhdsWithin fun x hx => (hTn h.symm x hx).trans hT
  exact hlo.and hhi

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : Set E} {I : Set ℝ}
  {f : ℕ → ℝ → E → F}

/-- **Smooth Arzelà-Ascoli in time.**  Families that are eventually smooth on compact intervals
times an open set, with space derivatives of every order eventually bounded and Lipschitz in time
on compact subsets, have a subsequence converging with all space derivatives uniformly on compact
subsets of the product. -/
theorem exists_subseq_tendsto_time (hI : I.OrdConnected) (hI' : I.Nontrivial) (hU : IsOpen U)
    (hf : ∀ b T, b < T → Icc b T ⊆ I →
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (Function.uncurry (f k)) (Icc b T ×ˢ U))
    (hb : ∀ b T, b < T → Icc b T ⊆ I → ∀ K ⊆ U, IsCompact K → ∀ l, ∃ C, ∀ᶠ k in atTop, ∀ y ∈ K,
      (∀ t ∈ Icc b T, ‖iteratedFDeriv ℝ l (f k t) y‖ ≤ C) ∧
      ∀ s ∈ Icc b T, ∀ t ∈ Icc b T,
        ‖iteratedFDeriv ℝ l (f k t) y - iteratedFDeriv ℝ l (f k s) y‖ ≤ C * |t - s|) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → E → F), StrictMono φ ∧ (∀ t ∈ I, ContDiffOn ℝ ∞ (g t) U) ∧
      (∀ l, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ l (g p.1) p.2) (I ×ˢ U)) ∧
      ∀ b T, b < T → Icc b T ⊆ I → ∀ K ⊆ U, IsCompact K → ∀ l,
        TendstoUniformlyOn (fun k (p : ℝ × E) => iteratedFDeriv ℝ l (f (φ k) p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (g p.1) p.2) atTop (Icc b T ×ˢ K) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hsl : ∀ b T, b < T → Icc b T ⊆ I →
      ∀ᶠ k in atTop, ∀ t ∈ Icc b T, ContDiffOn ℝ ∞ (f k t) U := fun b T hbT hsub =>
    (hf b T hbT hsub).mono fun k hk t ht =>
      hk.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let q : ℕ → ℝ := fun m => (e m : ℝ)
  -- a subsequence converging at the rational times
  obtain ⟨φ, hφ, hP⟩ := SmoothConvergence.exists_diagonal_subseq
    (P := fun m φ => q m ∈ I → ∀ l, ∀ K ⊆ U, IsCompact K →
      UniformCauchySeqOn (fun n => iteratedFDeriv ℝ l (f (φ n) (q m))) atTop K) (fun m φ hφ => by
        by_cases hq : q m ∈ I
        · obtain ⟨b, T, hbT, htm, hsub, -⟩ := exists_Icc_mem_nhdsWithin hI hI' hq
          obtain ⟨ψ, g, hψ, -, -, hlim⟩ := exists_subseq_tendsto (f := fun n => f (φ n) (q m)) hU
            ((hφ.tendsto_atTop.eventually (hsl b T hbT hsub)).mono fun n hn => hn _ htm)
            (fun k K hKU hK => by
              obtain ⟨C, hC⟩ := hb b T hbT hsub K hKU hK k
              exact ⟨C, (hφ.tendsto_atTop.eventually hC).mono fun n hn y hy => (hn y hy).1 _ htm⟩)
          exact ⟨ψ, hψ, fun _ l K hKU hK =>
            (((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 (hlim l) K hKU
              hK).uniformCauchySeqOn)⟩
        · exact ⟨id, strictMono_id, fun h => absurd h hq⟩)
    (fun m φ φ' σ h hσ heσ hq l K hKU hK u hu => by
      filter_upwards [(hσ.prodMap hσ).eventually (h hq l K hKU hK u hu), heσ.prod_mk heσ]
        with p hp hp' x hx
      simp only [Function.comp_apply] at hp'
      rw [hp'.1, hp'.2]
      exact hp x hx)
  -- uniformly Cauchy on compact pieces of space-time
  have hC : ∀ b T, b < T → Icc b T ⊆ I → ∀ K ⊆ U, IsCompact K → ∀ l, UniformCauchySeqOn
      (fun k (p : ℝ × E) => iteratedFDeriv ℝ l (f (φ k) p.1) p.2) atTop (Icc b T ×ˢ K) := by
    intro b T hbT hsub K hKU hK l u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨C, hC⟩ := hb b T hbT hsub K hKU hK l
    set δ := ε / (3 * (|C| + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hcov : Icc b T ⊆ ⋃ m : {m : ℕ // q m ∈ Ioo b T}, ball (q m.1) δ := by
      intro t ht
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show max b (t - δ) < min T (t + δ) from
        max_lt (lt_min hbT (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith)))
      obtain ⟨m, hm⟩ := he r
      have hr : q m = r := by simp [q, hm]
      refine mem_iUnion.2 ⟨⟨m, ?_⟩, ?_⟩
      · rw [hr]
        exact ⟨(le_max_left _ _).trans_lt h1, h2.trans_le (min_le_left _ _)⟩
      · simp only [mem_ball, hr, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [(le_max_right b (t - δ)).trans_lt h1,
          h2.trans_le (min_le_right T (t + δ))]
    obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
    have hfin : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ m ∈ s, ∀ y ∈ K,
        dist (iteratedFDeriv ℝ l (f (φ p.1) (q m.1)) y)
          (iteratedFDeriv ℝ l (f (φ p.2) (q m.1)) y) < ε / 3 :=
      (eventually_all_finset s).2 fun m _ => hP m.1 (hsub (Ioo_subset_Icc_self m.2)) l K hKU hK
        _ (Metric.dist_mem_uniformity (by positivity))
    filter_upwards [hfin, (hφ.tendsto_atTop.eventually hC).prod_mk
      (hφ.tendsto_atTop.eventually hC)] with p hp hlip x hx
    obtain ⟨t, y⟩ := x
    obtain ⟨m, hms, htm⟩ := mem_iUnion₂.1 (hs hx.1)
    refine hεu ?_
    have key : ∀ k, (∀ y ∈ K, (∀ t ∈ Icc b T, ‖iteratedFDeriv ℝ l (f k t) y‖ ≤ C) ∧
        ∀ s ∈ Icc b T, ∀ t ∈ Icc b T,
          ‖iteratedFDeriv ℝ l (f k t) y - iteratedFDeriv ℝ l (f k s) y‖ ≤ C * |t - s|) →
        dist (iteratedFDeriv ℝ l (f k t) y) (iteratedFDeriv ℝ l (f k (q m.1)) y) < ε / 3 := by
      intro k hk
      rw [dist_eq_norm]
      refine ((hk y hx.2).2 _ (Ioo_subset_Icc_self m.2) _ hx.1).trans_lt ?_
      calc C * |t - q m.1| ≤ (|C| + 1) * |t - q m.1| :=
            mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (abs_nonneg _)
        _ < (|C| + 1) * δ := mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using htm)
            (by positivity)
        _ = ε / 3 := by rw [hδ]; field_simp
    linarith [key _ hlip.1, key _ hlip.2, hp m hms y hx.2,
      dist_triangle4 (iteratedFDeriv ℝ l (f (φ p.1) t) y)
        (iteratedFDeriv ℝ l (f (φ p.1) (q m.1)) y) (iteratedFDeriv ℝ l (f (φ p.2) (q m.1)) y)
        (iteratedFDeriv ℝ l (f (φ p.2) t) y),
      dist_comm (iteratedFDeriv ℝ l (f (φ p.2) (q m.1)) y)
        (iteratedFDeriv ℝ l (f (φ p.2) t) y)]
  -- the limit at each time
  have hlim : ∀ t ∈ I, ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀ l, ∀ y ∈ U,
      Tendsto (fun k => iteratedFDeriv ℝ l (f (φ k) t) y) atTop (𝓝 (iteratedFDeriv ℝ l g y)) := by
    intro t ht
    obtain ⟨b, T, hbT, htI, hsub, -⟩ := exists_Icc_mem_nhdsWithin hI hI' ht
    obtain ⟨ψ, g, hψ, _, _, hψg⟩ := exists_subseq_tendsto (f := fun n => f (φ n) t) hU
      ((hφ.tendsto_atTop.eventually (hsl b T hbT hsub)).mono fun n hn => hn _ htI)
      (fun k K hKU hK => by
        obtain ⟨C, hC⟩ := hb b T hbT hsub K hKU hK k
        exact ⟨C, (hφ.tendsto_atTop.eventually hC).mono fun n hn y hy => (hn y hy).1 _ htI⟩)
    refine ⟨g, by assumption, fun l y hy => ?_⟩
    have hty : (t, y) ∈ Icc b T ×ˢ ({y} : Set E) := ⟨htI, mem_singleton y⟩
    have hc := (hC b T hbT hsub {y} (singleton_subset_iff.2 hy) isCompact_singleton l).cauchy_map
      hty
    exact tendsto_nhds_of_cauchySeq_of_subseq hc hψ.tendsto_atTop ((hψg l).tendsto_at hy)
  choose! g hgs hgl using hlim
  have huni : ∀ b T, b < T → Icc b T ⊆ I → ∀ K ⊆ U, IsCompact K → ∀ l,
      TendstoUniformlyOn (fun k (p : ℝ × E) => iteratedFDeriv ℝ l (f (φ k) p.1) p.2)
        (fun p => iteratedFDeriv ℝ l (g p.1) p.2) atTop (Icc b T ×ˢ K) := by
    intro b T hbT hsub K hKU hK l
    exact (hC b T hbT hsub K hKU hK l).tendstoUniformlyOn_of_tendsto fun p hp =>
      hgl p.1 (hsub hp.1) l p.2 (hKU hp.2)
  refine ⟨φ, g, hφ, hgs, fun l p hp => ?_, huni⟩
  obtain ⟨b, T, hbT, -, hsub, hnhds⟩ := exists_Icc_mem_nhdsWithin hI hI' hp.1
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp.2)
  have hcl : ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ l (g p.1) p.2)
      (Icc b T ×ˢ closedBall p.2 r) := by
    refine (huni b T hbT hsub _ hrU (isCompact_closedBall _ _) l).continuousOn
      (Filter.Eventually.frequently ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (hf b T hbT hsub)] with k hk
    exact (contDiffOn_iteratedFDeriv_slice (uniqueDiffOn_Icc hbT) hU hk l).continuousOn.mono
      (prod_mono subset_rfl hrU)
  have hmem : Icc b T ×ˢ closedBall p.2 r ∈ 𝓝[I ×ˢ U] p := by
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod hnhds (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr))
  exact (hcl p (mem_of_mem_nhdsWithin hp hmem)).mono_of_mem_nhdsWithin hmem

end SmoothLimit
