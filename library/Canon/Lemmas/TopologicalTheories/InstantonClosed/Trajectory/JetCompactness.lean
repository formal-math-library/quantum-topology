/-
Compactness of paths of connections with bounded derivatives.
-/
import Canon.Lemmas.Analysis.CountableSubsequence
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.UniformLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EndClass
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Compactness of paths with bounded derivatives

Paths of forms whose derivatives in time and along the frame are bounded on every window of times
have a subsequence converging with all of them, uniformly on every window, to a smooth path.  When
the values outside large windows are uniformly close to those at their edges the convergence is
uniform on the line.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_tendstoUniformlyOn_jets_on`: an open interval.
* `FarTopology.InstantonClosed.exists_subseq_tendstoUniformlyOn_jets`: the windows.
* `FarTopology.InstantonClosed.tendstoUniformly_of_tails`: the line.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- Uniform convergence on every window and uniformly small variation outside large ones give
uniform convergence on the line. -/
theorem tendstoUniformly_of_tails {X E : Type*} [PseudoMetricSpace E] {f : ℕ → ℝ × X → E}
    {L : ℝ × X → E}
    (hwin : ∀ K : ℝ, TendstoUniformlyOn f L atTop (Icc (-K) K ×ˢ univ))
    (htail : ∀ ε > 0, ∃ K ≥ 0, ∀ n t x, (K ≤ t → dist (f n (t, x)) (f n (K, x)) ≤ ε) ∧
      (t ≤ -K → dist (f n (t, x)) (f n (-K, x)) ≤ ε)) :
    TendstoUniformly f L atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  obtain ⟨K, hK, hKn⟩ := htail (ε / 4) (by positivity)
  have hlim : ∀ q : ℝ × X, Tendsto (fun n => f n q) atTop (𝓝 (L q)) := fun q =>
    (hwin |q.1|).tendsto_at ⟨⟨neg_abs_le _, le_abs_self _⟩, mem_univ _⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hwin K) (ε / 4) (by positivity)] with n hn
  rintro ⟨t, x⟩
  have hmain : ∀ s : ℝ, s ∈ Icc (-K) K →
      (∀ m, dist (f m (t, x)) (f m (s, x)) ≤ ε / 4) → dist (L (t, x)) (f n (t, x)) < ε := by
    intro s hs h
    have h1 := le_of_tendsto' ((hlim (t, x)).dist (hlim (s, x))) h
    have h2 := dist_triangle4 (L (t, x)) (L (s, x)) (f n (s, x)) (f n (t, x))
    have h3 := hn (s, x) ⟨hs, mem_univ _⟩
    have h4 := h n
    rw [dist_comm] at h4
    linarith
  rcases le_total t (-K) with ht | ht
  · exact hmain (-K) ⟨le_rfl, neg_le_self hK⟩ fun m => (hKn m t x).2 ht
  rcases le_total K t with ht' | ht'
  · exact hmain K ⟨neg_le_self hK, le_rfl⟩ fun m => (hKn m t x).1 ht'
  · exact hmain t ⟨ht, ht'⟩ fun m => by rw [dist_self]; positivity

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A sequence of smooth functions with bounded derivatives along the frame has a subsequence
along which each of them converges uniformly. -/
theorem exists_subseq_tendstoUniformly_iteratedDeriv {f : ℕ → M → ℍ[ℝ]}
    (hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f n))
    (hb : ∀ w, ∃ B, ∀ n x, ‖e.iteratedDeriv w (f n) x‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ w, ∃ L : M → ℍ[ℝ],
      TendstoUniformly (fun n => e.iteratedDeriv w (f (φ n))) L atTop := by
  choose B hB using hb
  have hjet : ∀ k, ∃ R, ∀ n, jetNorm e.toFun k (f n) ≤ R := fun k => by
    obtain ⟨K, -, hK⟩ := exists_jetNorm_iteratedDeriv_le e B k []
    exact ⟨K, fun n => hK _ (hf n) fun w x => hB w n x⟩
  obtain ⟨φ, F, hφ, hF, hconv⟩ := exists_subseq_tendsto_jetNorm e.isFrame hf hjet
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  refine ⟨φ, hφ, fun w => ⟨e.iteratedDeriv w F, Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩⟩
  have ht : Tendsto (fun n => K * jetNorm e.toFun (2 + w.length) (f (φ n) - F)) atTop (𝓝 0) := by
    simpa using (hconv (2 + w.length)).const_mul K
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_eq_norm, norm_sub_rev, ← iteratedDeriv_sub_apply e w (hf _) hF]
  exact ((hK _ (e.contMDiff_iteratedDeriv w ((hf _).sub hF)) x).trans
    (mul_le_mul_of_nonneg_left (jetNorm_iteratedDeriv_le_add w 2 _) hK0)).trans_lt hn

/-- **Compactness on an open interval of times.**  Paths of forms with all derivatives eventually
bounded on the compact subintervals of an open interval have a subsequence converging with all
derivatives, uniformly on compact sets of its times, to a path smooth there. -/
theorem exists_subseq_tendstoUniformlyOn_jets_on {A : ℕ → ℝ → Form M} {U : Set ℝ}
    (hU : IsOpen U) (hUc : U.OrdConnected) (hA : ∀ n, IsSmoothPath (A n))
    (hb : ∀ a b, Icc a b ⊆ U → ∀ j w, ∃ B, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (L : ℝ → Form M), StrictMono φ ∧ (∀ i, ContMDiffOn
        (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => L p.1 i p.2) (U ×ˢ univ)) ∧
      ∀ K ⊆ U, IsCompact K → ∀ j w i, TendstoUniformlyOn (fun n (p : ℝ × M) =>
          e.iteratedDeriv w (formVelocity^[j] (A (φ n)) p.1 i) p.2)
        (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop (K ×ˢ univ) := by
  set f : ℕ → List (Fin 3) → Fin 3 → ℕ → ℝ × M → ℍ[ℝ] := fun j w i n p =>
    e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2 with hfdef
  have hsm : ∀ j n i, IsSmoothFamily fun t => formVelocity^[j] (A n) t i := fun j n i =>
    isSmoothPath_formVelocity_iterate (hA n) j i
  have hd : ∀ j w i n t x, HasDerivAt (fun s => f j w i n (s, x)) (f (j + 1) w i n (t, x)) t :=
    fun j w i n t x => (hasDerivAt_iteratedDeriv_family e (hsm j n i) w t x).congr_deriv
      (by simp only [hfdef, Function.iterate_succ_apply']; rfl)
  -- at one time all paths are bounded
  have hb₀ : ∀ q ∈ U, ∀ j w i, ∃ B, ∀ n x, ‖f j w i n (q, x)‖ ≤ B := fun q hq j w i => by
    obtain ⟨B, hB⟩ := hb q q (by simpa using hq) j w
    obtain ⟨N, hN⟩ := eventually_atTop.1 hB
    choose D hD using fun n => isCompact_univ.exists_bound_of_continuousOn
      (e.contMDiff_iteratedDeriv w (contMDiff_slice (hsm j n i) q)).continuous.continuousOn
    refine ⟨|B| + ∑ m ∈ Finset.range N, |D m|, fun n x => ?_⟩
    rcases le_or_gt N n with hn | hn
    · exact ((hN n hn q ⟨le_rfl, le_rfl⟩ i x).trans (le_abs_self B)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => abs_nonneg _))
    · exact (((hD n x trivial).trans (le_abs_self _)).trans (Finset.single_le_sum
        (f := fun m => |D m|) (fun m _ => abs_nonneg _) (Finset.mem_range.2 hn))).trans
        (le_add_of_nonneg_left (abs_nonneg B))
  -- convergence at rational times
  obtain ⟨φ, hφ, hq⟩ := exists_subseq_forall (ι := {q : ℚ // (q : ℝ) ∈ U} × ℕ × Fin 3)
    (p := fun s φ => ∀ w, ∃ l : M → ℍ[ℝ],
      TendstoUniformly (fun n x => f s.2.1 w s.2.2 (φ n) ((s.1.1 : ℝ), x)) l atTop)
    (fun s φ Φ ψ h hψ he w => by
      obtain ⟨l, hl⟩ := h w
      refine ⟨l, Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
      filter_upwards [hψ.eventually (Metric.tendstoUniformly_iff.1 hl ε hε), he] with n hn hn' x
      rw [hn']
      exact hn x)
    (fun s φ hφ => exists_subseq_tendstoUniformly_iteratedDeriv (fun n =>
        contMDiff_slice (hsm s.2.1 (φ n) s.2.2) _) fun w =>
      (hb₀ _ s.1.2 s.2.1 w s.2.2).imp fun B hB n x => hB (φ n) x)
  -- uniform Cauchy sequences on compact sets
  have hcauchy : ∀ K ⊆ U, IsCompact K → ∀ j w i,
      UniformCauchySeqOn (fun n => f j w i (φ n)) atTop (K ×ˢ univ) := by
    intro K hK hKc j w i
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun n _ m _ p hp => hp.1.elim⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU _ (hK (hKc.sInf_mem hne))
    set a' := sInf K - ρ / 2 with ha'
    set b := sSup K
    have hsub : Icc a' b ⊆ U := hUc.out (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos] <;> linarith)) (hK (hKc.sSup_mem hne))
    obtain ⟨B, hB⟩ := hb a' b hsub (j + 1) w
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hB)
    set C := max B 1
    obtain ⟨d, hd0⟩ := exists_nat_gt (max (4 * C / ε) (2 / ρ))
    have hdpos : (0 : ℝ) < d := lt_trans (lt_max_of_lt_right (by positivity)) hd0
    have hd1 : 4 * C ≤ ε * d := (div_le_iff₀' hε).1 ((le_max_left _ _).trans hd0.le)
    have hd2 : 1 ≤ ρ / 2 * d := by
      have h := (div_le_iff₀ hρ).1 ((le_max_right _ _).trans hd0.le)
      linarith
    have hnet : ∀ k ∈ Finset.Icc ⌈a' * d⌉ ⌊b * d⌋, ∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ x,
        dist (f j w i (φ n) ((((k : ℚ) / d : ℚ) : ℝ), x))
          (f j w i (φ m) ((((k : ℚ) / d : ℚ) : ℝ), x)) < ε / 4 := fun k hk => by
      have hkU : (((k : ℚ) / d : ℚ) : ℝ) ∈ U := hsub (by
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, mem_Icc, le_div_iff₀ hdpos,
          div_le_iff₀ hdpos]
        exact ⟨Int.ceil_le.1 (Finset.mem_Icc.1 hk).1, Int.le_floor.1 (Finset.mem_Icc.1 hk).2⟩)
      obtain ⟨l, hl⟩ := hq (⟨_, hkU⟩, j, i) w
      have h := Metric.tendstoUniformly_iff.1 hl (ε / 8) (by positivity)
      filter_upwards [h] with n hn
      filter_upwards [h] with m hm x
      refine lt_of_le_of_lt (dist_triangle_left _ _ (l x)) ?_
      linarith [hn x, hm x]
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n ≥ n₀, ∀ᶠ m in atTop, ∀ k ∈ Finset.Icc ⌈a' * d⌉ ⌊b * d⌋,
        ∀ x, dist (f j w i (φ n) ((((k : ℚ) / d : ℚ) : ℝ), x))
          (f j w i (φ m) ((((k : ℚ) / d : ℚ) : ℝ), x)) < ε / 4 :=
      eventually_atTop.1 (((Finset.eventually_all _).2 hnet).mono fun n hn =>
        (Finset.eventually_all _).2 hn)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hn₀ n₀ le_rfl)
    refine ⟨max N (max n₀ m₀), fun n hn m hm p hp => ?_⟩
    obtain ⟨hnN, hn'⟩ := max_le_iff.1 hn
    obtain ⟨hmN, hm'⟩ := max_le_iff.1 hm
    have hpa := csInf_le hKc.bddBelow hp.1
    have hpb : p.1 ≤ b := le_csSup hKc.bddAbove hp.1
    set k := ⌊p.1 * d⌋ with hk
    have hk1 := Int.floor_le (p.1 * d)
    have hk2 := Int.lt_floor_add_one (p.1 * d)
    rw [← hk] at hk1 hk2
    have hka : a' * d ≤ k := by
      have := mul_le_mul_of_nonneg_right hpa hdpos.le
      rw [ha', sub_mul]; linarith
    have hkN : k ∈ Finset.Icc ⌈a' * d⌉ ⌊b * d⌋ :=
      Finset.mem_Icc.2 ⟨Int.ceil_le.2 hka,
        Int.floor_le_floor (mul_le_mul_of_nonneg_right hpb hdpos.le)⟩
    set q : ℝ := (((k : ℚ) / d : ℚ) : ℝ) with hqdef
    have hq' : q = k / d := by rw [hqdef]; push_cast; rfl
    have hqt : q ≤ p.1 := by rw [hq', div_le_iff₀ hdpos]; exact hk1
    have hqt' : p.1 - q ≤ 1 / d := by
      rw [hq', sub_le_iff_le_add, ← add_div, le_div_iff₀ hdpos]; linarith
    have hqI : q ∈ Icc a' b := ⟨by rw [hq', le_div_iff₀ hdpos]; exact hka, hqt.trans hpb⟩
    have hpI : p.1 ∈ Icc a' b := ⟨hqI.1.trans hqt, hpb⟩
    have hlip : ∀ r, N ≤ r → dist (f j w i (φ r) p) (f j w i (φ r) (q, p.2)) ≤ ε / 4 :=
      fun r hr => by
      rw [dist_eq_norm]
      refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
        (f := fun s => f j w i (φ r) (s, p.2))
        (fun s _ => (hd j w i (φ r) s p.2).hasDerivWithinAt)
        (fun s hs => (hN r hr s hs i p.2).trans (le_max_left _ _))
        (convex_Icc a' b) hqI hpI).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hqt)]
      refine (mul_le_mul_of_nonneg_left hqt' (by positivity)).trans ?_
      rw [mul_one_div, div_le_iff₀ hdpos]; linarith
    have h1 := hm₀ n (le_of_max_le_right hn') k hkN p.2
    have h2 := hm₀ m (le_of_max_le_right hm') k hkN p.2
    have h3 : dist (f j w i (φ n) (q, p.2)) (f j w i (φ m) (q, p.2)) < ε / 2 :=
      (dist_triangle_left _ _ (f j w i (φ n₀) (q, p.2))).trans_lt (by linarith)
    have h4 := dist_triangle4 (f j w i (φ n) p) (f j w i (φ n) (q, p.2))
      (f j w i (φ m) (q, p.2)) (f j w i (φ m) p)
    have h5 := hlip n hnN
    have h6 := hlip m hmN
    rw [dist_comm] at h6
    linarith
  -- the limits
  have hlim : ∀ j w i (p : ℝ × M), ∃ l, p.1 ∈ U →
      Tendsto (fun n => f j w i (φ n) p) atTop (𝓝 l) := fun j w i p => by
    by_cases hp : p.1 ∈ U
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
        ((hcauchy {p.1} (singleton_subset_iff.2 hp) isCompact_singleton j w i).cauchy_map
          (⟨mem_singleton _, mem_univ _⟩ : p ∈ ({p.1} : Set ℝ) ×ˢ univ))
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose l hl using hlim
  have hC : ∀ K ⊆ U, IsCompact K → ∀ j w i,
      TendstoUniformlyOn (fun n => f j w i (φ n)) (l j w i) atTop (K ×ˢ univ) :=
    fun K hK hKc j w i =>
      (hcauchy K hK hKc j w i).tendstoUniformlyOn_of_tendsto fun p hp => hl j w i p (hK hp.1)
  have hnhds : ∀ t ∈ U, ∃ η > 0, Icc (t - η) (t + η) ⊆ U := fun t ht => by
    obtain ⟨η, hη, hη'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ht)
    exact ⟨η, hη, by rwa [← Real.closedBall_eq_Icc]⟩
  have hslice : ∀ j i, ∀ t ∈ U, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => l j [] i (t, x)) ∧
      ∀ w, e.iteratedDeriv w (fun x => l j [] i (t, x)) = fun x => l j w i (t, x) :=
    fun j i t ht => contMDiff_of_tendstoUniformly_iteratedDeriv e (l := atTop)
      (L := fun w x => l j w i (t, x))
      (fun n => contMDiff_slice (hsm j (φ n) i) t) fun w => by
        refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
        filter_upwards [Metric.tendstoUniformlyOn_iff.1
          (hC {t} (singleton_subset_iff.2 ht) isCompact_singleton j w i) ε hε] with n hn x
        exact hn (t, x) ⟨mem_singleton _, mem_univ _⟩
  have hderiv : ∀ j w i, ∀ t ∈ U, ∀ x,
      HasDerivAt (fun s => l j w i (s, x)) (l (j + 1) w i (t, x)) t := by
    intro j w i t ht x
    obtain ⟨η, hη, hsub⟩ := hnhds t ht
    refine hasDerivAt_of_tendstoUniformlyOn (g' := fun s => l (j + 1) w i (s, x))
      (s := Ioo (t - η) (t + η)) isOpen_Ioo ?_
      (Eventually.of_forall fun n s _ => hd j w i (φ n) s x)
      (fun s hs => hl j w i (s, x) (hsub (Ioo_subset_Icc_self hs)))
      ⟨by linarith, by linarith⟩
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hC _ hsub isCompact_Icc (j + 1) w i) ε hε]
      with n hn s hs
    exact hn (s, x) ⟨Ioo_subset_Icc_self hs, mem_univ _⟩
  have hcont : ∀ j w i, ContinuousOn (l j w i) (U ×ˢ univ) := fun j w i p hp => by
    obtain ⟨η, hη, hsub⟩ := hnhds p.1 hp.1
    exact (((hC _ hsub isCompact_Icc j w i).continuousOn (Frequently.of_forall fun n =>
      (contMDiff_iteratedDeriv_family e (hsm j (φ n) i) w).continuous.continuousOn)).continuousAt
      (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem)).continuousWithinAt
  set L : ℕ → ℝ → Form M := fun j t i x => l j [] i (t, x) with hLdef
  have hvel : ∀ j, ∀ t ∈ U, formVelocity^[j] (L 0) t = L j t := fun j => by
    induction j with
    | zero => exact fun t _ => rfl
    | succ j ih =>
      intro t ht
      rw [Function.iterate_succ_apply']
      funext i x
      exact (Filter.EventuallyEq.deriv_eq (mem_of_superset (hU.mem_nhds ht) fun s hs => by
        show formVelocity^[j] (L 0) s i x = l j [] i (s, x)
        rw [ih s hs])).trans (hderiv j [] i t ht x).deriv
  have hjet : ∀ j w i, ∀ t ∈ U, e.iteratedDeriv w (L j t i) = fun x => l j w i (t, x) :=
    fun j w i t ht => (hslice j i t ht).2 w
  refine ⟨φ, L 0, hφ, fun i => ?_, fun K hK hKc j w i => ?_⟩
  · refine Cylinder.contMDiffOn_of_jets e (F := fun j t => L j t i) hU
      (fun j t ht => (hslice j i t ht).1) (fun j w => ?_) (fun j w t ht x => ?_) 0
    · exact (hcont j w i).congr fun p hp => congrFun (hjet j w i p.1 hp.1) p.2
    · exact (hderiv j w i t ht x).congr_of_eventuallyEq
        (mem_of_superset (hU.mem_nhds ht) fun s hs => congrFun (hjet j w i s hs) x)
        |>.congr_deriv (congrFun (hjet (j + 1) w i t ht) x).symm
  · refine (hC K hK hKc j w i).congr_right fun p hp => ?_
    rw [hvel j p.1 (hK hp.1), hjet j w i p.1 (hK hp.1)]

/-- **Compactness on windows.**  Paths of forms with all derivatives bounded on every window have
a subsequence converging with all derivatives, uniformly on every window, to a smooth path. -/
theorem exists_subseq_tendstoUniformlyOn_jets {A : ℕ → ℝ → Form M} (hA : ∀ n, IsSmoothPath (A n))
    (hb : ∀ K j w, ∃ B, ∀ n, ∀ t ∈ Icc (-K) K, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (L : ℝ → Form M), StrictMono φ ∧ IsSmoothPath L ∧ ∀ K j w i,
      TendstoUniformlyOn (fun n (p : ℝ × M) =>
          e.iteratedDeriv w (formVelocity^[j] (A (φ n)) p.1 i) p.2)
        (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop
        (Icc (-K) K ×ˢ univ) := by
  obtain ⟨φ, L, hφ, hL, hconv⟩ := exists_subseq_tendstoUniformlyOn_jets_on isOpen_univ
    ordConnected_univ hA fun a b _ j w => by
      obtain ⟨B, hB⟩ := hb (max |a| |b|) j w
      exact ⟨B, .of_forall fun n t ht => hB n t
        ⟨neg_le.1 ((neg_le_neg ht.1).trans ((neg_le_abs a).trans (le_max_left _ _))),
          ht.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩⟩
  refine ⟨φ, L, hφ, fun i => ?_, fun K => hconv _ (subset_univ _) isCompact_Icc⟩
  have h := hL i
  rwa [univ_prod_univ, contMDiffOn_univ] at h

end FarTopology.InstantonClosed

end
