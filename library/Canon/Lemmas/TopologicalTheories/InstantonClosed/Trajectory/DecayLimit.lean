/-
Limits of paths of connections with uniformly decaying velocity.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BrokenLimit
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation

/-!
# Limits of paths with uniform decay

Smooth paths of connections whose velocities decay with all derivatives at one exponential rate on
intervals of times exhausting the line, with all derivatives bounded at the time zero, have a
subsequence converging with all derivatives, uniformly on those intervals, to a smooth path with
exponential ends.  No equation is asked, so the same limit serves the trajectories, the solutions
of interpolating data and those along a contraction.

## Main results

* `FarTopology.InstantonClosed.norm_iteratedDeriv_sub_le_of_decay`: the distance to the start.
* `FarTopology.InstantonClosed.exists_subseq_limit_of_decay`: the limit of a subsequence.
* `FarTopology.InstantonClosed.exists_subseq_limit_from_start`: the case of one start.
* `FarTopology.InstantonClosed.tendstoUniformly_end`: the ends of uniformly convergent paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- A function whose derivative is at most `C exp (-δ |s|)` between the times `K ≤ t` moves at most
`C / δ exp (-δ K)` between them. -/
theorem norm_sub_le_of_norm_deriv_le_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' : ℝ → V} {C δ K t : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Icc K t, ‖f' s‖ ≤ C * Real.exp (-δ * |s|)) (hK : 0 ≤ K) (ht : K ≤ t) :
    ‖f t - f K‖ ≤ C / δ * Real.exp (-δ * K) := by
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := K) (b := t)
    (f := fun s => f s - f K) (f' := f')
    (B := fun s => C / δ * (Real.exp (-δ * K) - Real.exp (-δ * s)))
    (B' := fun s => C * Real.exp (-δ * s))
    (fun s _ => ((hf s).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun s _ => ((hf s).sub_const (f K)).hasDerivWithinAt) (by simp) (by fun_prop)
    (fun s _ => by
      refine HasDerivAt.hasDerivWithinAt ?_
      refine (((hasDerivAt_id s).const_mul (-δ)).exp.const_sub _ |>.const_mul
        (C / δ)).congr_deriv ?_
      simp only [id, mul_one]
      field_simp)
    (fun s hs => by simpa [abs_of_nonneg (hK.trans hs.1)] using hb s (Ico_subset_Icc_self hs))
    (right_mem_Icc.2 ht)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [Real.exp_pos (-δ * t)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **The ends of uniformly convergent paths converge uniformly**, along times in the sets where
they approach them exponentially. -/
theorem tendstoUniformly_end {B : ℕ → ℝ → Form M} {L : ℝ → Form M} {η : ℕ → Form M} {γ : Form M}
    {S : Set ℝ} {s : ℕ → ℝ} (hs : ∀ m, s m ∈ S) (habs : Tendsto (fun m => |s m|) atTop atTop)
    (hη : ∀ n, IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), B n t - η n))
    (hL : IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), L t - γ))
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ m i x, dist (B n (s m) i x) (L (s m) i x) < ε) (i : Fin 3) :
    TendstoUniformly (fun n => η n i) (γ i) atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn x
  refine lt_of_le_of_lt (le_of_tendsto'
    (((tendsto_of_isExpSmall (mem_map.2 (univ_mem' hs)) ?_ hL i x).dist
      (tendsto_of_isExpSmall (mem_map.2 (univ_mem' hs)) ?_ (hη n) i x)).comp
        (tendsto_map (f := s) (x := atTop)))
    fun m => show dist (L (s m) i x) (B n (s m) i x) ≤ ε / 2 by
      rw [dist_comm]; exact (hn m i x).le) (half_lt_self hε)
  all_goals exact tendsto_map'_iff.2 habs

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The derivatives along the frame of a path vary at large times as little as its velocity. -/
theorem norm_iteratedDeriv_sub_le_of_velocity {B : ℝ → Form M} (hB : IsSmoothPath B) {δ : ℝ}
    (hδ : 0 < δ) {j : ℕ} {w : List (Fin 3)} {C : ℝ} (hC : 0 ≤ C) {I : Set ℝ} (hI : I.OrdConnected)
    (hdec : ∀ t ∈ I, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] B t i) x‖ ≤
      C * Real.exp (-δ * |t|))
    (i : Fin 3) (x : M) {K : ℝ} (hK : 0 ≤ K) :
    (K ∈ I → ∀ t ∈ I, K ≤ t → ‖e.iteratedDeriv w (formVelocity^[j] B t i) x -
        e.iteratedDeriv w (formVelocity^[j] B K i) x‖ ≤ C / δ * Real.exp (-δ * K)) ∧
      (-K ∈ I → ∀ t ∈ I, t ≤ -K → ‖e.iteratedDeriv w (formVelocity^[j] B t i) x -
        e.iteratedDeriv w (formVelocity^[j] B (-K) i) x‖ ≤ C / δ * Real.exp (-δ * K)) := by
  have hd : ∀ t, HasDerivAt (fun s => e.iteratedDeriv w (formVelocity^[j] B s i) x)
      (e.iteratedDeriv w (formVelocity^[j + 1] B t i) x) t := fun t =>
    (hasDerivAt_iteratedDeriv_family e (isSmoothPath_formVelocity_iterate hB j i) w t
      x).congr_deriv (by simp only [Function.iterate_succ_apply']; rfl)
  refine ⟨fun hKI t ht hKt => norm_sub_le_of_norm_deriv_le_exp hC hδ hd
    (fun s hs => hdec s (hI.out hKI ht hs) i x) hK hKt, fun hKI t ht htK => ?_⟩
  have h := norm_sub_le_of_norm_deriv_le_exp hC hδ
    (f := fun s => e.iteratedDeriv w (formVelocity^[j] B (-s) i) x)
    (fun s => (hd (-s)).scomp s (hasDerivAt_neg s))
    (fun s hs => by
      simpa using hdec (-s) (hI.out ht hKI ⟨by linarith [hs.2], by linarith [hs.1]⟩) i x)
    hK (le_neg.1 htK)
  simpa using h

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- **The distance to the start**: before the time `-K` a path exponentially close to `α` at `-∞`
is, with each derivative, as close to `α` as its velocity is small there. -/
theorem norm_iteratedDeriv_sub_le_of_decay {B : ℝ → Form M} (hB : IsSmoothPath B)
    {α : Form M} (hα : IsConnection α)
    (hend : IsExpSmall e (Iic 0) fun t => ((0 : M → ℍ[ℝ]), B t - α)) {δ : ℝ} (hδ : 0 < δ)
    {w : List (Fin 3)} {C : ℝ} (hC : 0 ≤ C)
    (hdec : ∀ t ≤ (0 : ℝ), ∀ i x, ‖e.iteratedDeriv w (formVelocity B t i) x‖ ≤
      C * Real.exp (-δ * |t|))
    (i : Fin 3) (x : M) {t : ℝ} (ht : t ≤ 0) :
    ‖e.iteratedDeriv w (B t i) x - e.iteratedDeriv w (α i) x‖ ≤ C / δ * Real.exp (-δ * |t|) := by
  rw [norm_sub_rev, abs_of_nonpos ht]
  have hneg : Tendsto (fun m : ℕ => -(m : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  refine le_of_tendsto ((((tendsto_iteratedDeriv_of_isExpSmall (S := Iic 0) (s := id)
    (fun t i => contMDiff_slice (hB i) t) hα (Iic_mem_atBot 0)
    tendsto_abs_atBot_atTop hend w i x).comp hneg).sub tendsto_const_nhds).norm) ?_
  filter_upwards [hneg.eventually (eventually_le_atBot t)] with m hm
  have h := (norm_iteratedDeriv_sub_le_of_velocity (j := 0) hB hδ hC ordConnected_Iic
    (fun s hs => hdec s hs) i x (K := -t) (by linarith)).2 (show -(-t) ≤ (0 : ℝ) by linarith) _
      (show -(m : ℝ) ≤ 0 by simp) (by linarith)
  simpa using h

variable [ConnectedSpace M]

/-- **A subsequence converges.**  Smooth paths of connections whose velocities decay with all
derivatives at one exponential rate on intervals exhausting the line, with all derivatives bounded
at the time zero, have a subsequence converging with all derivatives, uniformly on those intervals,
to a smooth path approaching connections exponentially at both ends. -/
theorem exists_subseq_limit_of_decay {A : ℕ → ℝ → Form M} (hA : ∀ n, IsSmoothPath (A n))
    (hA' : ∀ n t, IsConnection (A n t)) {I : ℕ → Set ℝ} (hI : ∀ n, (I n).OrdConnected)
    (hgrow : ∀ K : ℝ, ∀ᶠ n in atTop, Icc (-K) K ⊆ I n) (hzero : ∀ n, (0 : ℝ) ∈ I n)
    {δ : ℝ} (hδ : 0 < δ) {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ n j w, ∀ t ∈ I n, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * Real.exp (-δ * |t|))
    (hb0 : ∀ w, ∃ D, ∀ n i x, ‖e.iteratedDeriv w (A n 0 i) x‖ ≤ D) :
    ∃ (φ : ℕ → ℕ) (L : ℝ → Form M) (γ γ' : Form M), StrictMono φ ∧ IsSmoothPath L ∧
      (∀ t, IsConnection (L t)) ∧ IsConnection γ ∧ IsConnection γ' ∧
      IsExpSmall e (Iic 0) (fun t => ((0 : M → ℍ[ℝ]), L t - γ)) ∧
      IsExpSmall e (Ici 0) (fun t => ((0 : M → ℍ[ℝ]), L t - γ')) ∧
      (∀ j w t i x, Tendsto (fun n => e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x) atTop
        (𝓝 (e.iteratedDeriv w (formVelocity^[j] L t i) x))) ∧
      ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ I (φ n), ∀ i x,
        dist (e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x)
          (e.iteratedDeriv w (formVelocity^[j] L t i) x) < ε := by
  have hC : ∀ j w, 0 ≤ C j w := fun j w => by
    obtain ⟨x⟩ : Nonempty M := inferInstance
    simpa using (norm_nonneg _).trans (hdec 0 j w 0 (hzero 0) 0 x)
  have hexp : ∀ t : ℝ, Real.exp (-δ * |t|) ≤ 1 := fun t =>
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (abs_nonneg t))
  have hvar := fun n j w i x K (hK : (0 : ℝ) ≤ K) =>
    norm_iteratedDeriv_sub_le_of_velocity (hA n) hδ (hC j w) (hI n) (hdec n j w) i x hK
  -- bounds on windows
  have hb : ∀ K j w, ∃ B, ∀ n, ∀ t ∈ Icc (-K) K, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x‖ ≤ B := by
    intro K j w
    obtain ⟨B, hB⟩ : ∃ B, ∀ n, ∀ t ∈ I n, ∀ i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x‖ ≤ B := by
      rcases j with - | j
      · obtain ⟨D, hD⟩ := hb0 w
        refine ⟨C 0 w / δ + D, fun n t ht i x => ?_⟩
        refine (norm_le_norm_sub_add _ (e.iteratedDeriv w (A n 0 i) x)).trans
          (add_le_add ?_ (hD n i x))
        rcases le_total 0 t with h0 | h0
        · simpa using (hvar n 0 w i x 0 le_rfl).1 (hzero n) t ht h0
        · simpa using (hvar n 0 w i x 0 le_rfl).2 (by simpa using hzero n) t ht (by simpa using h0)
      · exact ⟨C j w, fun n t ht i x => (hdec n j w t ht i x).trans
          (mul_le_of_le_one_right (hC j w) (hexp t))⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hgrow K)
    choose D hD using fun n i => (isCompact_Icc (a := -K) (b := K)).prod isCompact_univ
      |>.exists_bound_of_continuousOn (contMDiff_iteratedDeriv_family e
        (isSmoothPath_formVelocity_iterate (hA n) j i) w).continuous.continuousOn
    refine ⟨|B| + ∑ n ∈ Finset.range N, ∑ i, |D n i|, fun n t ht i x => ?_⟩
    have h0 : 0 ≤ ∑ n ∈ Finset.range N, ∑ i, |D n i| := by positivity
    rcases lt_or_ge n N with hn | hn
    · refine ((hD n i (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)).trans
        (le_add_of_nonneg_of_le (abs_nonneg B) ?_)
      exact (Finset.single_le_sum (f := fun i => |D n i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun n => ∑ i, |D n i|)
          (fun _ _ => by positivity) (Finset.mem_range.2 hn))
    · exact le_add_of_le_of_nonneg ((hB n t (hN n hn ht) i x).trans (le_abs_self _)) h0
  obtain ⟨φ, L, hφ, hLs, hwin⟩ := exists_subseq_tendstoUniformlyOn_jets hA hb
  have hpt : ∀ j w t i x, Tendsto
      (fun n => e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x) atTop
      (𝓝 (e.iteratedDeriv w (formVelocity^[j] L t i) x)) := fun j w t i x =>
    (hwin |t| j w i).tendsto_at (x := (t, x)) ⟨⟨neg_abs_le t, le_abs_self t⟩, trivial⟩
  have hmem : ∀ t, ∀ᶠ n in atTop, t ∈ I (φ n) := fun t =>
    hφ.tendsto_atTop.eventually ((hgrow |t|).mono fun n hn => hn ⟨neg_abs_le t, le_abs_self t⟩)
  have hLc : ∀ t, IsConnection (L t) := fun t i => ⟨contMDiff_slice (hLs i) t, fun x =>
    tendsto_nhds_unique ((Quaternion.continuous_re.tendsto _).comp (hpt 0 [] t i x))
      (tendsto_const_nhds.congr fun n => ((hA' (φ n) t i).2 x).symm)⟩
  have hLdec : ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] L t i) x‖ ≤
      C j w * Real.exp (-δ * |t|) := fun j w t i x =>
    le_of_tendsto (hpt (j + 1) w t i x).norm
      ((hmem t).mono fun n hn => hdec (φ n) j w t hn i x)
  have hLvar := fun j w i x K (hK : (0 : ℝ) ≤ K) =>
    norm_iteratedDeriv_sub_le_of_velocity hLs hδ (hC j w) ordConnected_univ
      (fun t _ => hLdec j w t) i x hK
  have hsmall : ∀ j w, Tendsto (fun K : ℝ => C j w / δ * Real.exp (-δ * K)) atTop (𝓝 0) :=
    fun j w => by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul (C j w / δ)
  -- the ends of the limit
  obtain ⟨γ, γ', hγ, hγ', hγL, hγ'L⟩ := exists_ends_of_decay hLs hLc hδ hLdec
  refine ⟨φ, L, γ, γ', hφ, hLs, hLc, hγ, hγ', hγL, hγ'L, hpt, fun j w ε hε => ?_⟩
  -- uniform convergence on the intervals
  obtain ⟨K, hKε, hK⟩ := (((hsmall j w).eventually
    (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (eventually_ge_atTop 0)).exists
  have hW := eventually_all.2 fun i =>
    Metric.tendstoUniformlyOn_iff.1 (hwin K j w i) (ε / 4) (by positivity)
  filter_upwards [hW, hφ.tendsto_atTop.eventually (hgrow K)] with n hn hKI t ht i x
  have hn' : ∀ s ∈ Icc (-K) K, dist (e.iteratedDeriv w (formVelocity^[j] L s i) x)
      (e.iteratedDeriv w (formVelocity^[j] (A (φ n)) s i) x) < ε / 4 := fun s hs =>
    hn i (s, x) ⟨hs, trivial⟩
  have hmain : ∀ s ∈ Icc (-K) K, ‖e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (A (φ n)) s i) x‖ ≤ ε / 4 →
      ‖e.iteratedDeriv w (formVelocity^[j] L t i) x -
        e.iteratedDeriv w (formVelocity^[j] L s i) x‖ ≤ ε / 4 →
      dist (e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x)
        (e.iteratedDeriv w (formVelocity^[j] L t i) x) < ε := fun s hs h1 h2 => by
    rw [← dist_eq_norm] at h1 h2
    rw [dist_comm] at h2
    have h3 := hn' s hs
    rw [dist_comm] at h3
    linarith [dist_triangle4 (e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x)
      (e.iteratedDeriv w (formVelocity^[j] (A (φ n)) s i) x)
      (e.iteratedDeriv w (formVelocity^[j] L s i) x) (e.iteratedDeriv w (formVelocity^[j] L t i) x)]
  rcases le_total t (-K) with h | h
  · exact hmain (-K) ⟨le_rfl, neg_le_self hK⟩
      (((hvar (φ n) j w i x K hK).2 (hKI ⟨le_rfl, neg_le_self hK⟩) t ht h).trans hKε.le)
      (((hLvar j w i x K hK).2 trivial t trivial h).trans hKε.le)
  rcases le_total K t with h' | h'
  · exact hmain K ⟨neg_le_self hK, le_rfl⟩
      (((hvar (φ n) j w i x K hK).1 (hKI ⟨neg_le_self hK, le_rfl⟩) t ht h').trans hKε.le)
      (((hLvar j w i x K hK).1 trivial t trivial h').trans hKε.le)
  · exact hmain t ⟨h, h'⟩ (by simpa using (by positivity : 0 ≤ ε / 4))
      (by simpa using (by positivity : 0 ≤ ε / 4))

/-- **A subsequence of paths from one connection converges.**  Smooth paths from one connection
whose velocities decay with all derivatives at one exponential rate have a subsequence converging
with all derivatives, uniformly on the line, to a path from that connection, and their other ends
converge uniformly to its end. -/
theorem exists_subseq_limit_from_start {α : Form M} (hα : IsConnection α) {β : ℕ → Form M}
    {A : ℕ → ℝ → Form M} (hA' : ∀ n t, IsConnection (A n t)) (hA : ∀ n, IsSmoothPath (A n))
    (hleft : ∀ n, IsExpSmall e (Iic 0) fun t => ((0 : M → ℍ[ℝ]), A n t - α))
    (hright : ∀ n, IsExpSmall e (Ici 0) fun t => ((0 : M → ℍ[ℝ]), A n t - β n))
    {δ : ℝ} (hδ : 0 < δ) {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * Real.exp (-δ * |t|)) :
    ∃ (φ : ℕ → ℕ) (L : ℝ → Form M) (γ : Form M), StrictMono φ ∧ IsConnection γ ∧
      (∀ t, IsConnection (L t)) ∧ IsSmoothPath L ∧
      IsExpSmall e (Iic 0) (fun t => ((0 : M → ℍ[ℝ]), L t - α)) ∧
      IsExpSmall e (Ici 0) (fun t => ((0 : M → ℍ[ℝ]), L t - γ)) ∧
      (∀ i, TendstoUniformly (fun n => β (φ n) i) (γ i) atTop) ∧
      ∀ j w i, TendstoUniformly
        (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A (φ n)) p.1 i) p.2)
        (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop := by
  have hC : ∀ j w, 0 ≤ C j w := fun j w => by
    obtain ⟨x⟩ : Nonempty M := inferInstance
    simpa using (norm_nonneg _).trans (hdec 0 j w 0 0 x)
  choose D hD using fun w i => isCompact_univ.exists_bound_of_continuousOn
    (e.contMDiff_iteratedDeriv w (hα i).1).continuous.continuousOn
  obtain ⟨φ, L, γ₀, γ, hφ, hLs, hLc, -, hγ, hγ₀L, hγL, -, huni⟩ :=
    exists_subseq_limit_of_decay hA hA' (I := fun _ => univ)
      (fun _ => ordConnected_univ) (fun _ => .of_forall fun _ => subset_univ _)
      (fun _ => trivial) hδ (fun n j w t _ => hdec n j w t) fun w =>
        ⟨C 0 w / δ + ∑ i, |D w i|, fun n i x => by
          have h := norm_iteratedDeriv_sub_le_of_decay (hA n) hα (hleft n) hδ
            (hC 0 w) (fun t _ => hdec n 0 w t) i x (le_refl (0 : ℝ))
          simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h
          exact (norm_le_norm_sub_add _ _).trans (add_le_add h ((hD w i x trivial).trans
            ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |D w i|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))))⟩
  have hu : ∀ j w i, TendstoUniformly
      (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A (φ n)) p.1 i) p.2)
      (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop := fun j w i =>
    Metric.tendstoUniformly_iff.2 fun ε hε => (huni j w ε hε).mono fun n hn p => by
      rw [dist_comm]
      exact hn p.1 trivial i p.2
  have hend : ∀ {S : Set ℝ} {s : ℕ → ℝ}, (∀ m, s m ∈ S) →
      Tendsto (fun m => |s m|) atTop atTop → ∀ {η : ℕ → Form M} {κ : Form M},
      (∀ n, IsExpSmall e S fun t => (0, A (φ n) t - η n)) →
      IsExpSmall e S (fun t => (0, L t - κ)) → ∀ i, TendstoUniformly (fun n => η n i) (κ i) atTop :=
    fun {S s} hs habs {η κ} hη hκ => tendstoUniformly_end hs habs hη hκ fun ε hε =>
      (huni 0 [] ε hε).mono fun n hn m i x => hn _ trivial i x
  -- the start of the limit
  obtain rfl : γ₀ = α := funext fun i => funext fun x => tendsto_nhds_unique
    ((hend (s := fun m : ℕ => -(m : ℝ)) (fun m => by simp)
      (by simpa using tendsto_natCast_atTop_atTop) (fun n => hleft (φ n)) hγ₀L i).tendsto_at
        x) tendsto_const_nhds
  exact ⟨φ, L, γ, hφ, hγ, hLc, hLs, hγ₀L, hγL,
    hend (s := fun m : ℕ => (m : ℝ)) (fun m => by simp)
      (by simpa using tendsto_natCast_atTop_atTop) (fun n => hright (φ n)) hγL, hu⟩

end FarTopology.InstantonClosed

end
