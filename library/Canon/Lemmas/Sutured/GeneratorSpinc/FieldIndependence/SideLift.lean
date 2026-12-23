/-
Spinors over the interior of a lower side, the projection of the north spinor near the boundary.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.LowerLift
import Canon.Lemmas.Sutured.Slides.SideRetraction

/-!
# Spinors which are canonical near the boundary

A map to `ℝ × ℂ` without zeros on the interior of a lower side, with positive first coordinate
on a closed part near the boundary which every interior point leaves forwards, has spinors there
which are the projections of `(1, 0)` on that part.  Blended to `(1, 0)` at the boundary the map
has spinors on the whole lower side; on the part they differ from the projection by a factor with
a logarithm, as the flow carries the part to the boundary.  For a side flow the part below a low
level and over the outside of a compact set of the middle level is such a part.

## Main results

* `Sutured.IsHeightFlow.exists_lift_eq_project_on`: spinors canonical on a part.
* `Sutured.Slides.IsSideFlow.exists_sideLift`: spinors canonical outside a compact set of the
  middle level and below a low level.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology PoleDegree EulerVect FloerAnalysis.SpinClass

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}


/-- **Spinors canonical on a part.**  A map without zeros on the interior of the lower side, with
positive first coordinate on a closed part near the boundary that is carried into itself backwards
and is left forwards by every interior point, has spinors on the interior of the lower side which
are the projections of `(1, 0)` on the part. -/
theorem IsHeightFlow.exists_lift_eq_project_on {ι : Type*} [Finite ι] {a : ι → M}
    (h : IsHeightFlow v g Θ)
    (hsad : ∀ i, v (a i) = 0 ∧ g (a i) < 0 ∧ ∃ k Φ, IsSaddleChart v (a i) k Φ)
    (hz : ∀ q, v q = 0 → -1 < g q → g q ≤ 0 → q ∈ range a)
    {n : M → ℝ × ℂ} (hn : ContinuousOn n {q | q ∈ (𝓡∂ 3).interior M ∧ g q ≤ 0})
    (hn0 : ∀ q ∈ (𝓡∂ 3).interior M, g q ≤ 0 → n q ≠ 0)
    {D : Set M} (hDc : IsClosed D) (hDg : ∀ q ∈ D, g q ≤ 0)
    (hDb : ∀ q ∈ (𝓡∂ 3).boundary M, g q ≤ 0 → D ∈ 𝓝[{p | g p ≤ 0}] q)
    (hdown : ∀ q ∈ D, ∀ t ≤ (0 : ℝ), Θ t q ∈ D)
    (hleave : ∀ q ∈ D, q ∈ (𝓡∂ 3).interior M → ∃ k : ℕ, Θ k q ∉ D)
    (hpos : ∀ q ∈ D, q ∈ (𝓡∂ 3).interior M → 0 < (n q).1) :
    ∃ s : M → ℂ × ℂ, ContinuousOn s {q | q ∈ (𝓡∂ 3).interior M ∧ g q ≤ 0} ∧
      (∀ q ∈ (𝓡∂ 3).interior M, g q ≤ 0 → IsSpinor (n q) (s q) ∧ s q ≠ 0) ∧
      ∀ q ∈ D, q ∈ (𝓡∂ 3).interior M → s q = project (n q) (1, 0) := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have hgc := h.contMDiff_height.continuous
  set K : Set M := {p | g p ≤ 0}
  set Z : Set M := {q | q ∈ (𝓡∂ 3).interior M ∧ g q ≤ 0}
  have hKc : IsClosed K := isClosed_le hgc continuous_const
  have hio : IsOpen ((𝓡∂ 3).interior M) := Brouwer.isOpen_manifoldInterior (𝓡∂ 3)
  have hbi : ∀ {q}, q ∉ (𝓡∂ 3).interior M ↔ q ∈ (𝓡∂ 3).boundary M := fun {q} => by
    rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  set B : Set M := (𝓡∂ 3).boundary M ∩ K
  have hBc : IsClosed B := (Brouwer.isClosed_manifoldBoundary (𝓡∂ 3)).inter hKc
  -- an open set which meets the lower side inside the part
  choose! W hWo hWm hWD using fun q (hq : q ∈ B) => mem_nhdsWithin.1 (hDb q hq.1 hq.2)
  set O : Set M := ⋃ q ∈ B, W q
  have hO : IsOpen O := isOpen_biUnion fun q hq => hWo q hq
  have hOD : ∀ q ∈ O, g q ≤ 0 → q ∈ D := fun q hq hqg => by
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
    exact hWD p hp ⟨hqp, hqg⟩
  have hBO : B ⊆ O := fun q hq => mem_biUnion hq (hWm q hq)
  obtain ⟨O₁, hO₁, hBO₁, hO₁O⟩ := normal_exists_closure_subset hBc hO hBO
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl
    (isClosed_closure (s := O₁)) (disjoint_compl_left.mono_right hO₁O)
  have hχB : ∀ q ∈ B, ∀ᶠ p in 𝓝 q, χ p = 1 := fun q hq => by
    filter_upwards [hO₁.mem_nhds (hBO₁ hq)] with p hp using hχ1 (subset_closure hp)
  have hχD : ∀ q, g q ≤ 0 → χ q ≠ 0 → q ∈ D := fun q hq h0 =>
    hOD q (not_not.1 fun hn => h0 (hχ0 hn)) hq
  -- the map blended to the north at the boundary
  set n' : M → ℝ × ℂ := fun q => (1 - χ q) • n q + χ q • ((1, 0) : ℝ × ℂ)
  have hn'c : ContinuousOn n' K := fun q hq => by
    by_cases hqi : q ∈ (𝓡∂ 3).interior M
    · refine (((continuous_const.sub χ.continuous).continuousWithinAt.smul ?_).add
        (χ.continuous.continuousWithinAt.smul continuousWithinAt_const))
      exact (hn q ⟨hqi, hq⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds (hio.mem_nhds hqi)) self_mem_nhdsWithin)
    · refine (continuousAt_const (y := ((1, 0) : ℝ × ℂ))).congr ?_ |>.continuousWithinAt
      filter_upwards [hχB q ⟨hbi.1 hqi, hq⟩] with p hp
      simp [n', hp]
  have hn'fst : ∀ q ∈ D, 0 < (n' q).1 := fun q hq => by
    by_cases hqi : q ∈ (𝓡∂ 3).interior M
    · have h1 := hpos q hq hqi
      simp only [n', Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      rcases (hχI q).1.lt_or_eq with h2 | h2
      · nlinarith [mul_nonneg (sub_nonneg.2 (hχI q).2) h1.le]
      · rw [← h2]; linarith
    · simp [n', (hχB q ⟨hbi.1 hqi, hDg q hq⟩).self_of_nhds]
  have hn'0 : ∀ q, g q ≤ 0 → n' q ≠ 0 := fun q hq e => by
    by_cases h0 : χ q = 0
    · by_cases hqi : q ∈ (𝓡∂ 3).interior M
      · exact hn0 q hqi hq (by simpa [n', h0, ← Prod.mk_zero_zero] using e)
      · simp [(hχB q ⟨hbi.1 hqi, hq⟩).self_of_nhds] at h0
    · exact (hn'fst q (hχD q hq h0)).ne' (by rw [e]; rfl)
  have hn'B : ∀ q ∈ B, n' q = (1, 0) := fun q hq => by simp [n', (hχB q hq).self_of_nhds]
  obtain ⟨s', hs', hs'sp, hs'B⟩ := h.exists_lift_eq_project_bottom hsad hz hn'c hn'0
    fun q hq hqg => by simp [hn'B q ⟨hq, hqg⟩]
  -- the factor on the part, near one near the boundary
  have hDK : D ⊆ K := hDg
  have hne : ∀ q ∈ D, project (n' q) (1, 0) ≠ 0 := fun q hq =>
    project_north_ne_zero (by linarith [hn'fst q hq, norm_nonneg (n' q).2])
  set μ : M → ℂ := fun q => spinorFactor (project (n' q) (1, 0)) (s' q)
  have hμc : ContinuousOn μ D := continuousOn_spinorFactor
    ((continuous_project _).comp_continuousOn (hn'c.mono hDK)) (hs'.mono hDK) hne
  have hμs : ∀ q ∈ D, s' q =
      (μ q * (project (n' q) (1, 0)).1, μ q * (project (n' q) (1, 0)).2) := fun q hq =>
    eq_spinorFactor (hn'0 q (hDg q hq)) (isSpinor_project _ _) (hne q hq) (hs'sp q (hDg q hq)).1
  have hμ0 : ∀ q ∈ D, μ q ≠ 0 := fun q hq e => (hs'sp q (hDg q hq)).2 <| by
    rw [hμs q hq, e, zero_mul, zero_mul]
    rfl
  have hμB : ∀ q ∈ B, q ∈ D → μ q = 1 := fun q hq hqD => by
    simp only [μ]
    rw [hs'B q hq.1 hq.2]
    simpa using spinorFactor_mul (hne q hqD) 1
  obtain ⟨μ', hμ'⟩ := ContinuousMap.exists_restrict_eq hDc
    ⟨D.domRestrict μ, continuousOn_iff_continuous_domRestrict.1 hμc⟩
  have hμ'D : ∀ q ∈ D, μ' q = μ q := fun q hq => congrArg (fun F => F ⟨q, hq⟩) hμ'
  set U : Set M := {q | 0 < (μ' q).re}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp μ'.continuous)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Θ (-j) '' D ⊆ U :=
    h.exists_image_neg_subset hDc.isCompact hdown fun q hq hstay => by
      refine hU.mem_nhds ?_
      have hqB : q ∈ B := ⟨hbi.1 fun hqi => by
        obtain ⟨k, hk⟩ := hleave q hq hqi; exact hk (hstay k), hDg q hq⟩
      show 0 < (μ' q).re
      rw [hμ'D q hq, hμB q hqB hq, Complex.one_re]
      exact one_pos
  -- a logarithm of the factor on the part
  obtain ⟨ψ, hψ, hψe⟩ := ContinuousLog.exists_log_of_homotopy hDc.isCompact
    (fun p : M × ℝ => μ (Θ (-((1 - p.2) * j)) p.1))
    (hμc.comp (h.continuous_flow.comp
      (f := fun p : M × ℝ => (-((1 - p.2) * j), p.1)) (by fun_prop)).continuousOn
      fun p hp => hdown _ hp.1 _ (by nlinarith [hp.2.2, (j : ℝ)]))
    fun p hp => hμ0 _ (hdown _ hp.1 _ (neg_nonpos.2 (mul_nonneg (by linarith [hp.2.2])
      j.cast_nonneg)))
  have hlogc : ContinuousOn (fun q => Complex.log (μ' (Θ (-(j : ℝ)) q)) + ψ q) D := by
    refine ((μ'.continuous.comp (h.continuous_time _)).continuousOn.clog fun q hq => ?_).add hψ
    exact Complex.mem_slitPlane_iff.2 (Or.inl (hj ⟨q, hq, rfl⟩))
  have hlog : ∀ q ∈ D, Complex.exp (Complex.log (μ' (Θ (-(j : ℝ)) q)) + ψ q) = μ q := fun q hq => by
    have hq' : Θ (-(j : ℝ)) q ∈ D := hdown q hq _ (by simp)
    have h1 := hψe q hq
    simp only [sub_self, zero_mul, neg_zero, h.map_zero, sub_zero, one_mul] at h1
    rw [Complex.exp_add, Complex.exp_log (by rw [hμ'D _ hq']; exact hμ0 _ hq'), hμ'D _ hq', ← h1]
  obtain ⟨Λ, hΛ⟩ := ContinuousMap.exists_restrict_eq hDc
    ⟨D.domRestrict fun q => Complex.log (μ' (Θ (-(j : ℝ)) q)) + ψ q,
      continuousOn_iff_continuous_domRestrict.1 hlogc⟩
  have hΛD : ∀ q ∈ D, Complex.exp (Λ q) = μ q := fun q hq => by
    rw [show Λ q = _ from congrArg (fun F => F ⟨q, hq⟩) hΛ]
    exact hlog q hq
  set s₁ : M → ℂ × ℂ := fun q =>
    (Complex.exp (-Λ q) * (s' q).1, Complex.exp (-Λ q) * (s' q).2)
  have hs₁D : ∀ q ∈ D, s₁ q = project (n' q) (1, 0) := fun q hq => by
    simp only [s₁]
    rw [hμs q hq, ← hΛD q hq, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul, one_mul]
  have hs₁c : ContinuousOn s₁ K := by
    have he : ContinuousOn (fun q => Complex.exp (-Λ q)) K :=
      (Complex.continuous_exp.comp Λ.continuous.neg).continuousOn
    exact (he.mul hs'.fst).prodMk (he.mul hs'.snd)
  -- back to the map itself
  set T : Set M := Z ∩ {q | χ q = 0}
  have hT : ∀ q ∈ T, n' q = n q := fun q hq => by simp [n', show χ q = 0 from hq.2]
  refine ⟨fun q => if q ∈ D then project (n q) (1, 0) else s₁ q, ?_, fun q hqi hq => ?_,
    fun q hq _ => if_pos hq⟩
  · have hcov : ∀ q ∈ Z, q ∈ (Z ∩ D) ∪ T := fun q hq => by
      by_cases hqD : q ∈ D
      · exact Or.inl ⟨hq, hqD⟩
      · exact Or.inr ⟨hq, not_not.1 fun h0 => hqD (hχD q hq.2 h0)⟩
    intro q hq
    refine ContinuousWithinAt.mono (t := (Z ∩ D) ∪ T) ?_ hcov
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hqD : q ∈ D
      · exact (((continuous_project _).comp_continuousOn (hn.mono inter_subset_left)) q
          ⟨hq, hqD⟩).congr (fun p hp => if_pos hp.2) (if_pos hqD)
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          hqD (hDc.closure_subset (closure_mono inter_subset_right hc))
    · have heq : ∀ p ∈ T, (if p ∈ D then project (n p) (1, 0) else s₁ p) = s₁ p := fun p hp => by
        split_ifs with hpD
        · rw [hs₁D p hpD, hT p hp]
        · rfl
      by_cases hqT : q ∈ T
      · exact ((hs₁c q hq.2).mono fun p hp => hp.1.2).congr heq (heq q hqT)
      · exact continuousWithinAt_of_notMem_closure fun hc => hqT ⟨hq,
          (isClosed_eq χ.continuous continuous_const).closure_subset
            (closure_mono inter_subset_right hc)⟩
  · dsimp only
    split_ifs with hqD
    · exact ⟨isSpinor_project _ _, project_north_ne_zero
        (by linarith [hpos q hqD hqi, norm_nonneg (n q).2])⟩
    · have hqT : n' q = n q := hT q ⟨⟨hqi, hq⟩, not_not.1 fun h0 => hqD (hχD q hq h0)⟩
      have h1 := hs'sp q hq
      rw [hqT] at h1
      refine ⟨h1.1.mul _, fun e => h1.2 ?_⟩
      exact Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left (Complex.exp_ne_zero _))
        ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left (Complex.exp_ne_zero _))

namespace Slides.IsSideFlow

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S}
  {a : Fin d → M}

/-- An orbit from the lower side that is not at rest reaches the level or ends at a zero. -/
theorem exists_crossing_or_tendsto (H : IsSideFlow ι C a v g Θ) {q : M}
    (hq0 : v q ≠ 0) (hq : g q ≤ 0) :
    (∃ t, g (Θ t q) = 0) ∨ ∃ i, Tendsto (fun t => Θ t q) atTop (𝓝 (a i)) := by
  have h := H.flow
  have hq1 : -1 < g q := (abs_lt.1 (h.abs_lt_one_of_ne hq0)).1
  rcases h.neg.exists_time_or_tendsto_atBot (c := 0) (q := q) (neg_ne_zero.2 hq0)
    (neg_nonneg.2 hq) ((finite_range a).subset fun x hx => H.mem_range x (neg_eq_zero.1 hx.1)
      (by linarith [hx.2.2]) (by linarith [hx.2.1])) with ⟨t, ht⟩ | ⟨x, hx0, hxg, hxt⟩
  · exact Or.inl ⟨-t, neg_eq_zero.1 ht⟩
  · obtain ⟨i, rfl⟩ := H.mem_range x (neg_eq_zero.1 hx0) (by linarith [hxg.2]) (by linarith [hxg.1])
    exact Or.inr ⟨i, by simpa [comp_def] using hxt.comp tendsto_neg_atTop_atBot⟩

/-- The part below a low level and over a closed part of the middle level away from the circles is
closed. -/
theorem isClosed_outside (H : IsSideFlow ι C a v g Θ) {c : ℝ} {O : Set M} (hO : IsOpen O)
    (hCO : ∀ i, ι '' range (C i) ⊆ O) :
    IsClosed {q | g q ≤ 0 ∧
      (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O)} := by
  have h := H.flow
  have hgc := h.contMDiff_height.continuous
  refine isClosed_iff_frequently.2 fun q hq => ?_
  have hq0 : g q ≤ 0 :=
    (isClosed_le hgc continuous_const).closure_subset
      (mem_closure_iff_frequently.2 (hq.mono fun p hp => hp.1))
  refine ⟨hq0, ?_⟩
  by_contra hnot
  simp only [not_or, not_le, not_exists, not_and, not_not] at hnot
  obtain ⟨hqc, hqb, hqt⟩ := hnot
  have hqi : q ∈ (𝓡∂ 3).interior M := by
    rwa [← ModelWithCorners.compl_boundary]
  -- near the point all crossings are in the open set
  have hcross : ∀ᶠ p in 𝓝 q, g p ≤ 0 → ∀ t, g (Θ t p) = 0 → Θ t p ∈ O := by
    by_cases hex : ∃ t, g (Θ t q) = 0
    · have hv : v q ≠ 0 := fun h0 => by
        obtain ⟨t, ht⟩ := hex
        rw [h.flow_of_eq_zero h0] at ht
        obtain ⟨i, hi⟩ := H.mem_range q h0 (abs_lt.1 (h.abs_lt_one q hqi)).1 hq0
        exact (H.height_neg i).ne (hi ▸ ht)
      have h1 : ∀ᶠ p in 𝓝 q, Θ (levelTime g Θ 0 p) p ∈ O :=
        (h.continuousAt_flow_levelTime hv hex).eventually
          (hO.mem_nhds (hqt _ (IsHeightFlow.apply_levelTime hex)))
      filter_upwards [h1, h.eventually_field_ne_zero hv] with p hp hpv hpg t ht
      rwa [← h.levelTime_eq hpv ht]
    · have h1 := H.eventually_levelPoint_mem hqi hex hO hCO
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1, (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hqi]
        with p hp hpi hpg t ht
      have hpv : v p ≠ 0 := fun h0 => by
        have ht' := ht
        rw [h.flow_of_eq_zero h0] at ht'
        obtain ⟨i, hi⟩ := H.mem_range p h0 (abs_lt.1 (h.abs_lt_one p hpi)).1 hpg
        exact (H.height_neg i).ne (hi ▸ ht')
      rw [← h.levelTime_eq hpv ht]
      exact hp ⟨hpi, hpg⟩ ⟨t, ht⟩
  have h2 : ∀ᶠ p in 𝓝 q, c < g p := (hgc.tendsto q).eventually (lt_mem_nhds hqc)
  have h3 : ∀ᶠ p in 𝓝 q, p ∉ (𝓡∂ 3).boundary M :=
    (Brouwer.isClosed_manifoldBoundary (𝓡∂ 3)).isOpen_compl.mem_nhds hqb
  obtain ⟨p, ⟨hp0, hp⟩, hpc, hpb, hpO⟩ := (hq.and_eventually (h2.and (h3.and hcross))).exists
  rcases hp with hp | hp | ⟨t, ht, htO⟩
  exacts [hpc.not_ge hp, hpb hp, htO (hpO hp0 t ht)]

omit [CompactSpace M] in
/-- The part is carried into itself backwards. -/
theorem flow_mem_outside (H : IsSideFlow ι C a v g Θ) {c : ℝ} {O : Set M} {q : M}
    (hq : g q ≤ 0 ∧ (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O))
    {t : ℝ} (ht : t ≤ 0) :
    g (Θ t q) ≤ 0 ∧ (g (Θ t q) ≤ c ∨ Θ t q ∈ (𝓡∂ 3).boundary M ∨
      ∃ u, g (Θ u (Θ t q)) = 0 ∧ Θ u (Θ t q) ∉ O) := by
  have h := H.flow
  have hg' : g (Θ t q) ≤ g q := by simpa [h.map_zero] using h.monotone_height q ht
  refine ⟨hg'.trans hq.1, ?_⟩
  rcases hq.2 with hq' | hq' | ⟨u, hu, huO⟩
  · exact Or.inl (hg'.trans hq')
  · exact Or.inr (Or.inl (h.mem_boundary_flow hq' t))
  · exact Or.inr (Or.inr ⟨u - t, by rwa [← h.map_add, sub_add_cancel],
      by rwa [← h.map_add, sub_add_cancel]⟩)

omit [CompactSpace M] in
/-- The field vanishes at the zeros. -/
theorem field_eq_zero (H : IsSideFlow ι C a v g Θ) (i : Fin d) : v (a i) = 0 := by
  have h := H.flow
  obtain ⟨-, -, hlim⟩ := (H.image_range i).subset (mem_image_of_mem ι (mem_range_self (1 : Circle)))
  have h1 : Θ 1 (a i) = a i := tendsto_nhds_unique
    (((h.continuous_time 1).tendsto _).comp hlim)
    ((hlim.comp (tendsto_atBot_add_const_left atBot 1 tendsto_id)).congr fun t => h.map_add 1 t _)
  by_contra hv
  have h2 : g (Θ 0 (a i)) < g (Θ 1 (a i)) := h.strictMono_height hv one_pos
  rw [h1, h.map_zero] at h2
  exact lt_irrefl _ h2

omit [CompactSpace M] in
/-- No zero is an interior point of the part. -/
theorem notMem_range_outside (H : IsSideFlow ι C a v g Θ) {c : ℝ} (hca : ∀ i, c < g (a i))
    {O : Set M} {q : M}
    (hq : g q ≤ 0 ∧ (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O))
    (hqi : q ∈ (𝓡∂ 3).interior M) : v q ≠ 0 ∧ q ∉ range a := by
  have h := H.flow
  have hv : v q ≠ 0 := fun hq0 => by
    obtain ⟨i, rfl⟩ := H.mem_range q hq0 (abs_lt.1 (h.abs_lt_one q hqi)).1 hq.1
    rcases hq.2 with hq' | hq' | ⟨t, ht, -⟩
    · exact absurd hq' (hca i).not_ge
    · rw [← ModelWithCorners.compl_interior] at hq'; exact absurd hqi hq'
    · rw [h.flow_of_eq_zero hq0] at ht; exact absurd ht (H.height_neg i).ne
  refine ⟨hv, ?_⟩
  rintro ⟨i, rfl⟩
  exact hv (H.field_eq_zero i)

/-- The interior points of the part leave it forwards. -/
theorem exists_flow_notMem_outside (H : IsSideFlow ι C a v g Θ) {c : ℝ}
    (hca : ∀ i, c < g (a i)) {O : Set M} {q : M}
    (hq : g q ≤ 0 ∧ (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O))
    (hqi : q ∈ (𝓡∂ 3).interior M) :
    ∃ k : ℕ, Θ k q ∉ {p | g p ≤ 0 ∧
      (g p ≤ c ∨ p ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t p) = 0 ∧ Θ t p ∉ O)} := by
  have h := H.flow
  have hgc := h.contMDiff_height.continuous
  have hq0 := (H.notMem_range_outside hca hq hqi).1
  rcases H.exists_crossing_or_tendsto hq0 hq.1 with ⟨t, ht⟩ | ⟨i, hi⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt t
    refine ⟨k, fun hkD => ?_⟩
    have h1 : g (Θ t q) < g (Θ k q) := h.strictMono_height hq0 hk
    linarith [hkD.1]
  · obtain ⟨k, hk⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (((hgc.tendsto _).comp hi).eventually (eventually_gt_nhds (hca i)))).exists
    refine ⟨k, fun hkD => ?_⟩
    rcases hkD.2 with hk' | hk' | ⟨t, ht, -⟩
    · exact hk'.not_gt hk
    · rw [← ModelWithCorners.compl_interior] at hk'
      exact hk' ((h.mem_interior_iff _ q).2 hqi)
    · have hlt : g (Θ (t + k) q) < g (a i) := by
        have h1 : g (Θ (t + k) q) < g (Θ (t + k + 1) q) :=
          h.strictMono_height hq0 (lt_add_one (t + k : ℝ))
        exact h1.trans_le
          ((h.monotone_height q).ge_of_tendsto ((hgc.tendsto _).comp hi) _)
      rw [h.map_add, ht] at hlt
      linarith [H.height_neg i]

/-- **Spinors over the lower side of a side flow.**  A map without zeros on the interior of the
lower side, with positive first coordinate below a low level and over the outside of a compact set
of the middle level, has spinors there which below the low level and over the outside of a larger
compact set are the projections of `(1, 0)`. -/
theorem exists_sideLift [ChartedSpace ℂ S] (H : IsSideFlow ι C a v g Θ)
    (hsad : ∀ i, v (a i) = 0 ∧ g (a i) < 0 ∧ ∃ k Φ, IsSaddleChart v (a i) k Φ) {c : ℝ}
    (hc : -1 < c) (hca : ∀ i, c < g (a i)) {n : M → ℝ × ℂ}
    (hn : ContinuousOn n {q | q ∈ (𝓡∂ 3).interior M ∧ g q ≤ 0})
    (hn0 : ∀ q ∈ (𝓡∂ 3).interior M, g q ≤ 0 → n q ≠ 0)
    {K₀ : Set S} (hK₀ : IsCompact K₀)
    (hn1 : ∀ q ∈ (𝓡∂ 3).interior M, g q ≤ 0 →
      (g q ≤ c ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ ι '' K₀) → 0 < (n q).1) :
    ∃ (s : M → ℂ × ℂ) (K₁ : Set S), IsCompact K₁ ∧ K₀ ⊆ K₁ ∧
      ContinuousOn s {q | q ∈ (𝓡∂ 3).interior M ∧ g q ≤ 0} ∧
      (∀ q ∈ (𝓡∂ 3).interior M, g q ≤ 0 → IsSpinor (n q) (s q) ∧ s q ≠ 0) ∧
      ∀ q ∈ (𝓡∂ 3).interior M, g q ≤ 0 →
        (g q ≤ c ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ ι '' K₁) → s q = project (n q) (1, 0) := by
  have h := H.flow
  have hgc := h.contMDiff_height.continuous
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have := H.isEmbedding.t2Space
  -- a compact set of the level with the given one and the circles inside
  set K' : Set S := K₀ ∪ ⋃ i, range (C i)
  have hK' : IsCompact K' :=
    hK₀.union (isCompact_iUnion fun i => isCompact_range (H.isEmbedding_circle i).continuous)
  obtain ⟨K₁, hK₁, hK'₁⟩ := exists_compact_superset hK'
  obtain ⟨O, hO, hOK⟩ :=
    H.isEmbedding.isInducing.isOpen_iff.1 (isOpen_interior (s := K₁))
  have hιi : ∀ z, ι z ∈ (𝓡∂ 3).interior M ∧ g (ι z) = 0 := fun z =>
    H.range_eq.subset (mem_range_self z)
  have hιK : IsClosed (ι '' K₁) := (hK₁.image H.isEmbedding.continuous).isClosed
  have hCO : ∀ i, ι '' range (C i) ⊆ O := fun i => by
    rw [image_subset_iff, hOK]
    exact (subset_iUnion (fun j => range (C j)) i).trans (subset_union_right.trans hK'₁)
  set D : Set M := {q | g q ≤ 0 ∧
    (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O)}
  have hlevel : ∀ p, p ∈ (𝓡∂ 3).interior M → g p = 0 → p ∈ O → p ∈ ι '' K₁ := by
    intro p hp hg hpO
    obtain ⟨z, rfl⟩ := H.range_eq.symm.subset ⟨hp, hg⟩
    exact ⟨z, interior_subset (hOK.subset hpO), rfl⟩
  have hlevel' : ∀ p, p ∈ ι '' K₀ → p ∈ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact hOK.symm.subset (hK'₁ (Or.inl hz))
  have hnhds : ∀ q ∈ (𝓡∂ 3).boundary M, g q ≤ 0 → D ∈ 𝓝[{p | g p ≤ 0}] q := by
    intro q hqb hqg
    -- the part is a neighbourhood of the boundary
    rcases lt_or_ge (g q) c with hqc | hqc
    · exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_,
        (hgc.tendsto q).eventually (gt_mem_nhds hqc), fun p hp => ⟨hp.2, Or.inl (le_of_lt hp.1)⟩⟩
    have hqni : q ∉ (𝓡∂ 3).interior M := by
      rwa [← mem_compl_iff, ModelWithCorners.compl_interior]
    have hv : v q ≠ 0 := fun h0 => by
      obtain ⟨i, rfl⟩ := H.mem_range q h0 (hc.trans_le hqc) hqg
      exact hqni (H.mem_interior i)
    obtain ⟨τ, hτ⟩ : ∃ t, g (Θ t q) = 0 := (H.exists_crossing_or_tendsto hv hqg).resolve_right
      fun ⟨i, hi⟩ => by
        obtain ⟨t, ht⟩ := (hi.eventually ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds
          (H.mem_interior i))).exists
        exact hqni ((h.mem_interior_iff t q).1 ht)
    have hout : Θ (levelTime g Θ 0 q) q ∉ ι '' K₁ := fun ⟨z, _, hz⟩ =>
      hqni ((h.mem_interior_iff _ q).1 (hz ▸ (hιi z).1))
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_,
      ((h.eventually_levelTime_mem hv ⟨τ, hτ⟩ one_pos).mono fun p hp => hp.1).and
        ((h.continuousAt_flow_levelTime hv ⟨τ, hτ⟩).eventually (hιK.isOpen_compl.mem_nhds hout)),
      fun p ⟨⟨hp, hpK⟩, hpg⟩ => ⟨hpg, Or.inr ?_⟩⟩
    by_cases hpi : p ∈ (𝓡∂ 3).interior M
    · exact Or.inr ⟨levelTime g Θ 0 p, IsHeightFlow.apply_levelTime hp, fun hpO => hpK
        (hlevel _ ((h.mem_interior_iff _ p).2 hpi) (IsHeightFlow.apply_levelTime hp) hpO)⟩
    · left
      rwa [← ModelWithCorners.compl_interior]
  have hdown : ∀ q ∈ D, ∀ t ≤ (0 : ℝ), Θ t q ∈ D := fun q hq t ht => H.flow_mem_outside hq ht
  have hleave : ∀ q ∈ D, q ∈ (𝓡∂ 3).interior M → ∃ k : ℕ, Θ k q ∉ D :=
    fun q hq hqi => H.exists_flow_notMem_outside hca hq hqi
  have hpos : ∀ q ∈ D, q ∈ (𝓡∂ 3).interior M → 0 < (n q).1 := fun q hq hqi => by
    rcases hq.2 with hq' | hq' | ⟨t, ht, htO⟩
    · exact hn1 q hqi hq.1 (Or.inl hq')
    · rw [← ModelWithCorners.compl_interior] at hq'; exact absurd hqi hq'
    · exact hn1 q hqi hq.1 (Or.inr ⟨t, ht, fun htK => htO (hlevel' _ htK)⟩)
  obtain ⟨s, hs, hsp, hsD⟩ := h.exists_lift_eq_project_on hsad H.mem_range hn hn0
    (H.isClosed_outside (c := c) hO hCO) (fun q hq => hq.1) hnhds hdown hleave hpos
  refine ⟨s, K₁, hK₁, subset_union_left.trans (hK'₁.trans interior_subset), hs, hsp,
    fun q hqi hqg hq => hsD q ⟨hqg, ?_⟩ hqi⟩
  rcases hq with hq | ⟨t, ht, htK⟩
  · exact Or.inl hq
  · exact Or.inr (Or.inr ⟨t, ht, fun htO =>
      htK (hlevel _ ((h.mem_interior_iff t q).2 hqi) ht htO)⟩)

end Slides.IsSideFlow

end Sutured
