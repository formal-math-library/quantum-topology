/-
Parallel transport in Hermitian line bundles with unitary connection.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.HermitianLineConnection.Curvature
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Clopen

/-!
# Parallel transport in Hermitian line bundles

Let `γ` be a continuously differentiable curve in a manifold with a Hermitian line bundle and a
unitary connection.  Over a short interval of times the curve stays in the domain of a frame, and
`exp (-i ∫ θ(γ'))` times the frame is parallel.  Parallel sections over an interval are fixed by
one value, so these pieces fit together, and transport along `γ` exists.

## Main definitions

* `Manifold.HermitianLineConnection.IsParallelOn`: sections that are parallel at some times.

## Main results

* `Manifold.HermitianLineConnection.existsUnique_isParallel`: along a continuously differentiable
  curve every vector over a point of the curve is the value of exactly one parallel section.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Manifold.HermitianLineConnection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (B : HermitianLineConnection I M) {γ : ℝ → M} {J K : Set ℝ}
  {u u' : ∀ t, B.Line (γ t)}

/-- The section `u` along the curve `γ` is parallel at the times in `J`. -/
def IsParallelOn (γ : ℝ → M) (J : Set ℝ) (u : ∀ t, B.Line (γ t)) : Prop :=
  ∀ t ∈ J, ∀ i, γ t ∈ B.domain i →
    HasDerivAt (fun s => inner ℂ (B.frame i (γ s)) (u s))
      (-Complex.I * (B.form i (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)] : ℂ) *
        inner ℂ (B.frame i (γ t)) (u t)) t

variable {B}

/-- The coefficient of a vector in a frame has its norm. -/
theorem norm_inner_frame {i : B.Index} {x : M} (hx : x ∈ B.domain i) (v : B.Line x) :
    ‖inner ℂ (B.frame i x) v‖ = ‖v‖ := by
  have h0 : B.frame i x ≠ 0 := fun h => by simpa [h] using B.norm_frame i x hx
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (B.frame i x) h0).1 (B.finrank_line x) v
  simp [inner_smul_right, norm_smul, B.norm_frame i x hx]

/-- A section that agrees with a parallel one on an open set of times is parallel there. -/
theorem IsParallelOn.congr (hu : B.IsParallelOn γ J u) (hJ : IsOpen J) (h : ∀ t ∈ J, u' t = u t) :
    B.IsParallelOn γ J u' := fun t ht i hi => by
  rw [h t ht]
  exact (hu t ht i hi).congr_of_eventuallyEq
    (Filter.mem_of_superset (hJ.mem_nhds ht) fun s hs => by simp only [mem_ofPred_eq, h s hs])

/-- A parallel section minus a multiple of one is parallel. -/
theorem IsParallelOn.sub_smul (hu : B.IsParallelOn γ J u) (hu' : B.IsParallelOn γ J u') (c : ℂ) :
    B.IsParallelOn γ J fun t => u t - c • u' t := fun t ht i hi => by
  refine ((hu t ht i hi).sub ((hu' t ht i hi).const_mul c)).congr_deriv ?_ |>.congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  · rw [inner_sub_right, inner_smul_right]
    ring
  · simp only [inner_sub_right, inner_smul_right, Pi.sub_apply]

/-- On an interval of times a parallel section has constant norm. -/
theorem IsParallelOn.norm_eq (hu : B.IsParallelOn γ J u) (hγ : Continuous γ) (hJ : IsOpen J)
    (hJ' : J.OrdConnected) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : ‖u s‖ = ‖u t‖ := by
  have hd : ∀ r ∈ J, HasDerivAt (fun r => ‖u r‖ ^ 2) 0 r := fun r hr => by
    obtain ⟨i, hi⟩ := B.exists_mem_domain (γ r)
    refine ((hu r hr i hi).norm_sq.congr_deriv ?_).congr_of_eventuallyEq ?_
    · generalize inner ℂ (B.frame i (γ r)) (u r) = c
      rw [Complex.inner]
      simp
      ring
    · filter_upwards [hγ.continuousAt.preimage_mem_nhds
        ((B.isOpen_domain i).mem_nhds hi)] with q hq
      rw [norm_inner_frame hq]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (hJ.is_const_of_deriv_eq_zero hJ'.isPreconnected
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hd r hr).deriv)
      hs ht)

/-- On an interval of times a parallel section is fixed by one value. -/
theorem IsParallelOn.eqOn (hu : B.IsParallelOn γ J u) (hu' : B.IsParallelOn γ J u')
    (hγ : Continuous γ) (hJ : IsOpen J) (hJ' : J.OrdConnected) {s t : ℝ} (hs : s ∈ J)
    (ht : t ∈ J) (h : u s = u' s) : u t = u' t := by
  have h1 := (hu.sub_smul hu' 1).norm_eq hγ hJ hJ' ht hs
  simpa [h, sub_eq_zero] using h1

/-- The connection form of a frame on the velocity of a curve is continuous. -/
theorem continuousAt_form_velocity {t₀ : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t₀) {i : B.Index}
    (hi : γ t₀ ∈ B.domain i) :
    ContinuousAt (fun t => B.form i (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)]) t₀ := by
  have hd : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hγ).mono fun t ht =>
      ht.mdifferentiableAt (by simp)
  have heq := formInChart_pullback_eventuallyEq (I := 𝓘(ℝ, ℝ)) (I' := I) hd (B.form i)
  have hF := (contMDiffAt_iff.1 hγ).2
  have hFx : writtenInExtChartAt 𝓘(ℝ, ℝ) I t₀ γ (extChartAt 𝓘(ℝ, ℝ) t₀ t₀) =
      extChartAt I (γ t₀) (γ t₀) := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hη := (B.contDiffWithinAt_form hi).continuousWithinAt
  rw [← hFx] at hη
  have h1 := hη.comp hF.continuousWithinAt fun _ _ => mem_range_self _
  have h2 := (hF.fderivWithin_right (m := 0) 𝓘(ℝ, ℝ).uniqueDiffOn (by simp)
    (mem_range_self _)).continuousWithinAt
  have h3 := (contDiff_alternating_compContinuousLinearMap.continuous.continuousAt
    |>.comp_continuousWithinAt (h1.prodMk h2)).congr_of_eventuallyEq heq
      (heq.self_of_nhdsWithin (mem_range_self _))
  rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id] at h3
  have h4 : ContinuousAt (fun z : ℝ => (show ℝ [⋀^Fin 1]→L[ℝ] ℝ from
      pullback 𝓘(ℝ, ℝ) I γ (B.form i) z)) t₀ := (continuousWithinAt_univ _ _).1 h3
  refine ((ContinuousAlternatingMap.apply ℝ ℝ ℝ ![(1 : ℝ)]).continuous.continuousAt.comp h4).congr
    (Eventually.of_forall fun t => ?_)
  refine (pullback_apply γ (B.form i) t ![(1 : ℝ)]).trans
    (congrArg (B.form i (γ t)) (funext fun k => ?_))
  fin_cases k
  rfl

/-- The derivative of a transition function along a curve. -/
theorem hasDerivAt_transition {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) {i j : B.Index}
    (hi : γ t ∈ B.domain i) (hj : γ t ∈ B.domain j) :
    HasDerivAt (fun s => inner ℂ (B.frame j (γ s)) (B.frame i (γ s)))
      (Complex.I * ((B.form i (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)] -
        B.form j (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)] : ℝ) : ℂ) *
          inner ℂ (B.frame j (γ t)) (B.frame i (γ t))) t := by
  have hg : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => inner ℂ (B.frame j y) (B.frame i y)) (γ t) :=
    ((B.contMDiffOn_transition j i).contMDiffAt (((B.isOpen_domain j).inter
      (B.isOpen_domain i)).mem_nhds ⟨hj, hi⟩)).mdifferentiableAt (by simp)
  have h : HasFDerivAt (fun s => inner ℂ (B.frame j (γ s)) (B.frame i (γ s)))
      (show ℝ →L[ℝ] ℂ from (mfderiv I 𝓘(ℝ, ℂ) (fun y => inner ℂ (B.frame j y) (B.frame i y))
        (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t)) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hg.hasMFDerivAt.comp t hγ.hasMFDerivAt)
  refine h.hasDerivAt.congr_deriv ?_
  exact B.mfderiv_transition j i (γ t) ⟨hj, hi⟩ (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))

variable (B) in
/-- Near each time there is a parallel section that is not zero. -/
theorem exists_isParallelOn (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (t₀ : ℝ) :
    ∃ J : Set ℝ, IsOpen J ∧ J.OrdConnected ∧ t₀ ∈ J ∧
      ∃ u, B.IsParallelOn γ J u ∧ u t₀ ≠ 0 := by
  obtain ⟨i, hi⟩ := B.exists_mem_domain (γ t₀)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((B.isOpen_domain i).preimage hγ.continuous) t₀ hi
  set f : ℝ → ℝ := fun t => B.form i (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)] with hf
  have hc : ContinuousOn f (Metric.ball t₀ ε) := fun t ht =>
    (continuousAt_form_velocity (hγ t) (hball ht)).continuousWithinAt
  have hJ : (Metric.ball t₀ ε).OrdConnected := (convex_ball t₀ ε).ordConnected
  have hF : ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s => ∫ r in t₀..s, f r) (f t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      (hc.mono (hJ.uIcc_subset (Metric.mem_ball_self hε) ht)).intervalIntegrable
      (hc.stronglyMeasurableAtFilter Metric.isOpen_ball t ht)
      (hc.continuousAt (Metric.isOpen_ball.mem_nhds ht))
  refine ⟨Metric.ball t₀ ε, Metric.isOpen_ball, hJ, Metric.mem_ball_self hε,
    fun t => Complex.exp (-Complex.I * ((∫ r in t₀..t, f r : ℝ) : ℂ)) • B.frame i (γ t),
    fun t ht j hj => ?_, ?_⟩
  · have h1 := (((hF t ht).ofReal_comp.const_mul (-Complex.I)).cexp.mul
      (hasDerivAt_transition ((hγ t).mdifferentiableAt (by simp)) (hball ht) hj))
    simp only [inner_smul_right]
    refine h1.congr_deriv ?_
    simp only [hf]
    push_cast
    ring
  · refine smul_ne_zero (Complex.exp_ne_zero _) fun h => ?_
    simpa [h] using B.norm_frame i (γ t₀) hi

/-- Multiples of parallel sections are parallel. -/
theorem IsParallelOn.smul (hu : B.IsParallelOn γ J u) (c : ℂ) :
    B.IsParallelOn γ J fun t => c • u t := by
  simpa only [_root_.sub_smul, one_smul, sub_sub_cancel] using hu.sub_smul hu (1 - c)

/-- A section that is parallel on a set of times is parallel on every subset. -/
theorem IsParallelOn.mono (hu : B.IsParallelOn γ J u) (h : K ⊆ J) : B.IsParallelOn γ K u :=
  fun t ht => hu t (h ht)

/-- A section that is parallel on each of two sets of times is parallel on their union. -/
theorem IsParallelOn.union (hJ : B.IsParallelOn γ J u) (hK : B.IsParallelOn γ K u) :
    B.IsParallelOn γ (J ∪ K) u := fun t ht => ht.elim (hJ t) (hK t)

/-- Parallel sections over two intervals with a common time fit together. -/
theorem IsParallelOn.exists_union (hu : B.IsParallelOn γ J u) (hu' : B.IsParallelOn γ K u')
    (hγ : Continuous γ) (hJ : IsOpen J) (hJ' : J.OrdConnected) (hK : IsOpen K)
    (hK' : K.OrdConnected) {t : ℝ} (htJ : t ∈ J) (htK : t ∈ K) (h0 : u' t ≠ 0) :
    ∃ w, B.IsParallelOn γ (J ∪ K) w ∧ ∀ s ∈ J, w s = u s := by
  classical
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (u' t) h0).1 (B.finrank_line _) (u t)
  have hw : ∀ s ∈ J, (if s ∈ J then u s else c • u' s) = u s := fun s hs => if_pos hs
  have hw' : ∀ s ∈ K, (if s ∈ J then u s else c • u' s) = c • u' s := fun s hs => by
    split_ifs with h
    · exact (hu.mono inter_subset_left).eqOn ((hu'.smul c).mono inter_subset_right) hγ
        (hJ.inter hK) (hJ'.inter hK') ⟨htJ, htK⟩ ⟨h, hs⟩ hc.symm
    · rfl
  exact ⟨_, (hu.congr hJ hw).union ((hu'.smul c).congr hK hw'), hw⟩

variable (B) in
/-- Over an interval that contains two given times there is a parallel section that is not zero. -/
theorem exists_isParallelOn_of_pair (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (s t : ℝ) :
    ∃ J : Set ℝ, IsOpen J ∧ J.OrdConnected ∧ s ∈ J ∧ t ∈ J ∧
      ∃ u, B.IsParallelOn γ J u ∧ u s ≠ 0 := by
  refine PreconnectedSpace.induction₂' (fun s t => ∃ J : Set ℝ, IsOpen J ∧ J.OrdConnected ∧ s ∈ J ∧
    t ∈ J ∧ ∃ u, B.IsParallelOn γ J u ∧ u s ≠ 0) (fun x => ?_) ⟨fun x y z => ?_⟩ s t
  · obtain ⟨J, hJ, hJ', hx, u, hu, h0⟩ := B.exists_isParallelOn hγ x
    filter_upwards [hJ.mem_nhds hx] with y hy
    refine ⟨⟨J, hJ, hJ', hx, hy, u, hu, h0⟩, J, hJ, hJ', hy, hx, u, hu, fun h => h0 ?_⟩
    rw [← norm_eq_zero, hu.norm_eq hγ.continuous hJ hJ' hx hy, h, norm_zero]
  · rintro ⟨J, hJ, hJ', hx, hy, u, hu, h0⟩ ⟨K, hK, hK', hyK, hz, v, hv, hv0⟩
    obtain ⟨w, hw, hwu⟩ := hu.exists_union hv hγ.continuous hJ hJ' hK hK' hy hyK hv0
    exact ⟨J ∪ K, hJ.union hK, (hJ'.isPreconnected.union y hy hyK hK'.isPreconnected).ordConnected,
      .inl hx, .inr hz, w, hw, by rwa [hwu x hx]⟩

/-- **Parallel transport.** Along a continuously differentiable curve every vector over a point of
the curve is the value there of exactly one parallel section. -/
theorem existsUnique_isParallel (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a : ℝ) (v : B.Line (γ a)) :
    ∃! u : ∀ t, B.Line (γ t), B.IsParallel γ u ∧ u a = v := by
  have hex : ∀ t, ∃ J : Set ℝ, IsOpen J ∧ J.OrdConnected ∧ a ∈ J ∧ t ∈ J ∧
      ∃ u, B.IsParallelOn γ J u ∧ u a = v := fun t => by
    obtain ⟨J, hJ, hJ', ha, ht, u, hu, h0⟩ := B.exists_isParallelOn_of_pair hγ a t
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (u a) h0).1 (B.finrank_line _) v
    exact ⟨J, hJ, hJ', ha, ht, _, hu.smul c, hc⟩
  choose J hJ hJ' ha ht u hu huv using hex
  have key : ∀ t, ∀ s ∈ J t, u s s = u t s := fun t s hs =>
    ((hu s).mono inter_subset_left).eqOn ((hu t).mono inter_subset_right) hγ.continuous
      ((hJ s).inter (hJ t)) ((hJ' s).inter (hJ' t)) ⟨ha s, ha t⟩ ⟨ht s, hs⟩
      ((huv s).trans (huv t).symm)
  have hU : B.IsParallelOn γ univ fun t => u t t := fun t _ =>
    (hu t).congr (hJ t) (key t) t (ht t)
  have h1 : ∀ w, B.IsParallel γ w → B.IsParallelOn γ univ w := fun w hw t _ => hw t
  exact ⟨fun t => u t t, ⟨fun t => hU t (mem_univ t), huv a⟩, fun w hw => funext fun t =>
    (h1 w hw.1).eqOn hU hγ.continuous isOpen_univ ordConnected_univ (mem_univ a) (mem_univ t)
      (hw.2.trans (huv a).symm)⟩

end Manifold.HermitianLineConnection
