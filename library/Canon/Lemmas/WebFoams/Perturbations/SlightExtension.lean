/-
Solutions of equations of first order off a set of codimension two in a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormInCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected

/-!
# Solutions off sets of codimension two

On a Riemannian manifold let a function solve a linear equation of first order off a closed set of
codimension two.  Then it extends smoothly over this set.

## Main results

* `FurtherProofs.Orbifold.IsSlight.exists_contMDiffAt`: functions near a point.
* `FurtherProofs.Orbifold.IsSlight.exists_gradient_eq`: sections with a given gradient.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : InstantonKnot.MetricFrame I M n} {S : Set M}

set_option maxSynthPendingDepth 3 in
/-- **Solutions of equations of first order** extend over sets of codimension two. -/
theorem IsSlight.exists_contMDiffAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hS : IsSlight I S) {k : T.Index} {x : M} (hk : x ∈ T.source k)
    {L : Fin n → M → V →L[ℝ] V} {b : Fin n → M → V}
    (hL : ∀ i, ContMDiffOn I 𝓘(ℝ, V →L[ℝ] V) ∞ (L i) (T.source k))
    (hb : ∀ i, ContMDiffOn I 𝓘(ℝ, V) ∞ (b i) (T.source k)) {f : M → V}
    (hf : ∀ᶠ y in 𝓝 x, y ∉ S → MDifferentiableAt I 𝓘(ℝ, V) f y ∧
      ∀ i, frameDeriv (T.gauge k) i f y = L i y (f y) + b i y) :
    ∃ g : M → V, ContMDiffAt I 𝓘(ℝ, V) ∞ g x ∧ ∀ᶠ y in 𝓝 x, y ∉ S → g y = f y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set he := T.isLocalFrameOn_gaugeFrame k
  let x' : T.piece k := ⟨x, hk⟩
  set φ := extChartAt I x'
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.1 (inter_mem (extChartAt_target_mem_nhds (I := I) x')
    ((continuousAt_extChartAt_symm x').preimage_mem_nhds
      ((extChartAt_to_inv (I := I) x').symm ▸ (continuousAt_subtype_val (x := x')).eventually hf)))
  set B := Metric.ball (φ x') r
  have hp : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm B :=
    (contMDiffOn_extChartAt_symm x').mono fun y hy => (hB hy).1
  have hv {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : M → W}
      (hc : ContMDiffOn I 𝓘(ℝ, W) ∞ c (T.source k)) :
      ContMDiff I 𝓘(ℝ, W) ∞ fun z : T.piece k => c z := fun z =>
    (hc.contMDiffAt ((T.isOpen_source k).mem_nhds z.2)).comp z (contMDiff_subtype_val z)
  obtain ⟨A, hA, hAe, -⟩ := InstantonKnot.exists_formPullback he Metric.isOpen_ball hp
    fun i => hv (hL i)
  obtain ⟨β, hβ, hβe, -⟩ := InstantonKnot.exists_formPullback he Metric.isOpen_ball hp
    fun i => hv (hb i)
  set S' := {y | y ∈ B ∧ (φ.symm y : M) ∈ S}
  have hS' : dimH S' + 2 ≤ Module.finrank ℝ E := by
    refine (add_le_add_left (dimH_mono ?_) 2).trans (hS.dimH_add_two_le x)
    rintro y ⟨hy, hyS⟩
    have h := φ.map_target (hB hy).1
    rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source] at h
    exact ⟨_, ⟨by rwa [extChartAt_source], hyS⟩, φ.right_inv (hB hy).1⟩
  have hBS : B \ S' = B ∩ (fun y => (φ.symm y : M)) ⁻¹' Sᶜ := by
    ext y
    simp [S']
  obtain ⟨G, hG, hGf⟩ := exists_contDiffOn_of_hasFDerivAt hS' Metric.isOpen_ball
    (hBS ▸ (continuous_subtype_val.comp_continuousOn hp.continuousOn).isOpen_inter_preimage
      Metric.isOpen_ball hS.isClosed.isOpen_compl)
    (L := fun y => (A y).flip) (b := β) (f := fun y => f (φ.symm y))
    ((ContinuousLinearMap.flipₗᵢ ℝ E V V).contDiff.comp_contDiffOn hA) hβ fun y hy => by
      obtain ⟨hf1, hf2⟩ := (hB hy.1).2 fun h => hy.2 ⟨hy.1, h⟩
      have hf3 : MDifferentiableAt I 𝓘(ℝ, V) (fun z : T.piece k => f z) (φ.symm y) :=
        hf1.comp (φ.symm y) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      have hp1 := (hp.contMDiffAt (Metric.isOpen_ball.mem_nhds hy.1)).mdifferentiableAt (by simp)
      have h2 (v : E) : mfderiv I 𝓘(ℝ, V) (fun z : T.piece k => f z) (φ.symm y)
          (mfderiv 𝓘(ℝ, E) I φ.symm y v) = A y v (f (φ.symm y)) + β y v := by
        have h1 := he.coeff_sum_eq (fun _ => (mfderiv 𝓘(ℝ, E) I φ.symm y v : E))
          (mem_univ (φ.symm y))
        rw [hAe, hβe, _root_.sum_apply, ← Finset.sum_add_distrib]
        refine ((congrArg _ h1).trans (map_sum _ _ _)).trans (Finset.sum_congr rfl fun i _ => ?_)
        have h3 : frameDeriv (T.gauge k) i f (φ.symm y : M) =
            ∑ j, T.turn k (φ.symm y : M) i j • frameDeriv T.frame j f (φ.symm y : M) :=
          (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
        rw [map_smul, _root_.smul_apply, ← smul_add, ← hf2 i, h3, ← T.frameDeriv_gaugeFrame k hf1 i]
        rfl
      refine (hf3.comp y hp1).hasMFDerivAt.hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      rw [mfderiv_comp y hf3 hp1]
      exact h2 v
  refine ⟨G ∘ extChartAt I x, (hG.contDiffAt (Metric.ball_mem_nhds _ hr)).contMDiffAt.comp x
    contMDiffAt_extChartAt, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, extChartAt I x y ∈ B :=
    (continuousAt_extChartAt x).eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [h1, (T.isOpen_source k).mem_nhds hk, extChartAt_source_mem_nhds (I := I) x]
    with y hy hyk hyx hyS
  have h2 : φ.symm (φ ⟨y, hyk⟩) = ⟨y, hyk⟩ := by
    refine φ.left_inv ?_
    rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source]
    rwa [extChartAt_source] at hyx
  have h3 : (φ.symm (extChartAt I x y) : M) = y := congrArg Subtype.val h2
  exact (hGf ⟨hy, fun h => hyS (h3 ▸ h.2)⟩).trans (congrArg f h3)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : InstantonKnot.MetricBundle T V}

/-- Sections which agree off a set of codimension two near a point agree there. -/
theorem IsSlight.eq_of_isDiffAt (hS : IsSlight I S) {x : M} {g h : M → V}
    (hg : F.IsDiffAt g x) (hh : F.IsDiffAt h x) (he : ∀ᶠ y in 𝓝 x, y ∉ S → g y = h y) :
    g x = h x := by
  refine (F.turn (T.index x) x).injective (tendsto_nhds_unique_of_frequently_eq hg.continuousAt
    hh.continuousAt ((mem_closure_iff_frequently.1 (hS.dense_compl x)).mp
      (he.mono fun y hy hyS => congrArg (F.turn (T.index x) y) (hy hyS))))

variable [FiniteDimensional ℝ V]

/-- **Sections with a given gradient** off a set of codimension two extend. -/
theorem IsSlight.exists_gradient_eq (hS : IsSlight I S) {R : Set M} (hR : IsOpen R)
    {b : M → PiLp 2 fun _ : Fin n => V} (hb : F.forms.IsSmooth b) {f : M → V}
    (hf : ∀ x ∈ R, x ∉ S → F.IsDiffAt f x ∧ F.gradient f x = b x) :
    ∃ g, (∀ x ∈ R, F.IsSmoothAt g x ∧ F.gradient g x = b x) ∧ ∀ x ∈ R, x ∉ S → g x = f x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h (x : M) (hx : x ∈ R) :
      ∃ g, F.IsSmoothAt g x ∧ ∀ᶠ y in 𝓝 x, y ∉ S → g y = f y := by
    set k := T.index x
    have hk : x ∈ T.source k := T.mem_source_index x
    obtain ⟨g, hg, hgf⟩ := hS.exists_contMDiffAt (T := T) (f := F.read k f) hk
      (L := fun i => -F.gaugeForm k i) (b := fun i y => F.forms.read k b y i)
      (fun i y hy => ((F.contMDiffAt_gaugeForm hy i).neg).contMDiffWithinAt)
      (fun i => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i).contMDiff.comp_contMDiffOn (hb k))
      <| by
        filter_upwards [hR.mem_nhds hx, (T.isOpen_source k).mem_nhds hk] with y hy hyk hyS
        obtain ⟨h1, h2⟩ := hf y hy hyS
        refine ⟨(InstantonKnot.MetricBundle.isDiffAt_iff hyk).1 h1, fun i => ?_⟩
        have h3 := InstantonKnot.MetricBundle.forms_read_gradient hyk h1 i
        rw [InstantonKnot.MetricBundle.read, h2] at h3
        exact eq_neg_add_of_add_eq ((add_comm _ _).trans h3.symm)
    refine ⟨fun y => (F.turn k y).symm (g y), (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
      (hg.congr_of_eventuallyEq (.of_forall fun y => (F.turn k y).apply_symm_apply _)),
        hgf.mono fun y hy hyS => ?_⟩
    exact (congrArg (F.turn k y).symm (hy hyS)).trans ((F.turn k y).symm_apply_apply _)
  choose! g hg hgf using h
  have h1 {x : M} (hx : x ∈ R) : (fun y => g y y) =ᶠ[𝓝 x] g x := by
    filter_upwards [hR.mem_nhds hx, (hg x hx).eventually_isDiffAt, (hgf x hx).eventually_nhds]
      with y hy hyx hyf
    exact hS.eq_of_isDiffAt (hg y hy).isDiffAt hyx ((hgf y hy).and hyf |>.mono fun z hz hzS =>
      (hz.1 hzS).trans (hz.2 hzS).symm)
  have h2 {x : M} (hx : x ∈ R) := (hg x hx).congr_of_eventuallyEq (h1 hx)
  refine ⟨fun y => g y y, fun x hx => ⟨h2 hx, ?_⟩, fun x hx hxS =>
    (hgf x hx).self_of_nhds hxS⟩
  refine hS.eq_of_isDiffAt (F := F.forms) (h2 hx).gradient.isDiffAt (hb.isDiffAt x) ?_
  filter_upwards [hR.mem_nhds hx] with y hy hyS
  rw [← (hf y hy hyS).2]
  refine PiLp.ext fun i => InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq ?_ i
  filter_upwards [hR.mem_nhds hy, hS.isClosed.isOpen_compl.mem_nhds hyS] with z hz hzS
  exact (hgf z hz).self_of_nhds hzS

end FurtherProofs.Orbifold
