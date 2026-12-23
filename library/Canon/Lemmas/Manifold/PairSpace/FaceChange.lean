/-
Polar parameters of nearby pairs of points in two charts.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.PolarLift
import Canon.Lemmas.Manifold.PairSpace.Distinct

/-!
# The polar parameters at a face of the compactified pairs in two charts

Near a face of the compactified pairs, two points are given by a vector `u = t • w` that is zero on
the face and the position `v` of a finite point.  In other charts of the finite points the vector is
`(t * c) • w'`, with a positive number `c` and a vector `w'` that are smooth functions of
`(t, w, v)`, also at `t = 0`.

## Main results

* `Manifold.PairPiece.exists_faceChange`: the parameters in other charts.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Changes of charts are smooth. -/
theorem contDiffAt_chart_trans {f g : OpenPartialHomeomorph M E₃}
    (hf : f ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hg : g ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {v : E₃} (hv : v ∈ f.target) (hvg : f.symm v ∈ g.source) :
    ContDiffAt ℝ ∞ (fun v => g (f.symm v)) v :=
  (((contMDiffOn_of_mem_maximalAtlas hg).contMDiffAt (g.open_source.mem_nhds hvg)).comp v
    ((contMDiffOn_symm_of_mem_maximalAtlas hf).contMDiffAt
      (f.open_target.mem_nhds hv))).contDiffAt

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a change of charts is injective. -/
theorem fderiv_chartChange_ne_zero {f g : OpenPartialHomeomorph M E₃}
    (hf : f ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hg : g ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {v w : E₃} (hv : v ∈ f.target) (hvg : f.symm v ∈ g.source) (hw : w ≠ 0) :
    fderiv ℝ (fun v => g (f.symm v)) v w ≠ 0 := by
  have h1 := contDiffAt_chart_trans hf hg hv hvg
  have h2 : ContDiffAt ℝ ∞ (fun v => f (g.symm v)) (g (f.symm v)) := by
    refine contDiffAt_chart_trans hg hf (g.map_source hvg) ?_
    rw [g.left_inv hvg]
    exact f.map_target hv
  have hev : (fun v => f (g.symm v)) ∘ (fun v => g (f.symm v)) =ᶠ[𝓝 v] id := by
    filter_upwards [f.open_target.mem_nhds hv,
      (f.continuousAt_symm hv).preimage_mem_nhds (g.open_source.mem_nhds hvg)] with y hy hyg
    show f (g.symm (g (f.symm y))) = y
    rw [g.left_inv hyg, f.right_inv hy]
  have h3 := fderiv_comp v (h2.differentiableAt (by simp)) (h1.differentiableAt (by simp))
  rw [hev.fderiv_eq, fderiv_id] at h3
  intro h
  apply hw
  have := congrArg (fun L : E₃ →L[ℝ] E₃ => L w) h3
  simpa [h] using this

namespace PairPiece

variable {ψ : OpenPartialHomeomorph M E₃}

/-- The change from the charts of one piece to those of another, for both points. -/
def chartChange (ψ : OpenPartialHomeomorph M E₃) (i j : PairPiece M) (a : E₃ × E₃) : E₃ × E₃ :=
  ((j.charts ψ).1 ((i.charts ψ).1.symm a.1), (j.charts ψ).2 ((i.charts ψ).2.symm a.2))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The charts of a piece at a face. -/
theorem charts_of_isAt {s : PairFace} {i : PairPiece M} (hi : i.IsAt s) :
    (s = .diagonal → (i.charts ψ).1 = (i.charts ψ).2) ∧ (s = .first → (i.charts ψ).1 = ψ) ∧
      (s = .second → (i.charts ψ).2 = ψ) := by
  cases i with
  | apart => exact hi.elim
  | single s' =>
    obtain rfl : s' = s := hi
    cases s' <;> simp [charts]
  | double s' => simp [charts]

/-- **The polar parameters at a face in other charts.** -/
theorem exists_faceChange (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {s : PairFace}
    {i j : PairPiece M} (hi : i.IsAt s) (hj : j.IsAt s) {w₀ v₀ : E₃} (hw₀ : w₀ ≠ 0)
    (h1 : (s.place (0, v₀)).1 ∈ (i.charts ψ).1.target)
    (h2 : (s.place (0, v₀)).2 ∈ (i.charts ψ).2.target)
    (h3 : (i.charts ψ).1.symm (s.place (0, v₀)).1 ∈ (j.charts ψ).1.source)
    (h4 : (i.charts ψ).2.symm (s.place (0, v₀)).2 ∈ (j.charts ψ).2.source) :
    ∃ (c : ℝ × E₃ × E₃ → ℝ) (w v : ℝ × E₃ × E₃ → E₃) (V : Set (ℝ × E₃ × E₃)), IsOpen V ∧
      (0, w₀, v₀) ∈ V ∧ ContDiffOn ℝ ∞ c V ∧ ContDiffOn ℝ ∞ w V ∧ ContDiffOn ℝ ∞ v V ∧
        ∀ q ∈ V, 0 < c q ∧ w q ≠ 0 ∧ s.place ((q.1 * c q) • w q, v q) =
          i.chartChange ψ j (s.place (q.1 • q.2.1, q.2.2)) := by
  obtain ⟨hi1, hi2⟩ := charts_mem_maximalAtlas hψ i
  obtain ⟨hj1, hj2⟩ := charts_mem_maximalAtlas hψ j
  obtain ⟨di, fi, si⟩ := charts_of_isAt (ψ := ψ) hi
  obtain ⟨dj, fj, sj⟩ := charts_of_isAt (ψ := ψ) hj
  have hw : ContDiff ℝ ∞ fun q : ℝ × E₃ × E₃ => q.2.1 := contDiff_snd.fst
  have hv : ContDiff ℝ ∞ fun q : ℝ × E₃ × E₃ => q.2.2 := contDiff_snd.snd
  have hu : Continuous fun q : ℝ × E₃ × E₃ => q.1 • q.2.1 :=
    continuous_fst.smul continuous_snd.fst
  -- the points that both charts see
  have ho : ∀ f g : OpenPartialHomeomorph M E₃, IsOpen (f.target ∩ f.symm ⁻¹' g.source) :=
    fun f g => f.symm.isOpen_inter_preimage g.open_source
  have hτ : ∀ {f g : OpenPartialHomeomorph M E₃}, f ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M →
      g ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M → ContDiffOn ℝ ∞
        (fun q : ℝ × E₃ × E₃ => g (f.symm q.2.2)) {q | q.2.2 ∈ f.target ∩ f.symm ⁻¹' g.source} :=
    fun {f g} hf hg q hq => (ContDiffAt.comp (g := fun v => g (f.symm v))
      (f := fun q : ℝ × E₃ × E₃ => q.2.2) q (contDiffAt_chart_trans hf hg hq.1 hq.2)
        hv.contDiffAt).contDiffWithinAt
  cases s with
  | diagonal =>
    obtain ⟨f, hf⟩ : ∃ f, f = (i.charts ψ).1 := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = (j.charts ψ).1 := ⟨_, rfl⟩
    rw [← hf] at h1 h3 hi1
    rw [← hg] at h3 hj1
    have ef : (i.charts ψ).2 = f := hf ▸ (di rfl).symm
    have eg : (j.charts ψ).2 = g := hg ▸ (dj rfl).symm
    have hv₀ : v₀ ∈ f.target ∩ f.symm ⁻¹' g.source := ⟨h1, h3⟩
    set τ : E₃ → E₃ := fun v => g (f.symm v) with hτ'
    have hτ0 : HasFDerivAt τ (fderiv ℝ τ v₀) v₀ :=
      ((contDiffAt_chart_trans hi1 hj1 hv₀.1 hv₀.2).differentiableAt (by simp)).hasFDerivAt
    have hadd : Tendsto (fun x : E₃ × E₃ => x.1 + x.2) (𝓝 (v₀, 0)) (𝓝 v₀) := by
      have : Continuous fun x : E₃ × E₃ => x.1 + x.2 := by fun_prop
      simpa using this.tendsto (v₀, 0)
    obtain ⟨c, w, V, hV, hmem, hc, hw', hVq⟩ := ComplementaryLemmas.RealBlowUp.exists_polarLift
      (f := fun x : E₃ × E₃ => τ (x.1 + x.2) - τ x.1) (y₀ := v₀) (u₀ := w₀) (by
        filter_upwards [hadd.eventually ((ho f g).mem_nhds hv₀),
          (continuous_fst.tendsto (v₀, (0 : E₃))).eventually ((ho f g).mem_nhds hv₀)] with x hx hx'
        exact (ContDiffAt.comp (g := τ) (f := fun x : E₃ × E₃ => x.1 + x.2) x
          (contDiffAt_chart_trans hi1 hj1 hx.1 hx.2) (by fun_prop)).sub
            (ContDiffAt.comp (g := τ) (f := fun x : E₃ × E₃ => x.1) x
              (contDiffAt_chart_trans hi1 hj1 hx'.1 hx'.2) (by fun_prop)))
      (by simp) (by
        have d1 : HasFDerivAt (fun x : E₃ × E₃ => τ (x.1 + x.2)) ((fderiv ℝ τ v₀).comp
            (ContinuousLinearMap.fst ℝ E₃ E₃ + ContinuousLinearMap.snd ℝ E₃ E₃)) (v₀, 0) :=
          HasFDerivAt.comp (g := τ) (f := fun x : E₃ × E₃ => x.1 + x.2) (v₀, (0 : E₃))
            (by simpa using hτ0) (hasFDerivAt_fst.add hasFDerivAt_snd)
        have d2 : HasFDerivAt (fun x : E₃ × E₃ => τ x.1) ((fderiv ℝ τ v₀).comp
            (ContinuousLinearMap.fst ℝ E₃ E₃)) (v₀, 0) :=
          HasFDerivAt.comp (g := τ) (f := fun x : E₃ × E₃ => x.1) (v₀, (0 : E₃)) hτ0 hasFDerivAt_fst
        rw [show (fun x : E₃ × E₃ => τ (x.1 + x.2) - τ x.1) =
          (fun x : E₃ × E₃ => τ (x.1 + x.2)) - fun x => τ x.1 from rfl, (d1.sub d2).fderiv]
        simpa using fderiv_chartChange_ne_zero hi1 hj1 hv₀.1 hv₀.2 hw₀)
    have hperm : ContDiff ℝ ∞ fun q : ℝ × E₃ × E₃ => (q.2.2, q.1, q.2.1) :=
      hv.prodMk (contDiff_fst.prodMk hw)
    refine ⟨fun q => c (q.2.2, q.1, q.2.1), fun q => w (q.2.2, q.1, q.2.1), fun q => τ q.2.2,
      (fun q : ℝ × E₃ × E₃ => (q.2.2, q.1, q.2.1)) ⁻¹' V ∩
        {q | q.2.2 ∈ f.target ∩ f.symm ⁻¹' g.source},
      (hV.preimage hperm.continuous).inter ((ho _ _).preimage hv.continuous), ⟨hmem, hv₀⟩,
      hc.comp hperm.contDiffOn fun q hq => hq.1, hw'.comp hperm.contDiffOn fun q hq => hq.1,
      (hτ hi1 hj1).mono inter_subset_right, fun q hq => ?_⟩
    obtain ⟨e1, e2, e3, -⟩ := hVq _ hq.1
    refine ⟨e1, norm_pos_iff.1 (by rw [e2]; exact one_pos), ?_⟩
    rw [chartChange, ← hf, ← hg, ef, eg]
    refine Prod.ext rfl ?_
    show τ q.2.2 + (q.1 * c (q.2.2, q.1, q.2.1)) • w (q.2.2, q.1, q.2.1) = τ (q.2.2 + q.1 • q.2.1)
    rw [← e3, add_sub_cancel]
  | first =>
    have e1 : ∀ {u : E₃}, u ∈ ψ.target → (j.charts ψ).1 ((i.charts ψ).1.symm u) = u := fun hu => by
      rw [fi rfl, fj rfl, ψ.right_inv hu]
    rw [fi rfl] at h1
    refine ⟨fun _ => 1, fun q => q.2.1, fun q => (j.charts ψ).2 ((i.charts ψ).2.symm q.2.2),
      ({q | q.1 • q.2.1 ∈ ψ.target} ∩ {q | q.2.1 ≠ 0}) ∩
        {q | q.2.2 ∈ (i.charts ψ).2.target ∩ (i.charts ψ).2.symm ⁻¹' (j.charts ψ).2.source},
      ((ψ.open_target.preimage hu).inter (isOpen_ne_fun hw.continuous continuous_const)).inter
        ((ho _ _).preimage hv.continuous), ⟨⟨?_, hw₀⟩, h2, h4⟩, contDiffOn_const, hw.contDiffOn,
      (hτ hi2 hj2).mono inter_subset_right, fun q hq => ⟨one_pos, hq.1.2, ?_⟩⟩
    · show (0 : ℝ) • w₀ ∈ ψ.target
      rw [zero_smul]
      exact h1
    · rw [mul_one]
      exact Prod.ext (e1 hq.1.1).symm rfl
  | second =>
    have e1 : ∀ {u : E₃}, u ∈ ψ.target → (j.charts ψ).2 ((i.charts ψ).2.symm u) = u := fun hu => by
      rw [si rfl, sj rfl, ψ.right_inv hu]
    rw [si rfl] at h2
    refine ⟨fun _ => 1, fun q => q.2.1, fun q => (j.charts ψ).1 ((i.charts ψ).1.symm q.2.2),
      ({q | q.1 • q.2.1 ∈ ψ.target} ∩ {q | q.2.1 ≠ 0}) ∩
        {q | q.2.2 ∈ (i.charts ψ).1.target ∩ (i.charts ψ).1.symm ⁻¹' (j.charts ψ).1.source},
      ((ψ.open_target.preimage hu).inter (isOpen_ne_fun hw.continuous continuous_const)).inter
        ((ho _ _).preimage hv.continuous), ⟨⟨?_, hw₀⟩, h1, h3⟩, contDiffOn_const, hw.contDiffOn,
      (hτ hi1 hj1).mono inter_subset_right, fun q hq => ⟨one_pos, hq.1.2, ?_⟩⟩
    · show (0 : ℝ) • w₀ ∈ ψ.target
      rw [zero_smul]
      exact h2
    · rw [mul_one]
      exact Prod.ext rfl (e1 hq.1.1).symm

end PairPiece

end Manifold
