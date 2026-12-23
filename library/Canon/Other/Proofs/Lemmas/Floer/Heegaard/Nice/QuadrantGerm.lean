import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.AxisChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Bands
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Darts

/-!
# Quadrants near a point in two charts

Near a point, the quadrants and sides of curves are the same in two charts in which the curves
are the zero sets of the coordinates, up to renaming.

## Main definitions

* `Canon.Floer.Heegaard.graphShear`: the plane sheared along a graph.

## Main results

* `Canon.Floer.Heegaard.exists_openQuadrant_eventually`: quadrants go to quadrants;
* `Canon.Floer.Heegaard.exists_side_eventually`: sides of a graph go to sides of an axis.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Examples (E2)
open CurveSystem Nice

variable {S : Type*} [TopologicalSpace S]

/-- The plane moved down by the height of a graph and left by `a`. -/
def graphShear (φ : ℝ → ℝ) (hφ : Continuous φ) (a : ℝ) : E2 ≃ₜ E2 where
  toFun v := !₂[v 0 - a, v 1 - φ (v 0)]
  invFun v := !₂[v 0 + a, v 1 + φ (v 0 + a)]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem graphShear_apply {φ : ℝ → ℝ} {hφ : Continuous φ} {a : ℝ} (v : E2) :
    graphShear φ hφ a v = !₂[v 0 - a, v 1 - φ (v 0)] :=
  rfl

/-- In a chart the shear along a smooth graph is positive. -/
theorem isPositiveChart_graphShear {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : ℝ) :
    IsPositiveChart (standardOrientation 2)
      (graphShear φ hφ.continuous a).toOpenPartialHomeomorph := by
  have h0 : ContDiff ℝ ∞ fun v : E2 => v 0 := contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))
  have h1 : ContDiff ℝ ∞ fun v : E2 => v 1 := contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))
  have hf : ContDiff ℝ ∞ (graphShear φ hφ.continuous a : E2 → E2) := by
    refine (contDiff_piLp (p := 2)).2 fun i => ?_
    fin_cases i
    · simpa [graphShear_apply] using h0.sub (contDiff_const (c := a))
    · simpa [graphShear_apply] using h1.sub (hφ.comp h0)
  have hf' : ContDiff ℝ ∞ ((graphShear φ hφ.continuous a).symm : E2 → E2) := by
    refine (contDiff_piLp (p := 2)).2 fun i => ?_
    fin_cases i
    · simpa [graphShear] using h0.add (contDiff_const (c := a))
    · simpa [graphShear] using h1.add (hφ.comp (h0.add (contDiff_const (c := a))))
  refine isPositiveChart_of_det_pos hf.contDiffOn hf'.contDiffOn fun v _ => ?_
  set D := fderiv ℝ (graphShear φ hφ.continuous a : E2 → E2) v
  have hd : HasFDerivAt (graphShear φ hφ.continuous a : E2 → E2) D v :=
    (hf.differentiable (by simp) v).hasFDerivAt
  have hD0 : ∀ u, D u 0 = u 0 := fun u => by
    have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (graphShear φ hφ.continuous a v)
      (0 : Fin 2)).comp v hd).unique
      (show HasFDerivAt (fun v => graphShear φ hφ.continuous a v 0) _ v by
        simpa [graphShear_apply] using
          (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (0 : Fin 2)).sub_const (c := a))
    simpa using DFunLike.congr_fun h u
  have hD1 : D !₂[0, 1] 1 = 1 := by
    have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (graphShear φ hφ.continuous a v)
      (1 : Fin 2)).comp v hd).unique
      (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (1 : Fin 2)).sub
        ((hφ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt v
          (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (0 : Fin 2)))).congr_of_eventuallyEq
        (Eventually.of_forall fun w => by simp [graphShear_apply]))
    simpa using DFunLike.congr_fun h !₂[0, 1]
  rw [show fderiv ℝ ((graphShear φ hφ.continuous a).toOpenPartialHomeomorph : E2 → E2) v = D
    from rfl, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  have hs : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2) = !₂[0, 1] := by
    ext i; fin_cases i <;> simp
  simp [LinearMap.toMatrix_apply, hD0, hs, hD1]

/-- Near a point which one chart sends to the origin, each quadrant of it lies in a quadrant of
another chart whose coordinates vanish only with those of the first. -/
theorem exists_openQuadrant_eventually {c c' : OpenPartialHomeomorph S E2} {p : S}
    (hp : p ∈ c.source) (hp' : p ∈ c'.source) (h0 : c p = 0)
    (hev : ∀ᶠ z in 𝓝 p, (c' z 0 = 0 → c z 0 = 0) ∧ (c' z 1 = 0 → c z 1 = 0)) (q : Fin 4) :
    ∃ q', ∀ᶠ z in 𝓝 p, c z ∈ openQuadrant q → c' z ∈ openQuadrant q' := by
  obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1 (hev.and
    ((c.open_source.eventually_mem hp).and (c'.open_source.eventually_mem hp')))
  have hNs : N ⊆ c.source := fun z hz => (hN z hz).2.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_image_of_subset_source hNo hNs) (c p)
    ⟨p, hpN, rfl⟩
  rw [h0] at hball
  set T := c.symm '' (ball (0 : E2) r ∩ openQuadrant q)
  have htgt : ball (0 : E2) r ⊆ c.target := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := hball hv
    exact c.map_source (hNs hz)
  have hTN : T ⊆ N := by
    rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hball hv
    rwa [c.left_inv (hNs hz)]
  have hTc : IsPreconnected T :=
    ((convex_ball _ _).inter (convex_openQuadrant q)).isPreconnected.image _
      (c.continuousOn_symm.mono (inter_subset_left.trans htgt))
  have hne : ∀ z ∈ T, ∃ q', c' z ∈ openQuadrant q' := by
    intro z hz
    obtain ⟨v, ⟨hvb, hv⟩, rfl⟩ := hz
    obtain ⟨h, -, -⟩ := hN _ (hTN ⟨v, ⟨hvb, hv⟩, rfl⟩)
    rw [c.right_inv (htgt hvb)] at h
    obtain ⟨h₀, h₁⟩ := hv
    exact exists_mem_openQuadrant (fun e => h₀.ne' (by rw [h.1 e, zero_mul]))
      fun e => h₁.ne' (by rw [h.2 e, zero_mul])
  by_cases hT : T.Nonempty
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [hNo.mem_nhds hpN,
      (c.continuousAt hp).preimage_mem_nhds (by rw [h0]; exact ball_mem_nhds _ hr)] with z hz hzb hq
    exact absurd ⟨_, ⟨c z, ⟨hzb, hq⟩, c.left_inv (hNs hz)⟩⟩ hT
  obtain ⟨z₀, hz₀⟩ := hT
  obtain ⟨q', hq'⟩ := hne z₀ hz₀
  refine ⟨q', ?_⟩
  have hP : IsPreconnected (c' '' T) :=
    hTc.image _ (c'.continuousOn.mono fun z hz => (hN z (hTN hz)).2.2)
  have hsub : c' '' T ⊆ openQuadrant q' ∪ ⋃ (r') (_ : r' ≠ q'), openQuadrant r' := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r', hr'⟩ := hne z hz
    by_cases e : r' = q'
    · exact Or.inl (e ▸ hr')
    · exact Or.inr (mem_iUnion₂.2 ⟨r', e, hr'⟩)
  have hin := hP.subset_left_of_subset_union (isOpen_openQuadrant q')
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_openQuadrant _)
    (Set.disjoint_left.2 fun v hv hv' => by
      obtain ⟨r', hr', hvr⟩ := mem_iUnion₂.1 hv'
      exact hr' (eq_of_mem_openQuadrant hvr hv))
    hsub ⟨_, mem_image_of_mem c' hz₀, hq'⟩
  filter_upwards [hNo.mem_nhds hpN,
    (c.continuousAt hp).preimage_mem_nhds (by rw [h0]; exact ball_mem_nhds _ hr)] with z hz hzb hq
  exact hin (mem_image_of_mem c' ⟨c z, ⟨hzb, hq⟩, c.left_inv (hNs hz)⟩)

/-- Near a point where a graph in one chart is an axis of another, the two sides of the graph are
the two sides of the axis. -/
theorem exists_side_eventually {c c' : OpenPartialHomeomorph S E2} {p : S} (hp : p ∈ c.source)
    (hp' : p ∈ c'.source) (h0 : c' p = 0) {φ : ℝ → ℝ} (hφ : Continuous φ) {l : Fin 2}
    (hev : ∀ᶠ z in 𝓝 p, c' z l = 0 ↔ c z 1 = φ (c z 0)) :
    ∃ s : Bool, ∀ᶠ z in 𝓝 p, ∀ b : Bool, 0 < sgn b * (c z 1 - φ (c z 0)) →
      0 < sgn (s == b) * c' z l := by
  set d := c ≫ₕ (graphShear φ hφ 0).toOpenPartialHomeomorph
  have hd : ∀ z, d z 1 = c z 1 - φ (c z 0) := fun z => by
    simp [d, graphShear_apply]
  have hpd : p ∈ d.source := ⟨hp, trivial⟩
  have hd0 : d p 1 = 0 := by
    rw [hd, sub_eq_zero]
    exact hev.self_of_nhds.1 (by rw [h0]; simp)
  obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1 (hev.and
    ((d.open_source.eventually_mem hpd).and (c'.open_source.eventually_mem hp')))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (d.isOpen_image_of_subset_source hNo fun z hz => (hN z hz).2.1) (d p) ⟨p, hpN, rfl⟩
  have hmem : ∀ v ∈ ball (d p) r, d.symm v ∈ N ∧ d (d.symm v) = v := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := hball hv
    rw [d.left_inv (hN z hz).2.1]
    exact ⟨hz, rfl⟩
  set f : E2 → ℝ := fun v => c' (d.symm v) l
  have hfc : ContinuousOn f (ball (d p) r) :=
    (PiLp.continuous_apply 2 _ l).comp_continuousOn (c'.continuousOn.comp
      (d.continuousOn_symm.mono fun v hv => by
        rw [← (hmem v hv).2]
        exact d.map_source (hN _ (hmem v hv).1).2.1) fun v hv => (hN _ (hmem v hv).1).2.2)
  have hfz : ∀ v ∈ ball (d p) r, (f v = 0 ↔ v 1 = 0) := fun v hv => by
    have h := (hN _ (hmem v hv).1).1
    rw [h, ← sub_eq_zero, ← hd, (hmem v hv).2]
  set B : Bool → Set E2 := fun b => ball (d p) r ∩ {v | 0 < sgn b * v 1}
  have hconst : ∀ b, ∀ v ∈ B b, ∀ w ∈ B b, 0 < f v → 0 < f w := by
    intro b v hv w hw hpos
    by_contra! hle
    have hB : IsPreconnected (B b) := ((convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage
      (sgn b • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap))).isPreconnected
    obtain ⟨z, hz, hz0⟩ := hB.intermediate_value hw hv (hfc.mono inter_subset_left) ⟨hle, hpos.le⟩
    have h2 : 0 < sgn b * z 1 := hz.2
    rw [(hfz z hz.1).1 hz0, mul_zero] at h2
    exact h2.false
  -- the other chart takes both signs near the point
  have hboth : ∀ e : Bool, ∃ v ∈ ball (d p) r, 0 < sgn e * f v := by
    intro e
    have hN' : IsOpen (c' '' (N ∩ d ⁻¹' ball (d p) r)) := by
      refine c'.isOpen_image_of_subset_source ?_ fun z hz => (hN z hz.1).2.2
      exact (d.continuousOn.mono fun z hz => (hN z hz).2.1).isOpen_inter_preimage hNo isOpen_ball
    have h0m : (0 : E2) ∈ c' '' (N ∩ d ⁻¹' ball (d p) r) := ⟨p, ⟨hpN, mem_ball_self hr⟩, h0⟩
    have ht : Tendsto (fun w : ℝ => (sgn e * w) • EuclideanSpace.single l (1 : ℝ)) (𝓝[>] 0)
        (𝓝 (0 : E2)) := tendsto_nhdsWithin_of_tendsto_nhds
      (((continuous_const.mul continuous_id).smul continuous_const).tendsto' 0 0 (by simp))
    obtain ⟨w, ⟨z, ⟨hz, hzb⟩, he⟩, hw⟩ :=
      ((ht.eventually (hN'.mem_nhds h0m)).and self_mem_nhdsWithin).exists
    refine ⟨d z, hzb, ?_⟩
    show 0 < sgn e * c' (d.symm (d z)) l
    rw [d.left_inv (hN z hz).2.1, he]
    simpa [← mul_assoc, sgn_mul_self] using hw
  obtain ⟨v, hv, hvpos⟩ := hboth true
  obtain ⟨v', hv', hvneg⟩ := hboth false
  simp only [sgn_true, one_mul, sgn_false, neg_mul, Left.neg_pos_iff] at hvpos hvneg
  obtain ⟨b₀, hb₀⟩ := exists_sgn_mul_pos (a := v 1) fun e => hvpos.ne' ((hfz v hv).2 e)
  have key : ∀ b : Bool, ∀ w ∈ B b, 0 < sgn (b₀ == b) * f w := by
    intro b w hw
    have hne : f w ≠ 0 := fun e => by
      have h2 : 0 < sgn b * w 1 := hw.2
      rw [(hfz w hw.1).1 e, mul_zero] at h2
      exact h2.false
    by_cases hb : b = b₀
    · subst hb
      simpa using hconst b v ⟨hv, hb₀⟩ w hw hvpos
    · have hbb : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hbb
      obtain ⟨b', hb'⟩ := exists_sgn_mul_pos (a := v' 1) fun e => hvneg.ne ((hfz v' hv').2 e)
      have hb'ne : b' = !b₀ := by
        by_contra hne'
        obtain rfl : b' = b₀ := by cases b' <;> cases b₀ <;> simp_all
        exact hvneg.not_gt (hconst b' v ⟨hv, hb₀⟩ v' ⟨hv', hb'⟩ hvpos)
      subst hb'ne
      rcases hne.lt_or_gt with hlt | hgt
      · rw [show (b₀ == !b₀) = false by cases b₀ <;> rfl]
        simpa using hlt
      · exact absurd (hconst _ w hw v' ⟨hv', hb'⟩ hgt) hvneg.not_gt
  refine ⟨b₀, ?_⟩
  filter_upwards [hNo.mem_nhds hpN,
    (d.continuousAt hpd).preimage_mem_nhds (ball_mem_nhds _ hr)] with z hz hzb b hb
  have h := key b (d z) ⟨hzb, show 0 < sgn b * d z 1 by rwa [hd]⟩
  simp only [f, d.left_inv (hN z hz).2.1] at h
  exact h

end Canon.Floer.Heegaard

end
