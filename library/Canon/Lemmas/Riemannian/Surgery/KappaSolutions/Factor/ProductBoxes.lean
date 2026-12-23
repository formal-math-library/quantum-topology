/-
Boxes in which all metrics of a flow with a parallel potential are products.
-/
import Canon.Lemmas.Manifold.LevelBoxes
import Canon.Lemmas.Riemannian.Coordinate.Bianchi
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeSmooth.Coordinate
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.PotentialLines
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.FlowSplitting

/-!
# The boxes of a parallel potential of a flow

A parallel potential of a flow on `(-∞, 0]` is a function that has for each metric vanishing
Hessian and gradient of length one.  Its gradient is parallel, annihilates the Ricci tensor and
does not change with time, so about every point of a level there is a box in which the flow is
the product of a Ricci flow of the level with a line.

* `Riemannian.IsParallelPotential g φ`: parallel potentials.
* `Riemannian.Coord.IsFlowOn.exists_gradient_field`: the gradient does not change with time.
* `Riemannian.IsParallelPotential.exists_slice`: the product boxes.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- The Ricci tensor vanishes on the gradient of a function with vanishing Hessian. -/
theorem IsMetricOn.ricci_gradient_eq_zero {n : ℕ}
    {m : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ} {U : Set (Coord.Space n)}
    {f : Coord.Space n → ℝ} {y T : Coord.Space n} (hm : IsMetricOn m U) (hy : y ∈ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ y ∈ U, ∀ u v, fderiv ℝ (fderiv ℝ f) y u v = fderiv ℝ f y (christoffel m y u v))
    (hT : ∀ v, m y T v = fderiv ℝ f y v) (v : Coord.Space n) :
    ricci m y T v = 0 ∧ ricci m y v T = 0 := by
  have hR : ∀ u w, curvature m y u w T = 0 := fun u w => by_contra fun h0 =>
    (hm.pos y hy _ h0).ne' <| by
      rw [hm.apply_curvature_swap hy, hm.symm, hT, neg_eq_zero]
      exact fderiv_curvature_eq_zero hm hf (κ := 0)
        (fun x hx u v => by rw [hh x hx]; ring) hy _ _ _
  have h0 : ∀ v, ricci m y v T = 0 := fun v => by simp [ricci, hR]
  refine ⟨?_, h0 v⟩
  rw [Coord.ricci_eq_sum_ric hm hy, Finset.sum_comm,
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [Coord.ric_symm hm hy i j, mul_comm (T i) (v j)],
    ← Coord.ricci_eq_sum_ric hm hy, h0]

/-- The gradient of a function with vanishing Hessian is parallel. -/
theorem IsMetricOn.parallel_of_dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {f : E → ℝ} {X : E → E}
    (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ z ∈ U, ∀ u v, fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ f z (christoffel g z u v))
    (hX : ContDiffOn ℝ ∞ X U) (hdual : ∀ z ∈ U, ∀ v, g z (X z) v = fderiv ℝ f z v) :
    ∀ z ∈ U, ∀ u, fderiv ℝ X z u + christoffel g z u (X z) = 0 := fun z hz u => by
  have hd := ((((hg.contDiffAt hz).differentiableAt (by simp)).hasFDerivAt).clm_apply
    ((hX.contDiffAt (hg.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt)
  have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    (((hf.contDiffAt (hg.isOpen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  have h0 : ∀ v, g z (fderiv ℝ X z u + christoffel g z u (X z)) v = 0 := fun v => by
    have h1 := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) (hd.unique
      (hf2.congr_of_eventuallyEq (eventually_of_mem (hg.isOpen.mem_nhds hz)
        fun w hw => ContinuousLinearMap.ext (hdual w hw))))
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      fderiv_eq_christoffel hg.symm (hg.isInvertible hz), hh z hz, ← hdual z hz] at h1
    rw [map_add, add_apply]
    linarith
  by_contra hne
  exact (hg.pos z hz _ hne).ne' (h0 _)

/-- **The gradient of a parallel potential does not change with time.** -/
theorem Coord.IsFlowOn.exists_gradient_field {n : ℕ}
    {G : ℝ → Coord.Space (n + 1) → Coord.Space (n + 1) →L[ℝ] Coord.Space (n + 1) →L[ℝ] ℝ}
    {U : Set (Coord.Space (n + 1))} {f : Coord.Space (n + 1) → ℝ} (hG : Coord.IsFlowOn G (Iic 0) U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ t ≤ 0, ∀ z ∈ U, ∀ u v,
      fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ f z (christoffel (G t) z u v)) :
    ∃ X : Coord.Space (n + 1) → Coord.Space (n + 1), ContDiffOn ℝ ∞ X U ∧
      ∀ t ≤ 0, ∀ z ∈ U, ∀ v, G t z (X z) v = fderiv ℝ f z v := by
  have hU := (hG.isMetricOn 0).isOpen
  refine ⟨fun z => ContinuousLinearMap.inverse (G 0 z) (fderiv ℝ f z), ?_, fun t ht z hz => ?_⟩
  · intro z hz
    exact ((((hG.isMetricOn 0).isInvertible hz).contDiffAt_map_inverse.comp z
      ((hG.isMetricOn 0).contDiffAt hz)).clm_apply
      ((hf.contDiffAt (hU.mem_nhds hz)).fderiv_right (by simp))).contDiffWithinAt
  set k : ℝ → Coord.Space (n + 1) := fun s => ContinuousLinearMap.inverse (G s z) (fderiv ℝ f z) with hk
  have hself : ∀ s v, G s z (k s) v = fderiv ℝ f z v := fun s v => by
    rw [hk, ((hG.isMetricOn s).isInvertible hz).self_apply_inverse]
  have hGs : ∀ s ∈ Iic (0 : ℝ), ContDiffWithinAt ℝ ∞ (fun s => G s z) (Iic 0) s := fun s hs =>
    (hG.contDiffOn.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => ⟨hs, hz⟩) s hs
  have hk0 : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt k 0 (Iic 0) s := fun s hs => by
    have hkd := (((((hG.isMetricOn s).isInvertible hz).contDiffAt_map_inverse.comp_contDiffWithinAt
      s (hGs s hs)).clm_apply (contDiffWithinAt_const (c := fderiv ℝ f z))).differentiableWithinAt
        (by simp)).hasDerivWithinAt
    have hGd := ((hGs s hs).differentiableWithinAt (by simp)).hasDerivWithinAt
    set k' := derivWithin k (Iic 0) s
    have hu : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) s := uniqueDiffOn_Iic 0 s hs
    -- the rate of the metric annihilates the gradient
    have hrate : ∀ v, derivWithin (fun s => G s z) (Iic 0) s (k s) v = 0 := fun v => by
      refine (hu.eq_deriv _ ?_ (hG.hasDerivWithinAt_apply hs hz (k s) v)).trans ?_
      · have := (hGd.clm_apply (hasDerivWithinAt_const s _ (k s))).clm_apply
          (hasDerivWithinAt_const s _ v)
        simp at this
        exact this
      · rw [((hG.isMetricOn s).ricci_gradient_eq_zero hz hf (hh s hs) (hself s) v).1, mul_zero]
    have h0 : ∀ v, G s z k' v = 0 := fun v => by
      have h1 := ((hGd.clm_apply hkd).clm_apply (hasDerivWithinAt_const s _ v))
      have h2 := hu.eq_deriv _ (h1.congr_of_eventuallyEq
        (f₁ := fun _ => fderiv ℝ f z v) (Eventually.of_forall fun u => (hself u v).symm)
          (hself s v).symm) (hasDerivWithinAt_const s _ (fderiv ℝ f z v))
      have h3 := hrate v
      simp [hk] at h2 h3 ⊢
      linarith
    have hk' : k' = 0 := by_contra fun hne => ((hG.isMetricOn s).pos z hz _ hne).ne' (h0 _)
    exact hkd.congr_deriv hk'
  have hkt : k t = k 0 := (convex_Iic (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hk0 s hs).differentiableWithinAt)
    (fun s hs => by
      ext
      simp [(hk0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic 0 s hs)])
    ht (self_mem_Iic (a := (0 : ℝ)))
  intro v
  show G t z (k 0) v = _
  rw [← hkt, hself]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord.Space n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A parallel potential of a flow on `(-∞, 0]`: for every metric its Hessian vanishes and its
gradient has length one. -/
structure IsParallelPotential
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Coord.Space n)
      (fun x : M => TangentSpace (𝓡 n) x)) (φ : M → ℝ) : Prop where
  /-- The function is smooth. -/
  smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ
  /-- The gradient has length one. -/
  unit : ∀ t ≤ 0, HasUnitGradient (g t) φ
  /-- The Hessian vanishes. -/
  hess : ∀ t ≤ 0, ∀ e ∈ atlas (Coord.Space n) M, ∀ y ∈ e.target, ∀ u v,
    fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) y u v =
      fderiv ℝ (φ ∘ e.symm) y (christoffel (chartMetric (g t).inner e) y u v)

/-- **Product boxes.**  About every point of a level there is a box in which the flow is the product
of a Ricci flow `h` of the level with a line, with the curvatures of `h`. -/
theorem IsParallelPotential.exists_slice {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coord.Space (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 (n + 1)) ∞ (Coord.Space (n + 1))
      (fun x : M => TangentSpace (𝓡 (n + 1)) x)} {φ : M → ℝ}
    (hp : IsParallelPotential g φ) (hg : IsRicciFlowOn g (Iic 0)) {c : ℝ} {x : M} (hx : φ x = c) :
    ∃ r > 0, ∃ B : OpenPartialHomeomorph (Coord.Space n × ℝ) M,
      ∃ e ∈ atlas (Coord.Space (n + 1)) M,
      ∃ h : ℝ → Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ,
      Manifold.IsLevelBox φ c B ∧ B.source = ball 0 r ×ˢ Ioo (-r) r ∧ B 0 = x ∧
      B.target ⊆ e.source ∧ ContDiffOn ℝ ∞ (e ∘ B) B.source ∧
      Coord.IsFlowOn h (Iic 0) (ball 0 r) ∧
      ∀ t ≤ 0, ∀ p ∈ B.source,
        (∀ a b σ τ, chartMetric (g t).inner e (e (B p)) (fderiv ℝ (e ∘ B) p (a, σ))
            (fderiv ℝ (e ∘ B) p (b, τ)) = h t p.1 a b + σ * τ) ∧
        Coord.scal (chartMetric (g t).inner e) (e (B p)) = Coord.scal (h t) p.1 ∧
        curvatureNormSq (chartMetric (g t).inner e) (e (B p)) = curvatureNormSq (h t) p.1 ∧
        ∀ u v, sectionalCurvature (h t) p.1 u v =
          sectionalCurvature (chartMetric (g t).inner e) (e (B p))
            (fderiv ℝ (e ∘ B) p (u, 0)) (fderiv ℝ (e ∘ B) p (v, 0)) := by
  set e := chartAt (Coord.Space (n + 1)) x
  have he : e ∈ atlas (Coord.Space (n + 1)) M := chart_mem_atlas _ x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hem := IsManifold.subset_maximalAtlas (I := 𝓡 (n + 1)) (n := ∞) he
  set f : Coord.Space (n + 1) → ℝ := φ ∘ e.symm with hfdef
  have hf : ContDiffOn ℝ ∞ f e.target :=
    contMDiffOn_iff_contDiffOn.1 (hp.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hem))
  have hG := hg.isFlowOn_chart he
  obtain ⟨X, hX, hXd⟩ := hG.exists_gradient_field hf fun t ht => hp.hess t ht e he
  have hXX : ∀ z ∈ e.target, chartMetric (g 0).inner e z (X z) (X z) = 1 := fun z hz => by
    obtain ⟨T, hT, hTv⟩ := hp.unit 0 le_rfl e he z hz
    have h0 : ∀ v, chartMetric (g 0).inner e z (T - X z) v = 0 := fun v => by
      rw [map_sub, sub_apply, hTv, hXd 0 le_rfl z hz, sub_self]
    have hTX : T - X z = 0 := by_contra fun hne =>
      ((hG.isMetricOn 0).pos z hz _ hne).ne' (h0 _)
    rw [← sub_eq_zero.1 hTX]
    exact hT
  obtain ⟨r, hr, e', h, hsrc, he0, htgt, hes, hesymm, hflow, hprop⟩ :=
    hG.exists_product_flow (t₀ := 0) ordConnected_Iic self_mem_Iic (e.map_source hxe) hX
      (fun t ht => (hG.isMetricOn t).parallel_of_dual hf (hp.hess t ht e he) hX (hXd t ht)) hXX
      fun t ht z hz p => by
        have h0 := ((hG.isMetricOn t).ricci_gradient_eq_zero hz hf (hp.hess t ht e he) (hXd t ht z hz)
          (Coord.vec p)).2
        rw [Coord.ricci_eq_sum_ric (hG.isMetricOn t) hz] at h0
        simpa [Coord.vec, Pi.single_apply, mul_comm] using h0
  rw [hsrc] at hes hprop
  set P : Set (Coord.Space n × ℝ) := ball 0 r ×ˢ Ioo (-r) r
  have hPo : IsOpen P := isOpen_ball.prod isOpen_Ioo
  have hmem : ∀ p ∈ P, e' p ∈ e.target := fun p hp' => htgt (e'.map_source (hsrc ▸ hp'))
  have hprod : ∀ t ≤ 0, ∀ p ∈ P, ∀ a b σ τ, chartMetric (g t).inner e (e' p)
      (fderiv ℝ e' p (a, σ)) (fderiv ℝ e' p (b, τ)) = h t p.1 a b + σ * τ :=
    fun t ht p hp' => ((hprop p hp').2 t ht).1
  -- the function is the last coordinate
  have hlev : ∀ p ∈ P, f (e' p) = c + p.2 := fun p hp' => by
    have hd : ∀ q ∈ P, HasFDerivAt (fun q => f (e' q) - q.2) (0 : Coord.Space n × ℝ →L[ℝ] ℝ) q :=
      fun q hq => by
      have h1 := ((hf.contDiffAt (e.open_target.mem_nhds (hmem q hq))).differentiableAt
        (by simp)).hasFDerivAt.comp q
          ((hes.contDiffAt (hPo.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
      refine (h1.sub hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      have hv : fderiv ℝ f (e' q) (fderiv ℝ e' q v) = v.2 := by
        rw [← hXd 0 le_rfl _ (hmem q hq), ← (hprop q hq).1]
        simpa using hprod 0 le_rfl q hq 0 v.1 1 v.2
      simp [hv]
    have h00 : (0 : Coord.Space n × ℝ) ∈ P := ⟨mem_ball_self hr, neg_lt_zero.2 hr, hr⟩
    have := hPo.is_const_of_fderiv_eq_zero
      ((convex_ball 0 r).prod (convex_Ioo (-r) r)).isPreconnected
      (fun q hq => (hd q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (hd q hq).fderiv) hp' h00
    simp only [he0, hfdef, Function.comp_apply, e.left_inv hxe, hx, Prod.snd_zero, sub_zero] at this
    simp only [hfdef, Function.comp_apply]
    linarith
  set B : OpenPartialHomeomorph (Coord.Space n × ℝ) M := e'.trans e.symm with hB
  have hBs : B.source = P := by
    rw [hB, OpenPartialHomeomorph.trans_source, hsrc]
    exact inter_eq_left.2 hmem
  have hBt : B.target ⊆ e.source := fun y hy => hy.1
  have heB : ∀ p ∈ P, e (B p) = e' p := fun p hp' => e.right_inv (hmem p hp')
  have hd : ∀ p ∈ P, fderiv ℝ (e ∘ B) p = fderiv ℝ e' p := fun p hp' =>
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hPo.mem_nhds hp') heB)
  refine ⟨r, hr, B, e, he, h, ⟨?_, ?_, ?_⟩, hBs, ?_, hBt, ?_, hflow, fun t ht p hp' => ?_⟩
  · rw [hBs]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hem).comp hes.contMDiffOn hmem
  · exact hesymm.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hem).mono hBt)
      fun y hy => hy.2
  · intro p hp'
    exact hlev p (hBs ▸ hp')
  · show e.symm (e' 0) = x
    rw [he0, e.left_inv hxe]
  · rw [hBs]
    exact hes.congr heB
  rw [hBs] at hp'
  have hm := hflow.isMetricOn t
  rw [hd p hp', heB p hp']
  exact ⟨hprod t ht p hp',
    Coord.scal_eq_of_product (hG.isMetricOn t) hm hmem hes (hprod t ht) hp',
    Coord.curvatureNormSq_eq_of_product (hG.isMetricOn t) hm hmem hes (hprod t ht) hp',
    fun u v => (Coord.sectionalCurvature_eq_of_product (hG.isMetricOn t) hm hmem hes (hprod t ht)
      hp' u v).symm⟩

end Riemannian
