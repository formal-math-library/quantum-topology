/-
Pullback and descent of Riemannian metrics along local diffeomorphisms.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Riemannian.ConstantCurvature
import Canon.Riemannian.Isometry
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pullback and descent of Riemannian metrics

Let `f : N → M` be a map of manifolds of the same dimension.

* `Riemannian.sectionalCurvature_pullback`: a change of coordinates that pulls one metric back to
  another keeps the sectional curvatures.
* `Riemannian.exists_metric_comap`: the pullback of a smooth metric by a smooth map with injective
  derivatives is a smooth metric.
* `Riemannian.exists_metric_of_surjective`: a metric upstairs that is constant on the fibres of a
  surjective local diffeomorphism is the pullback of a metric downstairs.
* `Riemannian.HasConstantCurvature.of_comap`, `Riemannian.hasConstantCurvature_comap_iff`: a
  metric and its pullback have the same constant curvature.
-/

open Bundle Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m m' : E → E →L[ℝ] E →L[ℝ] ℝ} {U U' : Set E} {τ : E → E} {y : E}

/-- **The sectional curvature does not depend on the coordinates.** -/
theorem sectionalCurvature_pullback (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) (u v : E) :
    sectionalCurvature m' (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v) =
      sectionalCurvature m y u v := by
  simp only [sectionalCurvature, hp.self_of_nhds, fderiv_curvature hm hm' hy hy' hτ hp]

end Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

omit [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- Evaluation of a field of bilinear forms at a point and at equal points. -/
theorem form_congr (G : (x : N) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    {x x' : N} (h : x' = x) (a b : E) : G x' a b = G x a b := by
  subst h
  rfl

/-- A field of bilinear forms, read in a chart of the atlas, gives back the form at the point. -/
theorem chartMetric_form_mfderiv
    (G : (x : N) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    {e : OpenPartialHomeomorph N E} (he : e ∈ atlas E N) {x : N} (hx : x ∈ e.source)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    chartMetric G e (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x w) =
      G x v w := by
  have h := (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) he).symm_comp_deriv hx
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x
  have hAB : A.comp B = ContinuousLinearMap.id ℝ E := h
  have key : ∀ a : E, A (B a) = a := fun a => congrArg (fun L : E →L[ℝ] E => L a) hAB
  calc chartMetric G e (e x) (B v) (B w)
      = G (e.symm (e x)) (A (B v)) (A (B w)) := rfl
    _ = G x (A (B v)) (A (B w)) := form_congr G (e.left_inv hx) _ _
    _ = G x v w := by rw [key v, key w]

/-- A smooth map, read in two charts of the atlases, is smooth and pulls the coordinate
expression of a field of forms back to that of its pullback. -/
theorem pullsBackNear_chartMetric_comap
    (G : (x : N) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (G' : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    {f : N → M} {e : OpenPartialHomeomorph N E} {e' : OpenPartialHomeomorph M E}
    (he : e ∈ atlas E N) (he' : e' ∈ atlas E M) {y : E} (hy : y ∈ e.target)
    (hy' : f (e.symm y) ∈ e'.source) {V : Set N} (hV : IsOpen V) (hyV : e.symm y ∈ V)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f V)
    (hG : ∀ x ∈ V, ∀ v w, G x v w =
      G' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x w)) :
    ContDiffAt ℝ ∞ (e' ∘ f ∘ e.symm) y ∧
      PullsBackNear (chartMetric G e) (chartMetric G' e') (e' ∘ f ∘ e.symm) y := by
  have hes : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm z := fun z hz =>
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hz)
  have hfs : ∀ z ∈ e.target, e.symm z ∈ V →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f ∘ e.symm) z := fun z hz hzV =>
    (hf.contMDiffAt (hV.mem_nhds hzV)).comp z (hes z hz)
  have he's : ∀ p ∈ e'.source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e' p := fun p hp =>
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he') hp
  refine ⟨contMDiffAt_iff_contDiffAt.1 ((he's _ hy').comp y (hfs y hy hyV)), ?_⟩
  have hcont : ContinuousAt (f ∘ e.symm) y := (hfs y hy hyV).continuousAt
  filter_upwards [e.open_target.mem_nhds hy,
    (e.symm.continuousAt (by simpa using hy)).preimage_mem_nhds (hV.mem_nhds hyV),
    hcont.preimage_mem_nhds (e'.open_source.mem_nhds hy')] with z hz hzV hz'
  intro u v
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (e.symm z)
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' (f (e.symm z))
  have hd : fderiv ℝ (e' ∘ f ∘ e.symm) z = B.comp (D.comp A) := by
    rw [← mfderiv_eq_fderiv,
      mfderiv_comp z ((he's _ hz').mdifferentiableAt (by simp))
        ((hfs z hz hzV).mdifferentiableAt (by simp)),
      mfderiv_comp z ((hf.contMDiffAt (hV.mem_nhds hzV)).mdifferentiableAt (by simp))
        ((hes z hz).mdifferentiableAt (by simp))]
    rfl
  rw [hd]
  show G (e.symm z) (A u) (A v) =
    chartMetric G' e' (e' (f (e.symm z))) (B (D (A u))) (B (D (A v)))
  exact (hG _ hzV _ _).trans (chartMetric_form_mfderiv G' he' hz' _ _).symm

/-- If `τ` is smooth and pulls a smooth field of forms back to `m`, then `m` is smooth. -/
theorem contDiffAt_of_pullsBackNear [FiniteDimensional ℝ E] {m m' : E → E →L[ℝ] E →L[ℝ] ℝ}
    {τ : E → E} {y : E} (hτ : ContDiffAt ℝ ∞ τ y) (hm' : ContDiffAt ℝ ∞ m' (τ y))
    (hp : PullsBackNear m m' τ y) : ContDiffAt ℝ ∞ m y := by
  refine contDiffAt_clm_apply fun u => contDiffAt_clm_apply fun v => ?_
  have hτ' : ContDiffAt ℝ ∞ (fderiv ℝ τ) y := hτ.fderiv_right (m := ∞) (by simp)
  exact (((hm'.comp y hτ).clm_apply (hτ'.clm_apply contDiffAt_const)).clm_apply
    (hτ'.clm_apply contDiffAt_const)).congr_of_eventuallyEq (hp.mono fun z hz => hz u v)

variable [FiniteDimensional ℝ E]

/-- A field of symmetric positive forms that is smooth in every chart is a smooth metric. -/
theorem exists_metric_of_form
    (G : (x : N) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (hsymm : ∀ x v w, G x v w = G x w v) (hpos : ∀ x v, v ≠ 0 → 0 < G x v v)
    (hsmooth : ∀ e ∈ atlas E N, ∀ y ∈ e.target, ContDiffAt ℝ ∞ (chartMetric G e) y) :
    ∃ h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : N => TangentSpace 𝓘(ℝ, E) x),
      ∀ x v w, h.inner x v w = G x v w := by
  have h1 : ∀ e ∈ atlas E N, ∀ y ∈ e.target, ∀ u v : E,
      chartMetric G e y u v = chartMetric G e y v u := fun e _ y _ u v =>
    hsymm (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v)
  have h2 : ∀ e ∈ atlas E N, ∀ y ∈ e.target, ∀ u : E, u ≠ 0 → 0 < chartMetric G e y u u := by
    intro e he y hy u hu
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y
    let B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y)
    have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) he).comp_symm_deriv hy
    have hB : B (A u) = u := congrArg (fun L : E →L[ℝ] E => L u) hBA
    refine hpos (e.symm y) (A u) fun h0 => hu ?_
    have h0' : A u = 0 := h0
    rw [← hB, h0', map_zero]
  have h3 : ∀ e ∈ atlas E N, ∀ e' ∈ atlas E N, ∀ x ∈ e.source, x ∈ e'.source → ∀ u v : E,
      chartMetric G e (e x) u v = chartMetric G e' (e' x) (fderiv ℝ (e' ∘ e.symm) (e x) u)
        (fderiv ℝ (e' ∘ e.symm) (e x) v) := by
    intro e he e' he' x hx hx' u v
    have hy := e.map_source hx
    have hl := e.left_inv hx
    have hx'' : e.symm (e x) ∈ e'.source := hl.symm ▸ hx'
    rw [fderiv_transition he he' hy hx'', fderiv_transition he he' hy hx'']
    exact (chartMetric_form_mfderiv G he' hx'' _ _).symm.trans (by rw [hl]; rfl)
  have hl : LocalModels.IsLocalMetric (fun e : OpenPartialHomeomorph N E => chartMetric G e) :=
    ⟨fun e he y hy => (hsmooth e he y hy).contDiffWithinAt, h1, h2, h3⟩
  exact ⟨LocalModels.metric hl, fun x v w =>
    congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v w) (LocalModels.chartMetric_chartAt G x)⟩

/-- **The pullback metric.** A smooth map with injective derivatives between manifolds of the
same dimension pulls every smooth metric back to a smooth metric. -/
theorem exists_metric_comap
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x)) :
    ∃ h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : N => TangentSpace 𝓘(ℝ, E) x),
      ∀ x v w, h.inner x v w =
        g.inner (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x w) := by
  let D : N → E →L[ℝ] E := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
  let B : N → E →L[ℝ] E →L[ℝ] ℝ := fun x => g.inner (f x)
  let G : N → E →L[ℝ] E →L[ℝ] ℝ := fun x => (B x).bilinearComp (D x) (D x)
  refine exists_metric_of_form G (fun x v w => g.symm (f x) (D x v) (D x w))
    (fun x v hv => g.pos (f x) (D x v) fun h0 => hv (hinj x (h0.trans (map_zero (D x)).symm)))
    fun e he y hy => ?_
  have he' := chart_mem_atlas E (f (e.symm y))
  obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap G g.inner he he' hy (mem_chart_source E _)
    isOpen_univ (Set.mem_univ _) hf.contMDiffOn fun x _ v w => rfl
  exact contDiffAt_of_pullsBackNear hτ ((contDiffOn_chartMetric g he').contDiffAt
    ((chartAt E (f (e.symm y))).open_target.mem_nhds
      ((chartAt E (f (e.symm y))).map_source (mem_chart_source E _)))) hp

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The derivative of a local diffeomorphism undoes that of its local inverse. -/
theorem mfderiv_comp_localInverse {q : N → M} (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q)
    (a : N) {p : M} (hp : p ∈ (hq a).localInverse.source) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q ((hq a).localInverse p)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hq a).localInverse p) = ContinuousLinearMap.id ℝ E := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hV := (hq a).localInverse_open_source
  rw [← mfderiv_comp p ((hq _).mdifferentiableAt hn)
      (((hq a).localInverse_contMDiffOn.contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt hn),
    EventuallyEq.mfderiv_eq (f₁ := q ∘ (hq a).localInverse) (f := id)
      (Filter.eventually_of_mem (hV.mem_nhds hp) fun r hr => (hq a).localInverse_right_inv hr),
    mfderiv_id]
  rfl

/-- If the field of forms `B` is the pullback of `G` by `q` with derivatives `D`, then `G` is at
`q a` the pullback of `B` by a right inverse of `D a`. -/
theorem apply_eq_of_rightInverse {α β F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : α → F →L[ℝ] F →L[ℝ] ℝ) (B : β → F →L[ℝ] F →L[ℝ] ℝ) (q : β → α) (D : β → F →L[ℝ] F)
    (hG : ∀ a v w, G (q a) (D a v) (D a w) = B a v w) {p : α} {a : β} (ha : q a = p)
    (S : F →L[ℝ] F) (hS : (D a).comp S = ContinuousLinearMap.id ℝ F) (v w : F) :
    G p v w = B a (S v) (S w) := by
  have key : ∀ x, D a (S x) = x := fun x => congrArg (fun L : F →L[ℝ] F => L x) hS
  rw [← hG, key, key, ha]

/-- **Descent of a metric.** A metric on the source of a surjective local diffeomorphism whose
values at two points of one fibre correspond under the derivatives is the pullback of a metric on
the target. -/
theorem exists_metric_of_surjective
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : N => TangentSpace 𝓘(ℝ, E) x))
    {q : N → M} (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q) (hsurj : Surjective q)
    (hinv : ∀ a b, q a = q b → ∀ v w : TangentSpace 𝓘(ℝ, E) a, ∀ v' w' : TangentSpace 𝓘(ℝ, E) b,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q a v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q b v' →
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q a w : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q b w' →
      h.inner a v w = h.inner b v' w') :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x),
      ∀ a v w, g.inner (q a) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q a v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q a w) = h.inner a v w := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let D : N → E ≃L[ℝ] E := fun a => hq.mfderivToContinuousLinearEquiv hn a
  have hD : ∀ a (v : E), D a v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q a v := fun a v => rfl
  choose σ hσ using hsurj
  let B : N → E →L[ℝ] E →L[ℝ] ℝ := fun a => h.inner a
  let G : M → E →L[ℝ] E →L[ℝ] ℝ := fun p =>
    (B (σ p)).bilinearComp ((D (σ p)).symm : E →L[ℝ] E) ((D (σ p)).symm : E →L[ℝ] E)
  have hGv : ∀ p v w, G p v w = B (σ p) ((D (σ p)).symm v) ((D (σ p)).symm w) := fun p v w =>
    ContinuousLinearMap.bilinearComp_apply _ _ _ _ _
  have hG : ∀ a (v w : E), G (q a) (D a v) (D a w) = B a v w := fun a v w => by
    rw [hGv]
    exact hinv (σ (q a)) a (hσ _) _ _ v w
      ((hD _ _).symm.trans (((D _).apply_symm_apply _).trans (hD a v)))
      ((hD _ _).symm.trans (((D _).apply_symm_apply _).trans (hD a w)))
  have hsymm : ∀ p v w, G p v w = G p w v := fun p v w => by
    rw [hGv, hGv]
    exact h.symm (σ p) _ _
  have hpos : ∀ p v, v ≠ 0 → 0 < G p v v := fun p v hv => by
    rw [hGv]
    exact h.pos (σ p) _ fun h0 => hv ((D (σ p)).symm.map_eq_zero_iff.1 h0)
  suffices hsmooth : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ContDiffAt ℝ ∞ (chartMetric G e) y by
    obtain ⟨g, hg⟩ := exists_metric_of_form G hsymm hpos hsmooth
    exact ⟨g, fun a v w => (hg (q a) (D a v) (D a w)).trans (hG a v w)⟩
  intro e he y hy
  obtain ⟨a, ha⟩ : ∃ a, q a = e.symm y := ⟨σ _, hσ _⟩
  have hL := hq a
  set s := hL.localInverse with hs
  have hV : IsOpen s.source := hL.localInverse_open_source
  have hyV : e.symm y ∈ s.source := ha ▸ hL.localInverse_mem_source
  have hGs : ∀ p ∈ s.source, ∀ v w : E, G p v w = B (s p)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s p v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s p w) := fun p hp =>
    apply_eq_of_rightInverse G B q (fun x => (D x : E →L[ℝ] E)) hG (hL.localInverse_right_inv hp)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s p) (mfderiv_comp_localInverse hq a hp)
  obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap G h.inner (f := s) he
    (chart_mem_atlas E (s (e.symm y))) hy (mem_chart_source E _) hV hyV
    hL.localInverse_contMDiffOn hGs
  exact contDiffAt_of_pullsBackNear hτ ((contDiffOn_chartMetric h (chart_mem_atlas E _)).contDiffAt
    ((chartAt E _).open_target.mem_nhds ((chartAt E _).map_source (mem_chart_source E _)))) hp

section Curvature

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {f : N → M} {κ : ℝ}

/-- A pullback of a metric of constant curvature has the same constant curvature. -/
theorem HasConstantCurvature.of_comap (hg : HasConstantCurvature g κ)
    (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hh : ∀ x v w, h.inner x v w =
      g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)) :
    HasConstantCurvature h κ := by
  intro e he y hy u v huv
  have he' := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (f (e.symm y))
  obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap h.inner g.inner he he' hy
    (mem_chart_source _ _) isOpen_univ (Set.mem_univ _) hf.contMDiffOn fun x _ => hh x
  have hy' : (chartAt (EuclideanSpace ℝ (Fin n)) (f (e.symm y)) ∘ f ∘ e.symm) y ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) (f (e.symm y))).target :=
    (chartAt _ _).map_source (mem_chart_source _ _)
  rw [← sectionalCurvature_pullback (isMetricOn_chartMetric h he) (isMetricOn_chartMetric g he')
    hy hy' (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp]
  refine hg _ he' _ hy' _ _ ?_
  have hi := injective_fderiv_of_pullsBack (isMetricOn_chartMetric h he) hy hp
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 huv a b (hi ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact hab

/-- A metric has constant curvature `κ` when its pullback by a surjective smooth map has. -/
theorem HasConstantCurvature.of_comap_surjective (hh' : HasConstantCurvature h κ)
    (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) (hsurj : Surjective f)
    (hh : ∀ x v w, h.inner x v w =
      g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)) :
    HasConstantCurvature g κ := by
  intro e' he' y' hy' u' v' huv
  obtain ⟨x, hx⟩ := hsurj (e'.symm y')
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with hedef
  have hy : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  have hex : e.symm (e x) = x := e.left_inv (mem_chart_source _ x)
  obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap h.inner g.inner he he' hy
    (by rw [hex, hx]; exact e'.map_target hy') isOpen_univ (Set.mem_univ _) hf.contMDiffOn
    fun x _ => hh x
  have hτy : (e' ∘ f ∘ e.symm) (e x) = y' := by
    simp only [comp_apply, hex, hx]
    exact e'.right_inv hy'
  obtain ⟨u, rfl⟩ := surjective_fderiv_of_pullsBack (isMetricOn_chartMetric h he) hy hp u'
  obtain ⟨v, rfl⟩ := surjective_fderiv_of_pullsBack (isMetricOn_chartMetric h he) hy hp v'
  conv_lhs => rw [← hτy]
  rw [sectionalCurvature_pullback (isMetricOn_chartMetric h he) (isMetricOn_chartMetric g he')
    hy (by rw [hτy]; exact hy') (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp]
  refine hh' _ he _ hy _ _ (LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 huv a b ?_)
  rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]

/-- A metric and its pullback by a surjective smooth map have the same constant curvature. -/
theorem hasConstantCurvature_comap_iff (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) (hsurj : Surjective f)
    (hh : ∀ x v w, h.inner x v w =
      g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)) :
    HasConstantCurvature h κ ↔ HasConstantCurvature g κ :=
  ⟨fun H => H.of_comap_surjective hf hsurj hh, fun H => H.of_comap hf hh⟩

/-- An isometry keeps constant curvature. -/
theorem IsIsometry.hasConstantCurvature_iff {φ : N ≃ₘ⟮𝓡 n, 𝓡 n⟯ M} (hφ : IsIsometry h g φ) :
    HasConstantCurvature h κ ↔ HasConstantCurvature g κ :=
  hasConstantCurvature_comap_iff φ.contMDiff φ.surjective fun x v w => (hφ x v w).symm

/-- **Transport by a diffeomorphism.** Every metric pulls back along a diffeomorphism to a metric
for which the diffeomorphism is an isometry. -/
theorem exists_metric_isIsometry
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (φ : N ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) :
    ∃ h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x), IsIsometry h g φ := by
  obtain ⟨h, hh⟩ := exists_metric_comap g φ.contMDiff fun x => by
    rw [← φ.mfderivToContinuousLinearEquiv_coe (by simp : (∞ : WithTop ℕ∞) ≠ 0)]
    exact ContinuousLinearEquiv.injective _
  exact ⟨h, fun x v w => (hh x v w).symm⟩

/-- A manifold diffeomorphic to one with a metric of constant curvature `κ` has such a metric. -/
theorem exists_hasConstantCurvature_of_diffeomorph (φ : N ≃ₘ⟮𝓡 n, 𝓡 n⟯ M)
    (hg : HasConstantCurvature g κ) :
    ∃ h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x),
      IsIsometry h g φ ∧ HasConstantCurvature h κ := by
  obtain ⟨h, hh⟩ := exists_metric_isIsometry g φ
  exact ⟨h, hh, hh.hasConstantCurvature_iff.2 hg⟩

end Curvature

end Riemannian

end
