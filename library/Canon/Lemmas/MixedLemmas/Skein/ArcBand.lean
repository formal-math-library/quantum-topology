/-
Flat rectangles along the properly embedded arcs of a surface with boundary.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Bands
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.RelFibred.CollarShadow
import Canon.Lemmas.Skein.RelFibred.ThinClean
import Canon.Lemmas.MixedLemmas.Skein.StraightCurves

/-!
# Flat rectangles along proper arcs

An arc in an oriented surface with boundary which begins and ends straight in half-plane charts and
runs in the interior in between is the centre line of a rectangle immersed along it.  Near its ends
the rectangle is a straight band of the charts.  It is glued from the straight bands and from a
rectangle in the interior of the surface.

## Main definitions

* `MixedLemmas.Skein.endBand`: the straight band along the axis of a half-plane chart.

## Main results

* `MixedLemmas.Skein.isField_endBand`: straight bands are positive when the chart reverses the
  orientation.
* `MixedLemmas.Skein.exists_properBand`: the rectangle along a proper arc.
* `MixedLemmas.Skein.exists_closedBand`: the band along a closed curve.
-/

open scoped Manifold ContDiff Topology
open Set Metric _root_.Skein Skein.SurfaceDiagram Skein.RelFibred
open FurtherTheory.ColouredRelExists

noncomputable section

namespace MixedLemmas.Skein

/-- An affine change of the parameters which reverses the orientation, followed by the half-plane
coordinates, reverses the orientation. -/
theorem preservesAt_halfPoint {a₀ a₁ ν : ℝ} {q : ℝ × ℝ} (hq : 0 < a₀ + a₁ * q.1)
    (h : a₁ * ν < 0) : stdPlane.PreservesAt (-HalfPlaneBand.halfPlaneOrientation)
      (fun p => halfPoint (a₀ + a₁ * p.1) (ν * p.2)) q := by
  have hT : IsOpen {p : ℝ × ℝ | 0 < a₀ + a₁ * p.1} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_fst))
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2)
      (fun p : ℝ × ℝ => HalfPlaneBand.pt (a₀ + a₁ * p.1) (ν * p.2)) q
      (HalfPlaneBand.planeMap (E' := ℝ × ℝ) (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ν • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    (HalfPlaneBand.hasMFDerivWithinAt_pt (T := {p : ℝ × ℝ | 0 < a₀ + a₁ * p.1}) hq
      ((hasFDerivAt_fst.const_mul a₁).const_add a₀).hasFDerivWithinAt
      (hasFDerivAt_snd.const_mul ν).hasFDerivWithinAt fun p hp => le_of_lt hp).hasMFDerivAt
        (hT.mem_nhds hq)
  have hpt : (fun p : ℝ × ℝ => halfPoint (a₀ + a₁ * p.1) (ν * p.2)) =
      fun p => HalfPlaneBand.pt (a₀ + a₁ * p.1) (ν * p.2) := funext fun p => halfPoint_eq_pt _ _
  rw [hpt]
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 2) (by simp) (by simp)
    (Module.Basis.finTwoProd ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl
    (Module.Basis.orientation_reindex _ _).symm ?_
  have hdet : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
      HalfPlaneBand.planeMap (E' := ℝ × ℝ) (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ν • ContinuousLinearMap.snd ℝ ℝ ℝ) (Module.Basis.finTwoProd ℝ i)) = a₁ * ν := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, HalfPlaneBand.planeMap_apply_zero,
      HalfPlaneBand.planeMap_apply_one]
  rw [hd.mfderiv]
  exact hdet.trans_lt h

/-- The inverse of local coordinates which preserve orientation preserves orientation. -/
theorem preservesAt_symm {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [TopologicalSpace M'] [ChartedSpace H M] [ChartedSpace H' M'] [IsManifold I 1 M]
    [IsManifold I' 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {e : OpenPartialHomeomorph M M'} {x : M} (hx : x ∈ e.source) (h : o.PreservesAt o' e x)
    (he : MDifferentiableAt I I' e x) (he' : MDifferentiableAt I' I e.symm (e x)) :
    o'.PreservesAt o e.symm (e x) :=
  h.of_comp_right ((o.preservesAt_id x).congr_of_eventuallyEq
    ((e.eventually_left_inverse hx).mono fun _ hy => hy.symm)) he' he

variable {F G : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G]
  [IsManifold (𝓡 2) ∞ G] {j : OpenPartialHomeomorph F G} {o : Manifold.Orientation (𝓡∂ 2) F}
  {o' : Manifold.Orientation (𝓡 2) G} {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {a₀ a₁ ν : ℝ}

/-- The straight band along the axis of a half-plane chart: the depth is `a₀ + a₁ s`. -/
def endBand (e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (a₀ a₁ ν : ℝ) (q : ℝ × ℝ) : F :=
  e.symm (halfPoint (a₀ + a₁ * q.1) (ν * q.2))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The straight band is smooth. -/
theorem contMDiffOn_endBand (he : IsSmoothChart (𝓡∂ 2) e) {S : Set (ℝ × ℝ)}
    (hS : ∀ q ∈ S, 0 ≤ a₀ + a₁ * q.1 ∧ halfPoint (a₀ + a₁ * q.1) (ν * q.2) ∈ e.target) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (endBand e a₀ a₁ ν) S := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (a₀ + a₁ * q.1, ν * q.2) := by fun_prop
  exact he.2.comp (contMDiffOn_halfPoint.comp h1.contMDiff.contMDiffOn fun q hq => (hS q hq).1)
    fun q hq => (hS q hq).2

/-- **The straight band is a field** along the axis, seen in the interior of the surface. -/
theorem isField_endBand (hsrc : j.source = (𝓡∂ 2).interior F)
    (hj : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ j j.source) (hj' : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ j.symm)
    (ho : o'.Preserves o j.symm) (he : IsSmoothChart (𝓡∂ 2) e)
    (heo : ∀ x ∈ e.source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) e x)
    (ha : a₁ * ν < 0) {γ : ℝ → G} {J : Set ℝ} (hJ : ∀ s ∈ J, 0 < a₀ + a₁ * s ∧
      halfPoint (a₀ + a₁ * s) 0 ∈ e.target ∧ γ s = j (e.symm (halfPoint (a₀ + a₁ * s) 0))) :
    IsField o' γ (j ∘ endBand e a₀ a₁ ν) J := by
  have hc : Continuous fun q : ℝ × ℝ => halfPoint (a₀ + a₁ * q.1) (ν * q.2) :=
    continuous_halfPoint.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (a₀ + a₁ * q.1, ν * q.2))
  set U : Set (ℝ × ℝ) := {q | 0 < a₀ + a₁ * q.1} ∩
    (fun q => halfPoint (a₀ + a₁ * q.1) (ν * q.2)) ⁻¹' e.target with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul continuous_fst))).inter
      (e.open_target.preimage hc)
  have hJU : ∀ s ∈ J, (s, (0 : ℝ)) ∈ U := fun s hs => ⟨(hJ s hs).1, by
    simpa only [mem_preimage, mul_zero] using (hJ s hs).2.1⟩
  have hsm : ∀ q ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (endBand e a₀ a₁ ν) q := fun q hq =>
    (contMDiffOn_endBand he fun q' hq' => ⟨le_of_lt hq'.1, hq'.2⟩).contMDiffAt (hUo.mem_nhds hq)
  have hint : ∀ q ∈ U, endBand e a₀ a₁ ν q ∈ j.source := fun q hq => by
    rw [hsrc]
    exact (isInteriorPoint_symm_halfPoint_iff (le_of_lt hq.1) hq.2).2 hq.1
  have hjs : ∀ q ∈ U, ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ j (endBand e a₀ a₁ ν q) := fun q hq =>
    hj.contMDiffAt (j.open_source.mem_nhds (hint q hq))
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [(hJ s hs).2.2, Function.comp_apply, endBand, mul_zero]
  · filter_upwards [hUo.mem_nhds (hJU s hs)] with q hq
    exact (hjs q hq).comp q (hsm q hq)
  · have hq := hJU s hs
    set x := endBand e a₀ a₁ ν (s, 0) with hx
    have hxs : x ∈ e.source := e.map_target hq.2
    have hex : e x = halfPoint (a₀ + a₁ * s) (ν * 0) := e.right_inv hq.2
    have he1 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e x :=
      (he.1.contMDiffAt (e.open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
    have he2 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e.symm (e x) :=
      (he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hxs))).mdifferentiableAt (by simp)
    have h1 := preservesAt_symm hxs (heo x hxs) he1 he2
    have hjx : j.symm (j x) = x := j.left_inv (hint _ hq)
    have h2 : o.PreservesAt o' j x := by
      have h3 := preservesAt_symm (e := j.symm) (x := j x) (by simpa using j.map_source (hint _ hq))
        (ho (j x)) (hj'.mdifferentiable (by simp) _) (by
          rw [hjx]
          exact (hjs _ hq).mdifferentiableAt (by simp))
      rw [hjx] at h3
      exact h3
    refine Manifold.Orientation.PreservesAt.comp h2 ?_ ((hjs _ hq).mdifferentiableAt (by simp))
      ((hsm _ hq).mdifferentiableAt (by simp))
    rw [hex] at h1 he2
    refine Manifold.Orientation.PreservesAt.comp (g := e.symm)
      (f := fun q : ℝ × ℝ => halfPoint (a₀ + a₁ * q.1) (ν * q.2)) h1
      (preservesAt_halfPoint hq.1 ha) he2 ?_
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (a₀ + a₁ * q.1, ν * q.2) := by fun_prop
    exact ((contMDiffAt_halfPoint (q := (a₀ + a₁ * s, ν * 0)) hq.1).comp
      ((s, 0) : ℝ × ℝ) h3.contMDiff.contMDiffAt).mdifferentiableAt (by simp)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A rectangle which near a point is a straight band is immersed there. -/
theorem injective_mfderivWithin_endBand (he : IsSmoothChart (𝓡∂ 2) e) (ha : a₁ ≠ 0) (hν : ν ≠ 0)
    {α : ℝ × ℝ → F} {S : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ S) (hS : UniqueDiffWithinAt ℝ S q)
    (hα : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) α S q)
    (h : ∀ᶠ p in 𝓝[S] q, 0 ≤ a₀ + a₁ * p.1 ∧ halfPoint (a₀ + a₁ * p.1) (ν * p.2) ∈ e.target ∧
      α p = endBand e a₀ a₁ ν p) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) α S q) := by
  have h0 := h.self_of_nhdsWithin hq
  have hsrc : α q ∈ e.source := h0.2.2 ▸ e.map_target h0.2.1
  have hc := (contMDiffAt_collarCoord (I := 𝓡∂ 2) (p := id) contMDiff_id he
    hsrc).mdifferentiableAt (by simp)
  have hA := (hasFDerivAt_affine a₀ a₁ 0 ν q).hasFDerivWithinAt (s := S)
  have heq : collarCoord id e ∘ α =ᶠ[𝓝[S] q] fun p => (a₀ + a₁ * p.1, 0 + ν * p.2) := by
    filter_upwards [h] with p hp
    rw [Function.comp_apply, hp.2.2, zero_add]
    exact collarCoord_collarBand (s := id) (q := (a₀ + a₁ * p.1, ν * p.2)) (fun _ => rfl) hp.1
      hp.2.1
  have h1 := mfderiv_comp_mfderivWithin q hc hα hS.uniqueMDiffWithinAt
  rw [(hA.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin
    hq)).hasMFDerivWithinAt.mfderivWithin hS.uniqueMDiffWithinAt] at h1
  have h2 : Function.Injective ((a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ν • ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun x y hxy => by
    have e1 : a₁ * x.1 = a₁ * y.1 := congrArg Prod.fst hxy
    have e2 : ν * x.2 = ν * y.2 := congrArg Prod.snd hxy
    exact Prod.ext (mul_left_cancel₀ ha e1) (mul_left_cancel₀ hν e2)
  rw [h1] at h2
  exact Function.Injective.of_comp (f := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (collarCoord id e) (α q)) h2

/-- A field along a curve, with another affine parameter of the curve. -/
theorem isField_comp_affine {γ : ℝ → G} {Φ : ℝ × ℝ → G} {J J' : Set ℝ} (h : IsField o' γ Φ J)
    {A B : ℝ} (hB : 0 < B) (hJ : ∀ u ∈ J', A + B * u ∈ J) :
    IsField o' (fun u => γ (A + B * u)) (fun q => Φ (A + B * q.1, q.2)) J' := by
  have hT : ContDiff ℝ ∞ fun q : ℝ × ℝ => (A + B * q.1, q.2) := by fun_prop
  refine ⟨fun u hu => h.core _ (hJ u hu), fun u hu => ?_, fun u hu => ?_⟩
  · filter_upwards [hT.continuous.continuousAt.eventually (h.smooth _ (hJ u hu))] with q hq
    exact hq.comp q (hT.contMDiff q)
  · have h1 := h.positive _ (hJ u hu)
    have h2 := h.mdifferentiableAt (hJ u hu)
    have h3 := preservesAt_affine o' (Φ := Φ) (a₀ := A) (a₁ := B) (b₀ := 0) (b₁ := 1)
      (q := (u, 0)) (by simpa using h1) (by simpa using h2) (by simpa using hB)
    simpa using h3

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The flat rectangle along a proper arc.**  Bands at the two ends of a regular arc which runs in
the interior of the surface away from its ends continue along all of it to a rectangle. -/
theorem exists_properBand (htgt : j.target = univ)
    (hj : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ j j.source) (hj' : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ j.symm)
    {γ : ℝ → F} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1))
    (hreg : ∀ s ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s ≠ 0)
    (hint : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ j.source) {E₀ E₁ : ℝ × ℝ → F} {η : ℝ} (hη : 0 < η)
    (hE₀ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ E₀ (Icc 0 η ×ˢ Icc (-1) 1))
    (hE₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ E₁ (Icc (1 - η) 1 ×ˢ Icc (-1) 1))
    (hi₀ : ∀ q ∈ Ioc 0 η ×ˢ Icc (-1 : ℝ) 1, E₀ q ∈ j.source)
    (hi₁ : ∀ q ∈ Ico (1 - η) 1 ×ˢ Icc (-1 : ℝ) 1, E₁ q ∈ j.source)
    (hf₀ : IsField o' (j ∘ γ) (j ∘ E₀) (Ioo 0 η))
    (hf₁ : IsField o' (j ∘ γ) (j ∘ E₁) (Ioo (1 - η) 1)) :
    ∃ (α : ℝ × ℝ → F) (δ : ℝ), 0 < δ ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ α bandRect ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, α (s, 0) = γ s ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) α bandRect ((s, 0) : ℝ × ℝ))) ∧
      ∀ q ∈ bandRect, (q.1 ≤ δ → α q = E₀ q) ∧ (1 - δ ≤ q.1 → α q = E₁ q) := by
  set A := min (η / 4) (1 / 8) with hA
  have hA0 : 0 < A := lt_min (by linarith) (by norm_num)
  have hA8 : A ≤ 1 / 8 := min_le_right _ _
  have hAη : A ≤ η / 4 := min_le_left _ _
  set B := 1 - 2 * A with hB
  have hB0 : 0 < B := by linarith
  have hB1 : B ≤ 1 := by linarith
  have hθ : ∀ u ∈ Ioo (0 : ℝ) 1, A + B * u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hjs : ∀ s ∈ Ioo (0 : ℝ) 1, ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ j (γ s) := fun s hs =>
    hj.contMDiffAt (j.open_source.mem_nhds (hint s hs))
  have hγs : ∀ s ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ s := fun s hs =>
    hγ.contMDiffAt (Icc_mem_nhds hs.1 hs.2)
  have hlin : ContDiff ℝ ∞ fun u : ℝ => A + B * u := by fun_prop
  have hlin2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (A + B * q.1, q.2) := by fun_prop
  have hinj : ∀ {g : ℝ × ℝ → F} {f : ℝ × ℝ → G} {q : ℝ × ℝ}, g q ∈ j.source →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g q → j ∘ g =ᶠ[𝓝 q] f →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q) →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q) := by
    intro g f q hq hg hf hi
    rw [← hf.mfderiv_eq, mfderiv_comp q ((hj.contMDiffAt (j.open_source.mem_nhds
      hq)).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))] at hi
    exact Function.Injective.of_comp (f := mfderiv (𝓡∂ 2) (𝓡 2) j (g q)) hi
  -- the middle of the rectangle, in the interior
  have hreg' : ∀ u ∈ Ioo (0 : ℝ) 1,
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => (j ∘ γ) (A + B * u)) u ≠ 0 := fun u hu => by
    have hu' := hθ u hu
    have hjγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (j ∘ γ) (A + B * u) :=
      ((hjs _ hu').comp _ (hγs _ hu')).mdifferentiableAt (by simp)
    refine mfderiv_comp_ne_zero_of_hasDerivAt (φ := fun u => A + B * u) hjγ
      (((hasDerivAt_id u).const_mul B).const_add A) (by simpa using hB0.ne') fun h0 => ?_
    refine hreg _ hu' ?_
    have h1 : γ =ᶠ[𝓝 (A + B * u)] j.symm ∘ (j ∘ γ) := by
      filter_upwards [Ioo_mem_nhds hu'.1 hu'.2] with s hs
      exact (j.left_inv (hint s hs)).symm
    rw [h1.mfderiv_eq, mfderiv_comp _ (hj'.mdifferentiable (by simp) _) hjγ, h0]
    exact ContinuousLinearMap.comp_zero _
  have h₀ : ∀ q ∈ Icc (0 : ℝ) A ×ˢ Icc (-1 : ℝ) 1,
      (A + B * q.1, q.2) ∈ Ioc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1 := fun q hq =>
    ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.1, hq.1.2]⟩, hq.2⟩
  have h₁ : ∀ q ∈ Icc (1 - A) 1 ×ˢ Icc (-1 : ℝ) 1,
      (A + B * q.1, q.2) ∈ Ico (1 - η) 1 ×ˢ Icc (-1 : ℝ) 1 := fun q hq =>
    ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.1, hq.1.2]⟩, hq.2⟩
  obtain ⟨α', hα', hcore', δ', hδ', hend'⟩ := exists_arcBand o' (γ := fun u => (j ∘ γ) (A + B * u))
    (a := A) hA0 (by linarith) (fun u hu => ((hjs _ (hθ u hu)).comp u
      ((hγs _ (hθ u hu)).comp u hlin.contMDiff.contMDiffAt)).contMDiffWithinAt) hreg'
    (isField_comp_affine (J' := Ioo 0 A) hf₀ hB0 fun u hu =>
      ⟨by nlinarith [hu.1], by nlinarith [hu.1, hu.2]⟩)
    (isField_comp_affine (J' := Ioo (1 - A) 1) hf₁ hB0 fun u hu =>
      ⟨by nlinarith [hu.1], by nlinarith [hu.1, hu.2]⟩)
    (hj.comp (hE₀.comp hlin2.contMDiff.contMDiffOn fun q hq =>
      ⟨Ioc_subset_Icc_self (h₀ q hq).1, (h₀ q hq).2⟩) fun q hq => hi₀ _ (h₀ q hq))
    (hj.comp (hE₁.comp hlin2.contMDiff.contMDiffOn fun q hq =>
      ⟨Ico_subset_Icc_self (h₁ q hq).1, (h₁ q hq).2⟩) fun q hq => hi₁ _ (h₁ q hq))
  -- the whole rectangle
  set δ₁ := min δ' A with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ' hA0
  have hδ₁' : δ₁ ≤ δ' := min_le_left _ _
  have hδ₁A : δ₁ ≤ A := min_le_right _ _
  set δ := A + B * δ₁ with hδ
  have hAδ : A < δ := by linarith [mul_pos hB0 hδ₁0]
  have hδA : δ ≤ 2 * A := by nlinarith
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q => ((q.1 - A) / B, q.2) with hψ
  have hψs : ContDiff ℝ ∞ ψ := ((contDiff_fst.sub contDiff_const).div_const B).prodMk contDiff_snd
  have hψB : ∀ q : ℝ × ℝ, A + B * (ψ q).1 = q.1 := fun q => by
    simp only [hψ, mul_div_cancel₀ _ hB0.ne', add_sub_cancel]
  set α : ℝ × ℝ → F := fun q =>
    if q.1 ≤ A then E₀ q else if q.1 < 1 - A then j.symm (α' (ψ q)) else E₁ q with hα
  have hαm : ∀ q : ℝ × ℝ, A < q.1 → q.1 < 1 - A → α q = j.symm (α' (ψ q)) := fun q h1 h2 => by
    simp only [hα, if_neg (not_le.2 h1), if_pos h2]
  have hα0 : ∀ q ∈ bandRect, q.1 ≤ δ → α q = E₀ q := fun q hq h1 => by
    rcases le_or_gt q.1 A with h2 | h2
    · simp only [hα, if_pos h2]
    · have h3 : (ψ q).1 ≤ δ' := by
        refine le_trans ?_ hδ₁'
        have h4 := hψB q
        by_contra h5
        nlinarith [mul_lt_mul_of_pos_left (not_le.1 h5) hB0]
      rw [hαm q h2 (by linarith), (hend' _).1 h3]
      simp only [Function.comp_apply, hψB]
      exact j.left_inv (hi₀ q ⟨⟨by linarith, by linarith⟩, hq.2⟩)
  have hα1 : ∀ q ∈ bandRect, 1 - δ ≤ q.1 → α q = E₁ q := fun q hq h1 => by
    rcases lt_or_ge q.1 (1 - A) with h2 | h2
    · have h3 : 1 - δ' ≤ (ψ q).1 := by
        refine le_trans (sub_le_sub_left hδ₁' 1) ?_
        have h4 := hψB q
        by_contra h5
        nlinarith [mul_lt_mul_of_pos_left (not_le.1 h5) hB0]
      rw [hαm q (by linarith) h2, (hend' _).2 h3]
      simp only [Function.comp_apply, hψB]
      exact j.left_inv (hi₁ q ⟨⟨by linarith, by linarith⟩, hq.2⟩)
    · simp only [hα, if_neg (not_le.2 (show A < q.1 by linarith)), if_neg (not_lt.2 h2)]
  have hl : ∀ c : ℝ, IsOpen {q : ℝ × ℝ | q.1 < c} := fun c =>
    isOpen_lt continuous_fst continuous_const
  have hr : ∀ c : ℝ, IsOpen {q : ℝ × ℝ | c < q.1} := fun c =>
    isOpen_lt continuous_const continuous_fst
  have hmid : ∀ q : ℝ × ℝ, ¬ q.1 < δ → ¬ 1 - δ < q.1 → A < q.1 ∧ q.1 < 1 - A := fun q h1 h2 =>
    ⟨by linarith [not_lt.1 h1], by linarith [not_lt.1 h2]⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ α bandRect := by
    intro q hq
    by_cases h1 : q.1 < δ
    · refine ((hE₀ q ⟨⟨hq.1.1, by linarith⟩, hq.2⟩).mono_of_mem_nhdsWithin
        ?_).congr_of_eventuallyEq ?_ (hα0 q hq h1.le)
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hl δ).mem_nhds h1)]
          with p hp hp'
        exact ⟨⟨hp.1.1, by linarith [show p.1 < δ from hp']⟩, hp.2⟩
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hl δ).mem_nhds h1)]
          with p hp hp'
        exact hα0 p hp (le_of_lt hp')
    by_cases h2 : 1 - δ < q.1
    · refine ((hE₁ q ⟨⟨by linarith, hq.1.2⟩, hq.2⟩).mono_of_mem_nhdsWithin
        ?_).congr_of_eventuallyEq ?_ (hα1 q hq h2.le)
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hr (1 - δ)).mem_nhds h2)]
          with p hp hp'
        exact ⟨⟨by linarith [show 1 - δ < p.1 from hp'], hp.1.2⟩, hp.2⟩
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hr (1 - δ)).mem_nhds h2)]
          with p hp hp'
        exact hα1 p hp (le_of_lt hp')
    · obtain ⟨h3, h4⟩ := hmid q h1 h2
      have hV : {p : ℝ × ℝ | A < p.1} ∩ {p | p.1 < 1 - A} ∈ 𝓝 q :=
        ((hr A).inter (hl (1 - A))).mem_nhds ⟨h3, h4⟩
      have hmaps : ∀ p ∈ bandRect ∩ ({p : ℝ × ℝ | A < p.1} ∩ {p | p.1 < 1 - A}),
          ψ p ∈ bandRect := fun p hp => by
        have h5 : A < p.1 := hp.2.1
        have h6 : p.1 < 1 - A := hp.2.2
        exact ⟨⟨div_nonneg (by linarith) hB0.le, (div_le_one hB0).2 (by linarith)⟩, hp.1.2⟩
      have h5 := (hj' (α' (ψ q))).comp_contMDiffWithinAt q ((hα' (ψ q) (hmaps q
        ⟨hq, h3, h4⟩)).comp q hψs.contMDiff.contMDiffAt.contMDiffWithinAt hmaps)
      refine (h5.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hV)).congr_of_eventuallyEq ?_
        (hαm q h3 h4)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hV] with p hp
      exact hαm p hp.1 hp.2
  refine ⟨α, δ, hA0.trans hAδ, hsm, fun s hs => ?_, fun q hq => ⟨hα0 q hq, hα1 q hq⟩⟩
  have hn : ∀ u ∈ Ioo (0 : ℝ) 1, bandRect ∈ 𝓝 ((u, 0) : ℝ × ℝ) := fun u hu =>
    prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) (Icc_mem_nhds (by norm_num) (by norm_num))
  have hαs := hsm.contMDiffAt (hn s hs)
  have hend : ∀ {E : ℝ × ℝ → F} {J : Set ℝ}, IsField o' (j ∘ γ) (j ∘ E) J → s ∈ J →
      E (s, 0) ∈ j.source → α =ᶠ[𝓝 (s, 0)] E → α (s, 0) = γ s ∧
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) α bandRect ((s, 0) : ℝ × ℝ)) := by
    intro E J hf hsJ hi heq
    rw [mfderivWithin_of_mem_nhds (hn s hs)]
    refine ⟨heq.eq_of_nhds.trans (j.injOn hi (hint s hs) (hf.core s hsJ)),
      hinj (heq.eq_of_nhds ▸ hi) hαs (heq.fun_comp j)
        (injective_of_preservesAt o' (hf.positive s hsJ))⟩
  by_cases h1 : s < δ
  · refine hend hf₀ ⟨hs.1, by linarith⟩ (hi₀ _ ⟨⟨hs.1, by linarith⟩, by norm_num, by norm_num⟩) ?_
    filter_upwards [hn s hs, (hl δ).mem_nhds (show ((s, 0) : ℝ × ℝ).1 < δ from h1)] with q hq hq'
    exact hα0 q hq (le_of_lt hq')
  by_cases h2 : 1 - δ < s
  · refine hend hf₁ ⟨by linarith, hs.2⟩ (hi₁ _ ⟨⟨by linarith, hs.2⟩, by norm_num, by norm_num⟩) ?_
    filter_upwards [hn s hs, (hr (1 - δ)).mem_nhds (show 1 - δ < ((s, 0) : ℝ × ℝ).1 from h2)]
      with q hq hq'
    exact hα1 q hq (le_of_lt hq')
  · obtain ⟨h3, h4⟩ := hmid (s, 0) h1 h2
    have hu : (s - A) / B ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) hB0, (div_lt_one hB0).2 (by linarith)⟩
    obtain ⟨h5, h6⟩ := hcore' _ hu
    have h7 : α (s, 0) = γ s := by
      rw [hαm _ h3 h4, show ψ (s, 0) = ((s - A) / B, 0) from rfl, h5, Function.comp_apply,
        show A + B * ((s - A) / B) = s from hψB (s, 0), j.left_inv (hint s hs)]
    refine ⟨h7, ?_⟩
    rw [mfderivWithin_of_mem_nhds (hn s hs)]
    rw [mfderivWithin_of_mem_nhds (hn _ hu)] at h6
    refine hinj (f := α' ∘ ψ) (h7 ▸ hint s hs) hαs ?_ ?_
    · filter_upwards [((hr A).inter (hl (1 - A))).mem_nhds
        (show ((s, 0) : ℝ × ℝ) ∈ _ from ⟨h3, h4⟩)] with q hq
      rw [Function.comp_apply, hαm q hq.1 hq.2]
      exact j.right_inv (by simp [htgt])
    · have h8 : HasFDerivAt ψ ((B⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) := by
        simp only [hψ, div_eq_mul_inv]
        exact ((hasFDerivAt_fst.sub_const A).mul_const B⁻¹).prodMk hasFDerivAt_snd
      refine injective_mfderiv_comp ((hα'.contMDiffAt (hn _ hu)).mdifferentiableAt (by simp))
        h8.differentiableAt ?_ h6
      rw [h8.fderiv]
      intro x y hxy
      have e1 : B⁻¹ * x.1 = B⁻¹ * y.1 := congrArg Prod.fst hxy
      have e2 := congrArg Prod.snd hxy
      exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hB0.ne') e1) e2

/-- **The flat band along a closed curve** in the interior of a surface with boundary. -/
theorem exists_closedBand {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {ℓ : ℝ → F} (hℓ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ℓ)
    (hper : ∀ s, ℓ (s + 1) = ℓ s) (hreg : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ℓ s ≠ 0)
    (hint : ∀ s, (𝓡∂ 2).IsInteriorPoint (ℓ s)) :
    ∃ β : ℝ × ℝ → F, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ β ∧ (∀ s t, β (s + 1, t) = β (s, t)) ∧
      (∀ s, β (s, 0) = ℓ s) ∧
      ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) β ((s, 0) : ℝ × ℝ)) := by
  obtain ⟨G, _, _, _, _, j, hsrc, htgt, hj, hj', ho⟩ := exists_planarInterior ⟨_, hint 0⟩
  obtain ⟨o', -⟩ := ho o
  have hmem : ∀ s, ℓ s ∈ j.source := fun s => hsrc ▸ hint s
  have hjℓ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (j ∘ ℓ) := fun s =>
    (hj.contMDiffAt (j.open_source.mem_nhds (hmem s))).comp s (hℓ s)
  obtain ⟨β, hβ, hβper, hβ0, hβinj⟩ := exists_loopBand o' (ℓ := j ∘ ℓ) hjℓ
    (fun s => congrArg j (hper s)) fun s h0 => hreg s (by
      have h1 : ℓ = j.symm ∘ (j ∘ ℓ) := funext fun s => (j.left_inv (hmem s)).symm
      rw [h1, mfderiv_comp s (hj'.mdifferentiable (by simp) _) (hjℓ.mdifferentiable (by simp) _),
        h0]
      exact ContinuousLinearMap.comp_zero _)
  refine ⟨j.symm ∘ β, hj'.comp hβ, fun s t => congrArg j.symm (hβper s t), fun s => ?_, fun s => ?_⟩
  · rw [Function.comp_apply, hβ0]
    exact j.left_inv (hmem s)
  · have h1 := hβinj s
    have h2 : β = j ∘ (j.symm ∘ β) := funext fun q => (j.right_inv (by simp [htgt])).symm
    rw [h2, mfderiv_comp (g := j) (f := j.symm ∘ β) _ ((hj.contMDiffAt (j.open_source.mem_nhds
      (j.map_target (by simp [htgt])))).mdifferentiableAt (by simp))
      ((hj'.comp hβ).mdifferentiable (by simp) _)] at h1
    exact Function.Injective.of_comp (f := mfderiv (𝓡∂ 2) (𝓡 2) j ((j.symm ∘ β) (s, 0))) h1

end MixedLemmas.Skein
