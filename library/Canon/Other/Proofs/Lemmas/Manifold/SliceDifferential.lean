import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Differentials of the slices of a map

For a map of a product into a manifold the differentials of its slices depend continuously on the
point and on the parameter: where one is invertible those near it are, and at a point that all
nearby slices fix they vary continuously as maps of one tangent space.

## Main results

* `Canon.eventually_bijective_mfderiv_slice`;
* `Canon.continuousAt_mfderiv_slice_of_fixed`.
-/

noncomputable section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ G H'}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H' A] [IsManifold K 1 A]
  {X : M × A → M}

/-- The differentials of the slices, read in the charts at a point and at its image, are
continuous there. -/
lemma continuousAt_inTangentCoordinates_slice {q₀ : M × A}
    (hX : ContMDiffAt (I.prod K) I 1 X q₀) :
    ContinuousAt (inTangentCoordinates I I Prod.fst X
      (fun q : M × A ↦ mfderiv I I (fun y ↦ X (y, q.2)) q.1) q₀) q₀ := by
  have hf : ContMDiffAt ((I.prod K).prod I) I 1
      (uncurry fun (q : M × A) (y : M) ↦ X (y, q.2)) (q₀, q₀.1) :=
    hX.comp (q₀, q₀.1) (f := fun r : (M × A) × M ↦ (r.2, r.1.2))
      (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
  exact (ContMDiffAt.mfderiv (m := 0) (fun (q : M × A) (y : M) ↦ X (y, q.2)) Prod.fst hf
    contMDiffAt_fst le_rfl).continuousAt

/-- Slices near one with invertible differential have invertible differentials. -/
theorem eventually_bijective_mfderiv_slice [FiniteDimensional ℝ E] {q₀ : M × A}
    (hX : ContMDiffAt (I.prod K) I 1 X q₀)
    (hd : Bijective (mfderiv I I (fun y ↦ X (y, q₀.2)) q₀.1)) :
    ∀ᶠ q in 𝓝 q₀, Bijective (mfderiv I I (fun y ↦ X (y, q.2)) q.1) := by
  set D : ∀ q : M × A, E →L[ℝ] E := fun q ↦ mfderiv I I (fun y ↦ X (y, q.2)) q.1 with hD
  have hfst : ∀ᶠ q in 𝓝 q₀, q.1 ∈ (chartAt H q₀.1).source :=
    continuousAt_fst.eventually ((chartAt H q₀.1).open_source.mem_nhds (mem_chart_source H _))
  have hval : ∀ᶠ q in 𝓝 q₀, X q ∈ (chartAt H (X q₀)).source :=
    hX.continuousAt.eventually ((chartAt H (X q₀)).open_source.mem_nhds (mem_chart_source H _))
  set B : ∀ q : M × A, E →L[ℝ] E := fun q ↦
    (tangentBundleCore I M).coordChange (achart H q₀.1) (achart H q.1) q.1
  set B' : ∀ q : M × A, E →L[ℝ] E := fun q ↦
    (tangentBundleCore I M).coordChange (achart H q.1) (achart H q₀.1) q.1
  set C : ∀ q : M × A, E →L[ℝ] E := fun q ↦
    (tangentBundleCore I M).coordChange (achart H (X q)) (achart H (X q₀)) (X q)
  have hL : ∀ q, q.1 ∈ (chartAt H q₀.1).source → X q ∈ (chartAt H (X q₀)).source →
      inTangentCoordinates I I Prod.fst X D q₀ q = C q ∘L D q ∘L B q := fun q h h' ↦
    inTangentCoordinates_eq Prod.fst X D h h'
  have h0 : Injective (inTangentCoordinates I I Prod.fst X D q₀ q₀) := by
    rw [hL _ (mem_chart_source H _) (mem_chart_source H _)]
    intro v w h
    have hB : ∀ u, B q₀ u = u :=
      (tangentBundleCore I M).coordChange_self (achart H q₀.1) q₀.1 (mem_chart_source H _)
    have hC : ∀ u, C q₀ u = u :=
      (tangentBundleCore I M).coordChange_self (achart H (X q₀)) (X q₀) (mem_chart_source H _)
    simp only [ContinuousLinearMap.comp_apply, hB, hC] at h
    exact hd.1 h
  filter_upwards [(continuousAt_inTangentCoordinates_slice hX).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds h0), hfst, hval] with q hq h h'
  rw [← hD, hL q h h'] at hq
  have hBB : ∀ u, B q (B' q u) = u := fun u ↦
    ((tangentBundleCore I M).coordChange_comp (achart H q.1) (achart H q₀.1) (achart H q.1) q.1
      ⟨⟨mem_chart_source H _, h⟩, mem_chart_source H _⟩ u).trans
      ((tangentBundleCore I M).coordChange_self (achart H q.1) q.1 (mem_chart_source H _) u)
  have hi : Injective (D q) := fun v w hvw ↦ by
    have : B' q v = B' q w := hq (by
      simp only [ContinuousLinearMap.comp_apply, hBB]
      exact congrArg (C q) hvw)
    exact (hBB v).symm.trans ((congrArg (B q) this).trans (hBB w))
  have hs : Surjective (D q) :=
    (LinearMap.injective_iff_surjective (f := (D q).toLinearMap)).1 hi
  exact ⟨hi, hs⟩

/-- At a point which the slices near a parameter fix, the differentials of the slices are
continuous in the parameter, as maps of one tangent space. -/
theorem continuousAt_mfderiv_slice_of_fixed {p : M} {a₀ : A}
    (hX : ContMDiffAt (I.prod K) I 1 X (p, a₀)) (hfix : ∀ᶠ a in 𝓝 a₀, X (p, a) = p) :
    ContinuousAt (fun a ↦ show E →L[ℝ] E from mfderiv I I (fun y ↦ X (y, a)) p) a₀ := by
  have hc := (continuousAt_inTangentCoordinates_slice hX).comp (f := fun a ↦ (p, a))
    (continuousAt_const.prodMk continuousAt_id)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hfix] with a ha
  have e₀ : X (p, a₀) = p := hfix.self_of_nhds
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [comp_apply, inTangentCoordinates_eq (I := I) (I' := I) Prod.fst X
    (fun q : M × A ↦ mfderiv I I (fun y ↦ X (y, q.2)) q.1) (x₀ := (p, a₀)) (x := (p, a))
    (mem_chart_source H p) (by show X (p, a) ∈ _; rw [ha, e₀]; exact mem_chart_source H p)]
  have hid : ∀ {y y₀ : M}, y = p → y₀ = p → ∀ u : E,
      (tangentBundleCore I M).coordChange (achart H y) (achart H y₀) y u = u := by
    rintro _ _ rfl rfl u
    exact (tangentBundleCore I M).coordChange_self _ _ (mem_chart_source H _) u
  let D : E →L[ℝ] E := mfderiv I I (fun y ↦ X (y, a)) p
  show D v = (tangentBundleCore I M).coordChange (achart H (X (p, a))) (achart H (X (p, a₀)))
    (X (p, a)) (D ((tangentBundleCore I M).coordChange (achart H p) (achart H p) p v))
  rw [hid ha e₀, hid rfl rfl]

end Canon

end
