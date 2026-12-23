/-
Oriented boundaries read through an orientation-preserving homeomorphism.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Manifold.OrientedBoundary

/-!
# Oriented boundaries and orientation-preserving maps

* `Manifold.Orientation.IsBoundary.comp_of_preserves`: if `M` is the oriented boundary of `W` by
  the map `j` and `φ : M' → M` is a continuously differentiable surjective embedding which
  preserves orientation, then `M'` is the oriented boundary of `W` by `j ∘ φ`.
-/

open scoped Manifold ContDiff
open Module Set

namespace Manifold

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {G : Type*} [TopologicalSpace G] {I' : ModelWithCorners ℝ E G}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace G M'] [IsManifold I' 1 M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

/-- If `M` is the oriented boundary of `W` by `j` and `φ : M' → M` is a continuously
differentiable surjective embedding which preserves orientation, then `M'` is the oriented
boundary of `W` by `j ∘ φ`. -/
theorem IsBoundary.comp_of_preserves {oM : Orientation I M} {oM' : Orientation I' M'} {j : M → W}
    {oW : Orientation J W} {φ : M' → M} (h : oM.IsBoundary j oW) (hφ : ContMDiff I' I 1 φ)
    (hemb : Topology.IsEmbedding φ) (hsurj : Function.Surjective φ) (hp : oM'.Preserves oM φ) :
    oM'.IsBoundary (j ∘ φ) oW := by
  obtain ⟨hj, hjemb, hr, hinj, hd, hor⟩ := h
  have hcomp : ∀ x, mfderiv I' J (j ∘ φ) x = (mfderiv I J j (φ x)).comp (mfderiv I' I φ x) :=
    fun x => mfderiv_comp x ((hj (φ x)).mdifferentiableAt one_ne_zero)
      ((hφ x).mdifferentiableAt one_ne_zero)
  refine ⟨hj.comp hφ, hjemb.comp hemb, ?_, fun x => ?_, hd, fun x b c hc0 hci => ?_⟩
  · rw [hsurj.range_comp]
    exact hr
  · obtain ⟨A, hA, -⟩ := hp x
    intro v w hvw
    rw [hcomp] at hvw
    have hvw' : mfderiv I J j (φ x) (A v) = mfderiv I J j (φ x) (A w) := by
      rw [hA v, hA w]
      exact hvw
    exact A.injective (hinj (φ x) hvw')
  · obtain ⟨A, hA, hAo⟩ := hp x
    have h1 := hor (φ x) (b.map A) c hc0 fun i => by
      rw [hci i, hcomp, Basis.map_apply, hA]
      rfl
    have hAo' : _root_.Orientation.map (Fin (finrank ℝ E)) A (oM'.toFun x) = oM.toFun (φ x) :=
      (Orientation.reindex_finCongr_self _ _).symm.trans hAo
    refine Iff.trans ?_ h1
    rw [← hAo', Basis.orientation_map]
    exact ⟨fun hb => by rw [hb], fun hb => (_root_.Orientation.map _ A).injective hb⟩

end Orientation

end Manifold
