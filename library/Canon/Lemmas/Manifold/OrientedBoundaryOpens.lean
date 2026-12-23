/-
The oriented boundary of an open subset.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.OrientedBoundary

/-!
# The oriented boundary of an open subset

The boundary points of an open subset `U` of a manifold are the boundary points of the manifold
that lie in `U`, and the outward pointing vectors there are the same.  So the part in `U` of an
oriented boundary is the oriented boundary of `U`.

## Main result

* `Manifold.Orientation.IsBoundary.comapOpens`
-/

open TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

omit [IsManifold I 1 M] [IsManifold J 1 W] in
/-- The differential of a map between open subsets is that of the map itself. -/
theorem mfderiv_restrict_opens {f : M → W} (hf : MDifferentiable I J f) (V : Opens M) (U : Opens W)
    (h : ∀ x ∈ V, f x ∈ U) (x : V) :
    mfderiv I J (fun y : V => (⟨f y, h y y.2⟩ : U)) x = mfderiv I J f x := by
  set g : V → U := fun y => ⟨f y, h y y.2⟩
  have hv : MDifferentiableAt I I (Subtype.val : V → M) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hg : MDifferentiableAt I J g x := (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
    ((hf x).comp x hv)
  have h1 := mfderiv_comp x ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hg
  have h2 := mfderiv_comp x (hf x) hv
  rw [mfderiv_opens_subtype_val] at h1 h2
  exact ((ContinuousLinearMap.id_comp _).symm.trans h1.symm).trans
    (h2.trans (ContinuousLinearMap.comp_id _))

/-- The part in an open subset `U` of the oriented boundary of a manifold is the oriented boundary
of `U`. -/
theorem Orientation.IsBoundary.comapOpens {oM : Orientation I M} {j : M → W}
    {oW : Orientation J W} (h : oM.IsBoundary j oW) (U : Opens W) :
    (oM.restrictOpens (U.comap ⟨j, h.1.continuous⟩)).IsBoundary
      (fun x : U.comap ⟨j, h.1.continuous⟩ => (⟨j x, x.2⟩ : U)) (oW.restrictOpens U) := by
  obtain ⟨hj, he, hr, hi, hd, ho⟩ := h
  have hm := mfderiv_restrict_opens (hj.mdifferentiable one_ne_zero) (U.comap ⟨j, hj.continuous⟩) U
    fun x hx => hx
  refine ⟨fun x => ?_, ?_, ?_, fun x => (hm x).symm ▸ hi x, hd, fun x b c hc hbc => ?_⟩
  · exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
      ((hj.comp contMDiff_subtype_val) x)
  · exact (he.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _
  · ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact hr.le ⟨x, rfl⟩
    · intro hp
      obtain ⟨x, hx⟩ : (p : W) ∈ Set.range j := hr.ge hp
      exact ⟨⟨x, (congrArg (· ∈ U) hx).mpr p.2⟩, Subtype.ext hx⟩
  · exact ho x b c hc fun i => (hbc i).trans (congrArg (fun L : E →L[ℝ] E' => L (b i)) (hm x))

end Manifold
