import Canon.Lemmas.StatementNotions.BallRefinement.Fibres
import Canon.Lemmas.StatementNotions.PLFields.GluingCuts
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Cuts that are transverse to points

A cut of a manifold that is transverse to finitely many interior points contains none of them.  So
these points are the string locus of a field that splits along all cuts that avoid them.

## Main results

* `PLBlob.IsTransverse.notMem`: a cut that is transverse to a point does not contain it.
* `PLBlob.exists_complex_disjoint`: finitely many interior points as an embedded cell complex.
-/

open Filter Set Topology

noncomputable section

namespace PLBlob

/-- A cut that is transverse to a point does not contain it. -/
theorem IsTransverse.notMem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W Y : Set V}
    {𝓢 : Set (Set V)} (h : IsTransverse W Y 𝓢) {y : V} (hy : {y} ∈ 𝓢) : y ∉ Y := fun hY => by
  obtain ⟨f, g, hfg, -, hS⟩ := h y hY
  have h1 : Tendsto (fun s : ℝ => (y, s)) (𝓝 0) (𝓝[Y ×ˢ univ] (y, 0)) :=
    tendsto_nhdsWithin_iff.2
      ⟨(Continuous.prodMk_right y).tendsto 0, .of_forall fun _ => ⟨hY, trivial⟩⟩
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), s = 0 := by
    filter_upwards [h1.eventually hfg.right_inv,
      h1.eventually (hfg.symm.tendsto.eventually (hS _ hy))] with s hs hs'
    have h3 : g (y, s) = y := hs'.2 (congrArg Prod.fst hs.2)
    exact congrArg Prod.snd (hs.2.symm.trans ((congrArg f h3).trans hfg.apply_eq))
  obtain ⟨s, hs, hs'⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  exact hs' hs

/-- A set of points, as a simplicial complex. -/
theorem exists_complex_faces_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (P : Set V) :
    ∃ K : Geometry.SimplicialComplex ℝ V, K.faces = (fun p => {p}) '' P ∧ K.space = P := by
  refine ⟨{
    faces := (fun p => {p}) '' P
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }, rfl, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨Finset.singleton_nonempty p, fun t ht ht' =>
      ⟨p, hp, ((Finset.subset_singleton_iff.1 ht).resolve_left ht'.ne_empty).symm⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact affineIndependent_of_subsingleton ℝ _
  · rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    simp only [Finset.coe_singleton, convexHull_singleton]
    exact subset_convexHull ℝ _
  · ext p
    simp [Geometry.SimplicialComplex.mem_space_iff]

variable {k : ℕ} {X W : Manifold (k + 1)}

/-- An interior point that does not lie on the cut comes from an interior point. -/
theorem Gluing.notMem_image_range_incl (g : Gluing X W) {p : W} (hp : p ∉ W.rim) (hp' : p ∉ g.cut) :
    p ∉ g.proj '' range X.incl := by
  rintro ⟨x, hx, rfl⟩
  refine hp ((g.mem_range_incl_iff fun y hy => ?_).2 hx)
  by_contra hyx
  exact hp' (g.mem_cut_iff.2 ⟨x, y, hyx, rfl, hy.symm⟩)

/-- **Finitely many interior points as a string locus**: they are the cells of a complex, and a cut
that is transverse to this complex contains none of them. -/
theorem exists_complex_disjoint {P : Set W} (hP : P.Finite) (hr : Disjoint P W.rim) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin W.ambientDim → ℝ), K.faces.Finite ∧
      K.space ⊆ W.carrier ∧ ∀ {X : Manifold (k + 1)} (g : Gluing X W),
        IsTransverse W.carrier ((↑) '' g.cut) {C | ∃ s ∈ K.faces, convexHull ℝ ↑s = C} →
          Disjoint P (g.proj '' range X.incl) := by
  obtain ⟨K, hK, hKP⟩ := exists_complex_faces_eq ((↑) '' P : Set (Fin W.ambientDim → ℝ))
  refine ⟨K, hK ▸ (hP.image _).image _, ?_, fun g hg => Set.disjoint_left.2 fun p hp => ?_⟩
  · rw [hKP]
    rintro _ ⟨p, -, rfl⟩
    exact p.2
  · refine g.notMem_image_range_incl (Set.disjoint_left.1 hr hp) fun hp' => ?_
    exact hg.notMem ⟨{p.1}, hK ▸ ⟨p, ⟨p, hp, rfl⟩, rfl⟩, by simp⟩ ⟨p, hp', rfl⟩

end PLBlob

end
