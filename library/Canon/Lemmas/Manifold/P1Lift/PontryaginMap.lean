import Canon.Lemmas.Manifold.P1Lift.Classifier
import Canon.Lemmas.Manifold.P1Lift.PontryaginPullback
import Canon.Lemmas.Topology.GrassmannianStages

/-!
# The first Pontryagin class as a map

The first Pontryagin classes of the tautological bundles over the Grassmannians of the spaces `ℝ^q`
are represented by one map from the Grassmannian of `ℝ^∞` to an Eilenberg–MacLane space `K(ℤ, 4)`.

## Main results

* `TopCat.exists_map_isFirstPontryaginClass`
* `Manifold.P1Fibre.exists_representsPontryagin`: the same for the oriented planes.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber CobordismProgram

namespace TopCat

/-- **The first Pontryagin class is a map** from the Grassmannian to every Eilenberg–MacLane space
`K(ℤ, 4)`: its composite with a map `g` from a compact space pulls the fundamental class back to the
first Pontryagin class of the bundle of `g`. -/
theorem exists_map_isFirstPontryaginClass {K : Type} [TopologicalSpace K]
    {ι : singularCohomologyB ℤ K ℤ 4} (hι : EilenbergMacLane.IsFundamentalClass ι) (d : ℕ) :
    ∃ f : C(infiniteGrassmannian d, K), ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
      [Nonempty Y] (g : C(Y, infiniteGrassmannian d)),
        IsFirstPontryaginClass (EuclideanSpace ℝ (Fin d)) (TangentialFibre g)
          (singularCohomologyB.map ℤ ℤ 4 (f.comp g) ι) := by
  have h (m : ℕ) := existsUnique_isFirstPontryaginClass (F := EuclideanSpace ℝ (Fin d))
    (E := TangentialFibre (grassmannianIncl d m))
  choose c hc using fun m => (h m).exists
  obtain ⟨f, hf⟩ := exists_map_eq_of_stages hι (by norm_num) c fun m =>
    (isFirstPontryaginClass_comp (ComplementaryLemmas.Stages.incl (monotone_grassmannianStage d) m)
      (hc (m + 1))).unique (hc m)
  refine ⟨f, fun {Y} _ _ _ g => ?_⟩
  obtain ⟨m, g', rfl⟩ := exists_grassmannianIncl_comp_eq g
  have := isFirstPontryaginClass_comp g' (hc m)
  rwa [← hf, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at this

end TopCat

/-- **The first Pontryagin class is represented by a map** from `BSO(3)` to every Eilenberg–MacLane
space `K(ℤ, 4)`. -/
theorem Manifold.P1Fibre.exists_representsPontryagin {K : Type} [TopologicalSpace K]
    {ι : singularCohomologyB ℤ K ℤ 4} (hι : EilenbergMacLane.IsFundamentalClass ι) :
    ∃ p : C(TopCat.infiniteOrientedGrassmannian 3, K), RepresentsPontryagin ι p :=
  let ⟨f, hf⟩ := TopCat.exists_map_isFirstPontryaginClass hι 3
  ⟨f.comp (TopCat.orientedGrassmannianCover 3).hom, fun _ _ _ _ _ _ => hf _⟩
