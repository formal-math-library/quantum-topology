/-
Homeomorphisms and mapping classes act on the curve graph through the images of curves.
-/
import Canon.Surface.CurveGraph.MappingClassAction

/-!
# The action on the curve graph, by representatives

The action of the homeomorphisms of a surface on its curve graph, and that of the mapping class
group, are the only ones that take the class of each curve to the class of its image.

## Main results

* `Surface.eq_curveGraphMap_iff`: the action of the homeomorphisms.
* `Surface.eq_curveGraphAction_iff`: the action of the mapping class group.
-/

open scoped Manifold

namespace Surface

/-- **The action of the homeomorphisms** on the curve graph is the one that takes the class of each
curve to the class of its image. -/
theorem eq_curveGraphMap_iff {S : Type*} [TopologicalSpace S]
    {ρ : (S ≃ₜ S) →* (curveGraph S ≃g curveGraph S)} :
    ρ = curveGraphMap S ↔
      ∀ (e : S ≃ₜ S) (a : EssentialCurveClass S), ∀ C ∈ a, e '' C ∈ ρ e a := by
  refine ⟨?_, fun h => MonoidHom.ext fun e => RelIso.ext fun a => ?_⟩
  · rintro rfl e a C hC
    exact EssentialCurveClass.mem_map hC
  · obtain ⟨C, hC, rfl⟩ := a.exists_mk
    exact (h e _ C ⟨hC, rfl⟩).2.symm.trans (EssentialCurveClass.mem_map ⟨hC, rfl⟩).2

/-- **The action of the mapping class group** on the curve graph is the one in which the class of a
homeomorphism takes the class of each curve to the class of its image. -/
theorem eq_curveGraphAction_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {o : Manifold.Orientation (𝓡 2) S}
    {ρ : HomeoMod o (∅ : Set S) →* (curveGraph S ≃g curveGraph S)} :
    ρ = curveGraphAction o ↔ ∀ (φ : homeoGroup o (∅ : Set S)) (a : EssentialCurveClass S),
      ∀ C ∈ a, φ.1 '' C ∈ ρ (HomeoMod.mk φ) a := by
  refine ⟨?_, fun h => MonoidHom.ext fun f => ?_⟩
  · rintro rfl φ a C hC
    exact EssentialCurveClass.mem_map hC
  · obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective f
    refine RelIso.ext fun a => ?_
    obtain ⟨C, hC, rfl⟩ := a.exists_mk
    exact (h φ _ C ⟨hC, rfl⟩).2.symm.trans (EssentialCurveClass.mem_map ⟨hC, rfl⟩).2

end Surface
