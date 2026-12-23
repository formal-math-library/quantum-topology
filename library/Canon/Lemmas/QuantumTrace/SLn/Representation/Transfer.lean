/-
Punctured bordered surfaces without boundary as compact surfaces minus points, and the monodromy
along a homeomorphism.
-/
import Canon.Lemmas.QuantumTrace.SLn.Tighten.FacePaths
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Canon.QuantumTrace.SLn.Monodromy
import Canon.Surface.PuncturedBordered

/-!
# Transfer of the monodromy to a compact surface minus points

Quantum traces live on punctured bordered surfaces, framed local systems on compact surfaces minus
finitely many points.  A surface of the first kind is homeomorphic to one of the second, and the
monodromy and the itineraries of tight curves are carried along.

## Main results

* `Surface.IsPuncturedBordered.exists_homeomorph`
* `Surface.IdealTriangulation.exists_isMate_of_boundary_eq_empty`
* `Surface.IdealTriangulation.monodromy_congr`, `isTightLoop_congr_iff`
-/

open scoped Manifold ContDiff

universe u

noncomputable section

namespace Surface

/-- A punctured bordered surface is homeomorphic to a compact Hausdorff space minus finitely many
points. -/
theorem IsPuncturedBordered.exists_homeomorph {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (hS : IsPuncturedBordered o) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M) (P : Finset M),
      Nonempty (S ≃ₜ ↥((P : Set M)ᶜ)) := by
  obtain ⟨K, _, _, _, -, P, U, e, h₁, h₂, hP, -, -, hU, -⟩ := hS
  exact ⟨K, _, h₁, h₂, hP.toFinset,
    ⟨e.toHomeomorph.trans (Homeomorph.setCongr (by simpa using hU))⟩⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)

/-- In a surface without boundary every side of a face is glued to another one. -/
theorem exists_isMate_of_boundary_eq_empty [ChartedSpace (EuclideanHalfSpace 2) S]
    (hb : (𝓡∂ 2).boundary S = ∅) (q : F × Fin 3) : ∃ r, lam.IsMate q r := by
  by_contra! h
  obtain ⟨s, hs⟩ := lam.edgeSet_nonempty (lam.side q.1 q.2)
  have he : lam.IsBoundaryEdge (lam.side q.1 q.2) :=
    ⟨q, rfl, fun r hr => by_contra fun hne => h r ⟨fun e => hne e.symm, hr.symm⟩⟩
  have : s ∈ (𝓡∂ 2).boundary S := by
    rw [lam.boundary_eq_iUnion_edgeSet]
    exact Set.mem_biUnion he hs
  simp [hb] at this

variable {S' : Type*} [TopologicalSpace S'] (h : S ≃ₜ S') {A : Type*} {n : ℕ}

/-- Numbers at the small vertices are carried along a homeomorphism. -/
theorem exists_smallVertices_congr (x : lam.smallVertices n → A) :
    ∃ x' : (lam.congr h).smallVertices n → A,
      ∀ f b, x' ((lam.congr h).smallVertex f b) = x (lam.smallVertex f b) := by
  refine ⟨fun v => x ⟨h.symm v, ?_⟩, fun f b => congrArg x (Subtype.ext (h.symm_apply_apply _))⟩
  obtain ⟨_, p, rfl⟩ := v
  exact ⟨p, (h.symm_apply_apply _).symm⟩

/-- **The monodromy along a homeomorphism**: it is the same for the same numbers at the images of
the small vertices. -/
theorem monodromy_congr [CommRing A] {x : lam.smallVertices n → Aˣ}
    {x' : (lam.congr h).smallVertices n → Aˣ}
    (hx : ∀ f b, x' ((lam.congr h).smallVertex f b) = x (lam.smallVertex f b))
    (l : List (F × Fin 3 × Option Bool × ℤ)) :
    (lam.congr h).monodromy n x' l = lam.monodromy n x l := by
  have hc : (lam.congr h).coordinateAt x' = lam.coordinateAt x := by
    funext f c
    simp only [coordinateAt, hx]
  have ht : (lam.congr h).turnMatrix x' = lam.turnMatrix x := by
    funext f a b
    simp only [turnMatrix, hc]
  simp only [monodromy, crossingMatrix, passageMatrix, hc, ht]

/-- The image of a curve under a homeomorphism is tight exactly when the curve is, with the same
itinerary. -/
theorem isTightLoop_congr_iff {β : C(AddCircle (1 : ℝ), S)} {l : List (F × Fin 3 × Bool)} :
    (lam.congr h).IsTightLoop ((h : C(S, S')).comp β) l ↔ lam.IsTightLoop β l := by
  simp only [IsTightLoop, congr_faceMap, congr_side, ContinuousMap.comp_apply,
    ContinuousMap.coe_coe, h.injective.eq_iff]

end IdealTriangulation

end Surface

end
