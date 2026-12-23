import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.SignedFloer
import Canon.Lemmas.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.FurtherNotions.KahlerFloer.Finiteness
import Canon.Sutured.Floer

/-!
# Orientations of a balanced diagram and of a pair of Lagrangian submanifolds

The coherent systems of orientations of a balanced diagram, `Sutured.SurfaceFloerData.Orientations`,
and those of a pair of Lagrangian submanifolds are systems for two subsets of one manifold and a set
of paths of almost complex structures: for the diagram all paths of the data, for the pair the one
path by which its strips are counted.  Where the two situations meet, a system of the diagram gives
one of the pair, and the entries of the Floer differential are the signed numbers of strips of the
diagram.

## Main results

* `SharedLemmasB.FloerOrientations.exists_orientations`: the system of the pair.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.ModuliTransport FarFloer.Sutured

noncomputable section

namespace SharedLemmasB.FloerOrientations

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {D : Sutured.BalancedDiagram γ} [Nonempty D.Surface]
  {T : Sutured.SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Set E}
  {η : E → E [⋀^Fin D.size]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  {F : EmbeddedKahler.FloerData Y η L₀ θ₀ L₁ θ₁}
  {Φ : F.M ≃ₘ^∞⟮𝓘(ℝ, Fin D.size → ℂ), 𝓘(ℝ, Fin D.size → ℂ)⟯ D.SymProduct}

/-- Let a diffeomorphism of a Kähler manifold onto the symmetric product of a balanced diagram carry
a pair of Lagrangian submanifolds to the two tori and the path of almost complex structures of the
one to a path of the other.  Then each system of orientations of the diagram gives one of the pair,
with the same signed numbers of strips between two points of intersection. -/
theorem exists_orientations (hα : Φ '' F.firstSet = torus (range ∘ D.lower))
    (hβ : Φ '' F.secondSet = torus (range ∘ D.upper)) (J : T.Path) (hJ : Intertwines Φ F.J J.1)
    (or : T.Orientations) :
    ∃ o' : CoherentOrientation {F.J} F.firstSet F.secondSet, ∀ x y : F.Generator,
      F.differentialOver ℤ o' (Finsupp.single y 1) x =
        or.signedCount J.1 (intersectionImage hα hβ x) (intersectionImage hα hβ y)
          fun _ => True := by
  have := FurtherNotions.KahlerFloer.finite_generator F
  have := Fintype.ofFinite F.Generator
  have hP : MapsTo (fun _ => J.1) {F.J} T.paths := fun _ _ => J.2
  have hPi : ∀ K ∈ ({F.J} : Set _), Intertwines Φ K J.1 := fun K hK => by
    rwa [mem_singleton_iff.1 hK]
  refine ⟨pullbackOrientation hα hβ hP continuousOn_const hPi or, fun x y => Eq.trans ?_
    (signedCount_pullback hα hβ hP continuousOn_const hPi or (mem_singleton F.J)
      fun _ => Iff.rfl).symm⟩
  classical
  rw [EmbeddedKahler.FloerData.differentialOver, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end SharedLemmasB.FloerOrientations
