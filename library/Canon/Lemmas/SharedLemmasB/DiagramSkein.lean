/-
The skein module of diagrams and the skein module of a surface without marked points.
-/
import Canon.Lemmas.Checks.Skein.DiagramSkeinModule
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Skein.MarkedSurfaceSkein

/-!
# Diagrams and links of a surface without marked points

The skein module of a marked surface is spanned by its links (`Skein.markedSurfaceSkeinModule`) or
by its link diagrams (`Skein.DiagramSkeinModule`).  Without marked points the two modules are
isomorphic, by the isomorphism that sends a link to its diagram.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB

open Skein Skein.Fibred Export

/-- **The two skein modules of a surface without marked points.**  There is exactly one isomorphism
from the module of links to the module of diagrams which sends a link with a regular projection to
the class of its diagram times `(-A³)^(k/2)`, where `k` is the number of half twists of its framing
against the surface. -/
theorem existsUnique_linearEquiv_markedSurfaceSkeinModule {F : Type*} [TopologicalSpace F]
    [T2Space F] [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (M : MarkedSurface F ∅) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃! e : markedSurfaceSkeinModule M R A ≃ₗ[R] DiagramSkeinModule R A (∅ : Set F),
      ∀ (L : MarkedLink (𝓡∂ 2) (∅ : Set F)) (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
        (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (D : SurfaceDiagram (∅ : Set F)) (k : ℤ),
        (K : Set (F × ℝ)) = L.1 →
        IsRegularProjection (thickenedOrientation M.orientation) Prod.fst K b →
        IsLinkDiagramOver (thickenedOrientation M.orientation) Prod.fst (fun i t => b i (t, 0)) D →
        IsFramingHalfTwists (thickenedOrientation M.orientation) Prod.fst b k →
          e (markedSurfaceSkeinModule.mk M R A L) =
            (((-(A ^ 3)) ^ (k / 2) : Rˣ) : R) • DiagramSkeinModule.mk R A D := by
  obtain ⟨f, hf⟩ : ∃ f : markedSurfaceSkeinModule M R A ≃ₗ[R]
      SkeinModule (thickenedOrientation M.orientation) R A,
      ∀ (L : MarkedLink (𝓡∂ 2) (∅ : Set F)) (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (K : Set (F × ℝ)) = L.1 →
          f (markedSurfaceSkeinModule.mk M R A L) = SkeinModule.mk _ R A K :=
    (exists_linearEquiv_skeinModule M.orientation R A).imp fun _ h => h.1
  obtain ⟨e, he, huniq⟩ := Checks.existsUnique_linearEquiv_diagramSkeinModule_of_isSectioned
    (by simp) isSectioned_fst (thickenedOrientation M.orientation)
    (isFibred_fst (by simp) M.orientation) R A
  refine ⟨f.trans e, fun L K n b D k hK h hD hk => ?_, fun e' he' => ?_⟩
  · rw [LinearEquiv.trans_apply, hf L K hK]
    exact he K n b D k h hD hk
  · have key : f.symm.trans e' = e := huniq _ fun K n b D k h hD hk => by
      rw [LinearEquiv.trans_apply, ← hf (K.toMarkedLink ∅) K rfl, LinearEquiv.symm_apply_apply]
      exact he' (K.toMarkedLink ∅) K n b D k rfl h hD hk
    ext x
    rw [← key, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

end SharedLemmasB
