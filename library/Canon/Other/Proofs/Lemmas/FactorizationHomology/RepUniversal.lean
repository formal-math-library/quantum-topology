import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.QuasiCoherent
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.Factorization
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PuncturedSurface

/-!
# Factorization homology of manifolds with coefficients in representations

For an affine group over a field, the quasi-coherent sheaves on the character stack of a connected
manifold without boundary are its factorization homology with coefficients in the representations
of the group.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace Canon

universe u

/-- The quasi-coherent sheaves on the character stack of a connected manifold without boundary
compute its factorization homology with coefficients in the representations of an affine group. -/
theorem exists_isRepFactorizationHomology_characterStackQCoh (k : Type u) [Field k] (O : Type u)
    [CommRing O] [HopfAlgebra k O] (n : ℕ) (M : Type u) [TopologicalSpace M]
    [IsHausdorffLocallyEuclidean n M] [PathConnectedSpace M] (x : M) :
    ∃ D : PresentableLinearCategory.{u, u, u + 1} k, IsRepFactorizationHomology k O n M D ∧
      Nonempty (D.carrier ≌ CharacterStackQCoh (affineGroupPoints k O) (FundamentalGroup M x)) := by
  classical
  obtain ⟨sp, hsp⟩ :
      ∃ sp : ∀ y, FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y, sp x = 𝟙 _ :=
    ⟨Function.update (β := fun y => FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y)
      (fun y => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)) x (𝟙 _),
      Function.update_self ..⟩
  exact ⟨EquivariantModule.presentableModules k O (FundamentalGroup M x),
    ⟨fun U => AlgebraicRep.isLocallyPresentable_groupFunctorPi k O U.components,
      fun U V h => AlgebraicRep.preservesColimits_restrict _
        (groupFunctorPiMap _ (DiscOpens.componentsMap h)),
      _, EquivariantModule.isBicolimit_freeMonodromy sp hsp⟩,
    ⟨EquivariantModule.equivalenceQCoh k O (FundamentalGroup M x)⟩⟩

/-- A punctured closed surface is Hausdorff and locally Euclidean. -/
theorem IsPuncturedClosedSurface.isHausdorffLocallyEuclidean {g p : ℕ} {F : Type u}
    [TopologicalSpace F] (h : IsPuncturedClosedSurface g p F) :
    IsHausdorffLocallyEuclidean 2 F :=
  ⟨h.t2Space, h.exists_opens_homeomorph⟩

end Canon

end
