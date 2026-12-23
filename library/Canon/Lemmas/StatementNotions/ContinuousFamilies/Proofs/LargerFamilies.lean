/-
The action of larger simplicial monoids of homeomorphisms on the blob complex.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.BlobActionData
import Canon.Lemmas.FurtherProofs.BlobAction.RegionTop
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Gluing
import Canon.Lemmas.StatementNotions.DerivedInduction.ExtendedAction
import Canon.StatementNotions.CoherentAction

/-!
# Larger families of homeomorphisms act on the blob complex

The chains on the piecewise-linear families of homeomorphisms act on the blob complex.  So do the
chains on every larger simplicial monoid `E X` which has the same homology and in which each vertex
lies in the component of a homeomorphism.

## Main results

* `PLBlob.exists_action_of_inclusion`: the action.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open StatementNotions.ChainPairing StatementNotions.SimplicialMonoid FurtherProofs.BlobAction
open scoped TensorProduct MonObj

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)

/-- **Larger families of homeomorphisms act on the blob complex.**  Let the simplicial monoids `E X`
contain the piecewise-linear families, with the same homology, functorially for gluings, and let the
homeomorphism `s X p` lie in the component of the vertex `p`.  Then the chains on `E X` act on the
blob complex: a vertex `p` acts as `s X p` does; the action commutes up to homotopy with gluing; it
is associative up to homotopy, and the homotopy belongs to a coherent system. -/
theorem exists_action_of_inclusion {E : Manifold (n + 1) → SimplicialObject MonCat.{0}}
    (j : ∀ X, homeoMonoid X ⟶ E X) (θ : ∀ ⦃X Z : Manifold (n + 1)⦄, Gluing X Z → (E X ⟶ E Z))
    (s : ∀ X, (E X) _⦋0⦌ → (homeoGroup X) _⦋0⦌) (hj : ∀ X i, Function.Injective ((j X).app i))
    (hs : ∀ X p, SSet.π₀.mk (X := simplices.{0, w}.obj (E X)) ⟨p⟩ =
      SSet.π₀.mk (X := simplices.{0, w}.obj (E X)) ⟨(j X).app (op ⦋0⦌) (s X p)⟩)
    (hE : ∀ X, QuasiIso ((chainAlgebra.{0, w} K).map (j X)).hom)
    (hθ : ∀ ⦃X Z⦄ (g : Gluing X Z), j X ≫ θ g = g.homeoMonoidMap ≫ j Z) :
    ∃ e : ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        ((chainAlgebra.{0, w} K).obj (E X)).X ⊗ U.blobComplex C ⟶ U.blobComplex C,
      (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)) (p : (E X) _⦋0⦌) (m : ℕ)
          (b : (U.blobComplex C).X m),
        (e X C).f m ((HomologicalComplex.ιTensorObj ((chainAlgebra.{0, w} K).obj (E X)).X
            (U.blobComplex C) 0 m m (zero_add m)).hom
              (simplexChain K (K := simplices.{0, w}.obj (E X)) ⟨p⟩ ⊗ₜ[K] b)) =
          HomologicalComplex.Hom.f (U.homeoAction C (homeoGroup.vertexEquiv X (s X p))) m b) ∧
      (∀ (X Z : Manifold (n + 1)) (g : Gluing X Z) (C : Set (S.Field X.boundary))
          (C' : Set (S.Field Z.boundary)) (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c'),
        Nonempty (Homotopy ((((chainAlgebra.{0, w} K).map (θ g)).hom ⊗ₘ U.glue g h) ≫ e Z C')
          (e X C ≫ U.glue g h))) ∧
      (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        Nonempty (Homotopy (μ ▷ U.blobComplex C ≫ e X C)
          ((α_ _ _ _).hom ≫ _ ◁ e X C ≫ e X C))) ∧
      ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)), IsCoherentAction (e X C) := by
  have key (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)) :=
    (actionData U C).exists_isExtendedAction_of_π₀ (hj X) (s X) (hs X) (hE X)
      (HomotopyEquiv.ofIso (regionTopIso U C).symm)
      (fun f => U.homeoAction C (homeoGroup.vertexEquiv X f)) fun f =>
        ⟨Homotopy.ofEq (by ext m x; rfl)⟩
  choose e he hv using key
  refine ⟨e, fun X C p m b => congr(HomologicalComplex.Hom.f $(hv X C p) m b),
    fun X Z g C C' h => ?_, fun X C => (he X C).exists_aInfinityModule.1,
    fun X C => (he X C).exists_aInfinityModule.2⟩
  have hC (x : S.Field X) (hx : S.bd x ∈ C) :
      ∃ z, S.Splits (.glue g (.homeo (.refl _))) z x ∧ S.bd z ∈ C' := by
    obtain ⟨_, hc', h⟩ := h _ hx
    obtain ⟨z, hz, rfl⟩ := h.exists_splits x rfl
    exact ⟨z, hz, hc'⟩
  exact ActionData.IsExtendedAction.naturality (actionDataHom U g hC) (hθ g) (he X C) (he Z C')
    (U.glue g h) ⟨Homotopy.ofEq (by ext m x; rfl)⟩

end PLBlob

end
