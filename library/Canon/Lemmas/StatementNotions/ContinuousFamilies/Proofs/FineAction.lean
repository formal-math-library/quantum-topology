/-
The action of all singular chains on the space of homeomorphisms.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.FineMonoid
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Proofs.LargerFamilies

/-!
# All singular chains on the space of homeomorphisms act on the blob complex

The piecewise-linear homeomorphisms of a manifold that fix its boundary form a space, with the
finest topology for which piecewise-linear families are continuous.  All its singular chains act on
the blob complex.

## Main definitions

* `PLBlob.fineHomeoAlgebra K X`: the singular chains, with the product given by composition.
* `PLBlob.homeoChainsToFine K X`: the chains of piecewise-linear families among them.
* `PLBlob.FineHomeoSpace.pointChain K f`: a point of the space, as a chain.

## Main results

* `PLBlob.exists_fineHomeoChains_action`: the action.
* `PLBlob.quasiIso_homeoChainsToFine`: the piecewise-linear families give the same homology.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open StatementNotions.ChainPairing StatementNotions.SimplicialMonoid
open scoped TensorProduct MonObj

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ}

/-- The singular chains on the space of the piecewise-linear homeomorphisms of `X` that fix the
boundary, with the product given by composition. -/
def fineHomeoAlgebra (K : Type w) [CommRing K] (X : Manifold (n + 1)) :
    Mon (ChainComplex (ModuleCat.{w} K) ℕ) :=
  (chainAlgebra.{0, w} K).obj (singularSimplices (FineHomeoSpace X))

/-- The chains of piecewise-linear families of homeomorphisms, among all singular chains. -/
def homeoChainsToFine (K : Type w) [CommRing K] (X : Manifold (n + 1)) :
    homeoChains K X X 1 ⟶ (fineHomeoAlgebra K X).X :=
  ((chainAlgebra.{0, w} K).map (toFineMonoid X)).hom

/-- **The piecewise-linear families give the homology of the space of homeomorphisms.** -/
theorem quasiIso_homeoChainsToFine (K : Type w) [CommRing K] (X : Manifold (n + 1)) :
    QuasiIso (homeoChainsToFine K X) :=
  quasiIso_toFineMonoid X K

/-- The map of the singular chains on the spaces of homeomorphisms that is given by a gluing. -/
def Gluing.fineHomeoChainsMap (K : Type w) [CommRing K] {X Z : Manifold (n + 1)} (g : Gluing X Z) :
    (fineHomeoAlgebra K X).X ⟶ (fineHomeoAlgebra K Z).X :=
  ((chainAlgebra.{0, w} K).map g.fineMonoidMap).hom

namespace FineHomeoSpace

variable {X : Manifold (n + 1)}

/-- A point of the space, as a singular chain. -/
def pointChain (K : Type w) [CommRing K] (f : FineHomeoSpace X) : (fineHomeoAlgebra K X).X.X 0 :=
  simplexChain K (K := simplices.{0, w}.obj (singularSimplices (FineHomeoSpace X)))
    ⟨(TopCat.toSSetObj₀Equiv (X := .of (FineHomeoSpace X))).symm f⟩

end FineHomeoSpace

variable {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)

/-- **All singular chains on the space of homeomorphisms act on the blob complex.**  The space of
the piecewise-linear homeomorphisms of `X` that fix the boundary has the finest topology for which
piecewise-linear families are continuous.  Each point acts as the homeomorphism does; the action
commutes up to homotopy with gluing; it is associative up to homotopy, and the homotopy belongs to a
coherent system. -/
theorem exists_fineHomeoChains_action :
    ∃ e : ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        (fineHomeoAlgebra K X).X ⊗ U.blobComplex C ⟶ U.blobComplex C,
      (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)) (f : FineHomeoSpace X) (m : ℕ)
          (b : (U.blobComplex C).X m),
        (e X C).f m ((HomologicalComplex.ιTensorObj (fineHomeoAlgebra K X).X (U.blobComplex C)
            0 m m (zero_add m)).hom (f.pointChain K ⊗ₜ[K] b)) =
          HomologicalComplex.Hom.f (U.homeoAction C (FineHomeoSpace.toPLHomeo X f)) m b) ∧
      (∀ (X Z : Manifold (n + 1)) (g : Gluing X Z) (C : Set (S.Field X.boundary))
          (C' : Set (S.Field Z.boundary)) (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c'),
        Nonempty (Homotopy ((g.fineHomeoChainsMap K ⊗ₘ U.glue g h) ≫ e Z C')
          (e X C ≫ U.glue g h))) ∧
      (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        Nonempty (Homotopy (μ ▷ U.blobComplex C ≫ e X C)
          ((α_ _ _ _).hom ≫ _ ◁ e X C ≫ e X C))) ∧
      ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)), IsCoherentAction (e X C) := by
  obtain ⟨e, h₁, h⟩ := exists_action_of_inclusion U toFineMonoid (fun _ _ g => g.fineMonoidMap)
    (fun X p => (TopCat.toSSetObj₀Equiv (X := .of (FineHomeoSpace X)) p).vertex)
    (fun _ => injective_toFineMonoid)
    (fun X p => congrArg (fun q => SSet.π₀.mk
      (X := simplices.{0, w}.obj (singularSimplices (FineHomeoSpace X))) ⟨q⟩)
        (FineHomeoSpace.toFineMonoid_vertex p).symm)
    (quasiIso_homeoChainsToFine K) fun _ _ g => g.toFineMonoid_comp_fineMonoidMap
  refine ⟨e, fun X C f m b => (h₁ X C _ m b).trans ?_, h⟩
  rw [Equiv.apply_symm_apply]
  rfl

end PLBlob

end
