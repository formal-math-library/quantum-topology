/-
The singular chains of the space of piecewise-linear homeomorphisms act on the blob complex.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Proofs.LargerFamilies
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Realization
import Canon.Lemmas.StatementNotions.SimplicialMonoid.Proofs.UnitChains

/-!
# All singular chains on the space of homeomorphisms act on the blob complex

The piecewise-linear homeomorphisms of a manifold that fix its boundary form a space, the
realisation of the simplicial group of their piecewise-linear families.  Its singular chains are a
differential graded algebra, which acts on the blob complex.

## Main definitions

* `PLBlob.singularHomeoAlgebra K X`: the algebra of the singular chains.
* `PLBlob.homeoChainsToSingular K X`: the chains of piecewise-linear families, as singular chains.
* `PLBlob.Gluing.singularHomeoChainsMap K g`: the map given by a gluing.

## Main results

* `PLBlob.exists_singularHomeoChains_action`: the action.
* `PLBlob.quasiIso_homeoChainsToSingular`: the piecewise-linear families give the same homology.
* `PLBlob.quasiIso_homeoOfPoint`: so does the fine space of homeomorphisms.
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
def singularHomeoAlgebra (K : Type w) [CommRing K] (X : Manifold (n + 1)) :
    Mon (ChainComplex (ModuleCat.{w} K) ℕ) :=
  (chainAlgebra.{0, w} K).obj (singularSimplices (Realization (homeoMonoid X)))

/-- The chains of piecewise-linear families of homeomorphisms, as singular chains on the space of
homeomorphisms. -/
def homeoChainsToSingular (K : Type w) [CommRing K] (X : Manifold (n + 1)) :
    homeoChains K X X 1 ⟶ (singularHomeoAlgebra K X).X :=
  ((chainAlgebra.{0, w} K).map (toSingularMonoid (homeoMonoid X))).hom

/-- **The piecewise-linear families of homeomorphisms give the homology of the space of
homeomorphisms.** -/
theorem quasiIso_homeoChainsToSingular (K : Type w) [CommRing K] (X : Manifold (n + 1)) :
    QuasiIso (homeoChainsToSingular K X) :=
  quasiIso_toSingularMonoid K _

/-- **The realisation has the homology of the fine space of homeomorphisms**, by the map that sends
each point to its homeomorphism. -/
theorem quasiIso_homeoOfPoint (K : Type w) [CommRing K] (X : Manifold (n + 1)) :
    QuasiIso ((chainAlgebra.{0, w} K).map
      (singularSimplicesMap (homeoOfPoint X) (continuous_homeoOfPoint X))).hom := by
  have h := quasiIso_toFineMonoid X K
  rw [← toSingularMonoid_comp_homeoOfPoint, Functor.map_comp, Mon.comp_hom'] at h
  exact quasiIso_of_comp_left _ _ (hφ := quasiIso_homeoChainsToSingular K X) (hφφ' := h)

/-- A point of the space of homeomorphisms, as a singular chain. -/
def pointChain (K : Type w) [CommRing K] {X : Manifold (n + 1)} (p : Realization (homeoMonoid X)) :
    (singularHomeoAlgebra K X).X.X 0 :=
  simplexChain K (K := simplices.{0, w}.obj (singularSimplices (Realization (homeoMonoid X))))
    ⟨(TopCat.toSSetObj₀Equiv (X := .of (Realization (homeoMonoid X)))).symm p⟩

/-- The map of the singular chains on the spaces of homeomorphisms that is given by a gluing. -/
def Gluing.singularHomeoChainsMap (K : Type w) [CommRing K] {X Z : Manifold (n + 1)}
    (g : Gluing X Z) : (singularHomeoAlgebra K X).X ⟶ (singularHomeoAlgebra K Z).X :=
  ((chainAlgebra.{0, w} K).map (singularMonoidMap g.homeoMonoidMap)).hom

variable {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)

theorem injective_toSingularMonoid (X : Manifold (n + 1)) (j : SimplexCategoryᵒᵖ) :
    Function.Injective ((toSingularMonoid (homeoMonoid X)).app j) := by
  have h := injective_toFineMonoid (X := X) j
  rw [← toSingularMonoid_comp_homeoOfPoint] at h
  exact fun _ _ e => h (congrArg ((singularSimplicesMap (homeoOfPoint X) _).app j) e)

/-- **All singular chains on the space of homeomorphisms act on the blob complex.**  The space of
the piecewise-linear homeomorphisms of `X` that fix the boundary is the realisation of the
simplicial group of their piecewise-linear families.  Each point acts as its homeomorphism does; the
action commutes up to homotopy with gluing; it is associative up to homotopy, and the homotopy
belongs to a coherent system. -/
theorem exists_singularHomeoChains_action :
    ∃ e : ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        (singularHomeoAlgebra K X).X ⊗ U.blobComplex C ⟶ U.blobComplex C,
      (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)) (p : Realization (homeoMonoid X))
          (m : ℕ) (b : (U.blobComplex C).X m),
        (e X C).f m ((HomologicalComplex.ιTensorObj (singularHomeoAlgebra K X).X (U.blobComplex C)
            0 m m (zero_add m)).hom (pointChain K p ⊗ₜ[K] b)) =
          HomologicalComplex.Hom.f
            (U.homeoAction C (FineHomeoSpace.toPLHomeo X (homeoOfPoint X p))) m b) ∧
      (∀ (X Z : Manifold (n + 1)) (g : Gluing X Z) (C : Set (S.Field X.boundary))
          (C' : Set (S.Field Z.boundary)) (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c'),
        Nonempty (Homotopy ((g.singularHomeoChainsMap K ⊗ₘ U.glue g h) ≫ e Z C')
          (e X C ≫ U.glue g h))) ∧
      (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        Nonempty (Homotopy (μ ▷ U.blobComplex C ≫ e X C)
          ((α_ _ _ _).hom ≫ _ ◁ e X C ≫ e X C))) ∧
      ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)), IsCoherentAction (e X C) := by
  obtain ⟨e, h₁, h⟩ := exists_action_of_inclusion U (fun X => toSingularMonoid (homeoMonoid X))
    (fun _ _ g => singularMonoidMap g.homeoMonoidMap)
    (fun X p => (homeoOfPoint X
      (TopCat.toSSetObj₀Equiv (X := .of (Realization (homeoMonoid X))) p)).vertex)
    injective_toSingularMonoid (fun _ => π₀_mk_homeoOfPoint) (quasiIso_homeoChainsToSingular K)
    fun _ _ g => toSingularMonoid_naturality g.homeoMonoidMap
  refine ⟨e, fun X C p m b => (h₁ X C _ m b).trans ?_, h⟩
  rw [Equiv.apply_symm_apply]
  rfl

end PLBlob

end
