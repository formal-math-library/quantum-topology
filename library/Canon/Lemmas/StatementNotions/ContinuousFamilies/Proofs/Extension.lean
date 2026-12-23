/-
The action of all singular chains of homeomorphisms on the blob complex.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.BlobActionData
import Canon.Lemmas.FurtherProofs.BlobAction.RegionTop
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Gluing
import Canon.Lemmas.StatementNotions.DerivedInduction.ExtendedAction
import Canon.StatementNotions.CoherentAction

/-!
# All singular chains on homeomorphisms act on the blob complex

If the piecewise-linear families of homeomorphisms have the same homology as all continuous families
of piecewise-linear homeomorphisms, then the chains on the continuous families act on the blob
complex too.

## Main results

* `PLBlob.exists_continuousHomeoChains_action`: the action.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open StatementNotions.ChainPairing StatementNotions.SimplicialMonoid FurtherProofs.BlobAction
open scoped TensorProduct MonObj

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)

/-- The action on one manifold. -/
theorem exists_action_of_quasiIso {X : Manifold (n + 1)} (hX : QuasiIso (homeoChainsInclusion K X))
    (C : Set (S.Field X.boundary)) :
    ∃ e : (continuousHomeoAlgebra K X).X ⊗ U.blobComplex C ⟶ U.blobComplex C,
      (actionData U C).IsExtendedAction (homeoMonoidInclusion X) (regionTopIso U C).inv e ∧
      ∀ (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
            (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier))
          (m : ℕ) (b : (U.blobComplex C).X m),
        e.f m ((HomologicalComplex.ιTensorObj (continuousHomeoAlgebra K X).X
            (U.blobComplex C) 0 m m (zero_add m)).hom
          ((homeoChainsInclusion K X).f 0
            (homeoChains.single K f.1 (Manifold.apply_incl_of_fixes f.2)) ⊗ₜ[K] b)) =
              HomologicalComplex.Hom.f (U.homeoAction C f) m b := by
  have hv (f : (homeoGroup X) _⦋0⦌) :
      (show U.blobComplex C ⟶ U.blobComplex C from U.homeoAction C (homeoGroup.vertexEquiv X f)) ≫
        (regionTopIso U C).inv = (regionTopIso U C).inv ≫ (actionData U C).value f := by
    ext m x
    rfl
  obtain ⟨e, he, hev⟩ := (actionData U C).exists_isExtendedAction (j := homeoMonoidInclusion X)
    (fun _ _ _ h => Subtype.ext (Subtype.ext_iff.1 h :))
    (bijective_homeoMonoidInclusion_vertices X).2 hX
    (HomotopyEquiv.ofIso (regionTopIso U C).symm)
    (fun f => U.homeoAction C (homeoGroup.vertexEquiv X f)) fun f => ⟨Homotopy.ofEq (hv f)⟩
  refine ⟨e, he, fun f m b => ?_⟩
  have hf := hev ((homeoGroup.vertexEquiv X).symm f)
  have hc : (homeoChainsInclusion K X).f 0 (homeoChains.single K f.1
      (Manifold.apply_incl_of_fixes f.2)) = simplexChain K (K := simplices.{0, w}.obj
        (continuousHomeoMonoid X)) ⟨(homeoMonoidInclusion X).app (op ⦋0⦌)
          ((homeoGroup.vertexEquiv X).symm f)⟩ :=
    chainComplexMap_simplexChain K (simplices.{0, w}.map (homeoMonoidInclusion X)) _
  rw [hc]
  exact congr(HomologicalComplex.Hom.f $hf m b)

/-- The actions on two manifolds commute up to homotopy with gluing. -/
theorem homotopy_glue_of_isExtendedAction {X Z : Manifold (n + 1)} (g : Gluing X Z)
    {C : Set (S.Field X.boundary)} {C' : Set (S.Field Z.boundary)}
    (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c')
    {e : (continuousHomeoAlgebra K X).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    {e' : (continuousHomeoAlgebra K Z).X ⊗ U.blobComplex C' ⟶ U.blobComplex C'}
    (he : (actionData U C).IsExtendedAction (homeoMonoidInclusion X) (regionTopIso U C).inv e)
    (he' : (actionData U C').IsExtendedAction (homeoMonoidInclusion Z) (regionTopIso U C').inv e') :
    Nonempty (Homotopy ((g.continuousHomeoChainsMap K ⊗ₘ U.glue g h) ≫ e') (e ≫ U.glue g h)) := by
  have hC (x : S.Field X) (hx : S.bd x ∈ C) :
      ∃ z, S.Splits (.glue g (.homeo (.refl _))) z x ∧ S.bd z ∈ C' := by
    obtain ⟨_, hc', h⟩ := h _ hx
    obtain ⟨z, hz, rfl⟩ := h.exists_splits x rfl
    exact ⟨z, hz, hc'⟩
  exact ActionData.IsExtendedAction.naturality (actionDataHom U g hC)
    g.homeoMonoidMap_comp_inclusion.symm he he' (U.glue g h) ⟨Homotopy.ofEq (by ext m x; rfl)⟩

/-- **All singular chains on homeomorphisms act on the blob complex**, if on the manifold the
piecewise-linear families have the same homology as the continuous ones.  A vertex acts as the
homeomorphism does; the action commutes up to homotopy with gluing; it is associative up to
homotopy, and the homotopy belongs to a coherent system. -/
theorem exists_continuousHomeoChains_action :
    ∃ e : ∀ X : Manifold (n + 1), QuasiIso (homeoChainsInclusion K X) →
        ∀ C : Set (S.Field X.boundary),
          (continuousHomeoAlgebra K X).X ⊗ U.blobComplex C ⟶ U.blobComplex C,
      (∀ (X : Manifold (n + 1)) hX (C : Set (S.Field X.boundary))
          (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
            (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier))
          (m : ℕ) (b : (U.blobComplex C).X m),
        (e X hX C).f m ((HomologicalComplex.ιTensorObj (continuousHomeoAlgebra K X).X
            (U.blobComplex C) 0 m m (zero_add m)).hom
          ((homeoChainsInclusion K X).f 0
            (homeoChains.single K f.1 (Manifold.apply_incl_of_fixes f.2)) ⊗ₜ[K] b)) =
              HomologicalComplex.Hom.f (U.homeoAction C f) m b) ∧
      (∀ (X Z : Manifold (n + 1)) hX hZ (g : Gluing X Z) (C : Set (S.Field X.boundary))
          (C' : Set (S.Field Z.boundary)) (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c'),
        Nonempty (Homotopy ((g.continuousHomeoChainsMap K ⊗ₘ U.glue g h) ≫ e Z hZ C')
          (e X hX C ≫ U.glue g h))) ∧
      (∀ (X : Manifold (n + 1)) hX (C : Set (S.Field X.boundary)),
        Nonempty (Homotopy (μ ▷ U.blobComplex C ≫ e X hX C)
          ((α_ _ _ _).hom ≫ _ ◁ e X hX C ≫ e X hX C))) ∧
      ∀ (X : Manifold (n + 1)) hX (C : Set (S.Field X.boundary)), IsCoherentAction (e X hX C) := by
  choose e he hev using fun X hX C => exists_action_of_quasiIso U (X := X) hX C
  exact ⟨e, hev, fun X Z hX hZ g C C' h => homotopy_glue_of_isExtendedAction U g h (he X hX C)
    (he Z hZ C'), fun X hX C => (he X hX C).exists_aInfinityModule.1,
      fun X hX C => (he X hX C).exists_aInfinityModule.2⟩

end PLBlob

end
