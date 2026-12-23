/-
Homeomorphisms of a ball acting on its blob complex.
-/
import Canon.Lemmas.Homology.HomotopyOverField
import Canon.Lemmas.FurtherNotions.AlexanderTrick
import Canon.Lemmas.FurtherProofs.BlobGluing.HomologyMaps
import Canon.Lemmas.StatementNotions.CoherentAction
import Canon.Lemmas.StatementNotions.PLBlobComplex.Ball
import Canon.Lemmas.StatementNotions.PLBlobTensorProduct.Augmentation
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Inverses
import Canon.FurtherNotions.BlobComplex.HomeoActions

/-!
# Homeomorphisms of a ball act on its blob complex

A homeomorphism of a ball that fixes the boundary is isotopic to the identity, so it moves every
field by a local relation.  As the blob complex of a ball has no homology in positive degrees, the
homeomorphism acts homotopically to the identity.  So the chains on these homeomorphisms act on the
blob complex.

## Main results

* `PLBlob.LocalRelations.nonempty_homotopy_id`: chain maps that take fields to homologous chains.
* `PLBlob.LocalRelations.nonempty_homotopy_homeoMap`: homeomorphisms of a ball.
* `PLBlob.LocalRelations.exists_isCoherentAction_of_isBall`: the action.
-/

open CategoryTheory MonoidalCategory HomologicalComplex

universe w

noncomputable section

namespace PLBlob.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {X : Manifold (n + 1)} (hX : X.IsBall) (C : Set (S.Field X.boundary))

include hX

variable {U C} in
/-- On a ball, a chain map that takes fields to homologous chains is homotopic to the identity. -/
theorem nonempty_homotopy_id {f : U.blobComplex C ⟶ U.blobComplex C} (hf : ∀ x, S.bd x ∈ C → ∃ y,
      (U.blobComplex C).d 1 0 y = f.f 0 (U.chain C .ofIsEmpty x 0) - U.chain C .ofIsEmpty x 0) :
    Nonempty (Homotopy f (𝟙 _)) := by
  suffices ∀ q, homologyMap f q = homologyMap (𝟙 _) q by
    obtain ⟨h⟩ := nonempty_homotopy_zero (f - 𝟙 _) fun q => by
      rw [homologyMap_sub, this, sub_self]
    exact ⟨Homotopy.equivSubZero.symm h⟩
  intro q
  obtain _ | q := q
  · refine FurtherProofs.BlobGluing.homologyMap_eq fun z _ => ?_
    let N := LinearMap.range ((U.blobComplex C).d 1 0).hom
    refine (Submodule.Quotient.mk_eq_zero N).1 <| LinearMap.congr_fun (f := N.mkQ ∘ₗ
      ((f.f 0).hom - LinearMap.id)) (g := 0) (chains_hom_ext fun B x v hx => ?_) z
    rw [chain_zero B x v]
    exact (Submodule.Quotient.mk_eq_zero N).2 (hf x hx.1.2)
  · exact (exactAt_of_isBall _ hX C q).isZero_homology.eq_of_src _ _

/-- **Homeomorphisms of a ball** that fix the boundary act homotopically to the identity. -/
theorem nonempty_homotopy_homeoMap (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
    (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier)) :
    Nonempty (Homotopy (U.homeoMap C f) (𝟙 _)) := by
  refine nonempty_homotopy_id hX fun x hx => ?_
  have hf : IsIsotopicToId f.1 :=
    FurtherNotions.AlexanderTrick.isIsotopicToId hX fun _ ⟨y, hy⟩ =>
      hy ▸ Manifold.apply_incl_of_fixes f.2 y
  have hbd : S.bd (S.map f.1 x) = S.bd x := by
    rw [S.bd_map, show Manifold.Homeo.boundary f.1 = .refl _ from PLHomeo.ext fun y =>
      X.incl_injective (Manifold.apply_incl_of_fixes f.2 y), S.map_refl]
  obtain ⟨z, hz⟩ := exists_d_eq_sub_of_mem (U := U) (hX := hX) hbd (hbd ▸ hx)
    (U.sub_mem_of_extendedIsotopic hX _ _ ⟨⟨rfl, hbd.symm⟩, .symm _ _
      (.rel _ _ (.inl ⟨f.1, hf, S.restricts_map f.1 x⟩))⟩)
  refine ⟨z, hz.trans (congrArg (· - _) (Eq.symm ?_))⟩
  exact push_chain_of_isImage (h := .homeo f.1) _ (isDiagram_empty (by simp) hx)
    (S.restricts_map f.1 x) nofun

/-- **The action on a ball.**  The chains on the homeomorphisms of a ball that fix the boundary act
on its blob complex. -/
theorem exists_isCoherentAction_of_isBall :
    ∃ e : homeoChains K X X 1 ⊗ U.blobComplex C ⟶ U.blobComplex C,
      IsCoherentAction (A := .mk (homeoChains K X X 1)) e ∧
        FurtherNotions.BlobComplex.ExtendsHomeoAction U e := by
  obtain ⟨e, he, h⟩ := exists_coherentAction (K := K) (homeoMonoid X)
    (fun f => U.homeoMap C (homeoGroup.vertexEquiv X f.down))
    fun f => U.nonempty_homotopy_homeoMap hX C _
  exact ⟨e, he, FurtherNotions.BlobComplex.extendsHomeoAction_iff.2 fun f =>
    h ⟨(homeoGroup.vertexEquiv X).symm f⟩⟩

end PLBlob.LocalRelations

end
