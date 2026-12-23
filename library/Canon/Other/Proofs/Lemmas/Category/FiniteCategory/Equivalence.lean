import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Lemmas.Category.Fusion.EquivalenceFPDim

/-!
# Finite categories under equivalences

A linear abelian category equivalent to a finite one by a linear equivalence is finite.
-/

open CategoryTheory Limits

namespace Canon

universe w v v' u u'

/-- A linear category with a linear equivalence to a finite one is finite. -/
theorem isFiniteCategory_of_equivalence {k : Type w} [Field k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [IsFiniteCategory k D]
    (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k] : IsFiniteCategory k C := by
  have hlen : ∀ X : C, IsArtinianObject X ∧ IsNoetherianObject X := fun X => by
    have h := IsLocallyFinite.hasFiniteLength (k := k) (F.obj X)
    let φ : Subobject X → Subobject (F.obj X) := fun P => Subobject.mk (F.map P.arrow)
    have hφ : StrictMono φ := fun P Q hPQ => by
      refine lt_of_le_of_ne (Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE P Q hPQ.le))
        (by rw [← F.map_comp, Subobject.ofLE_arrow])) fun he => hPQ.ne (le_antisymm hPQ.le ?_)
      have hQP : Subobject.mk (F.map Q.arrow) ≤ Subobject.mk (F.map P.arrow) := he.ge
      refine Subobject.le_of_comm (F.preimage (Subobject.ofMkLEMk _ _ hQP)) (F.map_injective ?_)
      rw [F.map_comp, F.map_preimage, Subobject.ofMkLEMk_comp]
    have := h.1
    have := h.2
    exact ⟨⟨hφ.wellFoundedLT⟩, ⟨hφ.wellFoundedGT⟩⟩
  refine
    { finiteDimensional_hom := fun X Y =>
        haveI := IsLocallyFinite.finiteDimensional_hom (k := k) (F.obj X) (F.obj Y)
        Module.Finite.of_injective (F.mapLinearMap k (X := X) (Y := Y)) F.map_injective
      hasFiniteLength := hlen
      enoughProjectives := ⟨fun X => ⟨?_⟩⟩
      finite_simpleClass := ?_ }
  · have := IsFiniteCategory.enoughProjectives (k := k) (C := D)
    exact
      { p := F.inv.obj (Projective.over (F.obj X))
        projective := F.asEquivalence.symm.toAdjunction.map_projective _ inferInstance
        f := F.inv.map (Projective.π (F.obj X)) ≫ F.asEquivalence.unitIso.inv.app X
        epi := @epi_comp _ _ _ _ _ _
          ((F.inv.preservesEpimorphisms_of_adjunction
            F.asEquivalence.symm.toAdjunction).preserves _)
          _ (SplitEpi.epi ⟨F.asEquivalence.unitIso.hom.app X,
            (F.asEquivalence.unitIso.app X).hom_inv_id⟩) }
  · obtain ⟨e, -⟩ := exists_simpleClassEquiv F
    have := IsFiniteCategory.finite_simpleClass (k := k) (C := D)
    exact Finite.of_equiv _ e.symm

end Canon
