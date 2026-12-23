import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LeviImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.RestrictionAdjoint
import Canon.Lemmas.MainEquivalence.Separated.Proofs.PointFunctions

/-!
# Direct images of the structure sheaves of fields

The structure sheaf generates the sheaves on an affine prestack.  So on a perfect Artin stack the
direct images of the structure sheaves from spectra of fields generate what the direct images of all
sheaves from spectra of fields generate.

## Main definitions and results

* `SatakeTheory.MainEquivalence.fieldSheaves`: direct images of structure sheaves.
* `SatakeTheory.MainEquivalence.prop_of_unitObject`: structure sheaves of affine prestacks.
* `SatakeTheory.MainEquivalence.localizingClosure_fieldSheaves`: the theorem.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

open SatakeTheory.CoarseFunctor (unitObject hoPull)

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- The direct images of the structure sheaves of spectra of fields. -/
def fieldSheaves (S : Prestack k) : ObjectProperty (StableHomotopy (isStableCategory_qcoh S)) :=
  fun N => ∃ (K : CommAlgCat.{u} k) (T : Prestack k) (z : T.points _⦋0⦌) (σ : T ⟶ S)
    (G : StableHomotopy (isStableCategory_qcoh T) ⥤ StableHomotopy (isStableCategory_qcoh S))
    (_ : hoPull σ ⊣ G), IsField K ∧ IsStronglyInitial z ∧
      T.proj.app _ z = discreteVertex K ∧ Nonempty (N ≅ G.obj (unitObject T))

/-- **The structure sheaf generates** the sheaves on an affine prestack. -/
theorem prop_of_unitObject {T : Prestack k} {v : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    (hv : IsStronglyInitial v)
    (Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [Q.IsLocalizing.{u}]
    (h : Q (unitObject T)) (M : StableHomotopy (isStableCategory_qcoh T)) : Q M := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra T).app _ v = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨E, hE, hE'⟩ := exists_evaluation_moduleCategory hv hR
  obtain ⟨h₁, h₂, F, h₃, h₄⟩ := id hE
  have hF : IsEquivalence F := ⟨h₂, h₁, E, h₄.symm, h₃.symm⟩
  have hT := isStableCategory_qcoh T
  have hM := isStableCategory_moduleCategory R
  let F' := StableHomotopy.map hM hT F
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u} (hC := hM) (hD := hT)
    hF.preservesSmallColimits
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F' :=
    FurtherTheory.StableHomotopy.preservesCoproducts
      (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p) hF.preservesSmallColimits
  have : (Q.inverseImage F').IsLocalizing.{u} :=
    { isClosedUnderCoproducts := fun _ => ⟨fun _ ⟨p⟩ => Q.prop_of_isColimit
        (isColimitOfPreserves F' p.isColimit) fun j => p.prop_diag_obj j⟩ }
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := hT) (hD := hT) h₃
  rw [StableHomotopy.map_comp (hD := hM), show StableHomotopy.map hT hT (𝟙 _) = 𝟭 _ from
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)] at i
  refine Q.prop_of_iso (i.app M).symm (prop_of_freeModule (Q.inverseImage F') ?_ _)
  exact Q.prop_of_iso (i.app (unitObject T) ≪≫ F'.mapIso (eqToIso (congrArg hoObj hE'))) h

variable {S : Prestack k} (hS : IsPerfectArtinStack S)

include hS

/-- **Structure sheaves of fields generate** what all sheaves on spectra of fields generate. -/
theorem localizingClosure_fieldSheaves {N : StableHomotopy (isStableCategory_qcoh S)}
    (hN : ObjectProperty.localizingClosure.{u} (fieldImages S) N) :
    ObjectProperty.localizingClosure.{u} (fieldSheaves S) N := by
  intro P hP hle
  refine hN P hP ?_
  rintro N ⟨K, T, z, σ, G, adj, M, hK, hz, hKz, ⟨i⟩⟩
  obtain ⟨v, hv, -⟩ := exists_isOverResolution hz hKz
  have hT := isPerfectArtinStack_of_isStronglyInitial hv
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh S)
    (hD := isStableCategory_qcoh T) (preservesSmallColimits_underlyingPullback_field σ)
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  have hG := preservesCoproducts_of_underlyingPullback hT hS σ adj
  have : (P.inverseImage G).IsLocalizing.{u} :=
    { isClosedUnderCoproducts := fun _ => ⟨fun _ ⟨p⟩ => P.prop_of_isColimit
        (isColimitOfPreserves G p.isColimit) fun j => p.prop_diag_obj j⟩ }
  exact P.prop_of_iso i.symm (prop_of_unitObject hv (P.inverseImage G)
    (hle _ ⟨K, T, z, σ, G, adj, hK, hz, hKz, ⟨Iso.refl _⟩⟩) M)

end SatakeTheory.MainEquivalence

end
