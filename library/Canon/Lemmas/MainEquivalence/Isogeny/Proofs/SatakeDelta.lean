import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitModification
import Canon.Lemmas.MainEquivalence.Isogeny.Positions
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FibreRestriction
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianEmbedding
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianPullback
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictedColours
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.DeltaPullback

/-!
# The value of a Satake functor at the trivial representation, along an isogeny

Restriction of representations along the dual isogeny, a Satake functor of the quotient and pullback
of crystals along an isogeny take the trivial representation to the delta crystal at the unit.

## Main results

* `MainEquivalence.sendsTrivialToDelta_restriction`: the value is the delta crystal at the unit.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsTheory HopfAlgebra
open scoped TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ Hd₁ Hd₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₁]
  [HopfAlgebra k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁]
  [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} {φd : Hd₁ →ₐc[k] Hd₂} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG₁ BG₂ : Prestack k}
  {η₁ : classifyingPoints k Hd₁ ⟶ BG₁.obj} {η₂ : classifyingPoints k Hd₂ ⟶ BG₂.obj} {r : BG₂ ⟶ BG₁}
  (hφ : DetTransfer.{u, u + 1} φ)
  {S : representationFamily X BG₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}

/-- **The trivial representation goes to the delta crystal at the unit** along an integral map of
groups that keeps positions. -/
theorem sendsTrivialToDelta_restriction (h : KeepsPositions P₁ P₂ φ f)
    (hi : IsIntegralHom (SatakeTheory.MainEquivalence.isogenyHom φ).left) (hH₁ : IsReductive k H₁)
    (hH₂ : IsReductive k H₂) (hη₁ : IsClassifyingStack k Hd₁ η₁)
    (hr : IsInducedClassifyingMap φd η₂ η₁ r)
    (hS : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S) :
    SendsTrivialToDelta P₁.toBorelTorus η₁ fun F => ((representationRestriction X r ≫ S ≫
      isogenyPullback hφ X) ≫ (automorphicFamily k H₁ X).ι).app _ F := by
  intro V F hV hV' hF hM x
  obtain ⟨c, hc, hd⟩ := hS.2.2.2.2.1 ((FDComod.corestrict φd.toCoalgHom).obj V)
    ((representationRestriction X r).app _ F) hV
    (fun v => (congrArg _ (hV' v)).trans (congrArg (v ⊗ₜ[k] ·) (map_one φd)))
    (isGivenByRepresentation_restriction hη₁ hr hF) hM x
  obtain ⟨b, hb⟩ := Grassmannian.exists_mem_orbitPoints hH₁ P₁.toBorelTorus x (l := 0)
    fun _ _ => le_rfl
  obtain ⟨e⟩ := Grassmannian.nonempty_iso_of_mem_orbitPoints_zero hH₂ P₂.toBorelTorus hc
    ((mem_orbitPoints_grassmannianFibreMap_iff hφ x h hH₁ hH₂ b 0).2 hb)
  exact ⟨b, hb, (fibreRestriction_eq_pullback x (grassmannianRestriction_localHeckePullback hφ hH₂ 0
    ((S ≫ (automorphicFamily k H₂ X).ι).app _ ((representationRestriction X r).app _ F)) hM)).symm ▸
      isDeltaCrystal_pullback (bijective_grassmannianFibreMap_map hφ x hi hH₁ hH₂) e hd⟩

end MainEquivalence
