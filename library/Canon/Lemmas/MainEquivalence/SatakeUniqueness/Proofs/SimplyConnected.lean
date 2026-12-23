import Canon.Lemmas.MainEquivalence.Groups.Adjoint
import Canon.Lemmas.MainEquivalence.Groups.AdjointCentre
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SatakeMap
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.TrivialCentre
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.Uniqueness

/-!
# Satake functors of simply connected groups

Two Satake functors differ by a twist by a local system of the centre of the dual group.  The dual
of a simply connected group is adjoint, so its centre is trivial, and the Satake functor is unique.
In particular it is the pullback of the Satake functor of each quotient by a finite central
subgroup.

## Main results

* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_of_closure_positiveCoroots`: uniqueness.
* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_of_isIsogeny`: quotients.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry LanglandsStatement SSet
open InfinityCat
open _root_.MainEquivalence (IsIsogeny DetTransfer isogenyPullback representationRestriction
  areNaturallyEquivalentOver_twist_of_points exists_basis_of_closure_positiveCoroots
  isSatakeMap_isogeny nonempty_canonicalSquareRoot points_eq_one_of_isCentreInclusion)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ Λ₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)]
  {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} (h₁ : IsReductive k H₁)
  (hd₁ : IsReductive k Hd₁) (hdual₁ : P₁.IsDual Pd₁)
  (hP : AddSubgroup.closure P₁.positiveCoroots = ⊤) {BG₁ : Prestack k}
  {η₁ : classifyingPoints k Hd₁ ⟶ BG₁.obj} (hη₁ : IsClassifyingStack k Hd₁ η₁)
  {S : representationFamily X BG₁ ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
  (hS : IsSatakeMap P₁.toBorelTorus Pd₁.toBorelTorus η₁ S)

include h₁ hd₁ hdual₁ hP hη₁ hS

/-- **Satake functors of a simply connected group are unique.** -/
theorem areNaturallyEquivalentOver_of_closure_positiveCoroots
    {S' : representationFamily X BG₁ ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
    (hS' : IsSatakeMap P₁.toBorelTorus Pd₁.toBorelTorus η₁ S') :
    AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) S S' := by
  obtain ⟨θ⟩ := nonempty_canonicalSquareRoot X
  obtain ⟨Hz, _, _, i, hi, BZ, ηZ, hηZ, m, hm, τ, h⟩ :=
    exists_twist_of_isSatakeMap h₁ hd₁ θ hdual₁ hη₁ hS hS'
  obtain ⟨ι, v, hv⟩ := exists_basis_of_closure_positiveCoroots hdual₁ hP
  have hB : AddSubgroup.closure Pd₁.simpleRoots = ⊤ := by
    rw [← hv, ← Submodule.span_int_eq_addSubgroupClosure, v.span_eq]
    rfl
  have := h.innerFibration
  have : Quasicategory (automorphicFamily k H₁ X : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (automorphicFamily.proj k H₁ X)
  exact LanglandsSpectral.areNaturallyEquivalentOver_trans
    (CatTransfer.areNaturallyEquivalentOver_comp_right S hS.1.choose
      (areNaturallyEquivalentOver_twist_of_points
        (points_eq_one_of_isCentreInclusion hd₁ Pd₁.toBorelTorus hB hi) hη₁ hηZ hm τ))
    (LanglandsSpectral.areNaturallyEquivalentOver_symm h)

variable {H₂ Λ₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {P₂ : Pinning k H₂ Λ₂}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}

/-- **The Satake functor of a simply connected group** is that of each quotient. -/
theorem areNaturallyEquivalentOver_of_isIsogeny (h₂ : IsReductive k H₂) (hd₂ : IsReductive k Hd₂)
    (hdual₂ : P₂.IsDual Pd₂) {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f)
    {φd : Hd₁ →ₐc[k] Hd₂} (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (hφ : DetTransfer.{u, u + 1} φ) {BG₂ : Prestack k} {η₂ : classifyingPoints k Hd₂ ⟶ BG₂.obj}
    (hη₂ : IsClassifyingStack k Hd₂ η₂) {r : BG₂ ⟶ BG₁} (hr : IsInducedClassifyingMap φd η₂ η₁ r)
    {S₂ : representationFamily X BG₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
    (hS₂ : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S₂) :
    AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) S
      (representationRestriction X r ≫ S₂ ≫ isogenyPullback hφ X) :=
  areNaturallyEquivalentOver_of_closure_positiveCoroots h₁ hd₁ hdual₁ hP hη₁ hS
    (isSatakeMap_isogeny hφ h hd h₁ h₂ hd₁ hd₂ hdual₂ hη₁ hη₂ hr hS₂)

end SatakeTheory.MainEquivalence
