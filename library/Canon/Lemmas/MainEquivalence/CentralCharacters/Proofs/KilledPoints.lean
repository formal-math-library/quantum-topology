import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.Projectors
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LocalSystemPoints
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective

/-!
# Idempotents of the vacuum object that kill all points

An idempotent endomorphism of the vacuum object that kills the values at all local systems over
fields is zero.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.isLocalizing_killed`: the sheaves at which an idempotent
  kills the values form a localizing subcategory.
* `SatakeTheory.MainEquivalence.LanglandsDatum.eq_zero_of_isKilledAt`: the statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack Limits Pretriangulated
  CategoryTheory.Triangulated

namespace SatakeTheory.MainEquivalence.LanglandsDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hGd : HopfAlgebra.IsReductive k Hd) (D : LanglandsDatum X P Pd) {p : D.vacuum ⟶ D.vacuum}
  (hp : p ≫ p = p)

include hGd hp

/-- The sheaves at which an idempotent of the vacuum object kills the values form a localizing
subcategory. -/
theorem isLocalizing_killed : ((killedBy p).inverseImage D.e).IsLocalizing.{u} := by
  have : Algebra.Smooth k Hd := hGd.1
  have hY := isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack
  have hD := isCocomplete_halfTwisted D.L
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted D.L) hD
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh D.LS)
    hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_halfTwisted D.L)
    (hD := isStableCategory_qcoh D.LS) hD D.preservesSmallColimits
  let := D.adj.leftAdjointCommShift ℤ
  have := D.adj.commShift_of_rightAdjoint ℤ
  have := D.adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) D.e :=
    D.adj.leftAdjoint_preservesColimits.1
  have := isLocalizing_killedBy
    (factorsFiniteSums_obj D.adj (factorsFiniteSums_structureSheaf hY)) hp
  exact { isClosedUnderCoproducts := fun _ => ⟨fun _ ⟨q⟩ => (killedBy p).prop_of_isColimit
    (isColimitOfPreserves D.e q.isColimit) fun j => q.prop_diag_obj j⟩ }

variable [Algebra.FiniteType k Hd]
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} (hf : IsLocalSystemDictionary D.η f)

include hf

/-- **An idempotent of the vacuum object that kills the values at all local systems over fields** is
zero. -/
theorem eq_zero_of_isKilledAt
    (h : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra → D.IsKilledAt f p A) : p = 0 := by
  have : Algebra.Smooth k Hd := hGd.1
  have := localizingClosure_fieldImages_localSystems hGd D.isClassifyingStack D.unit
    ((killedBy p).inverseImage D.e) (D.isLocalizing_killed hGd hp) (fun N hN => by
      obtain ⟨A, hA, hN⟩ := exists_pointImages_of_fieldImages hf hN
      exact h A hA N hN) 0 ((shiftFunctorZero D.Crystals ℤ).inv.app _)
  simpa using this =≫ (shiftFunctorZero D.Crystals ℤ).hom.app _

end SatakeTheory.MainEquivalence.LanglandsDatum

end
