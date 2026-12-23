import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.CurveClasses.LiftedBundles
import Canon.Lemmas.MainEquivalence.Isogeny.LiftedConnections
import Canon.MainEquivalence.LocalSystemType

/-!
# Local systems lift along an isogeny by their type

An isogeny between the dual groups gives a map of finite index between their degrees. A local system
with a degree in its image lifts along the isogeny.

## Main results

* `SatakeTheory.MainEquivalence.HasType.exists_reduction`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.Scheme.diagonalNeighbourhood
open LanglandsSpectral
open _root_.MainEquivalence (IsIsogeny)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)]
  {Λ Λ₂ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {φ : Hd →ₐc[k] Hd₂} {g : Λ₂ →+ Λ} {J : Type u}
  {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)} {b : C.P.Base}

/-- **Local systems lift along an isogeny by their type.** -/
theorem HasType.exists_reduction (hGd : IsReductive k Hd) (hGd₂ : IsReductive k Hd₂)
    (hφ : IsIsogeny Pd₂ Pd φ g.toIntLinearMap.dualMap.toAddMonoidHom)
    (hC : IsCellDatumOf Pd.toBorelTorus C b)
    {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} {w : Λ₂}
    (h : HasType b A (g w)) :
    ∃ a : Reduction φ X, IsClosedPoint a.bundle ∧ Nonempty (A ⟶ a.bundle) := by
  obtain ⟨T, m, hT⟩ := h
  have := hφ.finite_quotient
  obtain ⟨T', ⟨t⟩⟩ := IsDegree.exists_torsorMapAlong (hφ.bijective_map hGd₂ hGd)
    (fun a ↦ (hφ.torus_apply a).trans (by rw [hC.torus_eq])) hφ.injective
    (d := (Module.Dual.eval ℤ Λ₂ w).toAddMonoidHom) hT
  obtain ⟨e, he⟩ := m.torsor.exists_commutes (firstOver X ◁ (algSpec _).map m.map.op)
    (whisker_exchange (firstSnd X) _) (whisker_exchange (firstFst X) _) A.connection.iso
  let c : T.ConnectionAlongFst :=
    ⟨e, he.isIdOnSection (whisker_exchange (firstDiag X) _).symm _ _ _ _ A.connection.iso_diag⟩
  obtain ⟨c', hc⟩ := exists_isCompatible hGd₂ hGd hφ t c
  exact ⟨⟨⟨⟨.of k k, T⟩, c⟩, T', c', t, hc⟩, Function.bijective_id, ⟨⟨m, he⟩⟩⟩

end SatakeTheory.MainEquivalence

end
