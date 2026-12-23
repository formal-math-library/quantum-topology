import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.PointSheaf
import Canon.Lemmas.MainEquivalence.Separated.Proofs.PointFunctions

/-!
# Values at local systems at which the left adjoint is fully faithful

The maps from the structure sheaf to the sheaf of a local system over the ground field form a line,
and there are none to its shifts.  So this holds for the values if the left adjoint of the Langlands
functor is fully faithful at this local system.

## Main result

* `SatakeTheory.MainEquivalence.finrank_value_of_hasUnitAt`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}

/-- **The values at a local system** over the ground field form a line in degree zero, if the left
adjoint is fully faithful at this local system. -/
theorem finrank_value_of_hasUnitAt (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (D : LanglandsDatum X P Pd)
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj} {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    (hA : IsClosedPoint A) {N : D.Sheaves} (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N)
    (h : HasUnitAt D.e f A) :
    Module.finrank k (D.Value N 0) = 1 ∧ ∀ i ≠ 0, ∀ a : D.Value N i, a = 0 := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  have : Algebra.Smooth k Hd := hGd.1
  have hY := isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  let := D.adj.leftAdjointCommShift ℤ
  have := D.additive
  obtain ⟨G, adj, ⟨i⟩⟩ := id hN
  have hb := h _ ⟨G, adj, _, ⟨i⟩⟩
  have h₀ := D.e.map_bijective_of_iso (Iso.refl D.unit) ((shiftFunctorZero _ ℤ).app N) (hb 0)
  refine ⟨?_, fun n hn a => ?_⟩
  · obtain ⟨ψ⟩ := exists_algEquiv_end (localSystemPoint f A)
    have : Nontrivial (localSystemPoint f A).R := hA.1.nontrivial
    have := ψ.injective.nontrivial
    have := Function.Injective.nontrivial (f := fun g : End (CoarseFunctor.unitObject _) =>
      adj.homEquiv _ _ (eqToHom (hoPull_obj_unitObject _) ≫ g) ≫ i.inv) fun g g' h =>
        (cancel_epi _).1 ((adj.homEquiv _ _).injective ((cancel_mono i.inv).1 h))
    obtain ⟨v, hv⟩ := exists_ne (0 : D.unit ⟶ N)
    have hv' : LanglandsDatum.ofSection v ≠ 0 := fun hv' => hv (h₀.1
      (((cancel_mono _).1 (hv'.trans zero_comp.symm)).trans (D.e.map_zero _ _).symm))
    refine (finrank_eq_one_iff_of_nonzero' _ hv').2 fun w => ?_
    obtain ⟨w', hw'⟩ := h₀.2 (w ≫ (shiftFunctorZero D.Crystals ℤ).hom.app _)
    obtain ⟨c, hc⟩ := exists_smul_ofSection hG hGd D hA hN hv' w'
    exact ⟨c, hc.symm.trans (by rw [LanglandsDatum.ofSection, hw', Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id])⟩
  · obtain ⟨g, hg⟩ := (hb n).2 (a ≫ (D.e.commShiftIso n).inv.app N)
    obtain rfl := hs.eq_zero_of_isPointSheaf (j := ⟨A, trivial⟩) hY hN hn g
    exact (cancel_mono ((D.e.commShiftIso n).inv.app N)).1
      (hg.symm.trans ((D.e.map_zero _ _).trans zero_comp.symm))

end SatakeTheory.MainEquivalence

end
