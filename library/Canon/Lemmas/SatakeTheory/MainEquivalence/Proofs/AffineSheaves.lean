import Canon.Lemmas.CategoryTheory.Triangulated.GenerationByCofibres
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.BundleKernel
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.AffineDetermined
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.UnitGeneration
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints

/-!
# Sheaves on affine schemes

On the spectrum of an algebra the structure sheaf is a compact generator of the triangulated
category of sheaves, and it has maps to its shifts in degree zero alone.

## Main results

* `SatakeTheory.MainEquivalence.factorsFiniteSums_unitObject`
* `SatakeTheory.MainEquivalence.prop_of_unitObject`
* `SatakeTheory.MainEquivalence.subsingleton_unitObject_shift`
* `SatakeTheory.MainEquivalence.isLeftAdjoint_hoPull`
-/

universe u

open CategoryTheory Limits Triangulated Simplicial SSet InfinityCat Opposite DerivedGeometry
  DerivedGeometry.Prestack CompactThick SatakeTheory.CoarseFunctor InfinityFoundations

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {S : Prestack k} {A : CommAlgCat.{u} k}
  {x : S.points _⦋0⦌} (hx : IsStronglyInitial x)
  (hA : S.proj.app _ x =
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))

include hx hA

/-- **The structure sheaf is compact**, and the maps of sheaves form small sets. -/
theorem factorsFiniteSums_unitObject :
    LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh S)) ∧
      factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh S)) (unitObject S) := by
  obtain ⟨c, hc, hR⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx hA
  obtain ⟨e, he, hes⟩ := exists_evaluation_moduleCategory hc hR
  obtain ⟨hq, hp⟩ := exists_isPresentable_moduleCategory (resolvedObj k A)
  have hM := isStableCategory_moduleCategory (resolvedObj k A)
  let : Preadditive (hoFunctor.obj (moduleCategory (resolvedObj k A))) := hoPreadditive hM
  let F := StableHomotopy.map (isStableCategory_qcoh S) hM e
  have : F.IsEquivalence := StableHomotopy.isEquivalence_map he
  have : LocallySmall.{u} (StableHomotopy hM) := locallySmall_hoFunctor hp.2.1
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh S) (isCocomplete_qcoh S)
  have : HasCoproducts.{u} (StableHomotopy hM) := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence F.inv
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  refine ⟨locallySmall_of_faithful F, factorsFiniteSums_of_fullyFaithful (F := F)
    ((factorsFiniteSums.{u} _).prop_of_iso (eqToIso ?_)
      (factorsFiniteSums_shift_unit (resolvedObj k A) 0))⟩
  rw [SemifreeModule.unit_shift_zero]
  exact (congrArg hoObj hes).symm

/-- The structure sheaf detects zero. -/
theorem isZero_of_forall_unitObject {Z : StableHomotopy (isStableCategory_qcoh S)}
    (hZ : ∀ (n : ℤ) (f : (unitObject S)⟦n⟧ ⟶ Z), f = 0) : IsZero Z := by
  obtain ⟨c, hc, hR⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx hA
  have hC := isStableCategory_qcoh S
  let : Preadditive (hoFunctor.obj (QCoh S : SSet.{u + 1})) := hoPreadditive hC
  let : HasShift (hoFunctor.obj (QCoh S : SSet.{u + 1})) ℤ := suspensionHasShift hC
  refine isZero_of_forall_hom_structureSheaf hc hR Z fun n y hy f => ?_
  obtain ⟨i⟩ := (isShift_iff (suspensionShiftIso hC) hC n _ y).1 hy
  exact (cancel_epi i.hom).1 ((hZ n _).trans comp_zero.symm)

/-- **The structure sheaf generates.** -/
theorem prop_of_unitObject (Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh S)))
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    [∀ J : Type u, Q.IsClosedUnderColimitsOfShape (Discrete J)] (hQ : Q (unitObject S)) (M) :
    Q M := by
  obtain ⟨_, ho⟩ := factorsFiniteSums_unitObject hx hA
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh S) (isCocomplete_qcoh S)
  exact prop_of_cofibres.{u} Q (fun J X hX => Q.prop_colimit _ fun j => hX j.as)
    (fun T hT h₁ h₂ => Q.ext_of_isTriangulatedClosed₃ _ hT h₁ h₂)
    (fun n : ULift.{u} ℤ => (unitObject S)⟦n.down⟧)
    (fun n => (factorsFiniteSums.{u} _).le_shift _ _ ho)
    (fun n => Q.le_shift _ _ hQ) (fun n => ⟨⟨n.down - 1⟩,
      ⟨((shiftFunctorAdd' _ (n.down - 1) 1 n.down (by simp)).app _).symm⟩⟩)
    (fun Z hZ => isZero_of_forall_unitObject hx hA fun n => hZ ⟨n⟩) M

/-- **Functions have degree zero.** -/
theorem subsingleton_unitObject_shift {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (unitObject S ⟶ (unitObject S)⟦i⟧) := by
  obtain ⟨c, hc, hR⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx hA
  have hC := isStableCategory_qcoh S
  let : Preadditive (hoFunctor.obj (QCoh S : SSet.{u + 1})) := hoPreadditive hC
  let : HasShift (hoFunctor.obj (QCoh S : SSet.{u + 1})) ℤ := suspensionHasShift hC
  have := subsingleton_homologyModule_resolvedObj A (neg_ne_zero.2 hi)
  have h₀ (Z : hoFunctor.obj (QCoh S : SSet.{u + 1}))
      (j : (hoObj (structureSheaf S : (QCoh S : SSet.{u + 1}) _⦋0⦌) :
        hoFunctor.obj (QCoh S : SSet.{u + 1}))⟦-i⟧ ≅ Z)
      (f : Z ⟶ hoObj (structureSheaf S)) : f = 0 := by
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
    exact eq_zero_of_hom_shift_structureSheaf hc hR (fun z hz =>
      (CommDGAlgCat.toHomologyModule_eq_zero_iff ⟨z, hz⟩).1 (Subsingleton.elim _ _))
        ((isShift_iff (suspensionShiftIso hC) hC _ _ y).2 ⟨j⟩) f
  have h (f : unitObject S ⟶ (unitObject S)⟦i⟧) : f = 0 := by
    refine (shiftFunctor _ (-i)).map_injective ((cancel_mono
      ((shiftFunctorCompIsoId _ i (-i) (add_neg_cancel i)).hom.app (unitObject S))).1 ?_)
    exact (h₀ _ (Iso.refl _) _).trans (h₀ _ (Iso.refl _) _).symm
  exact ⟨fun f g => (h f).trans (h g).symm⟩

/-- **Pullback from an affine has a right adjoint.** -/
theorem isLeftAdjoint_hoPull {S' : Prestack k} (g : S' ⟶ S)
    [LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh S'))] : (hoPull g).IsLeftAdjoint := by
  obtain ⟨_, ho⟩ := factorsFiniteSums_unitObject hx hA
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh S) (isCocomplete_qcoh S)
  have hg := preservesSmallColimits_underlyingPullback_field g
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh S)
    (hD := isStableCategory_qcoh S') hg
  have (J : Type u) := FurtherTheory.StableHomotopy.preservesCoproducts
    (hC := isStableCategory_qcoh S) (hD := isStableCategory_qcoh S') (isCocomplete_qcoh S) hg J
  exact isLeftAdjoint_of_compact_generators.{u} (fun _ : PUnit.{u + 1} => unitObject S)
    (fun _ => ho) fun Z hZ => isZero_of_forall_unitObject hx hA fun n => hZ ⟨⟩ n

end SatakeTheory.MainEquivalence
