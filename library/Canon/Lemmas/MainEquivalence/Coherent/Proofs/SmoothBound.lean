import Canon.Lemmas.DerivedGeometry.VectRigid.Proofs.CompactSmall
import Canon.Lemmas.MainEquivalence.Coherent.SmoothMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ClosedSheaf
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects

/-!
# Maps of compact sheaves on a smooth affine scheme into low degrees

On a smooth affine scheme the maps out of compact sheaves of cohomological degrees at least zero to
sheaves of low degrees are zero, with one bound for all of them.

See more: Stacks project, tag 065W.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_hom_eq_zero_of_isStronglyInitial`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory.CoarseFunctor Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Maps out of compact sheaves of degrees at least zero** on a smooth affine scheme to sheaves
of low degrees are zero, with one bound for all of them. -/
theorem exists_forall_hom_eq_zero_of_isStronglyInitial {S : Prestack k} (z : DiscretePoint S.proj)
    (hz : IsStronglyInitial z.pt) [Algebra.Smooth k z.R]
    {T : TStructure (StableHomotopy (isStableCategory_qcoh S))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves S) : ∃ d : ℤ,
    ∀ K Q : StableHomotopy (isStableCategory_qcoh S), factorsFiniteSums.{u} _ K →
      T.ge 0 K → ∀ m < -d, T.le m Q → ∀ φ : K ⟶ Q, φ = 0 := by
  have hC := isStableCategory_qcoh S
  have := hC.quasicategory
  obtain ⟨y, e, he, hy, hd⟩ := exists_chart_of_discretePoint hz
  have : IsIso (pointMap (animatedAlgebras.piZero k) S.proj e) :=
    isIso_homEquiv_of_isInvertibleEdge (he.map _)
  have hsm : Algebra.Smooth k y.algebra.1.zeroHomology :=
    Algebra.Smooth.of_equiv ((CommAlgCat.algEquivOfIso (z.ringIso.symm ≪≫
      asIso (pointMap (animatedAlgebras.piZero k) S.proj e))).trans (dgPoints.piZeroEquiv y.1).symm)
  have := Algebra.FiniteType.isNoetherianRing k y.algebra.1.zeroHomology
  have hf := DGModule.hasFiniteHomology_self_of_discrete hd
  obtain ⟨B⟩ := FreeGenerators.nonempty_of_isSemifree y.algebra.2
  have hR : (dgPoints.algebra S).app _ y.1 = algebraVertex y.algebra :=
    (algebraVertex_algebraOf _).symm
  obtain ⟨N, hN⟩ := exists_forall_homHomology_eq_zero_of_smooth
    (fun e he a ha => B.eq_zero_of_neg he ha) hf hd hsm
  have hE := isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hR hy
  refine ⟨N, fun K Q hK hK₀ m hm hQ φ => ?_⟩
  obtain ⟨P, hP⟩ := exists_eq_moduleObject ((pointValue hR).app _ K.as.as)
  obtain ⟨W, hW⟩ := exists_eq_moduleObject ((pointValue hR).app _ Q.as.as)
  have hv {F : (QCoh S : SSet.{u + 1}) _⦋0⦌} {M : SemifreeModule y.algebra.1.obj}
      (hM : (pointValue hR).app _ F = moduleObject y.algebra M) {n : ℤ}
      (h : ∀ a, ((valueTuple S F y.1).obj a).toDGModule.HomologyVanishes n) :
      M.toDGModule.HomologyVanishes n := by
    rw [valueTuple_eq_pointValue hR F, hM, moduleOf_moduleObject] at h
    exact h ⟨0, Nat.one_pos⟩
  have hPc : P.toDGModule.IsCoherent := by
    have h := (hE.isCardinalCompact_iff _ K.as.as).2
      ((StableHomotopy.isCardinalCompact_iff (hC := hC) (isCocomplete_qcoh S) K.as.as).2 hK)
    rw [hP] at h
    exact (SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect
      ⟨⟨0, 0, fun n hn => hd n (by lia)⟩, hf⟩ (isSmall_of_isCardinalCompact (fun A hA p =>
        moduleCategory_exists_isColimitCocone y.algebra A hA p) h).isRetractOfFinite.isPerfect).1
  have hP₀ : ∀ q, 0 < q → P.toDGModule.HomologyVanishes q := fun q hq => by
    have : T.IsLE ((unitObject S)⟦q⟧) (-q) := ⟨T.le_shift 0 q (-q) (by lia) _
      ((hT (unitObject S)).2 fun y a _ hn => homologyVanishes_structureSheaf_of_neg S y hn a)⟩
    have : T.IsGE K 0 := ⟨hK₀⟩
    have h (f : (unitObject S)⟦q⟧ ⟶ K) : f = 0 :=
      T.zero_of_isLE_of_isGE f (-q) 0 (by lia) ‹_› ‹_›
    exact hv hP ((subsingleton_hom_iff_homologyVanishes hy (isShift_unitObject q)).1
      ⟨fun f g => (h f).trans (h g).symm⟩)
  have hW₀ : ∀ q ≤ N, W.toDGModule.HomologyVanishes q := fun q hq => by
    let := suspensionHasShift hC
    have h := (hT (Q⟦m⟧)).1 (T.le_shift m m 0 (by lia) _ hQ) y.1
    exact hv hW (add_sub_cancel_right q m ▸ (homologyVanishes_valueTuple_shift_iff
      (suspensionShiftIso hC) Q y.1 m (q + m)).1 fun a => h a _ (by lia))
  have : (hoFunctor.map (pointValue hR)).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map hE
  have h : Subsingleton (hoObj (moduleObject y.algebra P) ⟶ hoObj (moduleObject y.algebra W)) :=
    ⟨fun f g => by
      obtain ⟨f, rfl⟩ := hoClass_bijective.2 f
      obtain ⟨g, rfl⟩ := hoClass_bijective.2 g
      rw [hN P hPc hP₀ _ hW₀ f, hN P hPc hP₀ _ hW₀ g]⟩
  rw [← hP, ← hW] at h
  have : Subsingleton (K ⟶ Q) := ((Functor.FullyFaithful.ofFullyFaithful
    (hoFunctor.map (pointValue hR)).toFunctor).homEquiv (X := K) (Y := Q)).subsingleton_congr.2 h
  exact Subsingleton.elim φ 0

end SatakeTheory.MainEquivalence

end
