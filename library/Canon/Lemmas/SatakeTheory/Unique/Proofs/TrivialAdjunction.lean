import Canon.Lemmas.InfinityCat.KeepsHomUniversal
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TupleSheaves
import Canon.Lemmas.SatakeTheory.Unique.Cobar.UniversalAdjunction
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TrivialRestriction

/-!
# Induction from the trivial bundles

Restriction of representations along a section over the tuples has a right adjoint over the
operators if it has one on every fibre.  The adjunction is the identity of the sheaves on tuples
over base colours, and exact on the fibres.

## Main results

* `SatakeTheory.exists_isHomUniversal_comp`: universal arrows along an equivalence.
* `SatakeTheory.exists_familyAdjunction`: the adjunction.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory
  LanglandsSpectral SSet Opposite Limits Simplicial InfinityCat.vertArrows
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- Universal arrows along an equivalence followed by a functor. -/
theorem exists_isHomUniversal_comp {C D E : SSet.{u}} [Quasicategory E] {f : C ⟶ D}
    (hf : IsEquivalence f) {g : D ⟶ E} {e : E _⦋0⦌}
    (hg : ∃ (d : D _⦋0⦌) (β : Edge (g.app _ d) e), IsHomUniversal g β) :
    ∃ (c : C _⦋0⦌) (α : Edge ((f ≫ g).app _ c) e), IsHomUniversal (f ≫ g) α := by
  have := hf.1
  have := hf.2.1
  obtain ⟨d, β, hβ⟩ := hg
  let Φ := mapHomotopyCategory ((truncation 2).map f)
  have : Φ.IsEquivalence := isEquivalence_hoFunctor_map hf
  obtain ⟨c, hc⟩ := HomotopyCategory.mk_surjective (Φ.objPreimage (HomotopyCategory.mk d))
  let i := eqToIso (congrArg Φ.obj hc) ≪≫ Φ.objObjPreimageIso (HomotopyCategory.mk d)
  obtain ⟨h, hh⟩ := TwoCells.exists_homMk_eq i.hom
  obtain ⟨α, hα⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (h.map g).toTruncated ≫ HomotopyCategory.homMk β.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (h.map g) β α).2 hα.symm
  exact ⟨c, α.ofEq rfl rfl, (isHomUniversal_comp_iff h β hβ _ (s.ofEq rfl rfl rfl)).2
    ((isHomUniversal_iff_isIso h).2 (hh ▸ i.isIso_hom))⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W)

/-- **Induction from a section over the tuples.**  The right adjoint is the source of a section of
final arrows, and exact on the fibres. -/
theorem exists_familyAdjunction
    (hfin : ∀ v (y : (fibre (tupleFamily.proj X) v : SSet.{u + 1}) _⦋0⦌),
      ∃ (x : (fibre (representationFamily.proj X W) v : SSet.{u + 1}) _⦋0⦌)
        (c : Edge ((fibreMap (restrictToTuples s) (restrictToTuples_proj s) v).app _ x) y),
          IsHomUniversal (fibreMap (restrictToTuples s) (restrictToTuples_proj s) v) c) :
    ∃ (adj : FamilyAdjunction (representationPullback X W) (tupleSheaves X).ι
        (representationFamily.proj X W) (tupleFamily.proj X))
      (σ : tupleFamily X ⟶ vertArrows (tupleFamily.proj X) (restrictToTuples s) (𝟙 _)),
      adj.left = restrictToTuples s ∧ σ ≫ π₁ _ _ _ = 𝟙 _ ∧ σ ≫ π₀ _ _ _ = adj.right ∧
        (∀ y, IsFinalOver (π₁ _ _ _) (σ.app _ y)) ∧
          ∀ v, SSet.IsRightExact (fibreMap adj.right adj.right_comp v) := by
  have hR := isCoCartesianFibration_representationFamily X W
  have hT := isCoCartesianFibration_tupleFamily X
  have := hR.1
  have := hT.1
  obtain ⟨hh, hc, hs⟩ := preservesValuesAndColimits_restrictToTuples s
  refine FamilyAdjunction.exists_of_isHomUniversal (restrictToTuples_proj s) hR hT
    (fun v => @isStableCategory_tupleFibre _ _ _ _ _ _ _ _ _ v hR.1) (fun e he => ?_) (fun v => ?_)
    (representationPullback_restrictToTuples s)
    (fun v => @isStableCategory_tupleFibre _ _ _ _ _ _ _ _ _ v hT.1) hfin fun v x ⟨b, hb⟩ => ?_
  · rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hT]
    rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR] at he
    exact hc e he
  · have := quasicategory_fibre (representationFamily.proj X W) v
    have := quasicategory_fibre (tupleFamily.proj X) v
    exact (isRightExact_iff_isColimitCocone _).2 fun K _ h x hh =>
      (preservesSmallColimits_iff _).1 (hs v) K (fun _ => inferInstance) h x hh
  · have := quasicategory_fibre (representationFamily.proj X W) v
    have := quasicategory_fibre (tupleFamily.proj X) v
    obtain rfl : b.1.1 = v := (congrArg (fun y => (representationFamily.proj X W).app _ y) hb).trans
      ((vertex_mem_fibre_iff _ v x.1).1 x.2)
    have := isIso_fibreMap_restrictToTuples s b.1.1 fun a =>
      colour_isHecke_eq_false_of_simplex X b 0 a
    have : (mapHomotopyCategory ((truncation 2).map (fibreMap (restrictToTuples s)
        (restrictToTuples_proj s) b.1.1))).IsEquivalence :=
      isEquivalence_hoFunctor_map (InfinityCat.isEquivalence_of_isIso _)
    exact (isHomUniversal_iff_isIso _).2 ((HomotopyCategory.homMk_id _).symm ▸ inferInstance)

end SatakeTheory

end
