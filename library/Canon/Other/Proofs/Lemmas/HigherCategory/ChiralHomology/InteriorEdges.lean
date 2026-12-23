import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoicesHypotheses
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ClosedEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ExtensionPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorComparison

/-!
# Restricted extensions invert inclusions of boxes with the same index

A section over discs and families which sends maps of tuples inducing weak equivalences of spaces
of discs to equivalences, restricted to the manifold of a bordism, sends the inclusions of
interior boxes into cut boxes with the same index to equivalences.

## Main results

* `Canon.OpenTuple.isWeakEquivalence_postcompMap`
* `Canon.Bordism.CutBoxes.isEquivalenceEdge_restrictSection_pieces`
-/

open CategoryTheory Opposite Set Simplicial

universe u

namespace Canon

variable {n N : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}

namespace OpenTuple

variable {U V : OpenTuple M.carrier}

/-- The member of the union of disjoint open subsets is the union of their members. -/
theorem isUnion_familyTuple (h : Pairwise fun i j ↦ Disjoint (U.member i) (U.member j)) :
    U.familyTuple.IsUnion (M.openMember U.union) where
  isOpenPart i := M.openMember_isOpenPart (le_iSup U.member i)
  disjoint _ _ hij := FramedSubmanifold.disjoint_openMember (h hij)
  exists_mem p hp := by
    obtain ⟨v, ⟨w, hw, rfl⟩, e⟩ := hp
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hw
    exact ⟨i, w.1, ⟨w, hi, rfl⟩, e⟩

/-- An inclusion of tuples of disjoint open subsets with an invertible map of indices is a weak
equivalence on spaces of discs when the discs landing in the union of the first include by one
into those landing in that of the second. -/
theorem isWeakEquivalence_postcompMap (φ : U ⟶ V) [IsIso φ.1]
    (hU : Pairwise fun i j ↦ Disjoint (U.member i) (U.member j))
    (hV : Pairwise fun i j ↦ Disjoint (V.member i) (V.member j)) (hle : U.union ≤ V.union)
    (hw : ∀ k, IsWeakEquivalence (Subfunctor.homOfLe (FramedEmbeddingFamily.landing_mono (M := M)
      (k := k) (show (U.union : Set M.carrier) ⊆ V.union from hle)))) (X : SegalGamma) :
    IsWeakEquivalence (DiscsAndFamilies.postcompMap ((toFamilyTuple M).map φ) X) := by
  have : IsIso (familyTupleMap φ).map := inferInstanceAs (IsIso φ.1)
  refine (isUnion_familyTuple hU).isWeakEquivalence_postcompMap (isUnion_familyTuple hV)
    (familyTupleMap φ) (M.openMember_isOpenPart hle) (fun k ↦ ?_) X
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (FramedSubmanifold.discSpaceIsoLanding k M V.union).hom)).1 ?_
  exact Eq.mp (congrArg IsWeakEquivalence
      (FramedSubmanifold.discSpaceIsoLanding_naturality (M := M) (k := k) hle))
    ((@IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_hom _)).comp (hw k))

end OpenTuple

namespace Bordism.CutBoxes

variable {k : MultiSimplex n} {b : ((PBordFr n).obj (SegalGamma.mk 1, op k)) _⦋0⦌}
  {S : SymmetricMonoidalQuasicategory.{u}}

/-- A section over discs and families which sends maps of tuples with invertible maps of indices
inducing weak equivalences of spaces of discs to equivalences, restricted to the manifold of a
bordism, sends the inclusions of interior boxes into cut boxes with the same index to
equivalences. -/
theorem isEquivalenceEdge_restrictSection_pieces
    (Φ : NerveSection (DiscsAndFamilies.toGamma n).toNerve S.diagram)
    (hΦ : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T'), IsIso φ.map →
      (∀ Z, IsWeakEquivalence (DiscsAndFamilies.postcompMap φ Z)) →
        PieceValues.InvertsTupleMap Φ φ)
    {X Y : CutBoxes k b.family.intervals} (f : X ⟶ Y) (hf : sameIndex f) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (((DiscsAndOpens.restrictSection Φ
          (b.family.isBordismFamily_total.thickenedManifold b.str)).pullback
        (nerveMap (pieces (b.family.isBordismFamily_total.thickenedManifold b.str) k
            b.family.intervals) ≫
          (DiscsAndOpens.ofOpens
            (b.family.isBordismFamily_total.thickenedManifold b.str)).ofNerve)).app
          (m := op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  let M := b.family.isBordismFamily_total.thickenedManifold b.str
  obtain ⟨hX, hiso⟩ := hf
  have : IsIso ((pieces M k b.family.intervals).map f).1 :=
    inferInstanceAs (IsIso ((SegalGamma.ofSimplices n).map f.1.op))
  have hd : ∀ Z : CutBoxes k b.family.intervals, Pairwise fun β γ ↦
      Disjoint (((pieces M k b.family.intervals).obj Z).member β)
        (((pieces M k b.family.intervals).obj Z).member γ) := fun Z _ _ h ↦
    TopologicalSpace.Opens.coe_disjoint.1 ((Z.disjoint_box h).preimage _)
  let e : ComposableArrows (FamilyTuple n) 1 :=
    ComposableArrows.mk₁ ((OpenTuple.toFamilyTuple M).map ((pieces M k b.family.intervals).map f))
  have he : (nerveMap (OpenTuple.toFamilyTuple M)).app (op ⦋1⦌)
      ((nerveMap (pieces M k b.family.intervals)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = e :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hpost : ∀ Z, IsWeakEquivalence (DiscsAndFamilies.postcompMap
      ((OpenTuple.toFamilyTuple M).map ((pieces M k b.family.intervals).map f)) Z) :=
    OpenTuple.isWeakEquivalence_postcompMap ((pieces M k b.family.intervals).map f) (hd X) (hd Y)
      (piecesUnion_mono f) fun j ↦ isWeakEquivalence_landing_piecesUnion hX f j
  have h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.app (m := op ⦋1⦌)
      ((DiscsAndFamilies.ofFamilies n).ofNerve.app (op ⦋1⦌) (e : (nerve (FamilyTuple n)) _⦋1⦌)))) :=
    hΦ _ (inferInstanceAs (IsIso ((pieces M k b.family.intervals).map f).1)) hpost
  rw [← he] at h
  exact (congrArg (fun z ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' z))
    (DiscsAndOpens.restrictSection_app_ofOpens Φ _)).mpr h

end Bordism.CutBoxes

end Canon
