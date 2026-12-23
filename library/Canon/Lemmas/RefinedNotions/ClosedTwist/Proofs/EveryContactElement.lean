/-
The contact class modulo two by open books, in every three-manifold.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.HatLaws
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.HatValues
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.StabilisedBooks

/-!
# The contact element and open books

The contact element is defined by the generator of a contact diagram.  It is also the image of the
homogeneous generator of a fibred manifold under the surgery on the binding of an open book: in
every three-manifold this is so for every open book with one binding, once it is changed near its
binding so that its pages have large genus.  On a manifold with finite first homology it is so for
all open books with one binding and pages of large genus, see
`RefinedNotions.OpenBookClass.exists_genus_forall_isCobordismClass_iff`.

## Main result

* `RefinedNotions.exists_genus_forall_isContactElement_iff`: every open book, changed near its binding.
-/

open Set HeegaardFloer FloerAnalysis StatementNotions Manifold3 FurtherProofs.ContactClass
open RefinedNotions.OpenBookClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold Polynomial

noncomputable section

namespace RefinedNotions

variable {X : BasedThreeManifold} {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

open scoped Classical in
/-- **The contact element as the image of the fibred class.** Let `(K, ρ)` be a supporting open book
with one binding.  It can be changed in a compact part of a tube of `K` so that its pages have any
large genus.  For all such changes in a given compact part the class of the new open book is the
contact element, from some genus on, for all surgeries on the binding and all triples of the
two-handle; and triples exist. -/
theorem exists_genus_forall_isContactElement_iff {K : Knot.Link (𝓡 3) X.carrier 1}
    {ρ : X.carrier → ℂ} (hK : IsSupportingOpenBook X.orientation α K ρ)
    (hw : X.basepoint ∉ range (K 0)) {T : Knot.Tube K} (hT : T.PreservesOrientation X.orientation)
    (hρ : IsPageFramed K ρ T) :
    (∃ (B : Set X.carrier) (g₀ : ℕ), IsCompact B ∧ B ⊆ T.openTube ∧ ∀ g, g₀ ≤ g →
      ∃ K' ρ', IsChangedBook X α ρ B g K' ρ' ∧ Nonempty (BindingSurgery X K' ρ')) ∧
    ∀ {B : Set X.carrier}, IsCompact B → B ⊆ T.openTube → ∃ g₀ : ℕ, ∀ {g : ℕ}
      {K' : Knot.Link (𝓡 3) X.carrier 1} {ρ' : X.carrier → ℂ}, g₀ ≤ g →
      IsChangedBook X α ρ B g K' ρ' → ∀ (S : BindingSurgery X K' ρ') {s : (reversed X).SpinClass},
        IsContactSpinClass X.orientation α s →
        (∃ (n₀ : FloerVertex (reversed S.result) .hat S.canonicalClass)
          (n : FloerVertex (reversed X) .hat s), Nonempty
            (TurnedTwoHandleTriple S.isTwoHandle n₀.diagram n₀.path n.diagram n.path)) ∧
        ∀ (n : FloerVertex (reversed X) .hat s) {D₀ : AnalyticDiagram (-S.result.orientation)}
          {J₀ : D₀.StructurePath}, J₀ ∈ GenericPaths D₀ →
          ∀ (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ n.diagram n.path)
            (or₀ : D₀.Orientations) (e : n.diagram.homology n.path .hat univ),
            IsCobordismClass α σ or₀ e ↔ ∃ (h : n.floerGroup)
              (ι : n.floerGroup →ₗ[(ZMod 2)[X]] n.diagram.homology n.path .hat univ),
              InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
                (Prod.map (fun x => ⟨x.1, trivial⟩) id)) ι ∧ ι h = e ∧
              IsContactElement X α (DirectSum.of _ s (FloerLimit.of n h)) := by
  refine ⟨exists_isChangedBook hK hw (Knot.Tube.isOpen_openTube T)
    ((iUnion_range_knot K).symm.trans_subset (carrier_subset_openTube T)), fun {B} hB hBT => ?_⟩
  obtain ⟨g₀, H⟩ := isCompatible_hatContacts.exists_genus_forall_hasValue
    (fun X hX => exists_genus_forall_hasValue_hatContacts hX) hK.2.1 hT hρ hB hBT
  exact ⟨max g₀ 2, fun {g K' ρ'} hg h S s hs => ⟨exists_turnedTwoHandleTriple S _ s,
    fun n _ _ hJ₀ σ or₀ e => isCobordismClass_iff_of_hasValue h.isSupportingOpenBook
      ⟨_, le_of_max_le_right hg, isOfType_fibration h.isSupportingOpenBook.2.1 h.isOfType S⟩
      (H (le_of_max_le_left hg) h S) hs n hJ₀ σ or₀ e⟩⟩

end RefinedNotions

end


