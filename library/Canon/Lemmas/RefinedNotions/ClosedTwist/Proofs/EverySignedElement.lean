/-
The contact class over the integers by open books, in every three-manifold.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.IntegralLaws
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.IntegralValues
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.StabilisedBooks

/-!
# The contact class over the integers and open books

The contact class over the integers, up to sign, is defined by the generator of a contact diagram.
It is also the image of a homogeneous class of a fibred manifold under the surgery on the binding of
an open book: in every three-manifold this is so for every open book with one binding, once it is
changed near its binding so that its pages have large genus.  On a manifold with finite first
homology it is so for all open books with one binding and pages of large genus, see
`RefinedNotions.OpenBookClass.exists_genus_forall_isOpenBookClass_iff`.

## Main result

* `RefinedNotions.exists_genus_forall_isSignedContactElement_iff`: every open book, changed near its
  binding.
-/

open Set HeegaardFloer FloerAnalysis StatementNotions Manifold3
open FarFloer.ContactIndependence FurtherProofs.ContactClass RefinedNotions.OpenBookClass
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions

variable {X : BasedThreeManifold} {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The contact class over the integers as the class of an open book.** Let `(K, ρ)` be a
supporting open book with one binding.  It can be changed in a compact part of a tube of `K` so that
its pages have any large genus.  For all such changes in a given compact part the class of the new
open book is that of every contact diagram, from some genus on, for all surgeries on the binding and
all systems of orientations in the canonical class; and every contact diagram has such a system. -/
theorem exists_genus_forall_isSignedContactElement_iff {K : Knot.Link (𝓡 3) X.carrier 1}
    {ρ : X.carrier → ℂ} (hK : IsSupportingOpenBook X.orientation α K ρ)
    (hw : X.basepoint ∉ range (K 0)) {T : Knot.Tube K} (hT : T.PreservesOrientation X.orientation)
    (hρ : IsPageFramed K ρ T) :
    (∃ (B : Set X.carrier) (g₀ : ℕ), IsCompact B ∧ B ⊆ T.openTube ∧ ∀ g, g₀ ≤ g →
      ∃ K' ρ', IsChangedBook X α ρ B g K' ρ' ∧ Nonempty (BindingSurgery X K' ρ')) ∧
    (∀ {s : X.SpinClass} (D : ContactDiagram X α s),
      ∃ o, SignedFloerLimit.IsInCanonicalClass D.vertex o) ∧
    ∀ {B : Set X.carrier}, IsCompact B → B ⊆ T.openTube → ∃ g₀ : ℕ, ∀ {g : ℕ}
      {K' : Knot.Link (𝓡 3) X.carrier 1} {ρ' : X.carrier → ℂ}, g₀ ≤ g →
        IsChangedBook X α ρ B g K' ρ' → ∀ (S : BindingSurgery X K' ρ') {s : X.SpinClass}
          (D : ContactDiagram X α s) {o : D.vertex.diagram.Orientations},
          SignedFloerLimit.IsInCanonicalClass D.vertex o → ∀ c,
            IsOpenBookClass α S c ↔ IsSignedContactElement D o c := by
  refine ⟨exists_isChangedBook hK hw (Knot.Tube.isOpen_openTube T)
    ((iUnion_range_knot K).symm.trans_subset (carrier_subset_openTube T)),
    fun D => SignedFloerLimit.exists_isInCanonicalClass D.vertex, fun {B} hB hBT => ?_⟩
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨g₀, H⟩ := isCompatible_integralContacts.exists_genus_forall_hasValue
    (fun X hX => exists_genus_forall_hasValue_integralContacts hX) hK.2.1 hT hρ hB hBT
  exact ⟨max g₀ 2, fun hg h S _ D _ ho => isOpenBookClass_iff_of_hasValue h.isSupportingOpenBook
    ⟨_, le_of_max_le_right hg, isOfType_fibration h.isSupportingOpenBook.2.1 h.isOfType S⟩
    (H (le_of_max_le_left hg) h S) D (isContact_of_isInCanonicalClass ho)⟩

end RefinedNotions

end
