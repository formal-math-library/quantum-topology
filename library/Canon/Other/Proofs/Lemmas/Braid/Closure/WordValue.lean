import Canon.Other.Proofs.Braid.GarsideElement
import Canon.Other.Proofs.Lemmas.Braid.Closure.WordSide
import Canon.Other.Proofs.Lemmas.Braid.Closure.Writhe
import Canon.Other.Proofs.Lemmas.Braid.Garside.Classical
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.ClosureUnique
import Canon.Other.Proofs.Lemmas.Braid.Traced.ClosureValue
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureValue
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureWord
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Moves
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlicedValue
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem
import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordWrithe

/-!
# A sliced diagram of a closed braid as the closed word

A closed sliced diagram of a framed link that is also the closure of a braid word is, as a plain
diagram, the word on upward strands closed up on the right, with the same writhe: the half twist
carries the word to the one in the mirrored places, which closes to the same link.

## Main result

* `Canon.BraidWord.plainIsotopic_rightClosure_of_representsFramed`
-/

namespace Canon.BraidWord

open SlicedTangle

variable {m : ℕ}

open BraidGroup

/-- Mirrored places twice are the places. -/
@[simp]
theorem map_mirrorLetter_map (w : BraidWord (m + 1)) :
    (w.map mirrorLetter).map mirrorLetter = w := by
  rw [List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id w)
  exact Prod.ext (Fin.rev_rev _) rfl

/-- The word in the mirrored places spells the conjugate by the half twist. -/
theorem ofWord_map_mirrorLetter (w : BraidWord (m + 1)) :
    ofWord (w.map mirrorLetter : BraidWord (m + 1)) =
      halfTwist (m + 1) * ofWord w * (halfTwist (m + 1))⁻¹ := by
  have hσ : ∀ (n : ℕ) (i : Fin (n - 1)), halfTwist n * σ i * (halfTwist n)⁻¹ = σ i.rev := by
    intro n i
    have h := congrArg PositiveBraidMonoid.toBraidGroup
      (PositiveBraidMonoid.twist_mul_gen (n := n) (i := (i : ℕ)) i.isLt le_rfl)
    rw [map_mul, map_mul, PositiveBraidMonoid.toBraidGroup_twist_eq,
      PositiveBraidMonoid.gen_of_lt i.isLt,
      PositiveBraidMonoid.gen_of_lt (by omega : n - 1 - 1 - (i : ℕ) < n - 1),
      PositiveBraidMonoid.toBraidGroup_σ, PositiveBraidMonoid.toBraidGroup_σ] at h
    rw [mul_inv_eq_iff_eq_mul, h]
    congr 2
    ext
    rw [Fin.val_rev]
    dsimp only
    omega
  induction w with
  | nil =>
    show ofWord ([] : BraidWord (m + 1)) = _ * ofWord ([] : BraidWord (m + 1)) * _
    simp [ofWord]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    rw [List.map_cons, ofWord_cons, ofWord_cons, ih]
    have h := hσ (m + 1) i
    cases b <;> simp [mirrorLetter, ← h, mul_assoc]

/-- A word and the word in the mirrored places close to the same link. -/
theorem represents_map_mirrorLetter {w : BraidWord (m + 1)} {L : Link}
    (h : w.closureDiagram.Represents L) :
    BraidWord.closureDiagram (n := m + 1) (w.map mirrorLetter) |>.Represents L :=
  ⟨_, (IsClosure.isIsotopic_closedLink ⟨w, rfl, h⟩).trans
    (isIsotopic_closedLink_conj (halfTwist (m + 1))⁻¹
      (by rw [inv_inv, ofWord_map_mirrorLetter])), isProjectionOf_closedLink _⟩

/-- A sliced diagram and a closed word of one framed link. -/
theorem plainIsotopic_rightClosure_of_representsFramed {v : BraidWord (m + 1)}
    {F : SpatialFramedLink} (hv : v.closureDiagram.RepresentsFramed F)
    {d : SlicedTangle Unit (NoCoupon Unit) [] []} (hd : d.linkDiagram.RepresentsFramed F) :
    PlainIsotopic [] [] d.slices (rightClosure (List.replicate (m + 1) ((), true))
        (wordSlices (fun _ => ()) v)) ∧
      wordWrithe d.slices = wordWrithe (wordSlices (fun _ : Fin (m + 1) => ()) v) := by
  constructor
  · set w : BraidWord (m + 1) := v.map mirrorLetter with hw_def
    have hw := represents_map_mirrorLetter hv.represents
    obtain ⟨x, hx, i⟩ := d.exists_hasValue_linkDiagram
    obtain ⟨x₁, hx₁, i₁⟩ := w.exists_value_cutState
    obtain ⟨x₂, hx₂, i₂⟩ := w.hasValue_of_cutState hx₁
    have hR := hd.represents.reidemeisterEquiv hw F.isIsotopic_refl.toLink
    obtain ⟨L, -, hL⟩ := id hd.represents
    obtain ⟨L', -, hL'⟩ := id hw
    have hxx := LinkDiagram.HasValue.of_reidemeisterEquiv hL.isPlanar hL'.isPlanar hR hx hx₂
    have hc := plainIsotopic_closureSlices w
    rw [hw_def, map_mirrorLetter_map] at hc
    exact ((i.symm.trans hxx).trans (i₂.symm.trans i₁)).trans hc
  · rw [← writhe_linkDiagram, hd.writhe_eq, ← hv.writhe_eq]
    refine (Finset.sum_congr rfl fun c _ => rfl).trans ((Fin.sum_univ_fun_getElem v fun l =>
      if l.2 then (1 : ℤ) else -1).trans ?_)
    rw [wordWrithe, wordSlices_const, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    simp [Slice.crossingSign, letterSlice, crossingIsPositive]

end Canon.BraidWord
