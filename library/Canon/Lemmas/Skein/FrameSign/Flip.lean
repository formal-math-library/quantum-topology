/-
The frame sign of a framed link changes when a crossing is smoothed.
-/
import Canon.Lemmas.Skein.FrameSign.ClosingSign
import Canon.Lemmas.Skein.FrameSign.ClosingValue
import Canon.Lemmas.Skein.FrameSign.CutReverseSign
import Canon.Lemmas.Skein.FrameSign.FlipInput
import Canon.Lemmas.Skein.FrameSign.FlipTable

/-!
# The frame sign at a crossing

In a parallelized three-manifold, a framed link has a sign, read off from the closed curves of
frames along the cores of its bands (`Skein.FramedLink.frameSign`).  This file compares the
signs of the three links of a skein triple: the link with a crossing and its two smoothings.

The three links agree outside the box of the crossing, where they consist of bands which miss
the box and of two strips joining the four faces of the box
(`Skein.KauffmanSphere.IsCrossingCutM`); inside the box each of them joins the four faces in
pairs.  A link which closes the cut along a pairing `μ` of the faces is swept out by a system of
pieces, and its sign is the sign of the permutation of the pieces times the signs of the pieces
(`Skein.FrameSign.frameSign_eq_of_closing`).  The signs of the closing strips are given by a
potential `g` on the faces of the box, so the sign of the link is a factor common to all
closings times a sign `Skein.FrameSign.Flip.sigma μ` which depends only on the pairing and on
the faces on which the two strips begin and end.

The potential is the potential of the flat bands of the chart at the centres of the faces
(`Skein.FrameSign.faceValue`); the crossing joins opposite faces and each smoothing joins
neighbouring faces, and the table of the signs `sigma` shows that each smoothing has the sign
opposite to that of the crossing (`Skein.FrameSign.Flip.sigma_eq_neg`).

## Main results

* `Skein.FrameSign.frameSign_eq_of_cut`: the sign of a link which closes a cut along a pairing
  of the faces of the box.
* `Skein.IsSkeinTriple.frameSign_eq`: each of the two smoothings of a crossing of a framed link
  has the frame sign opposite to that of the link.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace FrameSign

open KauffmanSphere Flip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {τ : TangentBundle J M → Fin 3 → ℝ}

/-- A permutation of two points is the identity or the transposition. -/
theorem perm_fin_two (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  revert π
  decide

/-- **The sign of a closing of a cut crossing.**  Let a cut of a crossing be given, with strips
`Λ 0` from the face `dS 0` to the face `dE 0` and `Λ 1` from the face `dS 1` to the face `dE 1`
of the box, and let `g` be a potential on the faces of the box which changes sign under a full
turn and gives the sign of the second strip run backwards.  Let `μ` be a pairing of the faces,
and `L` a framed link such that, for every cut with the same bands and the same strips up to
direction whose strips end on faces paired with faces on which a strip begins, `L` is swept out
by the pieces of the cut closed by two strips whose signs are given by `g`.  Then the frame
sign of `L` is the product of the signs of the bands away from the crossing, of the signs of
the two strips, of the common factor of `g` and of the sign `sigma μ` of the pairing. -/
theorem frameSign_eq_of_cut (hτ : IsParallelization J τ) {φ : E3 → M} {m : ℕ}
    {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M} {len lS lE : Fin 2 → ℝ}
    {dS dE : Fin 2 → Fin 4} (hcut : IsCrossingCutM J φ bZ Λ len lS lE dS dE)
    {g : Fin 4 → ℤ → ℤˣ} (hg : ∀ d k, g d (k + 4) = -g d k)
    (hrev : seg (fun x => bandFrame J τ (fun q : ℝ × ℝ => Λ 1 (len 1 - q.1, -q.2)) (x, 0)) 0
        (len 1) = seg (fun x => bandFrame J τ (Λ 1) (x, 0)) 0 (len 1) *
          (g (dS 1) (dS 1).val * g (dS 1) ((dS 1).val + 2)) *
          (g (dE 1) ((dE 1).val + 2) * g (dE 1) ((dE 1).val + 4)))
    {μ : Fin 4 → Fin 4} (hμ : ∀ d, μ d ≠ d) (hμμ : ∀ d, μ (μ d) = d) {L : FramedLink J M}
    (hclose : ∀ {Λ' : Fin 2 → ℝ × ℝ → M} {lS' lE' : Fin 2 → ℝ} {dS' dE' : Fin 2 → Fin 4},
      IsCrossingCutM J φ bZ Λ' len lS' lE' dS' dE' →
      (⋃ k, Λ' k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) = ⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1) →
      ∀ π : Equiv.Perm (Fin 2), (∀ k, dS' (π k) = μ (dE' k)) →
      ∃ (S : Fin 2 → ℝ × ℝ → M) (Lc : Fin 2 → ℝ),
        IsPieceSystem J (closingPiece bZ Λ' S) (closingLength m len Lc) (closingPerm m π) ∧
        (L : Set M) = ⋃ p, closingPiece bZ Λ' S p ''
          (Icc 0 (closingLength m len Lc p) ×ˢ Icc (-1) 1) ∧
        ∀ k, seg (fun x => bandFrame J τ (S k) (x, 0)) 0 (Lc k) =
          closeVal g (dE' k) (dS' (π k))) :
    L.frameSign J τ = (∏ j, -seg (fun x => bandFrame J τ (bZ j) (x, 0)) 0 1) *
      seg (fun x => bandFrame J τ (Λ 0) (x, 0)) 0 (len 0) *
      seg (fun x => bandFrame J τ (Λ 1) (x, 0)) 0 (len 1) *
      common g (dS 0) (dE 0) (dS 1) (dE 1) * sigma μ (dS 0) (dE 0) (dS 1) (dE 1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rcases hcut.directed_or_reverse hμ hμμ with ⟨π, hπ⟩ | hπ
  · obtain ⟨S, Lc, hsys, hL, hS⟩ := hclose hcut rfl π hπ
    rw [frameSign_eq_of_closing hτ hsys hL, hS 0, hS 1]
    rcases perm_fin_two π with rfl | rfl
    · -- each strip is closed up on itself: two closed curves
      have h0 : μ (dE 0) = dS 0 := (hπ 0).symm
      rw [sigma, if_pos h0, Equiv.Perm.sign_one, one_mul]
      exact closing_two hg (hcut.start_ne_finish 0 0).symm (hcut.start_ne_finish 1 1).symm _ _ _
    · -- the end of each strip is joined to the beginning of the other: one closed curve
      have h0 : μ (dE 0) = dS 1 := by
        have h := hπ 0
        rw [Equiv.swap_apply_left] at h
        exact h.symm
      have h1 : μ (dE 0) ≠ dS 0 := by
        rw [h0]
        exact fun h => h01 (hcut.start_injective h).symm
      rw [sigma, if_neg h1, if_pos h0, Equiv.Perm.sign_swap h01, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact closing_one hg (hcut.start_ne_finish 1 0).symm (hcut.start_ne_finish 0 1).symm _ _ _
  · -- the two ends are joined to each other: the second strip is reversed, one closed curve
    obtain ⟨S, Lc, hsys, hL, hS⟩ :=
      hclose hcut.reverse (iUnion_image_reverse Λ len) (Equiv.swap 0 1) hπ
    have h0 : μ (dE 0) = dE 1 := by
      have h := hπ 0
      rw [Equiv.swap_apply_left] at h
      exact h.symm
    have h1 : μ (dE 0) ≠ dS 0 := by
      rw [h0]
      exact (hcut.start_ne_finish 0 1).symm
    have h2 : μ (dE 0) ≠ dS 1 := by
      rw [h0]
      exact (hcut.start_ne_finish 1 1).symm
    rw [frameSign_eq_of_closing hτ hsys hL, hS 0, hS 1, sigma, if_neg h1, if_neg h2,
      Equiv.Perm.sign_swap h01, Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hrev]
    exact closing_reversed hg (fun h => h01 (hcut.finish_injective h))
      (fun h => h01 (hcut.start_injective h).symm) _ _ _

end FrameSign

open KauffmanSphere FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {τ : TangentBundle J M → Fin 3 → ℝ}

/-- **The frame sign changes at a smoothing.**  In a parallelized three-manifold, each of the
two smoothings of a crossing of a framed link has the frame sign opposite to that of the
link. -/
theorem IsSkeinTriple.frameSign_eq (hτ : IsParallelization J τ) {o : Manifold.Orientation J M}
    {Lp L0 Li : FramedLink J M} (h : IsSkeinTriple o Lp L0 Li) :
    L0.frameSign J τ = -Lp.frameSign J τ ∧ Li.frameSign J τ = -Lp.frameSign J τ := by
  obtain ⟨φ, m, bZ, Λ, len, lS, lE, dS, dE, hφ, hcut, hLp, hL0, hLi⟩ := h.exists_isCrossingCutM
  have hg : ∀ d k, faceValue J τ φ d (k + 4) = -faceValue J τ φ d k :=
    faceValue_add_four hτ hφ.1 fun p _ => (StripSurgery.bijective_mfderiv_of_isOrientedBall hφ p).1
  have hrev := hcut.seg_bandFrame_reverse hτ hφ
  have hab := hcut.start_ne_finish 0 0
  have hac : dS 0 ≠ dS 1 := fun h => absurd (hcut.start_injective h) (by decide)
  have had := hcut.start_ne_finish 0 1
  have hbc := (hcut.start_ne_finish 1 0).symm
  have hbd : dE 0 ≠ dE 1 := fun h => absurd (hcut.finish_injective h) (by decide)
  have hcd := hcut.start_ne_finish 1 1
  -- the link with the crossing closes the cut along the pairing of opposite faces
  have hp := frameSign_eq_of_cut hτ hcut hg hrev (μ := Flip.crossPairing) (by decide)
    (by decide) (L := Lp) fun hcut' hU π hπ => by
      obtain ⟨S, Lc, h1, h2, h3⟩ := hcut'.exists_closing_crossing hτ hφ π hπ
      exact ⟨S, Lc, h1, by rw [hLp, h2, hU], h3⟩
  -- a smoothing closes the cut along a pairing of neighbouring faces
  have hs : ∀ {T C : Set E3} {L : FramedLink J M},
      (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs) →
      (L : Set M) = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
        φ '' (T ∩ crossBox) → L.frameSign J τ = -Lp.frameSign J τ := by
    intro T C L hT hL
    obtain ⟨μ, hμμ, hμ, hclose⟩ := exists_closing_smoothing (τ := τ) hτ hφ hT
    have hμne : ∀ d, μ d ≠ d := by
      have h13 : ∀ d : Fin 4, d + 1 ≠ d ∧ d + 3 ≠ d := by decide
      intro d
      rcases hμ d with h | h <;> rw [h]
      · exact (h13 d).1
      · exact (h13 d).2
    rw [frameSign_eq_of_cut hτ hcut hg hrev hμne hμμ (L := L) fun hcut' hU π hπ => by
        obtain ⟨S, Lc, h1, h2, h3⟩ := hclose hcut' π hπ
        exact ⟨S, Lc, h1, by rw [hL, h2, hU], h3⟩,
      hp, Flip.sigma_eq_neg hμ hab hac had hbc hbd hcd, mul_neg]
  exact ⟨hs (Or.inl ⟨rfl, rfl⟩) hL0, hs (Or.inr ⟨rfl, rfl⟩) hLi⟩

end Skein
