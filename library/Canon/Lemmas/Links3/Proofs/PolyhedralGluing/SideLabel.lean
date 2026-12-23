import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.SurfaceOfPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveSides
import Canon.Published3.PolyhedralGluing.Checkerboard

/-!
# Sides of curves are checkerboard colourings

The certificate of knottedness tells the two sides of some of the boundary curves of a pattern by
numbers modulo two at the places between the points. These are the official checkerboard colourings
of the regions between the curves.

## Main result

* `Published3.Links.PatternedComplex.isSideLabel_iff`.
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex PolyhedralGluing

variable {C : PatternedComplex} (P : C.Pattern)

private theorem region_piece {x y : PolyhedralGluing.Place P.count}
    (h : y = (surface P).nextPiece x ∨ y = (surface P).flipPiece x) :
    (surface P).region y = (surface P).region x :=
  (Quot.sound (r := fun x y : PolyhedralGluing.Place P.count =>
    y = (surface P).nextPiece x ∨ y = (surface P).flipPiece x) h).symm

private theorem nextPiece_gapBefore (q : Point P.count) :
    (surface P).nextPiece (P.gapBefore q) = (P.arc q).place :=
  dif_pos q.2.2

private theorem nextPiece_last (d : Fin C.size) :
    (surface P).nextPiece ⟨d, Fin.last _⟩ = ⟨C.next d, 0⟩ :=
  dif_neg (lt_irrefl _)

private theorem flipPiece_place (q : Point P.count) :
    (surface P).flipPiece q.place = P.gapBefore (P.flipPoint q) :=
  Place.ext_val (P.fst_flipPoint q).symm <| by
    have h : (q.2.succ.rev : ℕ) = P.count q.1 + 1 - (q.2.succ + 1) := Fin.val_rev _
    refine h.trans (Eq.trans ?_ (P.val_flipPoint q).symm)
    rw [Fin.val_succ]
    omega

private theorem flipPiece_zero (d : Fin C.size) :
    (surface P).flipPiece ⟨d, 0⟩ = ⟨C.flip d, Fin.last _⟩ :=
  Place.ext_val rfl (P.count_flip d).symm

variable {P} in
/-- The points of the curves are those where the side changes. -/
private theorem mem_iff_ne {S : Point P.count → Prop} {ℓ : PatternedComplex.Place P.count → ZMod 2}
    (h : P.IsSideLabel S ℓ) (q : Point P.count) : S q ↔ ℓ q.place ≠ ℓ (P.gapBefore q) := by
  refine ⟨fun hq e => ?_, fun hq => by_contra fun hS => hq (h.pass q hS)⟩
  rw [h.cross q hq] at e
  exact one_ne_zero (left_eq_add.1 e.symm)

variable {P} in
private theorem mem_arc {S : Point P.count → Prop} {ℓ : PatternedComplex.Place P.count → ZMod 2}
    (h : P.IsSideLabel S ℓ) (q : Point P.count) : S (P.arc q) ↔ S q := by
  have e := h.arc (P.arc q)
  rw [P.arc_arc] at e
  rw [mem_iff_ne h, mem_iff_ne h, h.arc q, ← e, ne_comm]

variable {P} in
private theorem mem_flip {S : Point P.count → Prop} {ℓ : PatternedComplex.Place P.count → ZMod 2}
    (h : P.IsSideLabel S ℓ) (q : Point P.count) : S (P.flipPoint q) ↔ S q := by
  have e := h.flip (P.flipPoint q)
  rw [P.flipPoint_flipPoint] at e
  rw [mem_iff_ne h, mem_iff_ne h, h.flip q, ← e, ne_comm]

variable {P} in
private theorem label_piece {S : Point P.count → Prop}
    {ℓ : PatternedComplex.Place P.count → ZMod 2} (h : P.IsSideLabel S ℓ)
    (x : PolyhedralGluing.Place P.count) :
    ℓ ((surface P).nextPiece x) = ℓ x ∧ ℓ ((surface P).flipPiece x) = ℓ x := by
  obtain ⟨d, i⟩ := x
  constructor
  · induction i using Fin.lastCases with
    | last => exact (congrArg ℓ (nextPiece_last P d)).trans (h.corner d)
    | cast i => exact (congrArg ℓ (nextPiece_gapBefore P ⟨d, i⟩)).trans (h.arc ⟨d, i⟩)
  · induction i using Fin.cases with
    | zero => exact (congrArg ℓ (flipPiece_zero P d)).trans (h.flip_tail d)
    | succ i => exact (congrArg ℓ (flipPiece_place P ⟨d, i⟩)).trans (h.flip ⟨d, i⟩)

private theorem two_sides : ∀ u v : ZMod 2, decide (u = 1) ≠ decide (v = 1) ↔ v ≠ u := by
  decide

private theorem eq_ite_decide : ∀ u : ZMod 2, u = if decide (u = 1) then 1 else 0 := by
  decide

private theorem ite_ne : ∀ {a b : Bool}, a ≠ b →
    (if b then (1 : ZMod 2) else 0) = (if a then 1 else 0) + 1 := by
  decide

/-- **Sides of curves.** Numbers modulo two at the places of a pattern tell the sides of the curves
through the points of `S` exactly when they are the colours of a checkerboard colouring for some of
the discs, and `S` consists of the crossings of these discs. -/
theorem isSideLabel_iff (S : Point P.count → Prop) (ℓ : PatternedComplex.Place P.count → ZMod 2) :
    P.IsSideLabel S ℓ ↔ ∃ (X : Set (surface P).Disc) (c : (surface P).Region → Bool),
      (surface P).IsCheckerboardColouring X c ∧ (∀ q, S q ↔ (surface P).disc q ∈ X) ∧
        ∀ x, ℓ x = if c ((surface P).region x) then 1 else 0 := by
  constructor
  · intro h
    refine ⟨{δ | Quot.lift S (fun p q hpq => propext ?_) δ},
      Quot.lift (fun x => decide (ℓ x = 1)) fun x y hxy => ?_, fun q => ?_, fun q => Iff.rfl,
      fun x => ?_⟩
    · rcases hpq with rfl | rfl
      · exact (mem_arc h p).symm
      · exact (mem_flip h p).symm.trans (iff_of_eq (congrArg S (reverse_flip P p).symm))
    · rcases hxy with rfl | rfl
      · exact congrArg (fun u => decide (u = 1)) (label_piece h x).1.symm
      · exact congrArg (fun u => decide (u = 1)) (label_piece h x).2.symm
    · exact (two_sides (ℓ (P.gapBefore q)) (ℓ q.place)).trans (mem_iff_ne h q).symm
    · exact eq_ite_decide (ℓ x)
  · rintro ⟨X, c, hc, hS, hℓ⟩
    have key : ∀ {x y : PolyhedralGluing.Place P.count},
        (y = (surface P).nextPiece x ∨ y = (surface P).flipPiece x) → ℓ y = ℓ x := fun h => by
      rw [hℓ, hℓ, region_piece P h]
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun d => key (.inl (nextPiece_last P d).symm),
      fun q => key (.inl (nextPiece_gapBefore P q).symm),
      fun q => key (.inr (flipPiece_place P q).symm), fun d => key (.inr (flipPiece_zero P d).symm)⟩
    · rw [hℓ, hℓ]
      exact ite_ne ((hc q).2 ((hS q).1 hq))
    · rw [hℓ, hℓ]
      exact congrArg (fun b : Bool => if b then (1 : ZMod 2) else 0)
        (not_not.1 fun e => hq ((hS q).2 ((hc q).1 e))).symm

end Published3.Links.PatternedComplex
