import Canon.Other.Proofs.Knot.Tangle.BraidTangle
import Canon.Other.Proofs.Lemmas.Braid.Traced.ClosureSlices
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureSide
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CupsSlide

/-!
# A closed word of downward strands as a closed word of upward strands

Carried round the nested minima, a letter between downward strands becomes the letter in the
mirrored place between upward strands, of the same sign. So the closed-up diagram of a word is,
as a plain diagram on the sphere, the word with mirrored places on upward strands closed up on the
right.

## Main result

* `Canon.BraidWord.plainIsotopic_closureSlices`
-/

namespace Canon.BraidWord

open SlicedTangle

variable {m : ℕ}

/-- The letter of the same sign in the mirrored place. -/
def mirrorLetter (x : Fin m × Bool) : Fin m × Bool := (x.1.rev, x.2)

/-- With one colour the slices of a word are those of its letters. -/
theorem wordSlices_const {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (a : κ) : ∀ w : BraidWord (m + 1),
    wordSlices (Coupon := Coupon) (fun _ : Fin (m + 1) => a) w =
      w.map (letterSlice fun _ => a)
  | [] => rfl
  | _ :: w => congrArg (_ :: ·) (wordSlices_const a w)

/-- Ends of one colour. -/
theorem upEnds_const {κ : Type*} (a : κ) : ∀ n, upEnds (fun _ : Fin n => a) =
    List.replicate n (a, true)
  | 0 => rfl
  | n + 1 => congrArg (_ :: ·) (upEnds_const a n)

/-- A letter between downward strands, above the minima, is the mirrored letter between upward
strands. -/
theorem wordIsotopic_closureLetterSlice (x : Fin m × Bool) :
    WordIsotopic (Coupon := NoCoupon Unit) []
      (List.replicate (m + 1) ((), false) ++ List.replicate (m + 1) ((), true))
      (cupsWord (List.replicate (m + 1) ((), false)) ++ [closureLetterSlice (m + 1) x])
      (cupsWord (List.replicate (m + 1) ((), false)) ++
        [(letterSlice (fun _ => ()) (mirrorLetter x)).whisker
          (List.replicate (m + 1) ((), false)) []]) := by
  obtain ⟨i, o⟩ := x
  have h := wordIsotopic_cupsWord_crossing (Coupon := NoCoupon Unit) ((), true) ((), true) o
    (List.replicate (m - 1 - i) ((), true)) (List.replicate i ((), true))
  have hU : List.replicate (m - 1 - (i : ℕ)) (((), true) : TangleEnd Unit) ++
      ([((), true), ((), true)] ++ List.replicate (i : ℕ) ((), true)) =
        List.replicate (m + 1) ((), true) := by
    rw [show [((), true), ((), true)] = List.replicate 2 (((), true) : TangleEnd Unit) from rfl,
      ← List.replicate_add, ← List.replicate_add]
    congr 1
    omega
  have hD : ∀ k, dualEnds (List.replicate k (((), true) : TangleEnd Unit)) =
      List.replicate k ((), false) := fun k => by simp [dualEnds, TangleEnd.flip]
  rw [hU, hD, hD, hD] at h
  have e₁ : (⟨List.replicate i ((), false), .crossing ((), false) ((), false) o,
      List.replicate (m - 1 - i) ((), false) ++ List.replicate (m + 1) ((), true)⟩ :
        Slice Unit (NoCoupon Unit)) = closureLetterSlice (m + 1) (i, o) := by
    simp [closureLetterSlice]
  have e₂ : (⟨List.replicate (m + 1) ((), false) ++ List.replicate (m - 1 - i) ((), true),
      .crossing ((), true) ((), true) o, List.replicate i ((), true)⟩ :
        Slice Unit (NoCoupon Unit)) =
      (letterSlice (fun _ => ()) (mirrorLetter (i, o))).whisker
        (List.replicate (m + 1) ((), false)) [] := by
    have hi := i.isLt
    simp [letterSlice, mirrorLetter, Slice.whisker, upEnds_const, List.take_replicate,
      List.drop_replicate, Fin.val_rev]
    constructor <;> omega
  simp only [TangleEnd.flip, Bool.not_true] at h
  rw [e₁, e₂] at h
  exact h

/-- Letters between downward strands above the minima become the mirrored letters between upward
strands in the opposite order. -/
theorem wordIsotopic_closureLetterSlices (xs : BraidWord (m + 1)) :
    WordIsotopic (Coupon := NoCoupon Unit) []
      (List.replicate (m + 1) ((), false) ++ List.replicate (m + 1) ((), true))
      (cupsWord (List.replicate (m + 1) ((), false)) ++ xs.map (closureLetterSlice (m + 1)))
      (cupsWord (List.replicate (m + 1) ((), false)) ++
        ((xs.reverse.map mirrorLetter).map (letterSlice (Coupon := NoCoupon Unit) fun _ => ())).map
          (Slice.whisker · (List.replicate (m + 1) ((), false)) [])) := by
  set D : List (TangleEnd Unit) := List.replicate (m + 1) ((), false)
  set U : List (TangleEnd Unit) := List.replicate (m + 1) ((), true)
  have hc : IsPath (Coupon := NoCoupon Unit) [] (cupsWord D) (D ++ U) := by
    simpa [D, U, dualEnds, TangleEnd.flip] using isPath_cupsWord (Coupon := NoCoupon Unit) D
  induction xs using List.reverseRecOn with
  | nil => simpa using WordIsotopic.refl hc
  | append_singleton xs x ih =>
    have hx : IsPath (D ++ U) [closureLetterSlice (m + 1) x] (D ++ U) := by
      simpa using isPath_closureLetterSlices [x]
    set ys : BraidWord (m + 1) := xs.reverse.map mirrorLetter
    have hys : IsPath U (ys.map (letterSlice (Coupon := NoCoupon Unit) fun _ => ())) U := by
      have h := isPath_wordSlices (Coupon := NoCoupon Unit) (fun _ : Fin (m + 1) => ()) ys
      rw [wordSlices_const, upEnds_eq_ofFn] at h
      simpa [U, List.ofFn_const, List.replicate_succ] using h
    have hi := x.1.isLt
    let g : Slice Unit (NoCoupon Unit) :=
      ⟨List.replicate x.1 ((), false), .crossing ((), false) ((), false) x.2,
        List.replicate (m - 1 - x.1) ((), false)⟩
    have hg : IsPath D [g] D := by
      have hn : D = List.replicate x.1 ((), false) ++ [((), false), ((), false)] ++
          List.replicate (m - 1 - x.1) ((), false) := by
        rw [show [((), false), ((), false)] = List.replicate 2 (((), false) : TangleEnd Unit)
          from rfl, ← List.replicate_add, ← List.replicate_add]
        simp only [D]
        congr 1
        omega
      simp [IsPath, g, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hn]
    have c := ((wordIsotopic_comm hg hys []).cast (s' := D ++ U) (t' := D ++ U) (by simp)
      (by simp)).symm.appendLeft hc
    have w := (wordIsotopic_closureLetterSlice x).appendRight
      (v := (ys.map (letterSlice (Coupon := NoCoupon Unit) fun _ => ())).map
        (Slice.whisker · D [])) (u := D ++ U) (by simpa using hys.whisker D [])
    have h₁ := ih.appendRight hx
    have eg : g.whisker [] ([] ++ U) = closureLetterSlice (m + 1) x := by
      simp [g, closureLetterSlice, Slice.whisker, U]
    simp only [List.map_cons, List.map_nil, List.append_assoc, eg, List.append_nil] at c w h₁ ⊢
    simp only [List.map_append, List.reverse_append, List.reverse_singleton, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil]
    refine h₁.trans (c.trans ?_)
    simpa [D, U, ys, List.map_reverse] using w

/-- The closed-up diagram of a word is, as a plain diagram, the mirrored word on upward strands
closed up on the right. -/
theorem plainIsotopic_closureSlices (u : BraidWord (m + 1)) :
    PlainIsotopic [] [] u.closureSlices
      (rightClosure (List.replicate (m + 1) ((), true))
        (wordSlices (fun _ => ()) (u.map mirrorLetter : BraidWord (m + 1)))) := by
  set D : List (TangleEnd Unit) := List.replicate (m + 1) ((), false) with hD
  set U : List (TangleEnd Unit) := List.replicate (m + 1) ((), true) with hU
  have hd : dualEnds U = D := by simp [U, D, dualEnds, TangleEnd.flip]
  have hw : IsPath U (wordSlices (Coupon := NoCoupon Unit) (fun _ => ())
      (u.map mirrorLetter : BraidWord (m + 1))) U := by
    have h := isPath_wordSlices (Coupon := NoCoupon Unit) (fun _ : Fin (m + 1) => ())
      (u.map mirrorLetter : BraidWord (m + 1))
    rw [upEnds_eq_ofFn] at h
    simpa [U, List.ofFn_const, List.replicate_succ] using h
  have hcap : IsPath (Coupon := NoCoupon Unit) (D ++ U) (capsWord D) [] := by
    simpa [D, U, dualEnds, TangleEnd.flip] using isPath_capsWord (Coupon := NoCoupon Unit) D
  have h := ((wordIsotopic_closureLetterSlices u.reverse).appendRight hcap).plain
  refine PlainIsotopic.trans ?_ (plainIsotopic_leftClosure U hw)
  rw [leftClosure, hd, wordSlices_const]
  simpa [closureSlices, D, List.append_assoc] using h

end Canon.BraidWord
