import Canon.Lemmas.Links3.Tangle.BesideCoupon
import Canon.Lemmas.WFoam.SKTG.Sliced.Pair
import Canon.Lemmas.WFoam.SKTG.Sliced.Slid

/-!
# A strand on either side of a coupon

A strand of a sliced diagram crosses one leg of a coupon, or the two others.

## Main definitions

* `WFoamB.SKTG.Sliced.onLeg`, `WFoamB.SKTG.Sliced.offLeg`: the slices.

## Main results

* `WFoamB.SKTG.Sliced.wordEquivalent_offLeg`: the slices are isotopic.
* `WFoamB.SKTG.Sliced.pieces_onLeg`, `WFoamB.SKTG.Sliced.pieces_offLeg`: their pieces.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot : ℕ → List (TangleEnd I)} {e : Port → TangleEnd I} {s : ℕ → Bool}

/-- What belongs to the legs before the leg `l`. -/
def legsBefore {α : Type*} (l : Leg) (x : Leg → α) : List α :=
  [x 0, x 1, x 2].take l

/-- What belongs to the legs after the leg `l`. -/
def legsAfter {α : Type*} (l : Leg) (x : Leg → α) : List α :=
  [x 0, x 1, x 2].drop (l + 1)

/-- A strand crosses the leg `l` below a coupon and turns back. -/
def onLeg (l : Leg) (y : Leg → TangleEnd I) (z : TangleEnd I) (o : Bool) (v c k m : ℕ) :
    List (SimpleTangle I ℕ × ℕ) :=
  [((legsBefore l y, .cross z (y l) o, z.flip :: legsAfter l y), c),
    ((legsBefore l y ++ [y l], .cap z.flip, legsAfter l y), k), (([], .node v, []), m)]

/-- A strand crosses the legs of a coupon except `l`, and turns around the coupon. -/
def offLeg (l : Leg) (y : Leg → TangleEnd I) (z : TangleEnd I) (o : Bool) (v c₁ c₂ k m : ℕ) :
    List (SimpleTangle I ℕ × ℕ) :=
  (match l with
    | 0 => [(([z, y 0], .cross z.flip (y 1) o, [y 2]), c₁),
        (([z, y 0, y 1], .cross z.flip (y 2) o, []), c₂)]
    | 1 => [(([], .cross (y 0) z (!o), [y 1, z.flip, y 2]), c₂),
        (([z, y 0, y 1], .cross z.flip (y 2) o, []), c₁)]
    | 2 => [(([y 0], .cross (y 1) z (!o), [y 2, z.flip]), c₂),
        (([], .cross (y 0) z (!o), [y 1, y 2, z.flip]), c₁)]) ++
    [(([z], .node v, [z.flip]), m), (([], .cap z.flip, []), k)]

theorem wordEquivalent_offLeg (l : Leg) {y : Leg → TangleEnd I} (z : TangleEnd I) (o : Bool) {v : ℕ}
    (c c₁ c₂ k m : ℕ) (hv : bot v = [y 0, y 1, y 2]) :
    WordEquivalent (IsotopyMove bot fun _ => []) bot (fun _ => [])
      (legsBefore l y ++ z :: y l :: z.flip :: legsAfter l y)
      ((onLeg l y z o v c k m).map Prod.fst) ((offLeg l y z o v c₁ c₂ k m).map Prod.fst) [] := by
  have h := wordEquivalent_coupon (bot := bot) (top := fun _ => []) z (y l) o (legsBefore l y)
    (legsAfter l y) (k := v) (hv.trans (by fin_cases l <;> rfl)) rfl
  fin_cases l <;> simpa [onLeg, offLeg, legsBefore, legsAfter,
    SlicedTangle.crossingWord, Layer.pass, Layer.whisker] using h

theorem pieces_onLeg (l : Leg) (y : Leg → TangleEnd I) (z : TangleEnd I) (o : Bool) (v c k m : ℕ)
    (f : Leg → Foot) (p : Foot) (p' : Port) :
    (pieces (legsBefore l f ++ p :: f l :: (p', !p.2) :: legsAfter l f)
      (onLeg l y z o v c k m)).Perm
      [piece p (.inl (pieceMark o c, !p.2)), piece (.inl (pieceMark o c, p.2), p.2) p',
        piece (f l) (.inl (legMark o c, !(f l).2)),
        piece (.inl (legMark o c, (f l).2), (f l).2) (.inr (.leg v l)),
        piece (f (l + 1)) (.inr (.leg v (l + 1))), piece (f (l + 2)) (.inr (.leg v (l + 2)))] := by
  have h := (legMark_eq o c).symm
  refine List.perm_iff_count.2 fun s => ?_
  fin_cases l <;> simp [onLeg, legsBefore, legsAfter, pieces, next, ending, feet, Piece.cross,
    Piece.cap, Piece.node, h, piece_not] <;> simp only [List.count_cons, List.count_nil] <;> omega

theorem pieces_offLeg (l : Leg) (y : Leg → TangleEnd I) (z : TangleEnd I) (o : Bool)
    (v c₁ c₂ k m : ℕ) (f : Leg → Foot) (p : Foot) (p' : Port) :
    (pieces (legsBefore l f ++ p :: f l :: (p', !p.2) :: legsAfter l f)
      (offLeg l y z o v c₁ c₂ k m)).Perm
      [piece p (.inl (pieceMark o c₂, !p.2)),
        piece (.inl (pieceMark o c₂, p.2), p.2) (.inl (pieceMark o c₁, !p.2)),
        piece (.inl (pieceMark o c₁, p.2), p.2) p', piece (f l) (.inr (.leg v l)),
        piece (f (l + 1)) (.inl (legMark o c₁, !(f (l + 1)).2)),
        piece (.inl (legMark o c₁, (f (l + 1)).2), (f (l + 1)).2) (.inr (.leg v (l + 1))),
        piece (f (l + 2)) (.inl (legMark o c₂, !(f (l + 2)).2)),
        piece (.inl (legMark o c₂, (f (l + 2)).2), (f (l + 2)).2) (.inr (.leg v (l + 2)))] := by
  have h := (legMark_eq o c₁).symm
  have h' := (legMark_eq o c₂).symm
  refine List.perm_iff_count.2 fun s => ?_
  fin_cases l <;> simp [offLeg, legsBefore, legsAfter, pieces, next, ending, feet, Piece.cross,
    Piece.cap, Piece.node, h, h', piece_not] <;>
      simp only [List.count_cons, List.count_nil] <;> omega

theorem drawable_onLeg {l : Leg} {y : Leg → TangleEnd I} {z : TangleEnd I} {o : Bool} {v c : ℕ}
    (hv : bot v = [y 0, y 1, y 2]) (hy : ∀ k, e (.inr (.leg v k)) = y k)
    (hs : s c = (o == (z.2 == (y l).2))) (h₁ : e (.inl (pieceMark o c, !z.2)) = z)
    (h₂ : e (.inl (legMark o c, !(y l).2)) = y l) (h₃ : e (.inl (pieceMark o c, z.2)) = z.flip) :
    Drawable bot e s [c] [piece (.inl (legMark o c, (y l).2), (y l).2) (.inr (.leg v l))]
      (fun N => ∃ k m, N = onLeg l y z o v c k m)
      (legsBefore l (fun k => .inr (.leg v k)) ++ .inl (pieceMark o c, !z.2) ::
        .inl (legMark o c, !(y l).2) :: .inl (pieceMark o c, z.2) ::
          legsAfter l (fun k => .inr (.leg v k))) := by
  intro n hn
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hn
  have h := (legMark_eq o c).symm
  refine ⟨onLeg l y z o v c n (n + 1), ⟨?_, fun L hL => ⟨[], ?_, .perm ?_⟩⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · fin_cases l <;> simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross,
      Piece.cap, Piece.node, onLeg, legsBefore, legsAfter, h₁, h₂, h₃, hv, hy] at h₂ ⊢
  · simp [minima, onLeg, Piece.cross, Piece.cap, Piece.node]
  · have hL' : L.length = 5 := by
      have := congrArg List.length hL
      fin_cases l <;> simpa [legsBefore, legsAfter] using this
    obtain ⟨f₀, f₁, f₂, f₃, f₄, rfl⟩ : ∃ f₀ f₁ f₂ f₃ f₄, L = [f₀, f₁, f₂, f₃, f₄] := by
      rcases L with - | ⟨f₀, - | ⟨f₁, - | ⟨f₂, - | ⟨f₃, - | ⟨f₄, L⟩⟩⟩⟩⟩ <;> simp at hL' ⊢
      exact hL'
    refine List.perm_iff_count.2 fun s => ?_
    fin_cases l <;> simp [legsBefore, legsAfter, h₁, h₃, hy] at h₂ hL <;>
      simp [legsBefore, legsAfter, h₂, hL, onLeg, pieces, next, ending, feet, Piece.cross,
        Piece.cap, Piece.node, h] <;> simp only [List.count_cons, List.count_nil] <;> omega
  · simp [onLeg]
    omega
  · simp [onLeg]
  · simp [minima, onLeg, Piece.cross, Piece.cap, Piece.node]
  · simp [signs, onLeg, Piece.cross, Piece.cap, Piece.node, hs]
  · exact ⟨[], _, [], [], [], ⟨n, n + 1, rfl⟩, by simp [whisk, onLeg, Layer.whisker]⟩

theorem exists_feet {l : Leg} {y : Leg → TangleEnd I} {z : TangleEnd I} {R : List Foot}
    (h : R.map Prod.snd =
      (legsBefore l y ++ z :: y l :: z.flip :: legsAfter l y).map Prod.snd) :
    ∃ f p p', p.2 = z.2 ∧ R = legsBefore l f ++ p :: f l :: (p', !p.2) :: legsAfter l f := by
  have hL' : R.length = 5 := by
    have := congrArg List.length h
    fin_cases l <;> simpa [legsBefore, legsAfter] using this
  obtain ⟨f₀, f₁, f₂, f₃, f₄, rfl⟩ : ∃ f₀ f₁ f₂ f₃ f₄, R = [f₀, f₁, f₂, f₃, f₄] := by
    rcases R with - | ⟨f₀, - | ⟨f₁, - | ⟨f₂, - | ⟨f₃, - | ⟨f₄, R⟩⟩⟩⟩⟩ <;> simp at hL' ⊢
    exact hL'
  fin_cases l <;> simp [legsBefore, legsAfter, TangleEnd.flip] at h
  · exact ⟨![f₁, f₃, f₄], f₀, f₂.1, h.1, by simp [legsBefore, legsAfter, h, Prod.ext_iff]⟩
  · exact ⟨![f₀, f₂, f₄], f₁, f₃.1, h.2.1, by simp [legsBefore, legsAfter, h, Prod.ext_iff]⟩
  · exact ⟨![f₀, f₁, f₃], f₂, f₄.1, h.2.2.1, by simp [legsBefore, legsAfter, h, Prod.ext_iff]⟩

end WFoamB.SKTG.Sliced
