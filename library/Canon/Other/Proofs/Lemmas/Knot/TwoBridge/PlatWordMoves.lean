import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.MarkRules
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotWords
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turnable

/-!
# Plats of four strands and their moves

A plat of four strands has two minima below a braid, nested or side by side, and two nested maxima
above it. Equal braids give isotopic plats, a crossing of the two strands of one minimum or of the
inner maximum may be taken away, and a crossing beside the inner of two nested minima turns them
into minima side by side with the other crossing.

## Main definitions

* `Canon.SlicedTangle.IsPlatOf`: a knot has a plat as its word.
* `Canon.SlicedTangle.PlatBottomEquiv`: two plat bottoms are the same below every braid.

## Main results

* `Canon.SlicedTangle.platBottomEquiv_kink`
* `Canon.SlicedTangle.platBottomEquiv_swap_nested`
* `Canon.SlicedTangle.isPlatOf_top_kink`
-/

namespace Canon

namespace SlicedTangle

open Generator BraidGroup

variable {K : Knot}

/-- The ends above two minima: nested when `nested` holds, and side by side otherwise. -/
def platEnds : Bool → TangleEnd Unit → TangleEnd Unit → List (TangleEnd Unit)
  | true, a, b => [a, b, b.flip, a.flip]
  | false, a, b => [a, a.flip, b, b.flip]

/-- The two minima, nested or side by side. -/
def platCups : Bool → TangleEnd Unit → TangleEnd Unit → CodeValue.Word
  | true, a, b => [⟨[], cup a, []⟩, ⟨[a], cup b, [a.flip]⟩]
  | false, a, b => [⟨[], cup a, []⟩, ⟨[a, a.flip], cup b, []⟩]

/-- The two nested maxima. -/
def platCaps (a b : TangleEnd Unit) : CodeValue.Word :=
  [⟨[a], cap b, [a.flip]⟩, ⟨[], cap a, []⟩]

@[simp]
theorem length_platEnds (h : Bool) (a b : TangleEnd Unit) : (platEnds h a b).length = 4 := by
  cases h <;> rfl

theorem isPath_platCups (h : Bool) (a b : TangleEnd Unit) :
    IsPath [] (platCups h a b) (platEnds h a b) := by
  cases h <;> simp [platCups, platEnds, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

theorem isPath_platCaps (a b : TangleEnd Unit) :
    IsPath (platEnds true a b) (platCaps a b) [] := by
  simp [platCaps, platEnds, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

/-- The word of a plat. -/
def platWord (h : Bool) (w : BraidWord 4) (a b a' b' : TangleEnd Unit) : CodeValue.Word :=
  platCups h a b ++ (braidSlices (platEnds h a b) w ++ platCaps a' b')

theorem isPath_platWord {h : Bool} {w : BraidWord 4} {a b a' b' : TangleEnd Unit}
    (hp : braidEnds (platEnds h a b) w = platEnds true a' b') :
    IsPath [] (platWord h w a b a' b') [] :=
  (isPath_platCups h a b).append
    ((hp ▸ isPath_braidSlices (platEnds h a b) w).append (isPath_platCaps a' b'))

/-- The knot has as a word the plat of some word of the braid on the minima, for some directions
of their strands. -/
def IsPlatOf (K : Knot) (β : BraidGroup 4) (nested : Bool) : Prop :=
  ∃ (w : BraidWord 4) (a b a' b' : TangleEnd Unit), ofWord w = β ∧
    braidEnds (platEnds nested a b) w = platEnds true a' b' ∧
      K.HasWord (platWord nested w a b a' b')

/-- Any word of the braid will do. -/
theorem IsPlatOf.exists_word {β : BraidGroup 4} {h : Bool} (hK : IsPlatOf K β h)
    {w : BraidWord 4} (hw : ofWord w = β) :
    ∃ a b a' b', braidEnds (platEnds h a b) w = platEnds true a' b' ∧
      K.HasWord (platWord h w a b a' b') := by
  obtain ⟨v, a, b, a', b', hv, he, hword⟩ := hK
  have e := hv.trans hw.symm
  refine ⟨a, b, a', b', (braidEnds_congr (length_platEnds h a b) e).symm.trans he, hword.congr ?_⟩
  exact (PlainIsotopic.refl (isPath_platCups h a b)).append
    (((wordIsotopic_braidSlices (Coupon := NoCoupon Unit) (length_platEnds h a b) e).plain.cast rfl
      he).append (PlainIsotopic.refl (isPath_platCaps a' b')))

/-- Two braids on minima that give the same plats below every braid. -/
def PlatBottomEquiv (x y : BraidGroup 4 × Bool) : Prop :=
  ∀ (K : Knot) (γ : BraidGroup 4), IsPlatOf K (γ * x.1) x.2 ↔ IsPlatOf K (γ * y.1) y.2

theorem PlatBottomEquiv.refl (x : BraidGroup 4 × Bool) : PlatBottomEquiv x x := fun _ _ => .rfl

@[symm]
theorem PlatBottomEquiv.symm {x y : BraidGroup 4 × Bool} (h : PlatBottomEquiv x y) :
    PlatBottomEquiv y x := fun K γ => (h K γ).symm

@[trans]
theorem PlatBottomEquiv.trans {x y z : BraidGroup 4 × Bool} (h : PlatBottomEquiv x y)
    (h' : PlatBottomEquiv y z) : PlatBottomEquiv x z := fun K γ => (h K γ).trans (h' K γ)

theorem PlatBottomEquiv.mul_left {x y : BraidGroup 4 × Bool} (h : PlatBottomEquiv x y)
    (δ : BraidGroup 4) : PlatBottomEquiv (δ * x.1, x.2) (δ * y.1, y.2) := fun K γ => by
  simpa only [mul_assoc] using h K (γ * δ)

/-- A change of the lowest part of the plats is a change of the plats. -/
theorem IsPlatOf.of_bottom {h h' : Bool} {v v' : BraidWord 4} {γ : BraidGroup 4}
    (hvv : ∀ a b, ∃ a₁ b₁, braidEnds (platEnds h a b) v = braidEnds (platEnds h' a₁ b₁) v' ∧
      PlainIsotopic [] (braidEnds (platEnds h a b) v)
        (platCups h a b ++ braidSlices (platEnds h a b) v)
        (platCups h' a₁ b₁ ++ braidSlices (platEnds h' a₁ b₁) v'))
    (hK : IsPlatOf K (γ * ofWord v) h) : IsPlatOf K (γ * ofWord v') h' := by
  obtain ⟨u, rfl⟩ := ofWord_surjective γ
  obtain ⟨a, b, a', b', he, hword⟩ := hK.exists_word (w := u ++ v) (by simp)
  obtain ⟨a₁, b₁, he₁, hiso⟩ := hvv a b
  rw [braidEnds_append] at he
  refine ⟨u ++ v', a₁, b₁, a', b', by simp, by rw [braidEnds_append, ← he₁, he], hword.congr ?_⟩
  have hu := isPath_braidSlices (Coupon := NoCoupon Unit) (braidEnds (platEnds h a b) v) u
  rw [he] at hu
  simpa [platWord, he₁] using hiso.append (PlainIsotopic.refl (hu.append (isPath_platCaps a' b')))

/-- The crossing of the strands of one minimum, below nested or side by side minima. -/
def kinkLetter : Bool → Fin (4 - 1)
  | true => 1
  | false => 0

theorem platCups_kink (h o : Bool) (a b : TangleEnd Unit) :
    ∃ a₁ b₁, braidEnds (platEnds h a b) ([(kinkLetter h, o)] : BraidWord 4) =
        braidEnds (platEnds h a₁ b₁) ([] : BraidWord 4) ∧
      PlainIsotopic [] (braidEnds (platEnds h a b) ([(kinkLetter h, o)] : BraidWord 4))
        (platCups h a b ++ braidSlices (platEnds h a b) ([(kinkLetter h, o)] : BraidWord 4))
        (platCups h a₁ b₁ ++ braidSlices (platEnds h a₁ b₁) ([] : BraidWord 4)) := by
  cases h
  · refine ⟨a.flip, b, by simp [kinkLetter, platEnds, braidEnds, swapAt], ?_⟩
    have px : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], crossing a a.flip o, []⟩]
        [a.flip, a] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have pb : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup b, []⟩] [b, b.flip] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have pa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup a, []⟩] [a, a.flip] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have h₁ := ((wordIsotopic_comm px pb []).symm.appendLeft pa).plain
    have h₂ := (Marked.plainIsotopic_cup_turn a o).append
      (PlainIsotopic.refl (pb.whisker [a.flip, a] []))
    simp [Slice.whisker] at h₁ h₂
    simpa [kinkLetter, platEnds, platCups, braidEnds, braidSlices, swapAt, crossingAt,
      Slice.whisker] using h₁.trans h₂
  · refine ⟨a, b.flip, by simp [kinkLetter, platEnds, braidEnds, swapAt], ?_⟩
    have pa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup a, []⟩] [a, a.flip] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have h₁ := (PlainIsotopic.refl pa).append
      (((Marked.plainIsotopic_cup_turn b o).whisker [a] [a.flip]).cast rfl rfl)
    simpa [kinkLetter, platEnds, platCups, braidEnds, braidSlices, swapAt, crossingAt,
      Slice.whisker] using h₁

private theorem ofWord_letter (i : Fin (4 - 1)) (o : Bool) :
    ofWord ([(i, o)] : BraidWord 4) = cond o (σ i) (σ i)⁻¹ := by
  cases o <;> simp [ofWord]

/-- A crossing of the strands of one minimum may be taken away. -/
theorem platBottomEquiv_kink (h : Bool) :
    PlatBottomEquiv (σ (kinkLetter h), h) (1, h) := by
  intro K γ
  have key : ∀ (o : Bool) (δ : BraidGroup 4),
      IsPlatOf K (δ * cond o (σ (kinkLetter h)) (σ (kinkLetter h))⁻¹) h → IsPlatOf K δ h :=
    fun o δ hK => by
      have := IsPlatOf.of_bottom (γ := δ) (platCups_kink h o) (by rwa [ofWord_letter])
      rwa [ofWord_nil, mul_one] at this
  refine ⟨fun hK => by simpa using key true γ hK, fun hK => key false _ ?_⟩
  simpa using hK

theorem platCups_swap (o : Bool) (a b : TangleEnd Unit) :
    braidEnds (platEnds true a b) ([(0, o)] : BraidWord 4) =
        braidEnds (platEnds false b a) ([(1, !o)] : BraidWord 4) ∧
      PlainIsotopic [] (braidEnds (platEnds true a b) ([(0, o)] : BraidWord 4))
        (platCups true a b ++ braidSlices (platEnds true a b) ([(0, o)] : BraidWord 4))
        (platCups false b a ++ braidSlices (platEnds false b a) ([(1, !o)] : BraidWord 4)) := by
  refine ⟨by simp [platEnds, braidEnds, swapAt], ?_⟩
  have pa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pb : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup b, []⟩] [b, b.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have px : IsPath (Coupon := NoCoupon Unit) [b, b.flip, a, a.flip]
      [⟨[b], crossing b.flip a !o, [a.flip]⟩] [b, a, b.flip, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := (((wordIsotopic_cup_crossing (Coupon := NoCoupon Unit) a b o).whisker []
    [a.flip]).appendLeft pa).plain
  have h₂ := (((wordIsotopic_comm pb pa []).symm).appendRight px).plain
  simp [Slice.whisker] at h₁ h₂
  simpa [platEnds, platCups, braidEnds, braidSlices, swapAt, crossingAt, Slice.whisker]
    using h₁.trans h₂

/-- A crossing beside the inner of two nested minima is the opposite crossing of the neighbours
above two minima side by side. -/
theorem platBottomEquiv_swap_nested (o : Bool) :
    PlatBottomEquiv (cond o (σ 0) (σ 0)⁻¹, true) (cond o (σ 1)⁻¹ (σ 1), false) := by
  intro K γ
  have e : cond o (σ 1)⁻¹ (σ 1 : BraidGroup 4) = ofWord ([(1, !o)] : BraidWord 4) := by
    cases o <;> simp [ofWord]
  dsimp only
  rw [← ofWord_letter, e]
  exact ⟨IsPlatOf.of_bottom fun a b => ⟨b, a, platCups_swap o a b⟩,
    IsPlatOf.of_bottom fun b a => ⟨a, b, (platCups_swap o a b).1.symm,
      ((platCups_swap o a b).2.cast rfl (platCups_swap o a b).1).symm⟩⟩

/-- A crossing under a maximum is the maximum turned over. -/
theorem plainIsotopic_cap_turn (a : TangleEnd Unit) (o : Bool) :
    PlainIsotopic [a, a.flip] [] [⟨[], crossing a a.flip o, []⟩, ⟨[], cap a.flip, []⟩]
      [⟨[], cap a, []⟩] := by
  have pX : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], crossing a a.flip o, []⟩,
      ⟨[], cap a.flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pc : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pcup : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[a], cup a.flip, [a.flip]⟩]
      [a, a.flip, a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have p₃ : IsPath (Coupon := NoCoupon Unit) [a.flip, a, a] [⟨[], cap a.flip, [a]⟩] [a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  -- straighten the right strand, and bring the crossing down
  have z := ((wordIsotopic_cup_cap_right (Coupon := NoCoupon Unit) a.flip [a] []).appendRight
    pX).plain
  have c := ((wordIsotopic_comm pX pc []).appendLeft pcup).plain
  -- the loop so made is a curl
  have l₁ := (((wordIsotopic_cup_crossing (Coupon := NoCoupon Unit) a a.flip o).cast rfl
    (by simp)).appendRight p₃).plain
  have l₂ := (WordIsotopic.of_move (s := [a]) (t := [a])
    (Or.inl (Move.curl (Coupon := NoCoupon Unit) a !o))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).plain
  simp [Slice.whisker] at z c l₁ l₂
  have l := ((l₁.trans l₂.symm).trans (PlainIsotopic.uncurl a !o)).whisker [] [a.flip]
  simp [Slice.whisker] at l
  have := l.append (PlainIsotopic.refl pc)
  simp at this
  exact z.symm.trans (c.symm.trans this)

/-- A crossing under the inner maximum may be taken away. -/
theorem isPlatOf_top_kink (o h : Bool) {β : BraidGroup 4}
    (hK : IsPlatOf K (cond o (σ 1) (σ 1)⁻¹ * β) h) : IsPlatOf K β h := by
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  obtain ⟨a, b, a', b', he, hword⟩ := hK.exists_word (w := (1, o) :: u) (ofWord_cons (1, o) u)
  have he' : braidEnds (platEnds h a b) u = platEnds true a' b'.flip := by
    have := congrArg (swapAt · 1) he
    simpa [braidEnds, platEnds, swapAt] using this
  refine ⟨u, a, b, a', b'.flip, rfl, he', hword.congr ?_⟩
  have hu := isPath_braidSlices (Coupon := NoCoupon Unit) (platEnds h a b) u
  rw [he'] at hu
  have ht : PlainIsotopic (platEnds true a' b'.flip) []
      (crossingAt (platEnds true a' b'.flip) 1 o ++ platCaps a' b')
      (platCaps a' b'.flip) := by
    have h₁ := ((plainIsotopic_cap_turn b'.flip o).whisker [a'] [a'.flip]).append
      (PlainIsotopic.refl (t := ([] : List (TangleEnd Unit))) (w := [⟨[], cap a', []⟩])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))
    simpa [platEnds, platCaps, crossingAt, Slice.whisker] using h₁
  simpa [platWord, braidSlices, he'] using
    (PlainIsotopic.refl (isPath_platCups h a b)).append ((PlainIsotopic.refl hu).append ht)

end SlicedTangle

end Canon
