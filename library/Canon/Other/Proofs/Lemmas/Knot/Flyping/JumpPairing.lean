import Canon.Other.Proofs.Lemmas.Knot.Flyping.ColourChains
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipNodes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.RunColour

/-!
# The jumps of a colour are cycles among the ties

A colour without switches has jumps along the chords of the curve
of a leaf that pair to zero with every difference, at the two ends of the chords' ties, of weights
constant on the lower curves: each piece of the leaf meets an even number of jumps, and so does
each lower curve.

## Main results

* `Canon.Flyping.Leaf.sum_colourJump_mul_eq_zero`
-/

namespace Canon.Flyping

open Relation

/-- The sum over one end of each pair, of the sum of the coefficients at the two ends times a
value that both share, is the sum over all ends. -/
theorem sum_pairs {I : Type*} [Fintype I] (σ : Equiv.Perm I) (B A : I → Prop) [DecidablePred B]
    [DecidablePred A] (hBA : ∀ p, A (σ p) ↔ B p) (hsep : ∀ p, ¬ (B p ∧ A p))
    (c v : I → ZMod 2) (hv : ∀ p, B p → v (σ p) = v p) :
    ∑ p : {p // B p}, (c p + c (σ p)) * v p = ∑ p, if B p ∨ A p then c p * v p else 0 := by
  calc ∑ p : {p // B p}, (c p + c (σ p)) * v p
      = ∑ p, if B p then (c p + c (σ p)) * v p else 0 := by
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype _ (by simp) fun p => (c p + c (σ p)) * v p).symm
    _ = ∑ p, (if B p then c p * v p else 0) + ∑ p, (if A (σ p) then c (σ p) * v (σ p) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : B p
        · simp [h, (hBA p).2 h, hv p h, add_mul]
        · simp [h, mt (hBA p).1 h]
    _ = _ := by
        rw [Equiv.sum_comp σ fun p => if A p then c p * v p else 0, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hb : B p
        · simp [hb, show ¬ A p from fun ha => hsep p ⟨hb, ha⟩]
        · simp [hb]

/-- Twice each inner term of a sum of neighbours vanishes modulo two. -/
theorem sum_castSucc_add_succ {n : ℕ} (P : Fin (n + 1) → ZMod 2) :
    ∑ l : Fin n, (P l.castSucc + P l.succ) = P 0 + P (Fin.last n) := by
  rw [Finset.sum_add_distrib]
  have h₁ := Fin.sum_univ_succ P
  have h₂ := Fin.sum_univ_castSucc P
  have key : ∀ a b c d : ZMod 2, a + b = c + d → c + b = a + d := by decide
  exact key _ _ _ _ (h₁.symm.trans h₂)

namespace Leaf

open Classical Module

variable {C : Type} {F : Frame C} {S : State F} {L : Leaf S}

/-- Past an event the colour changes by those of its two sides, taken in either order. -/
theorem colourBelow_succ_pair (k : C × Bool) (l : Fin (S.numEvents k.1)) (g : L.colours) :
    L.colourBelow k.1 l.succ g = L.colourBelow k.1 l.castSucc g +
      (g.1.1 (.inr ⟨k, l⟩) + g.1.1 (.inr ⟨(k.1, !k.2), l⟩)) := by
  obtain ⟨c, b⟩ := k
  rw [L.colourBelow_succ]
  cases b
  · rfl
  · rw [Bool.not_true]
    abel

/-- A colour without switches has equal values at an event and vanishes at the letters. -/
theorem colour_switch {g : L.colours} (hg : L.switch g = 0) :
    (∀ v, g.1.2 (.inr v) = g.1.1 (.inr v)) ∧ ∀ l, g.1.2 (.inl l) = 0 :=
  ⟨fun v => CharTwo.add_eq_zero.1 (congrFun hg (.inr v)), fun l => by
    simpa [switch] using congrFun hg (.inl l)⟩

/-- A side of an event beside the leaf is on the curve, and a run is there. -/
theorem inRun_of_region (k : C × Bool) (l : Fin (S.numEvents k.1))
    {i : Fin (S.numEvents k.1 + 1)} (hi : i = l.castSucc ∨ i = l.succ)
    (h : L.Region (.corner k i)) : L.InRun k.1 i ∧ L.OnCurve k l := by
  refine ⟨?_, ?_⟩
  · have := L.not_both k.1 (S.band_eq_false l) i
    obtain ⟨c, _ | _⟩ := k <;> simp only [InRun] <;> tauto
  · rw [L.onCurve_iff]
    have := L.face_apart (.inr ⟨k, l⟩)
    simp only [Marks.faceBefore, Marks.faceAfter] at this
    rcases hi with rfl | rfl <;> tauto

/-- At an event in a run, one of the heights beside it is beside the leaf on one side. -/
theorem exists_region_of_inRun {c : C} {i : Fin (S.numEvents c + 1)} (h : L.InRun c i) :
    ∃ b, L.Region (.corner (c, b) i) := by
  by_contra hne
  push Not at hne
  exact h (iff_of_false (hne false) (hne true))

/-- Where the run goes on past an event, its colour does. -/
theorem colourBelow_succ_eq (g : L.colours) {c : C} {l : Fin (S.numEvents c)}
    (h : L.InRun c l.castSucc) (h' : L.InRun c l.succ) :
    L.colourBelow c l.succ g = L.colourBelow c l.castSucc g := by
  rw [L.colourBelow_succ, L.colour_add_of_not_isRunEnd g
    fun he => (L.inRun_succ_iff c l).1 h' (iff_of_true h he), add_zero]

/-- The colour of a run beside an event is that of the event. -/
theorem runColour_eq (g : L.colours) {c : C} {l : Fin (S.numEvents c)}
    {i : Fin (S.numEvents c + 1)} (hi : i = l.castSucc ∨ i = l.succ) (h : L.InRun c i) :
    L.runColour c l g = L.colourBelow c i g := by
  by_cases hc : L.InRun c l.castSucc
  · rw [runColour, if_pos hc]
    rcases hi with rfl | rfl
    exacts [rfl, (colourBelow_succ_eq g hc h).symm]
  · rw [runColour, if_neg hc]
    rcases hi with rfl | rfl
    exacts [absurd h hc, rfl]

variable [Fintype C] (hF : F.IsSpherical) (hS : S.IsNonCrossing) {T : S.TopRegion} {γ : S.TopNode}
  (hL : ∀ g, L.Region g ↔ S.regionAt g = T) (hγ : S.IsBoundary T γ)

include hF hS hL hγ in
/-- A colour without switches has jumps orthogonal to the differences of the
weights constant on the lower curves at the ties of the leaf's chords. -/
theorem sum_colourJump_mul_eq_zero (g : L.colours) (hg : L.switch g = 0)
    (f : S.Point ⊕ S.RegionPiece T → ZMod 2)
    (hf : ∀ a b, S.BottomStep a b → f (.inl a) = f (.inl b)) :
    ∑ i : S.LeafChord T, L.colourJump g (Sum.map Subtype.val Subtype.val i) *
      (f (S.chordTie T i).1 + f (S.chordTie T i).2) = 0 := by
  obtain ⟨hsw, hletter⟩ := colour_switch hg
  have hcurve : ∀ x : S.SideItem, (S.regionAt (S.before x) = T ∨ S.regionAt (S.after x) = T) →
      L.Curve (Sum.elim Sum.inl S.holeTop x) := fun x hx => by
    rcases x with p | q <;> exact (curve_iff_node hF hS hL hγ _).2 ((hγ _).2 hx)
  have hsep : ∀ x : S.SideItem, ¬ (S.regionAt (S.before x) = T ∧ S.regionAt (S.after x) = T) :=
    fun x h => S.regionAt_before_ne_after hF hS x (h.1.trans h.2.symm)
  -- the values at the pieces, zero off the leaf
  let W : S.Gap → ZMod 2 := fun x => if h : S.IsFaceGap x ∧ S.regionAt x = T then
    f (S.facePieceAt T x h.1 h.2) else 0
  let H : S.Gap → ZMod 2 := fun x => if h : S.IsHoleGap x ∧ S.regionAt x = T then
    f (S.holePieceAt T x h.1 h.2) else 0
  have hW : ∀ x, S.regionAt x ≠ T → W x = 0 := fun x h => dif_neg fun h' => h h'.2
  have hH : ∀ x, S.regionAt x ≠ T → H x = 0 := fun x h => dif_neg fun h' => h h'.2
  have hfb : ∀ p, S.IsFaceGap (S.faceBefore p) := fun p => by rcases p with p | v <;> trivial
  have hhb : ∀ q, S.IsHoleGap (S.holeBefore q) := fun q => by rcases q with q | v <;> trivial
  let u : S.FaceItem → ZMod 2 := fun p => f (.inl (.inl (.inl p))) +
    (W (S.faceBefore p) + W (S.faceAfter p))
  let u' : S.HoleItem → ZMod 2 := fun q => f (.inl (.inl (S.holeBottom q))) +
    (H (S.holeBefore q) + H (S.holeAfter q))
  have hu : ∀ p, S.regionAt (S.faceBefore p) = T → u (S.faceMate p) = u p := by
    intro p hp
    have hstep : S.FaceStep (S.faceBefore p) (S.faceAfter (S.faceMate p)) := .inr ⟨p, rfl, rfl⟩
    have hp' := (S.regionAt_of_faceStep hstep).symm.trans hp
    have h₁ : W (S.faceAfter p) = 0 := hW _ fun h => hsep (.inl p) ⟨hp, h⟩
    have h₂ : W (S.faceBefore (S.faceMate p)) = 0 :=
      hW _ fun h => hsep (.inl (S.faceMate p)) ⟨h, hp'⟩
    have h₃ : W (S.faceAfter (S.faceMate p)) = W (S.faceBefore p) := by
      simp only [W, dif_pos (And.intro (hfb p) hp),
        dif_pos (And.intro (Marks.isFaceGap_faceAfter _ (S.faceMate p)) hp')]
      rw [State.facePieceAt_eq hstep (h' := hp') (hg' := Marks.isFaceGap_faceAfter _ _)]
    simp only [u, h₁, h₂, h₃, zero_add, add_zero, hf _ _ (.inl ⟨p, rfl, rfl⟩)]
  have hu' : ∀ q, S.regionAt (S.holeBefore q) = T → u' (S.holeMate q) = u' q := by
    intro q hq
    have hstep : S.HoleStep (S.holeBefore q) (S.holeAfter (S.holeMate q)) := .inr ⟨q, rfl, rfl⟩
    have hq' := (S.regionAt_of_holeStep hstep).symm.trans hq
    have h₁ : H (S.holeAfter q) = 0 := hH _ fun h => hsep (.inr q) ⟨hq, h⟩
    have h₂ : H (S.holeBefore (S.holeMate q)) = 0 :=
      hH _ fun h => hsep (.inr (S.holeMate q)) ⟨h, hq'⟩
    have h₃ : H (S.holeAfter (S.holeMate q)) = H (S.holeBefore q) := by
      simp only [H, dif_pos (And.intro (hhb q) hq),
        dif_pos (And.intro (Marks.isHoleGap_holeAfter _ (S.holeMate q)) hq')]
      rw [State.holePieceAt_eq hstep (h' := hq') (hg' := Marks.isHoleGap_holeAfter _ _)]
    simp only [u', h₁, h₂, h₃, zero_add, add_zero, hf _ _ (.inr (.inr ⟨q, rfl, rfl⟩))]
  -- the sum over one end of each chord is that over all ends
  let ic : S.FaceItem ⊕ S.HoleItem → ZMod 2 := fun x => L.itemColour x g
  have key₁ := sum_pairs S.faceMate (fun p => S.regionAt (S.faceBefore p) = T)
    (fun p => S.regionAt (S.faceAfter p) = T) (fun p => by
      rw [S.regionAt_of_faceStep (.inr ⟨p, rfl, rfl⟩ : S.FaceStep (S.faceBefore p) _)])
    (fun p => hsep (.inl p)) (fun p => ic (.inl p)) u hu
  have key₂ := sum_pairs S.holeMate (fun q => S.regionAt (S.holeBefore q) = T)
    (fun q => S.regionAt (S.holeAfter q) = T) (fun q => by
      rw [S.regionAt_of_holeStep (.inr ⟨q, rfl, rfl⟩ : S.HoleStep (S.holeBefore q) _)])
    (fun q => hsep (.inr q)) (fun q => ic (.inr q)) u' hu'
  rw [Fintype.sum_sum_type]
  refine Eq.trans (congrArg₂ (· + ·) ((Finset.sum_congr rfl fun p _ => ?_).trans key₁)
    ((Finset.sum_congr rfl fun q _ => ?_).trans key₂)) ?_
  · have h₁ : W (S.faceAfter p.1) = 0 := hW _ fun h => hsep (.inl p.1) ⟨p.2, h⟩
    simp only [u, h₁, add_zero, colourJump, LinearMap.pi_apply, Sum.map_inl,
      if_pos (hcurve (.inl p.1) (.inl p.2)), ic, LinearMap.add_apply, State.chordTie]
    simp only [W, dif_pos (And.intro (hfb p.1) p.2)]
    rfl
  · have h₁ : H (S.holeAfter q.1) = 0 := hH _ fun h => hsep (.inr q.1) ⟨q.2, h⟩
    simp only [u', h₁, add_zero, colourJump, LinearMap.pi_apply, Sum.map_inr,
      if_pos (hcurve (.inr q.1) (.inl q.2)), ic, LinearMap.add_apply, State.chordTie]
    simp only [H, dif_pos (And.intro (hhb q.1) q.2)]
    rfl
  -- only the events are left
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_eq_zero (f := fun e : S.Endpoint => ite _ (ic (.inl (.inl e)) * _) 0)
      fun e _ => by simp [ic, itemColour],
    Finset.sum_eq_zero (f := fun l : S.Letter => ite _ (ic (.inr (.inl l)) * _) 0)
      fun l _ => by simp [ic, itemColour],
    zero_add, zero_add, ← Finset.sum_add_distrib]
  let rc : S.Event → ZMod 2 := fun v => L.runColour v.1.1 v.2 g
  let γv : S.Event → ZMod 2 := fun v => if L.OnCurve v.1 v.2 then 1 else 0
  let X : S.Event → ZMod 2 := fun v =>
    f (.inl (.inl (.inl (.inr v)))) + f (.inl (.inl (.inl (.inr (S.eventFlip v)))))
  let P : ∀ k : C × Bool, Fin (S.numEvents k.1 + 1) → ZMod 2 := fun k i =>
    L.colourBelow k.1 i g * (W (.corner k i) + H (.corner k i))
  have hsplit : ∀ v : S.Event,
      (if S.regionAt (S.faceBefore (.inr v)) = T ∨ S.regionAt (S.faceAfter (.inr v)) = T then
          ic (.inl (.inr v)) * u (.inr v) else 0) +
        (if S.regionAt (S.holeBefore (.inr v)) = T ∨ S.regionAt (S.holeAfter (.inr v)) = T then
          ic (.inr (.inr v)) * u' (.inr v) else 0) =
      γv v * rc v * X v + (P v.1 v.2.castSucc + P v.1 v.2.succ) := by
    rintro ⟨k, l⟩
    have hiff : L.OnCurve k l ↔
        S.regionAt (.corner k l.castSucc) = T ∨ S.regionAt (.corner k l.succ) = T := by
      rw [L.onCurve_iff, hL, hL]
      have := hsep (.inl (.inr ⟨k, l⟩))
      simp only [Marks.before, Marks.after, Sum.elim_inl, Marks.faceBefore, Marks.faceAfter] at this
      tauto
    have hiffF : (S.regionAt (S.faceBefore (.inr ⟨k, l⟩)) = T ∨
        S.regionAt (S.faceAfter (.inr ⟨k, l⟩)) = T) ↔ L.OnCurve k l := hiff.symm
    have hiffH : (S.regionAt (S.holeBefore (.inr ⟨k, l⟩)) = T ∨
        S.regionAt (S.holeAfter (.inr ⟨k, l⟩)) = T) ↔ L.OnCurve k l := Iff.trans or_comm hiff.symm
    have hval : ∀ i, i = l.castSucc ∨ i = l.succ → S.regionAt (.corner k i) = T →
        L.colourBelow k.1 i g = L.runColour k.1 l g := fun i hi h =>
      (runColour_eq g hi (inRun_of_region k l hi ((hL _).2 h)).1).symm
    simp only [hiffF, hiffH]
    simp only [u, u', ic, itemColour, rc, γv, X, P, Marks.faceBefore, Marks.faceAfter,
      Marks.holeBefore, Marks.holeAfter]
    by_cases hc : L.OnCurve k l
    · simp only [if_pos hc]
      rcases hiff.1 hc with h | h
      · have hn : S.regionAt (.corner k l.succ) ≠ T := fun h' =>
          hsep (.inl (.inr ⟨k, l⟩)) ⟨h, h'⟩
        rw [hW _ hn, hH _ hn, hval _ (.inl rfl) h]
        simp only [Marks.holeBottom, Sum.elim_inr]
        ring
      · have hn : S.regionAt (.corner k l.castSucc) ≠ T := fun h' =>
          hsep (.inl (.inr ⟨k, l⟩)) ⟨h', h⟩
        rw [hW _ hn, hH _ hn, hval _ (.inr rfl) h]
        simp only [Marks.holeBottom, Sum.elim_inr]
        ring
    · simp only [if_neg hc]
      rw [hW _ fun h => hc (hiff.2 (.inl h)), hH _ fun h => hc (hiff.2 (.inl h)),
        hW _ fun h => hc (hiff.2 (.inr h)), hH _ fun h => hc (hiff.2 (.inr h))]
      ring
  rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib]
  have htel : ∑ v : S.Event, (P v.1 v.2.castSucc + P v.1 v.2.succ) = 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine (sum_castSucc_add_succ (P k)).trans ?_
    simp [P, colourBelow_zero, L.colourBelow_eq_zero g k.1 _ (.inr rfl)]
  -- the rest is the sum of the colours times the weights along the chords
  have hX : ∑ v, γv v * rc v * X v = ∑ v, g.1.1 (.inr v) * X v := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_involution (fun v _ => S.eventFlip v) (fun v _ => ?_) (fun v _ _ h => ?_)
      (fun _ _ => Finset.mem_univ _) fun v _ => S.eventFlip_eventFlip v
    · have hXX : X (S.eventFlip v) = X v := by
        simp only [X, S.eventFlip_eventFlip]; exact add_comm _ _
      have hsum : γv v * rc v + γv (S.eventFlip v) * rc (S.eventFlip v) =
          g.1.1 (.inr v) + g.1.1 (.inr (S.eventFlip v)) := by
        obtain ⟨⟨c, b⟩, l⟩ := v
        have hcb := colourBelow_succ_pair (c, b) l g
        have hD : g.1.1 (.inr ⟨(c, b), l⟩) + g.1.1 (.inr ⟨(c, !b), l⟩) =
            L.colourBelow c l.castSucc g + L.colourBelow c l.succ g := by
          rw [hcb, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        simp only [γv, rc, Marks.eventFlip, Frame.flip_apply]
        have hval' : ∀ i, i = l.castSucc ∨ i = l.succ → L.InRun c i →
            L.colourBelow c i g = L.runColour c l g := fun i hi h => (runColour_eq g hi h).symm
        have hzero : ∀ i, ¬ L.InRun c i → L.colourBelow c i g = 0 := fun i h =>
          L.colourBelow_eq_zero g c i (.inl h)
        by_cases hk : L.OnCurve (c, b) l <;> by_cases hk' : L.OnCurve (c, !b) l
        · rw [if_pos hk, if_pos hk', g.2.2.2.1 (.inr ⟨(c, b), l⟩) hk,
            g.2.2.2.1 (.inr ⟨(c, !b), l⟩) hk', one_mul, CharTwo.add_self_eq_zero, add_zero]
        all_goals simp only [hk, hk', if_true, if_false, one_mul, zero_mul, add_zero, zero_add]
        all_goals rw [← sub_eq_zero]
        all_goals rw [hD]
        · have hne : ¬ (L.InRun c l.castSucc ↔ L.InRun c l.succ) := by
            rw [L.inRun_succ_iff]
            have : L.IsRunEnd c l := by
              cases b <;> simp only [IsRunEnd] <;> intro e
              exacts [hk' (e.1 hk), hk' (e.2 hk)]
            tauto
          by_cases hc : L.InRun c l.castSucc
          · rw [hval' _ (.inl rfl) hc, hzero _ fun h => hne (iff_of_true hc h), add_zero, sub_self]
          · rw [hzero _ hc, hval' _ (.inr rfl) (not_not.1 fun h => hne (iff_of_false hc h)),
              zero_add, sub_self]
        · have hne : ¬ (L.InRun c l.castSucc ↔ L.InRun c l.succ) := by
            rw [L.inRun_succ_iff]
            have : L.IsRunEnd c l := by
              cases b <;> simp only [IsRunEnd] <;> intro e
              exacts [hk (e.2 hk'), hk (e.1 hk')]
            tauto
          by_cases hc : L.InRun c l.castSucc
          · rw [hval' _ (.inl rfl) hc, hzero _ fun h => hne (iff_of_true hc h), add_zero, sub_self]
          · rw [hzero _ hc, hval' _ (.inr rfl) (not_not.1 fun h => hne (iff_of_false hc h)),
              zero_add, sub_self]
        · have hno : ∀ i, i = l.castSucc ∨ i = l.succ → ¬ L.InRun c i := fun i hi h => by
            obtain ⟨s, hs⟩ := exists_region_of_inRun h
            have := (inRun_of_region (c, s) l hi hs).2
            cases b <;> cases s
            exacts [hk this, hk' this, hk' this, hk this]
          rw [hzero _ (hno _ (.inl rfl)), hzero _ (hno _ (.inr rfl)), add_zero, sub_zero]
      rw [hXX]
      linear_combination X v * hsum
    · simpa [Marks.eventFlip, Frame.flip_apply, Prod.ext_iff] using congrArg Sigma.fst h
  rw [htel, add_zero, hX]
  have hface : ∑ p : S.FaceItem, g.1.1 p * f (.inl (.inl (.inl p))) = 0 :=
    Finset.sum_involution (fun p _ => S.faceMate p) (fun p _ => by
      rw [(g.2.1 p).1, ← hf _ _ (.inl ⟨p, rfl, rfl⟩), CharTwo.add_self_eq_zero])
      (fun p _ _ => S.faceMate_ne p) (fun _ _ => Finset.mem_univ _) fun p _ => S.faceMate_mate p
  have hhole : ∑ q : S.HoleItem, g.1.2 q * f (.inl (.inl (S.holeBottom q))) = 0 :=
    Finset.sum_involution (fun q _ => S.holeMate q) (fun q _ => by
      rw [(g.2.2.1 q).1, ← hf _ _ (.inr (.inr ⟨q, rfl, rfl⟩)), CharTwo.add_self_eq_zero])
      (fun q _ _ => S.holeMate_ne q) (fun _ _ => Finset.mem_univ _) fun q _ => S.holeMate_mate q
  rw [Fintype.sum_sum_type] at hface hhole
  simp only [colour_endpoint, hletter, zero_mul, Finset.sum_const_zero, zero_add, hsw,
    Marks.holeBottom, Sum.elim_inr] at hface hhole
  simp only [X, mul_add, Finset.sum_add_distrib, hface, hhole, add_zero]

end Leaf

end Canon.Flyping
