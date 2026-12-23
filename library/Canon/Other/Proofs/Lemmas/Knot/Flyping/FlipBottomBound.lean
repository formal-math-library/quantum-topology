import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipImage
import Canon.Other.Proofs.Lemmas.Knot.Flyping.CycleCount
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipHit
import Canon.Other.Proofs.Lemmas.Knot.Flyping.JumpPairing

/-!
# The lower sphere after a flip, with colours

The jumps of a colour without switches along the chords of the curve of a leaf are cycles among
the ties of the flip, and only colours without jumps come from the classes of the flip. So the
flipped lower sphere, with the circles cut off, has one curve more than the old one, less the
chords of the curve in black faces, and two more for each dimension of jumps.

## Main results

* `Canon.Flyping.Leaf.numBottom_add_le`
-/

namespace Canon.Flyping.Leaf

open Relation Classical Module

variable {C : Type} {F : Frame C} {S : State F} {L : Leaf S} [Fintype C] (hF : F.IsSpherical)
  (hS : S.IsNonCrossing) {T : S.TopRegion} {γ : S.TopNode}
  (hL : ∀ g, L.Region g ↔ S.regionAt g = T) (hγ : S.IsBoundary T γ)

include hL hγ in
omit [Fintype C] in
/-- A chain in white faces lies in one class of the flip. -/
theorem tie_faceChain {p q : S.FaceItem} (h : EqvGen L.FaceChain p q) :
    S.Tie T γ (.inl (.inl (.inl p))) (.inl (.inl (.inl q))) :=
  Quotient.exact (apply_faceChain (fun p => Quotient.mk (EqvGen.setoid
      (S.FlipStep T γ (S.bandTies T))) (.inl (.inl (.inl p))))
    (fun p => (Quotient.sound (State.tie_faceMate hγ p)).symm)
    (fun p => (Quotient.sound (EqvGen.trans _ _ _ (State.tie_faceMate hγ p)
      (by simpa only [S.faceMate_mate] using tie_faceMate_partner hL hγ (S.faceMate p)))).symm) h)

include hL hγ in
/-- A chain in black faces lies in one class of the flip. -/
theorem tie_holeChain {p q : S.HoleItem} (h : EqvGen L.HoleChain p q) :
    S.Tie T γ (.inl (.inl (S.holeBottom p))) (.inl (.inl (S.holeBottom q))) :=
  Quotient.exact (apply_holeChain (fun p => Quotient.mk (EqvGen.setoid
      (S.FlipStep T γ (S.bandTies T))) (.inl (.inl (S.holeBottom p))))
    (fun p => (Quotient.sound (State.tie_holeMate hγ p)).symm)
    (fun p => (Quotient.sound (EqvGen.trans _ _ _ (State.tie_holeMate hγ p)
      (by simpa only [S.holeMate_mate] using tie_holeMate_partner hL hγ (S.holeMate p)))).symm) h)

omit [Fintype C] in
/-- The jump at an item on the curve is the sum of the colours at the two ends of its chord. -/
theorem colourJump_apply (g : L.colours) (x : S.FaceItem ⊕ S.HoleItem) :
    L.colourJump g x = if L.Curve (Sum.elim Sum.inl S.holeTop x) then
      L.itemColour x g + L.itemColour (Sum.map S.faceMate S.holeMate x) g else 0 := by
  rw [colourJump, LinearMap.pi_apply]
  split_ifs <;> rfl

omit [Fintype C] in
/-- The jumps at the two ends of a chord are the same. -/
theorem colourJump_mate (g : L.colours) (x : S.FaceItem ⊕ S.HoleItem) :
    L.colourJump g (Sum.map S.faceMate S.holeMate x) = L.colourJump g x := by
  rw [colourJump_apply, colourJump_apply]
  rcases x with p | q
  · simp only [Sum.map_inl, Sum.elim_inl, S.faceMate_mate]
    exact if_congr (L.curve_faceMate p) (add_comm _ _) rfl
  · simp only [Sum.map_inr, Sum.elim_inr, S.holeMate_mate]
    exact if_congr (L.curve_holeMate q) (add_comm _ _) rfl

include hF hS hL hγ in
/-- A colour has no jumps when it has none at one end of each chord of the curve. -/
theorem colourJump_eq_zero_of_chords (g : L.colours)
    (h : ∀ i : S.LeafChord T, L.colourJump g (Sum.map Subtype.val Subtype.val i) = 0) :
    L.colourJump g = 0 := by
  funext x
  by_cases hx : L.Curve (Sum.elim Sum.inl S.holeTop x)
  swap
  · simp [colourJump, hx]
  have hT : S.regionAt (S.before x) = T ∨ S.regionAt (S.after x) = T := by
    rcases x with p | q <;> exact (hγ _).1 ((curve_iff_node hF hS hL hγ _).1 hx)
  rcases hT with hT | hT <;> rcases x with p | q
  · exact h (.inl ⟨p, hT⟩)
  · exact h (.inr ⟨q, hT⟩)
  · rw [← colourJump_mate]
    exact h (.inl ⟨S.faceMate p, (S.regionAt_of_faceStep
      (g := S.faceBefore (S.faceMate p)) (g' := S.faceAfter p)
      (.inr ⟨S.faceMate p, rfl, by rw [S.faceMate_mate]⟩)).trans hT⟩)
  · rw [← colourJump_mate]
    exact h (.inr ⟨S.holeMate q, (S.regionAt_of_holeStep
      (g := S.holeBefore (S.holeMate q)) (g' := S.holeAfter q)
      (.inr ⟨S.holeMate q, rfl, by rw [S.holeMate_mate]⟩)).trans hT⟩)

include hF hS hL hγ in
/-- A colour without switches has no jumps if off the curve it is
the value of a function on the classes of the flip that vanishes at the nodes of the crossings
that become bands. -/
theorem colourJump_eq_zero (g : L.colours) (hg : L.switch g = 0)
    (f : S.Point ⊕ S.RegionPiece T → ZMod 2) (htie : ∀ a b, S.Tie T γ a b → f a = f b)
    (hface : ∀ p, ¬ L.Curve (.inl p) → f (.inl (.inl (.inl p))) = g.1.1 p)
    (hhole : ∀ q, ¬ L.Curve (S.holeTop q) → f (.inl (.inl (S.holeBottom q))) = g.1.2 q)
    (hband : ∀ k : C × Bool, L.BecomesBand k.1 → f (S.flipNode T k 0) = 0) :
    L.colourJump g = 0 := by
  obtain ⟨hsw, hletter⟩ := colour_switch hg
  have hnode : ∀ k i, S.OnLeaf T k i → f (S.flipNode T k i) = L.colourBelow k.1 i g := by
    intro k i hi
    have hzero : ∀ hB : L.BecomesBand k.1,
        f (S.flipNode T k 0) = L.colourBelow k.1 0 g := fun hB =>
      (hband k hB).trans (L.colourBelow_zero _ _).symm
    rcases (S.band k.1).eq_false_or_eq_true.symm with hb | hb
    swap
    · rw [S.fin_eq_zero_of_band hb i]
      exact hzero (.inl hb)
    refine L.forall_inRun (fun i => f (S.flipNode T k i) = L.colourBelow k.1 i g)
      (fun l i hl hil hr => ?_) (fun hB _ => hzero hB) (fun l hl hr => ?_) i
      (inRun_of_onLeaf hL hb hi)
    · have hstep := colourBelow_succ_pair k l g
      have hne : ¬ (L.InRun k.1 l.castSucc ↔ L.InRun k.1 l.succ) := by
        rw [L.inRun_succ_iff]; tauto
      have hval : L.colourBelow k.1 i g =
          g.1.1 (.inr ⟨k, l⟩) + g.1.1 (.inr ⟨(k.1, !k.2), l⟩) := by
        rcases hil with rfl | rfl
        · have := L.colourBelow_eq_zero g k.1 l.succ (.inl fun h => hne (iff_of_true hr h))
          rw [this] at hstep
          exact CharTwo.add_eq_zero.1 hstep.symm
        · have := L.colourBelow_eq_zero g k.1 l.castSucc (.inl fun h => hne (iff_of_true h hr))
          rw [this, zero_add] at hstep
          exact hstep
      rw [hval, ← htie _ _ (State.tie_event_node k l hil (L.onLeaf_of_inRun hL hr))]
      by_cases hw' : L.Curve (.inl (.inr ⟨(k.1, !k.2), l⟩))
      · have hk : ¬ L.Curve (.inl (.inr ⟨k, l⟩)) := by
          intro hk
          refine hl ?_
          obtain ⟨c, b⟩ := k
          cases b
          exacts [iff_of_true hk hw', iff_of_true hw' hk]
        rw [g.2.2.2.1 _ hw', add_zero, ← hsw ⟨k, l⟩]
        exact hhole (.inr ⟨k, l⟩) hk
      · have hk : L.Curve (.inl (.inr ⟨k, l⟩)) := by
          by_contra hk
          refine hl ?_
          obtain ⟨c, b⟩ := k
          cases b
          exacts [iff_of_false hk hw', iff_of_false hw' hk]
        rw [g.2.2.2.1 _ hk, zero_add]
        exact hface _ hw'
    · have hr' : L.InRun k.1 l.succ := (L.inRun_succ_iff k.1 l).2 fun e => hl (e.1 hr)
      have e₁ := htie _ _ (State.tie_event_node (γ := γ) k l (.inl rfl) (L.onLeaf_of_inRun hL hr))
      have e₂ := htie _ _ (State.tie_event_node (γ := γ) k l (.inr rfl) (L.onLeaf_of_inRun hL hr'))
      rw [← e₁, ← e₂, colourBelow_succ_eq g hr hr']
  have hlink : L.IsLinkClosed T γ fun a => f a = 0 :=
    { tie := fun a b ha hab => (htie _ _ hab).symm.trans ha
      endpoint := fun e he => by
        rw [hface (.inl e) (mt (curve_iff_node hF hS hL hγ _).1 he), colour_endpoint]
      letter := fun l hl =>
        (hhole (.inl l) (mt (curve_iff_node hF hS hL hγ _).1 hl)).trans (hletter l)
      node := hband
      endNode := fun k i hi ho => by
        rw [hnode k i ho]
        rcases hi with rfl | rfl
        exacts [L.colourBelow_zero _ _, L.colourBelow_eq_zero g _ _ (.inr rfl)] }
  -- at an event on the curve the colour is that of its run
  have hevent : ∀ k l, L.OnCurve k l →
      f (.inl (.inl (.inl (.inr ⟨(k.1, !k.2), l⟩)))) = L.runColour k.1 l g ∧
        f (.inl (.inl (.inl (.inr ⟨k, l⟩)))) = L.runColour k.1 l g := by
    intro k l hk
    obtain ⟨i, hi, hr⟩ : ∃ i, (i = l.castSucc ∨ i = l.succ) ∧ L.InRun k.1 i := by
      have := (L.onCurve_iff k l).1 hk
      by_cases h : L.Region (.corner k l.castSucc)
      · exact ⟨_, .inl rfl, (inRun_of_region k l (.inl rfl) h).1⟩
      · exact ⟨_, .inr rfl, (inRun_of_region k l (.inr rfl) (by tauto)).1⟩
    have key : ∀ b, f (.inl (.inl (.inl (.inr ⟨(k.1, !b), l⟩)))) = L.runColour k.1 l g := by
      intro b
      have ho := L.onLeaf_of_inRun hL (k := (k.1, b)) hr
      rw [runColour_eq g hi hr, ← hnode (k.1, b) i ho]
      exact htie _ _ (State.tie_event_node (k.1, b) l hi ho)
    refine ⟨key k.2, ?_⟩
    obtain ⟨c, b⟩ := k
    cases b
    exacts [key true, key false]
  have hitem : ∀ x : S.FaceItem ⊕ S.HoleItem, L.Curve (Sum.elim Sum.inl S.holeTop x) →
      L.itemColour x g =
        f (.inl (.inl (Sum.elim Sum.inl S.holeBottom x))) := by
    rintro ((e | ⟨k, l⟩) | (e | ⟨k, l⟩)) hx
    · exact (mem_endpoint hL hγ hlink hF e).symm
    · exact (hevent k l hx).2.symm
    · exact (mem_letter hL hγ hlink hF e).symm
    · exact (hevent k l hx).1.symm
  funext x
  simp only [colourJump, LinearMap.pi_apply, Pi.zero_apply]
  split_ifs with hx
  · rw [LinearMap.add_apply, hitem x hx]
    rcases x with p | q
    · rw [hitem (Sum.map S.faceMate S.holeMate (.inl p)) ((L.curve_faceMate p).2 hx)]
      exact CharTwo.add_eq_zero.2 (htie _ _ (State.tie_faceMate hγ p))
    · rw [hitem (Sum.map S.faceMate S.holeMate (.inr q)) ((L.curve_holeMate q).2 hx)]
      exact CharTwo.add_eq_zero.2 (htie _ _ (State.tie_holeMate hγ q))
  · rfl

include hF hL hγ in
/-- Every class of a flip is met by what meets all that the flip keeps, but those of the pieces of
band faces, one for each face. -/
theorem classCount_le_card_add_bandFace {Y : Type*} (φ : Y → S.Point ⊕ S.RegionPiece T)
    (hkept : ∀ a, L.IsKept T γ a → ∃ y, S.Tie T γ (φ y) a) :
    classCount (S.FlipStep T γ (S.bandTies T)) ≤
      Nat.card {q : Quotient (EqvGen.setoid (S.FlipStep T γ (S.bandTies T))) //
          ∃ y, q = Quotient.mk _ (φ y)} +
        Nat.card {w // S.IsBandFace T w} := by
  let mem : Quotient (EqvGen.setoid (S.FlipStep T γ (S.bandTies T))) → Prop :=
    fun q => ∃ y, q = Quotient.mk _ (φ y)
  have hrest : ∀ q : {q // ¬ mem q}, ∃ k h, S.IsBandFace T (F.whiteFace k) ∧
      q.1 = Quotient.mk _ (S.facePieceAt T (.corner k 0) trivial h) := by
    rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | _ a => ?_
    rcases isHit_or_bandFace hL hγ hF a with ⟨a', ha', hta⟩ | ⟨k, h, hb, rfl⟩
    · obtain ⟨y, hy⟩ := hkept a' ha'
      exact absurd ⟨y, Quotient.sound ((hta.symm _ _).trans _ _ _ (hy.symm _ _))⟩ hq
    · exact ⟨k, h, hb, rfl⟩
  choose k hk hbf hq using hrest
  -- the corners of a band face have one piece
  have hsame : ∀ a b, EqvGen (fun a b => F.whiteNext a = b) a b →
      S.IsBandFace T (F.whiteFace a) → ∀ ha hb,
        S.Tie T γ (S.facePieceAt T (.corner a 0) trivial ha)
          (S.facePieceAt T (.corner b 0) trivial hb) := by
    intro a b h
    induction h with
    | rel a b h =>
      subst h
      intro hw ha hb
      obtain ⟨hband, -, h0⟩ := hw a rfl
      have h₁ : S.FaceStep (.corner a 0) (.whiteSide (F.under.symm a) (Fin.last _)) := by
        rw [← S.fin_eq_zero_of_band hband (Fin.last _)]
        exact .inl (.under a)
      have h₂ : S.FaceStep (.whiteSide (F.under.symm a) (Fin.last _))
          (.corner (F.whiteNext a) 0) := by
        rw [show (Fin.last (S.numEnds (F.under.symm a))) = 0 from Fin.ext h0,
          ← S.whiteSide_flip_flip (F.under.symm a)]
        exact .inl (.over (Frame.flip (F.under.symm a)))
      exact .trans _ _ _ (State.tie_facePieceAt h₁ (hg' := trivial)
        (h' := (S.regionAt_of_faceStep h₁).symm.trans ha)) (State.tie_facePieceAt h₂)
    | refl a => exact fun _ _ _ => .refl _
    | symm a b h ih =>
      intro hw ha hb
      exact .symm _ _ (ih (by rwa [show F.whiteFace a = F.whiteFace b from Quotient.sound h])
        hb ha)
    | trans a b c h _ ih ih' =>
      intro hw ha hc
      have hb : S.IsBandFace T (F.whiteFace b) := by
        rwa [← show F.whiteFace a = F.whiteFace b from Quotient.sound h]
      have hb' := (hb b rfl).2.1
      exact .trans _ _ _ (ih hw ha hb') (ih' hb hb' hc)
  have hinj : Function.Injective fun q : {q // ¬ mem q} =>
      (⟨F.whiteFace (k q), hbf q⟩ : {w // S.IsBandFace T w}) := fun q q' e => by
    refine Subtype.ext ((hq q).trans (Eq.trans ?_ (hq q').symm))
    exact Quotient.sound
      (hsame _ _ (Quotient.exact (congrArg Subtype.val e)) (hbf q) (hk q) (hk q'))
  have : Finite S.FacePiece := Quotient.finite _
  have : Finite S.HolePiece := Quotient.finite _
  have := Quotient.finite (EqvGen.setoid (S.FlipStep T γ (S.bandTies T)))
  show Nat.card (Quotient (EqvGen.setoid (S.FlipStep T γ (S.bandTies T)))) ≤ _
  rw [← Nat.card_congr (Equiv.sumCompl mem), Nat.card_sum]
  exact Nat.add_le_add_left (Nat.card_le_card_of_injective _ hinj) _

include hF hS hL hγ in
/-- **The bound of the lower sphere of a flip.** With the circles cut off the pushed lower sphere
has one curve more than the old one, less the chords of the leaf's curve in black faces, and two
more for each dimension of jumps. -/
theorem numBottom_add_le :
    S.numBottom + 1 +
        2 * finrank (ZMod 2) (LinearMap.range (L.colourJump ∘ₗ (LinearMap.ker L.switch).subtype)) ≤
      L.pushed.numBottom + (Nat.card L.FaceCircle + Nat.card L.HoleCircle) +
        Nat.card {q // S.regionAt (S.holeBefore q) = T} := by
  let M := LinearMap.ker L.switch
  let jump := L.colourJump ∘ₗ M.subtype
  let d : M →ₗ[ZMod 2] (S.LeafChord T → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (Sum.map Subtype.val Subtype.val) ∘ₗ jump
  have hmerge := S.numBottom_add_card_bandFace_le hF hS (fun x hx => (hγ x).2 (.inl hx)) d
    fun g f hf => sum_colourJump_mul_eq_zero hF hS hL hγ g.1 g.2 f hf
  have hrank : finrank (ZMod 2) (LinearMap.range jump) ≤
      finrank (ZMod 2) (LinearMap.range d) := by
    have hker : LinearMap.ker d ≤ LinearMap.ker jump := fun g hg =>
      colourJump_eq_zero_of_chords hF hS hL hγ g.1 (congrFun hg)
    have := Module.Finite.equiv (LinearMap.quotKerEquivRange d).symm
    exact (LinearMap.quotKerEquivRange jump).symm.finrank_eq.trans_le <| le_of_le_of_eq
      (LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hker))
      (LinearMap.quotKerEquivRange d).finrank_eq
  -- the pushed points and the circles, in the flip
  let Y := L.pushed.Point ⊕ (L.FaceCircle ⊕ L.HoleCircle)
  let s := S.FlipStep T γ (S.bandTies T)
  let φ : Y → S.Point ⊕ S.RegionPiece T
    | .inl a => L.flipImage T a
    | .inr (.inl c) => .inl (.inl (.inl c.1.out))
    | .inr (.inr c) => .inl (.inl (S.holeBottom c.1.out))
  let w : M →ₗ[ZMod 2] (Y → ZMod 2) := LinearMap.pi fun
    | .inl (.inl (.inl p)) =>
      LinearMap.proj (L.origin p) ∘ₗ LinearMap.fst _ _ _ ∘ₗ L.colours.subtype ∘ₗ M.subtype
    | .inl _ => 0
    | .inr (.inl c) =>
      LinearMap.proj c.1.out ∘ₗ LinearMap.fst _ _ _ ∘ₗ L.colours.subtype ∘ₗ M.subtype
    | .inr (.inr c) =>
      LinearMap.proj c.1.out ∘ₗ LinearMap.snd _ _ _ ∘ₗ L.colours.subtype ∘ₗ M.subtype
  have hbottom : ∀ (g : M) x,
      w g (.inl (.inl (L.pushedMarks.holeBottom x))) = g.1.1.2 (L.holeOrigin x) := by
    intro g
    obtain ⟨-, -, -, -, -, h₆, h₇, h₈⟩ := g.1.2
    rintro (l | v)
    · exact (h₆ l).symm
    · exact (h₈ v).trans (h₇ v)
  have hface : ∀ p, ¬ L.Curve (.inl p) → ∃ y : Y,
      S.Tie T γ (φ y) (.inl (.inl (.inl p))) ∧ ∀ g : M, w g y = g.1.1.1 p := by
    intro p hp
    obtain ⟨x | c, hx⟩ := exists_face_source hp
    · exact ⟨.inl (.inl (.inl x)), tie_faceChain hL hγ hx, fun g => colour_faceChain g.1 hx⟩
    · exact ⟨.inr (.inl c), tie_faceChain hL hγ hx, fun g => colour_faceChain g.1 hx⟩
  have hhole : ∀ q, ¬ L.Curve (S.holeTop q) → ∃ y : Y,
      S.Tie T γ (φ y) (.inl (.inl (S.holeBottom q))) ∧ ∀ g : M, w g y = g.1.1.2 q := by
    intro q hq
    obtain ⟨x | c, hx⟩ := exists_hole_source hq
    · exact ⟨.inl (.inl (L.pushedMarks.holeBottom x)),
        .trans _ _ _ (tie_holeBottom hL x) (tie_holeChain hL hγ hx),
        fun g => (hbottom g x).trans (colour_holeChain g.1 hx)⟩
    · exact ⟨.inr (.inr c), tie_holeChain hL hγ hx, fun g => colour_holeChain g.1 hx⟩
  have hband : ∀ k : C × Bool, L.BecomesBand k.1 → ∃ y : Y,
      φ y = S.flipNode T k 0 ∧ ∀ g : M, w g y = 0 := fun k hk =>
    ⟨.inl (.inr ⟨k, decide_eq_true hk⟩), rfl, fun _ => rfl⟩
  have hφ : ∀ x y : Y, (∃ a a', L.pushed.BottomStep a a' ∧ x = .inl a ∧ y = .inl a') →
      EqvGen s (φ x) (φ y) := by
    rintro _ _ ⟨a, a', h, rfl, rfl⟩
    exact tie_flipImage hL hγ h
  have hw : ∀ g x y, (∃ a a', L.pushed.BottomStep a a' ∧ x = Sum.inl a ∧ y = Sum.inl a') →
      w g x = w g y := by
    rintro g _ _ ⟨a, a', h, rfl, rfl⟩
    have hval : ∀ x, w g (.inl (.inl (.inl x))) = g.1.1.1 (L.origin x) := fun x => rfl
    have hlink : ∀ e i, w g (.inl (L.pushedMarks.listPoint e i)) = 0 := fun e i => by
      unfold Marks.listPoint
      split
      · split
        · rfl
        · exact g.1.2.2.2.2.2.1 _
      · exact g.1.2.2.2.2.2.1 _
    have hlast : ∀ e, w g (.inl (L.pushedMarks.lastPoint e)) = 0 := fun e => by
      unfold Marks.lastPoint
      split
      · rfl
      · exact hlink _ _
    rcases h with ⟨p, rfl, rfl⟩ | h | ⟨q, rfl, rfl⟩
    · exact (hval p).trans ((apply_isFirstReturn L.isFirstReturn_pushedMate (g := g.1.1.1)
        (fun p => (g.1.2.1 _).2.trans (g.1.2.1 p).1) p).symm.trans (hval _).symm)
    · cases h with
      | rung l h => exact (hlink _ _).symm
      | across c h => exact (hlast _).trans (hlast _).symm
      | toBand k h => exact hlast _
    · exact (hbottom g q).trans ((apply_isFirstReturn L.isFirstReturn_pushedHoleMate (g := g.1.1.2)
        (fun q => (g.1.2.2.1 _).2.trans (g.1.2.2.1 q).1) q).symm.trans (hbottom g _).symm)
  -- a weight that comes from the flip has no jumps
  have hd : ∀ (g : M) (f : S.Point ⊕ S.RegionPiece T → ZMod 2),
      (∀ x y, s x y → f x = f y) → f ∘ φ = w g → jump g = 0 := by
    intro g f hf hfw
    have htie : ∀ {a b}, S.Tie T γ a b → f a = f b := fun h =>
      Setoid.eqvGen_le (s := Setoid.ker f) hf h
    refine colourJump_eq_zero hF hS hL hγ g.1 g.2 f (fun _ _ => htie)
      (fun p hp => ?_) (fun q hq => ?_) fun k hk => ?_
    · obtain ⟨y, hy, hy'⟩ := hface p hp
      exact (htie hy).symm.trans ((congrFun hfw y).trans (hy' g))
    · obtain ⟨y, hy, hy'⟩ := hhole q hq
      exact (htie hy).symm.trans ((congrFun hfw y).trans (hy' g))
    · obtain ⟨y, hy, hy'⟩ := hband k hk
      exact hy ▸ (congrFun hfw y).trans (hy' g)
  have : Finite S.FacePiece := Quotient.finite _
  have : Finite S.HolePiece := Quotient.finite _
  have himage := card_image_add_finrank_le (N := S.FaceItem ⊕ S.HoleItem → ZMod 2)
    (fun x y : Y => ∃ a a', L.pushed.BottomStep a a' ∧ x = .inl a ∧ y = .inl a') s φ hφ w hw
    jump hd
  rw [classCount_sum_isolated, Nat.card_sum] at himage
  have hclasses : classCount (S.FlipStep T γ (S.bandTies T)) ≤
      Nat.card {q : Quotient (EqvGen.setoid s) // ∃ x, q = Quotient.mk _ (φ x)} +
        Nat.card {w // S.IsBandFace T w} := by
    refine classCount_le_card_add_bandFace hF hL hγ φ fun a ha => ?_
    rcases ha with ⟨p, hp⟩ | ⟨q, hq⟩ | ⟨k, hk⟩
    · obtain ⟨y, hy, -⟩ := hface p (mt (curve_iff_node hF hS hL hγ _).1 hp)
      exact ⟨y, hy⟩
    · obtain ⟨y, hy, -⟩ := hhole q (mt (curve_iff_node hF hS hL hγ _).1 hq)
      exact ⟨y, hy⟩
    · obtain ⟨y, hy, -⟩ := hband k hk
      exact ⟨y, hy ▸ .refl _⟩
  change S.numBottom + 1 + 2 * finrank (ZMod 2) (LinearMap.range jump) ≤ _
  have : classCount L.pushed.BottomStep = L.pushed.numBottom := rfl
  omega

end Canon.Flyping.Leaf
