import Canon.Other.Proofs.Lemmas.Knot.Flyping.ColourChains
import Canon.Other.Proofs.Lemmas.Knot.Flyping.CycleCount
import Canon.Other.Proofs.Lemmas.Knot.Flyping.TopImage

/-!
# The curves of the upper sphere after a flip

The pairs of joined or cancelled points tie the curves off the curve of a leaf, less one for each
independent switch of colours. The classes so got are those of the pushed upper sphere and of the
chains from which nothing comes, and of these there are as many more as there are independent
switches.

## Main results

* `Canon.Flyping.Leaf.two_mul_numTop_add_le`
-/

namespace Canon.Flyping.Leaf

open Relation Module

variable {C : Type} {F : Frame C} {S : State F} {L : Leaf S}

/-- The classes of the pushed upper sphere and of the circles, as points off the curve. -/
noncomputable def sourcePoint : L.pushedMarks.TopPoint ⊕ (L.FaceCircle ⊕ L.HoleCircle) →
    {a : S.TopPoint // ¬ L.Curve a}
  | .inl a => L.topImage a
  | .inr (.inl c) => ⟨.inl c.1.out, (c.2 _ c.1.out_eq).1⟩
  | .inr (.inr c) => ⟨S.holeTop c.1.out, (c.2 _ c.1.out_eq).1⟩

/-- A chain in a white face stays in one class. -/
theorem topClass_faceChain {p p' : S.FaceItem} (h : EqvGen L.FaceChain p p') :
    L.topClass (.inl p) = L.topClass (.inl p') :=
  apply_faceChain (fun p => L.topClass (.inl p)) topClass_faceMate topClass_partner h

/-- A chain in a black face stays in one class. -/
theorem topClass_holeChain {q q' : S.HoleItem} (h : EqvGen L.HoleChain q q') :
    L.topClass (S.holeTop q) = L.topClass (S.holeTop q') :=
  apply_holeChain (fun q => L.topClass (S.holeTop q)) topClass_holeMate topClass_holePartner h

/-- Every class of arcs off the curve is met. -/
theorem exists_sourcePoint (a : {a : S.TopPoint // ¬ L.Curve a}) :
    ∃ x, EqvGen L.TopTie a (sourcePoint x) := by
  have hhole : ∀ q, ∀ hq : ¬ L.Curve (S.holeTop q),
      ∃ x, EqvGen L.TopTie ⟨S.holeTop q, hq⟩ (sourcePoint x) := by
    intro q hq
    obtain ⟨x | c, hx⟩ := exists_hole_source hq
    · refine ⟨.inl (L.pushedMarks.holeTop x), topTie_of_topClass_eq ?_⟩
      show L.topClass (S.holeTop q) = L.topClass (L.topImage _).1
      rw [topImage_holeTop]
      exact (topClass_holeChain hx).symm
    · exact ⟨.inr (.inr c), topTie_of_topClass_eq (topClass_holeChain hx).symm⟩
  obtain ⟨p | l, ha⟩ := a
  · obtain ⟨x | c, hx⟩ := exists_face_source ha
    · exact ⟨.inl (.inl x), topTie_of_topClass_eq (topClass_faceChain hx).symm⟩
    · exact ⟨.inr (.inl c), topTie_of_topClass_eq (topClass_faceChain hx).symm⟩
  · exact hhole (.inl l) ha

/-- A side of an event that comes to an edge has no colour. -/
theorem colour_slot_event (g : L.colours) {t : (e : C × Bool) × Fin (L.slots e).card}
    {v : S.Event} (h : L.slotOrigin (.inl t) = .inr v) : g.1.1 (.inr v) = 0 := by
  obtain ⟨-, -, -, -, h₅, -⟩ := g.2
  have hs := L.slotOrigin_spec (.inl t)
  rw [h] at hs
  obtain ⟨x | w, hx⟩ := L.exists_origin (p := .inr v) hs.1 (hs.2 v rfl)
  · rw [← hx]
    exact h₅ _
  · have : L.slotOrigin (.inr w) = L.slotOrigin (.inl t) := by
      rw [h]
      exact congrArg Sum.inr (Sum.inr_injective hx)
    cases L.slotOrigin_injective this

/-- The two colours at an origin of a point of a black face agree. -/
theorem colour_origin (g : L.colours) (v : L.pushedMarks.Event) :
    g.1.1 (L.origin (.inr v)) = g.1.2 (L.holeOrigin (.inr v)) := g.2.2.2.2.2.2.2.1 v

/-- A moved point is off the curve. -/
theorem not_curve_of_moved {q : S.HoleItem} (h : L.holePartner q ≠ q) :
    ¬ L.Curve (S.holeTop q) := by
  have : ∃ r, L.HoleJoined q r := by
    by_contra hno
    exact h (dif_neg hno)
  obtain ⟨r, ⟨e, _, _, rfl, -⟩ | ⟨e, _, _, -, rfl⟩ | ⟨v, w, rfl, -, hvw⟩⟩ := this
  · exact (L.slotOrigin_spec _).1
  · exact (L.slotOrigin_spec _).1
  · exact hvw.elim (fun hj => (L.not_curve_of_isJoin hj).1) fun hj => (L.not_curve_of_isJoin hj).2

/-- The switch is zero where nothing is joined or cancelled. -/
theorem switch_eq_zero (g : L.colours) {q : S.HoleItem} (h : L.holePartner q = q) :
    L.switch g q = 0 := by
  obtain ⟨-, -, h₃, h₄, -, h₆, -, -⟩ := g.2
  show g.1.2 q + Sum.elim (fun _ => 0) (fun v => g.1.1 (.inr v)) q = 0
  by_cases hc : L.Curve (S.holeTop q)
  · rw [h₄ q hc]
    rcases q with l | v
    · simp
    · simp [h₃ _ hc]
  obtain ⟨x, rfl⟩ := (L.holePartner_eq_self_iff hc).2 h
  rcases x with l | w
  · rw [h₆ l, zero_add]
    rcases hq : L.holeOrigin (.inl l) with l' | v
    · rfl
    · exact colour_slot_event g hq
  · show g.1.2 (L.holeOrigin (.inr w)) + g.1.1 (L.origin (.inr w)) = 0
    rw [colour_origin g w]
    exact CharTwo.add_self_eq_zero _

/-- The switch is the same at the two points of a pair. -/
theorem switch_holePartner (g : L.colours) (q : S.HoleItem) :
    L.switch g (L.holePartner q) = L.switch g q := by
  by_cases h : ∃ r, L.HoleJoined q r
  swap
  · rw [show L.holePartner q = q from dif_neg h]
  obtain ⟨r, hr⟩ := h
  rw [L.holePartner_eq hr]
  have h₂ := (g.2.2.1 q).2
  rw [L.holePartner_eq hr] at h₂
  show g.1.2 r + _ = g.1.2 q + _
  rw [h₂]
  congr 1
  have hslot : ∀ {e : C × Bool} (i : Fin (L.slots e).card),
      Sum.elim (fun _ => (0 : ZMod 2)) (fun v => g.1.1 (.inr v))
        (L.slotOrigin (.inl ⟨e, i⟩)) = 0 := by
    intro e i
    rcases hq : L.slotOrigin (.inl ⟨e, i⟩) with l | v
    · rfl
    · exact colour_slot_event g hq
  rcases hr with ⟨e, _, _, rfl, rfl⟩ | ⟨e, _, _, rfl, rfl⟩ | ⟨v, w, rfl, rfl, hvw⟩
  · rw [hslot, hslot]
  · rw [hslot, hslot]
  · have h₁ := (g.2.1 (.inr v)).2
    rw [L.partner_eq hvw] at h₁
    exact h₁

variable [Fintype C]

/-- Functions on the arcs off the curve are orthogonal to the switch. -/
theorem sum_switch_mul (g : L.colours) (f : S.TopPoint → ZMod 2)
    (hf : ∀ a b, S.TopStep (.inl a) (.inl b) → f a = f b) :
    ∑ q, L.switch g q * f (S.holeTop q) = 0 := by
  classical
  have two : ∀ {I : Type} [Fintype I] (m : I → I), m.Involutive → (∀ i, m i ≠ i) →
      ∀ u : I → ZMod 2, (∀ i, u (m i) = u i) → ∑ i, u i = 0 := fun m hm hne u hu =>
    Finset.sum_involution (fun i _ => m i) (fun i _ => by rw [hu]; exact CharTwo.add_self_eq_zero _)
      (fun i _ _ => hne i) (fun i _ => Finset.mem_univ _) fun i _ => hm i
  have hhole := two S.holeMate S.holeMate_mate S.holeMate_ne
    (fun q => g.1.2 q * f (S.holeTop q)) fun q => by
      rw [(g.2.2.1 q).1, hf _ _ (.inr (.inr ⟨q, rfl, rfl⟩))]
  have hface := two S.faceMate S.faceMate_mate S.faceMate_ne
    (fun p => g.1.1 p * f (.inl p)) fun p => by
      rw [(g.2.1 p).1, hf _ _ (.inl ⟨p, rfl, rfl⟩)]
  rw [Fintype.sum_sum_type] at hhole hface
  simp only [colour_endpoint, zero_mul, Finset.sum_const_zero, zero_add] at hface
  show ∑ q, (g.1.2 q + Sum.elim (fun _ => 0) (fun v => g.1.1 (.inr v)) q) * f (S.holeTop q) = 0
  rw [Fintype.sum_sum_type]
  simp only [add_mul, Finset.sum_add_distrib, Sum.elim_inl, Sum.elim_inr, add_zero]
  rw [← add_assoc, hhole, zero_add]
  exact hface

variable {T : S.TopRegion} {γ : S.TopNode}

/-- The pairs tie the curves off the curve into classes, less one for each switch. -/
theorem two_mul_numTop_add_finrank_le (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    (hL : ∀ g, L.Region g ↔ S.regionAt g = T) (hγ : S.IsBoundary T γ) :
    2 * S.numTop + 2 * finrank (ZMod 2) (LinearMap.range L.switch) ≤
      2 * (classCount L.TopTie + 1) + Nat.card {q // L.holePartner q ≠ q} := by
  classical
  let base : {a : S.TopPoint // ¬ L.Curve a} → {a // ¬ L.Curve a} → Prop :=
    fun a b => S.TopStep (.inl a.1) (.inl b.1)
  have hbase : classCount base + 1 = S.numTop := by
    have key := S.classCount_topStep_ne_add_one γ
    have e : (fun a : S.TopPoint => (⟦a⟧ : S.TopNode) ≠ γ) = fun a => ¬ L.Curve a :=
      funext fun a => propext (not_congr (curve_iff_node hF hS hL hγ a).symm)
    revert key
    show classCount (fun a b : Subtype (fun a : S.TopPoint => (⟦a⟧ : S.TopNode) ≠ γ) =>
      S.TopStep (.inl a.1) (.inl b.1)) + 1 = _ → _
    rw [e]
    exact id
  let M := {q // L.holePartner q ≠ q}
  let mate : M → M := fun q => ⟨L.holePartner q, fun h => q.2 (by
    rw [L.holePartner_holePartner] at h
    exact h.symm)⟩
  have hinv : mate.Involutive := fun q => Subtype.ext (L.holePartner_holePartner q)
  obtain ⟨half, hhalf, hcard⟩ := exists_half mate hinv fun q h => q.2 (congrArg Subtype.val h)
  let pt : M → {a : S.TopPoint // ¬ L.Curve a} := fun q => ⟨S.holeTop q.1, not_curve_of_moved q.2⟩
  let res : (S.HoleItem → ZMod 2) →ₗ[ZMod 2] (half → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) fun i => i.1.1
  have hd : ∀ g, ∀ f : {a : S.TopPoint // ¬ L.Curve a} → ZMod 2,
      (∀ x y, base x y → f x = f y) →
      ∑ i : half, (res ∘ₗ L.switch) g i * (f (pt i.1) + f (pt (mate i.1))) = 0 := by
    intro g f hf
    let f' : S.TopPoint → ZMod 2 := fun a => if h : L.Curve a then 0 else f ⟨a, h⟩
    have hall := sum_switch_mul g f' fun a b hab => by
      by_cases ha : L.Curve a
      · simp [f', ha, (L.curve_step _ _ hab).1 ha]
      · simp [f', ha, mt (L.curve_step _ _ hab).2 ha]
        exact hf _ _ hab
    rw [← Fintype.sum_subtype_add_sum_subtype (fun q => L.holePartner q ≠ q),
      Finset.sum_eq_zero (s := (Finset.univ : Finset {q // ¬ L.holePartner q ≠ q}))
        (fun q _ => by rw [switch_eq_zero g (not_not.1 q.2), zero_mul]), add_zero] at hall
    refine Eq.trans ?_ ((sum_half mate hinv hhalf hcard (fun q : M => L.switch g q.1)
      (fun q : M => f' (S.holeTop q.1)) fun q => switch_holePartner g q.1).symm.trans
        ((Finset.sum_congr rfl fun q _ => mul_comm _ _).trans hall))
    rw [← Finset.sum_coe_sort half]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f', dif_neg (not_curve_of_moved i.1.2), dif_neg (not_curve_of_moved (mate i.1).2)]
    rfl
  have hmerge := classCount_add_finrank_le base (fun i : half => pt i.1)
    (fun i : half => pt (mate i.1)) (res ∘ₗ L.switch) hd
  have hker : LinearMap.ker L.switch = LinearMap.ker (res ∘ₗ L.switch) := by
    refine le_antisymm (LinearMap.ker_le_ker_comp _ _) fun g hg => LinearMap.mem_ker.2 ?_
    have hz : ∀ i : half, L.switch g i.1.1 = 0 := fun i => congrFun (LinearMap.mem_ker.1 hg) i
    funext q
    by_cases hq : L.holePartner q = q
    · exact switch_eq_zero g hq
    · rcases hhalf ⟨q, hq⟩ with h | h
      · exact hz ⟨_, h⟩
      · rw [← switch_holePartner g q]
        exact hz ⟨_, h⟩
  have hrank : finrank (ZMod 2) (LinearMap.range L.switch) =
      finrank (ZMod 2) (LinearMap.range (res ∘ₗ L.switch)) :=
    (L.switch.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans
      (res ∘ₗ L.switch).quotKerEquivRange)).finrank_eq
  have hfine : ∀ x y, L.TopTie x y → EqvGen
      (fun x y => base x y ∨ ∃ i : half, pt i.1 = x ∧ pt (mate i.1) = y) x y := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ (h | ⟨q, rfl, rfl⟩)
    · exact .rel _ _ (.inl h)
    by_cases hq : L.holePartner q = q
    · simp only [hq]
      exact .refl _
    rcases hhalf ⟨q, hq⟩ with h | h
    · exact .rel _ _ (.inr ⟨⟨_, h⟩, rfl, rfl⟩)
    · refine .symm _ _ (.rel _ _ (.inr ⟨⟨_, h⟩, rfl, ?_⟩))
      exact Subtype.ext (congrArg S.holeTop (L.holePartner_holePartner q))
  have hle := classCount_le_of_forall hfine
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hmerge
  rw [← hbase, hrank, show Nat.card {q // L.holePartner q ≠ q} = 2 * half.card from
    Nat.card_eq_fintype_card.trans hcard.symm]
  omega

/-- The classes so tied are met by the pushed upper sphere and by the circles, with one to spare
for each switch. -/
theorem classCount_topTie_add_finrank_le :
    classCount L.TopTie + finrank (ZMod 2) (LinearMap.range L.switch) ≤
      L.pushed.numTop + Nat.card L.FaceCircle + Nat.card L.HoleCircle := by
  classical
  let r : L.pushedMarks.TopPoint ⊕ (L.FaceCircle ⊕ L.HoleCircle) →
      L.pushedMarks.TopPoint ⊕ (L.FaceCircle ⊕ L.HoleCircle) → Prop := fun x y =>
    ∃ a a', L.pushed.TopStep (.inl a) (.inl a') ∧ x = .inl a ∧ y = .inl a'
  let colour : L.pushedMarks.TopPoint ⊕ (L.FaceCircle ⊕ L.HoleCircle) →
      (S.FaceItem → ZMod 2) × (S.HoleItem → ZMod 2) → ZMod 2
    | .inl (.inl p) => fun g => g.1 (L.origin p)
    | .inl (.inr l) => fun g => g.2 (L.holeOrigin (.inl l))
    | .inr (.inl c) => fun g => g.1 c.1.out
    | .inr (.inr c) => fun g => g.2 c.1.out
  let w : L.colours →ₗ[ZMod 2]
      (L.pushedMarks.TopPoint ⊕ (L.FaceCircle ⊕ L.HoleCircle) → ZMod 2) :=
    { toFun := fun g x => colour x g.1
      map_add' := fun g g' => funext fun x => by
        rcases x with (p | l) | (c | c) <;> rfl
      map_smul' := fun t g => funext fun x => by
        rcases x with (p | l) | (c | c) <;> rfl }
  have hw_hole : ∀ g q, w g (.inl (L.pushedMarks.holeTop q)) = g.1.2 (L.holeOrigin q) := by
    rintro g (l | v)
    exacts [rfl, colour_origin g v]
  have hw_link : ∀ g a b, L.pushedMarks.TopLink (.inl a) (.inl b) →
      w g (.inl a) = 0 ∧ w g (.inl b) = 0 := by
    intro g a b h
    have hlist : ∀ e i, ∀ a, L.pushedMarks.listPoint e i = .inl a → w g (.inl a) = 0 := by
      intro e i a ha
      unfold Marks.listPoint at ha
      split_ifs at ha <;> cases ha <;> exact g.2.2.2.2.2.1 _
    have hfirst : ∀ e a, L.pushedMarks.firstPoint e = .inl a → w g (.inl a) = 0 := by
      intro e a ha
      unfold Marks.firstPoint at ha
      split_ifs at ha
      · cases ha
        exact g.2.2.2.2.2.2.1 _
      · exact hlist _ _ _ ha
    generalize hA : (Sum.inl a : L.pushedMarks.Point) = A at h
    generalize hB : (Sum.inl b : L.pushedMarks.Point) = B at h
    cases h with
    | rung l hl =>
      cases hA
      exact ⟨g.2.2.2.2.2.2.1 _, hlist _ _ _ hB.symm⟩
    | across c hc => exact ⟨hfirst _ _ hA.symm, hfirst _ _ hB.symm⟩
  have hw : ∀ g x y, r x y → w g x = w g y := by
    rintro g _ _ ⟨a, b, h, rfl, rfl⟩
    rcases h with ⟨p, ha, hb⟩ | h | ⟨q, ha, hb⟩
    · cases ha
      cases hb
      exact (apply_isFirstReturn L.isFirstReturn_pushedMate (g := g.1.1)
        (fun p => (g.2.1 _).2.trans (g.2.1 p).1) p).symm
    · obtain ⟨ha, hb⟩ := hw_link g a b h
      rw [ha, hb]
    · cases ha
      cases hb
      refine (hw_hole g q).trans (Eq.trans ?_ (hw_hole g (L.pushedHoleMate q)).symm)
      exact (apply_isFirstReturn L.isFirstReturn_pushedHoleMate (g := g.1.2)
        (fun q => (g.2.2.1 _).2.trans (g.2.2.1 q).1) q).symm
  have hφ : ∀ x y, r x y → EqvGen L.TopTie (sourcePoint x) (sourcePoint y) := by
    rintro _ _ ⟨a, b, h, rfl, rfl⟩
    exact topTie_topImage h
  have hd : ∀ g, ∀ f : {a : S.TopPoint // ¬ L.Curve a} → ZMod 2,
      (∀ x y, L.TopTie x y → f x = f y) → f ∘ sourcePoint = w g → L.switch g = 0 := by
    intro g f hf hfw
    let fbar : Quotient (EqvGen.setoid L.TopTie) → ZMod 2 :=
      Quotient.lift f fun x y h => Setoid.eqvGen_le (s := Setoid.ker f) hf h
    let val : S.TopPoint → ZMod 2 := fun a => (L.topClass a).elim 0 fbar
    have hval : ∀ x : {a : S.TopPoint // ¬ L.Curve a}, val x.1 = f x := fun x => by
      simp only [val, topClass_of_not x.2]
      rfl
    have hsource : ∀ x, val (sourcePoint x).1 = w g x := fun x =>
      (hval _).trans (congrFun hfw x)
    -- the colours are the values at every point off the curve
    have hwhite : ∀ p, ¬ L.Curve (.inl p) → g.1.1 p = val (.inl p) := by
      intro p hp
      obtain ⟨x | c, hx⟩ := exists_face_source hp
      all_goals
        rw [← colour_faceChain g hx]
        simp only [val, ← topClass_faceChain hx]
      exacts [(hsource (.inl (.inl x))).symm, (hsource (.inr (.inl c))).symm]
    have hblack : ∀ q, ¬ L.Curve (S.holeTop q) → g.1.2 q = val (S.holeTop q) := by
      intro q hq
      obtain ⟨x | c, hx⟩ := exists_hole_source hq
      all_goals
        rw [← colour_holeChain g hx]
        simp only [val, ← topClass_holeChain hx]
      · have := hsource (.inl (L.pushedMarks.holeTop x))
        rw [hw_hole] at this
        simp only [Sum.elim_inl]
        rw [← this]
        simp only [val, sourcePoint, topImage_holeTop]
      · exact (hsource (.inr (.inr c))).symm
    funext q
    by_cases hq : L.holePartner q = q
    · exact switch_eq_zero g hq
    have hoff := not_curve_of_moved hq
    show g.1.2 q + Sum.elim (fun _ => 0) (fun v => g.1.1 (.inr v)) q = 0
    rcases q with ⟨e, l⟩ | v
    swap
    · rw [hblack _ hoff]
      show val _ + g.1.1 (.inr v) = 0
      rw [hwhite _ hoff]
      exact CharTwo.add_self_eq_zero _
    show g.1.2 _ + 0 = 0
    rw [add_zero, hblack _ hoff]
    by_cases hl : S.listLength e = 0
    · -- the letter of an edge without list points is cancelled with a side of an event
      have hn := S.numLetters_of_zero hl
      have hex : ∃ r, L.HoleJoined (.inl ⟨e, l⟩) r := by
        by_contra hno
        exact hq (dif_neg hno)
      obtain ⟨r, hr⟩ := hex
      have hv : ∃ v t, r = .inr v ∧ L.slotOrigin (.inl t) = .inr v := by
        have key : ∀ (e' : C × Bool) (i j : Fin (L.slots e').card), i ≠ j →
            L.slotOrigin (.inl ⟨e', i⟩) = .inl ⟨e, l⟩ →
            ∃ v t, L.slotOrigin (.inl ⟨e', j⟩) = .inr v ∧ L.slotOrigin (.inl t) = .inr v := by
          intro e' i j hij hi
          rcases hj : L.slotOrigin (.inl ⟨e', j⟩) with ⟨e'', l'⟩ | v
          swap
          · exact ⟨v, ⟨e', j⟩, rfl, hj⟩
          obtain rfl : e' = e := by
            rcases L.slotOrigin_inl_cases e' i with
              ⟨_, _, _, _, _, ho⟩ | ⟨_, _, _, _, _, ho⟩ | ⟨_, _, _, ho⟩ <;>
              rw [hi] at ho <;> cases ho
            rfl
          obtain rfl : e'' = e' := by
            rcases L.slotOrigin_inl_cases e' j with
              ⟨_, _, _, _, _, ho⟩ | ⟨_, _, _, _, _, ho⟩ | ⟨_, _, _, ho⟩ <;>
              rw [hj] at ho <;> cases ho
            rfl
          have := l.isLt
          have := l'.isLt
          have hll : l' = l := Fin.ext (by omega)
          rw [hll, ← hi] at hj
          cases L.slotOrigin_injective hj
          exact absurd rfl hij
        rcases hr with ⟨e', _, _, hp, rfl⟩ | ⟨e', _, _, rfl, hp⟩ | ⟨v, w, hv, -, -⟩
        · exact key _ _ _ (by simp [Fin.ext_iff]) hp.symm
        · exact key _ _ _ (by simp [Fin.ext_iff]) hp.symm
        · cases hv
      obtain ⟨v, t, rfl, ht⟩ := hv
      rw [← hblack _ hoff, ← (g.2.2.1 (.inl ⟨e, l⟩)).2, L.holePartner_eq hr]
      have hvoff : ¬ L.Curve (S.holeTop (.inr v)) := ht ▸ (L.slotOrigin_spec _).1
      rw [hblack _ hvoff]
      exact (hwhite _ hvoff).symm.trans (colour_slot_event g ht)
    have hn := S.numLetters_of_ne hl
    have := l.isLt
    have hlink := Marks.TopLink.rung (S := S.toMarks) ⟨e, l⟩
      (show (l : ℕ) + 1 < S.listLength e by omega)
    obtain ⟨p, hp⟩ : ∃ p : S.Endpoint,
        S.listPoint e ⟨l + 1, by omega⟩ = .inl (.inl (.inl p)) := by
      unfold Marks.listPoint
      split_ifs with hb hi
      exacts [absurd hi (by simp), ⟨_, rfl⟩, ⟨_, rfl⟩]
    rw [hp] at hlink
    have hstep : S.TopStep (.inl (.inr ⟨e, l⟩)) (.inl (.inl (.inl p))) := .inr (.inl hlink)
    show val (.inr ⟨e, l⟩) = 0
    rw [show val (.inr ⟨e, l⟩) = val (.inl (.inl p)) by simp only [val, topClass_step hstep],
      ← hwhite _ (mt (L.curve_step _ _ hstep).2 hoff), colour_endpoint]
  have key := card_image_add_finrank_le r L.TopTie sourcePoint hφ w hw L.switch hd
  have hmet : Nat.card {q : Quotient (EqvGen.setoid L.TopTie) //
      ∃ x, q = Quotient.mk _ (sourcePoint x)} = classCount L.TopTie :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun q => Quotient.inductionOn q fun a =>
      let ⟨x, hx⟩ := exists_sourcePoint a
      ⟨x, Quotient.sound hx⟩)
  have hr : classCount r = L.pushed.numTop + (Nat.card L.FaceCircle + Nat.card L.HoleCircle) := by
    rw [← Nat.card_sum]
    exact classCount_sum_isolated _
  rw [hmet, hr] at key
  omega

/-- **The upper sphere in a flip.** The curves are at most those of the pushed state, the circles
and the curve of the leaf, and half as many more as there are points joined or cancelled, less
two for each switch of colours. -/
theorem two_mul_numTop_add_le (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    (hL : ∀ g, L.Region g ↔ S.regionAt g = T) (hγ : S.IsBoundary T γ) :
    2 * S.numTop + 4 * finrank (ZMod 2) (LinearMap.range L.switch) ≤
      2 * (L.pushed.numTop + Nat.card L.FaceCircle + Nat.card L.HoleCircle + 1) +
        Nat.card {q // L.holePartner q ≠ q} := by
  have h₁ := two_mul_numTop_add_finrank_le hF hS hL hγ
  have h₂ := classCount_topTie_add_finrank_le (L := L)
  omega

end Canon.Flyping.Leaf
