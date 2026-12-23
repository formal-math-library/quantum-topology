/-
The pattern left when adjacent points are removed in pairs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Lists
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.DualPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern

/-!
# Removing adjacent points in pairs

Let some points of disjoint arcs be paired, each with a neighbour on its dart and alike from both
sides of every edge, and let the others be glued in reversed order across the glued regions, along
a gluing that follows the arcs and the pairs.  Following arcs and pairs from a point left in place
one ends at another one.  Joining the two gives disjoint arcs again, as a chain of arcs and pairs
cannot get to the other side of another one, so the points left in place form a pattern: the
surface after the surgery.

## Main definitions

* `PatternedComplex.IsPairRemoval`: the arcs, the pairs and the gluing.
* `PatternedComplex.IsPairRemoval.otherEnd`: the other point left in place of a chain.
* `PatternedComplex.IsPairRemoval.pattern`: the pattern after the surgery.

## Main results

* `PatternedComplex.IsPairRemoval.oldPoint_arc`, `oldPoint_flipPoint`, `oldPoint_gluePoint`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Pattern

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

/-- Arcs, pairs of neighbours to be removed, and a gluing of the points. -/
structure IsPairRemoval (hc : ∀ d, count (C.flip d) = count d) (a c g : Perm (Point count)) :
    Prop where
  /-- Caps are avoided. -/
  count_eq_zero_of_cap : ∀ d, C.kind d = .cap → count d = 0
  /-- The arcs are disjoint. -/
  isArcSystem : IsArcSystem a
  /-- Pairing twice does nothing; the points left in place are the fixed ones. -/
  pair_pair : ∀ x, c (c x) = x
  /-- A pair is on one dart. -/
  fst_pair : ∀ x, (c x).1 = x.1
  /-- Paired points are neighbours. -/
  adjacent : ∀ x, c x ≠ x → (c x).2.1 = x.2.1 + 1 ∨ x.2.1 = (c x).2.1 + 1
  /-- The pairs are seen alike from both sides of an edge. -/
  pair_flip : ∀ x, c (reversePoint C.flip C.flip_flip hc x) =
    reversePoint C.flip C.flip_flip hc (c x)
  /-- Gluing twice does nothing. -/
  glue_glue : ∀ x, g (g x) = x
  /-- The gluing follows the arcs. -/
  arc_glue : ∀ x, a (g x) = g (a x)
  /-- The gluing follows the pairs. -/
  pair_glue : ∀ x, c (g x) = g (c x)
  /-- A point is glued on the glued dart, unless it is glued to its pair, a fold. -/
  fst_glue : ∀ x, c x ≠ x ∧ g x = c x ∨ (g x).1 = C.glue x.1
  /-- A point outside the glued regions stays, unless it is a fold. -/
  glue_eq_self : ∀ x, C.kind x.1 ≠ .glued → c x ≠ x ∧ g x = c x ∨ g x = x
  /-- The order of the points left in place is reversed on a glued edge. -/
  antitone : ∀ x y, c x = x → c y = y → C.kind x.1 = .glued → x.1 = y.1 → x.2.1 < y.2.1 →
    (g y).2.1 < (g x).2.1

namespace IsPairRemoval

variable {hc : ∀ d, count (C.flip d) = count d} {a c g : Perm (Point count)}
  (h : IsPairRemoval hc a c g)

include h

/-- An arc has two ends. -/
theorem arc_ne (x : Point count) : a x ≠ x := fun e => h.isArcSystem.dart_ne x (by rw [e])

/-- A point left in place is glued on the glued dart. -/
theorem fst_glue_of_kept {x : Point count} (hx : c x = x) : (g x).1 = C.glue x.1 :=
  (h.fst_glue x).resolve_left fun e => e.1 hx

/-- A point left in place outside the glued regions stays. -/
theorem glue_eq_self_of_kept {x : Point count} (hx : c x = x) (hk : C.kind x.1 ≠ .glued) :
    g x = x :=
  (h.glue_eq_self x hk).resolve_left fun e => e.1 hx

/-- An arc is not glued to itself. -/
theorem arc_ne_glue (x : Point count) : a x ≠ g x := fun e => by
  rcases h.fst_glue x with ⟨-, hf⟩ | hf
  · exact h.isArcSystem.dart_ne x (by rw [e, hf, h.fst_pair])
  · by_cases hk : C.kind x.1 = .glued
    · refine C.glue_not_sameCycle x.1 hk ?_
      have := h.isArcSystem.sameRegion x
      rwa [e, hf] at this
    · rcases h.glue_eq_self x hk with ⟨-, hf'⟩ | hf'
      · exact h.isArcSystem.dart_ne x (by rw [e, hf', h.fst_pair])
      · exact h.arc_ne x (by rw [e, hf'])

/-- The other end of a fold is a fold: two pairs side by side bound a strip. -/
theorem fold_arc (x : Point count) (hx : c x ≠ x) (hfx : g x = c x) : g (a x) = c (a x) := by
  rcases h.fst_glue (a x) with ⟨-, hf⟩ | hf
  · exact hf
  · by_cases hk : C.kind (a x).1 = .glued
    · refine absurd ?_ (C.glue_not_sameCycle _ hk)
      rw [← hf, ← h.arc_glue, hfx]
      refine (h.isArcSystem.sameRegion x).symm.trans ?_
      have := h.isArcSystem.sameRegion (c x)
      rwa [h.fst_pair] at this
    · rcases h.glue_eq_self (a x) hk with ⟨-, hf'⟩ | hf'
      · exact hf'
      · rw [← h.arc_glue, hfx] at hf'
        exact absurd (a.injective hf') hx

/-- A chain of arcs and pairs stays in its region. -/
theorem sameRegion_of_chain {x y : Point count} (hxy : circleSetoid a c x y) :
    C.SameRegion x.1 y.1 := by
  induction hxy with
  | rel x y e =>
    rcases e with rfl | rfl
    · exact h.isArcSystem.sameRegion x
    · rw [h.fst_pair]
      exact Perm.SameCycle.refl _ _
  | refl x => exact Perm.SameCycle.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The gluing carries chains to chains. -/
theorem chain_glue {x y : Point count} (hxy : circleSetoid a c x y) :
    circleSetoid a c (g x) (g y) := by
  induction hxy with
  | rel x y e =>
    rcases e with rfl | rfl
    · rw [← h.arc_glue]
      exact circleSetoid_left a c _
    · rw [← h.pair_glue]
      exact circleSetoid_right a c _
  | refl x => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- A third point of the region is on one side of a pair. -/
theorem rimPos_pair_lt_iff {d : Fin C.size} {z v : Point count} (hz : C.SameRegion d z.1)
    (hv : C.SameRegion d v.1) (hvz : v ≠ z) (hvc : v ≠ c z) :
    rimPos d (c z) < rimPos d v ↔ rimPos d z < rimPos d v := by
  by_cases hzz : c z = z
  · rw [hzz]
  have hcz : C.SameRegion d (c z).1 := by rwa [h.fst_pair]
  have h1 : rimPos d v ≠ rimPos d z := fun e => hvz (eq_of_rimPos_eq hv hz e)
  have h2 : rimPos d v ≠ rimPos d (c z) := fun e => hvc (eq_of_rimPos_eq hv hcz e)
  have h3 := h.adjacent z hzz
  have h4 : dartDist d (c z).1 = dartDist d z.1 := by rw [h.fst_pair]
  simp only [rimPos, h4] at h1 h2 ⊢
  omega

/-- The two ends of an arc are on one side or on both sides of another arc, taken as a whole. -/
theorem arc_side {d : Fin C.size} {z v : Point count} (hz : C.SameRegion d z.1)
    (hv : C.SameRegion d v.1) (hvz : v ≠ z) (hvaz : v ≠ a z) :
    ((rimPos d z < rimPos d v ↔ rimPos d z < rimPos d (a v)) ↔
      (rimPos d (a z) < rimPos d v ↔ rimPos d (a z) < rimPos d (a v))) := by
  have hA := h.isArcSystem
  have haz := hz.trans (hA.sameRegion z)
  have hav := hv.trans (hA.sameRegion v)
  have havz : a v ≠ z := fun e => hvaz (by rw [← e, hA.arc_arc])
  have havaz : a v ≠ a z := fun e => hvz (a.injective e)
  have key : Between z.place (a z).place v.place ↔ Between z.place (a z).place (a v).place :=
    ⟨hA.between z v, fun hb => by simpa only [hA.arc_arc] using hA.between z (a v) hb⟩
  rw [between_place_iff hz haz hv, between_place_iff hz haz hav] at key
  have h0 : rimPos d (a z) ≠ rimPos d z := fun e => h.arc_ne z (eq_of_rimPos_eq haz hz e)
  have h1 : rimPos d v ≠ rimPos d z := fun e => hvz (eq_of_rimPos_eq hv hz e)
  have h2 : rimPos d v ≠ rimPos d (a z) := fun e => hvaz (eq_of_rimPos_eq hv haz e)
  have h3 : rimPos d (a v) ≠ rimPos d z := fun e => havz (eq_of_rimPos_eq hav hz e)
  have h4 : rimPos d (a v) ≠ rimPos d (a z) := fun e => havaz (eq_of_rimPos_eq hav haz e)
  omega

/-- **A point off a chain is moved by arcs and pairs on its own side.** -/
theorem chain_side {d : Fin C.size} {x y v : Point count} (hx : C.SameRegion d x.1)
    (hxy : circleSetoid a c x y) (hv : C.SameRegion d v.1) (hxv : ¬ circleSetoid a c x v) :
    ((rimPos d x < rimPos d v ↔ rimPos d x < rimPos d (a v)) ↔
      (rimPos d y < rimPos d v ↔ rimPos d y < rimPos d (a v))) := by
  induction hxy with
  | rel x y e =>
    have hvx : v ≠ x := fun e => hxv (by rw [e])
    rcases e with rfl | rfl
    · exact h.arc_side hx hv hvx fun e => hxv (e ▸ circleSetoid_left a c x)
    · have hcx : v ≠ c x := fun e => hxv (e ▸ circleSetoid_right a c x)
      have hav : C.SameRegion d (a v).1 := hv.trans (h.isArcSystem.sameRegion v)
      have havx : a v ≠ x := fun e => hxv (by
        rw [← e]
        exact Setoid.symm' _ (circleSetoid_left a c v))
      have havcx : a v ≠ c x := fun e => hxv (Setoid.trans' _ (circleSetoid_right a c x) (by
        rw [← e]
        exact Setoid.symm' _ (circleSetoid_left a c v)))
      rw [h.rimPos_pair_lt_iff hx hv hvx hcx, h.rimPos_pair_lt_iff hx hav havx havcx]
  | refl x => rfl
  | symm x y e ih =>
    exact (ih (hx.trans (h.sameRegion_of_chain (Setoid.symm' _ e)))
      fun e' => hxv (Setoid.trans' _ (Setoid.symm' _ e) e')).symm
  | trans x y z e e' ih ih' =>
    exact (ih hx hxv).trans (ih' (hx.trans (h.sameRegion_of_chain e))
      fun e'' => hxv (Setoid.trans' _ e e''))

/-- **A chain off another one is on one side of it.** -/
theorem between_chain {x y p q : Point count} (hxy : circleSetoid a c x y) (hne : x ≠ y)
    (hpq : circleSetoid a c p q) (hxp : ¬ circleSetoid a c x p) :
    Between x.place y.place p.place → Between x.place y.place q.place := by
  intro hb
  set d := x.1
  have hx : C.SameRegion d x.1 := Perm.SameCycle.refl _ _
  have hy : C.SameRegion d y.1 := h.sameRegion_of_chain hxy
  have hp : C.SameRegion d p.1 := hb.sameRegion
  have hq : C.SameRegion d q.1 := hp.trans (h.sameRegion_of_chain hpq)
  have hxy0 : rimPos d x ≠ rimPos d y := fun e => hne (eq_of_rimPos_eq hx hy e)
  -- the side of the points of the chain of `p`
  suffices hside : (rimPos d x < rimPos d p ↔ rimPos d y < rimPos d p) ↔
      (rimPos d x < rimPos d q ↔ rimPos d y < rimPos d q) by
    have h1 : rimPos d p ≠ rimPos d x := fun e =>
      hxp (by rw [eq_of_rimPos_eq hp hx e])
    have h2 : rimPos d p ≠ rimPos d y := fun e => hxp (eq_of_rimPos_eq hp hy e ▸ hxy)
    have h3 : rimPos d q ≠ rimPos d x := fun e =>
      hxp (Setoid.symm' _ (eq_of_rimPos_eq hq hx e ▸ hpq))
    have h4 : rimPos d q ≠ rimPos d y := fun e =>
      hxp (Setoid.trans' _ hxy (Setoid.symm' _ (eq_of_rimPos_eq hq hy e ▸ hpq)))
    rw [between_place_iff hx hy hp] at hb
    rw [between_place_iff hx hy hq]
    omega
  clear hb hq
  induction hpq with
  | rel p q e =>
    rcases e with rfl | rfl
    · have := h.chain_side hx hxy hp hxp
      tauto
    · by_cases hcp : c p = p
      · rw [hcp]
      have hcpR : C.SameRegion d (c p).1 := by rwa [h.fst_pair]
      have hxcp : ¬ circleSetoid a c x (c p) := fun e =>
        hxp (Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_right a c p)))
      have h3 := h.adjacent p hcp
      have h4 : dartDist d (c p).1 = dartDist d p.1 := by rw [h.fst_pair]
      have n1 : rimPos d x ≠ rimPos d p := fun e =>
        hxp (eq_of_rimPos_eq hx hp e ▸ Setoid.refl' _ x)
      have n2 : rimPos d y ≠ rimPos d p := fun e => hxp (eq_of_rimPos_eq hy hp e ▸ hxy)
      have n3 : rimPos d x ≠ rimPos d (c p) := fun e =>
        hxcp (eq_of_rimPos_eq hx hcpR e ▸ Setoid.refl' _ x)
      have n4 : rimPos d y ≠ rimPos d (c p) := fun e =>
        hxcp (eq_of_rimPos_eq hy hcpR e ▸ hxy)
      simp only [rimPos, h4] at n1 n2 n3 n4 ⊢
      omega
  | refl p => rfl
  | symm p q e ih =>
    exact (ih (fun e' => hxp (Setoid.trans' _ e' e))
      (hp.trans (h.sameRegion_of_chain (Setoid.symm' _ e)))).symm
  | trans p q r e e' ih ih' =>
    exact (ih hxp hp).trans (ih' (fun e'' => hxp (Setoid.trans' _ e'' (Setoid.symm' _ e)))
      (hp.trans (h.sameRegion_of_chain e)))

/-- A point left in place has a partner at the other end of its chain. -/
theorem existsUnique_otherEnd (x : {x // c x = x}) :
    ∃! y, y ≠ x.1 ∧ c y = y ∧ circleSetoid a c x.1 y :=
  existsUnique_other_fixed h.isArcSystem.arc_arc h.arc_ne h.pair_pair x.2

omit h in
/-- The other point left in place of a chain. -/
noncomputable def otherEndFun (h : IsPairRemoval hc a c g) (x : {x // c x = x}) :
    {x // c x = x} :=
  ⟨(h.existsUnique_otherEnd x).exists.choose, (h.existsUnique_otherEnd x).exists.choose_spec.2.1⟩

/-- The other end is the only other point left in place of the chain. -/
theorem otherEndFun_eq {x y : {x // c x = x}} (hne : y ≠ x)
    (hxy : circleSetoid a c x.1 y.1) : h.otherEndFun x = y :=
  Subtype.ext ((h.existsUnique_otherEnd x).unique
    (h.existsUnique_otherEnd x).exists.choose_spec
    ⟨fun e => hne (Subtype.ext e), y.2, hxy⟩)

omit h in
/-- **The other end of a chain**, on the points left in place. -/
noncomputable def otherEnd (h : IsPairRemoval hc a c g) : Perm {x // c x = x} :=
  Function.Involutive.toPerm h.otherEndFun fun x => by
    obtain ⟨hne, -, hxy⟩ := (h.existsUnique_otherEnd x).exists.choose_spec
    exact h.otherEndFun_eq (fun e => hne (congrArg Subtype.val e).symm) (Setoid.symm' _ hxy)

/-- The other end is another point of the chain. -/
theorem otherEnd_spec (x : {x // c x = x}) :
    h.otherEnd x ≠ x ∧ circleSetoid a c x.1 (h.otherEnd x).1 :=
  ⟨fun e => (h.existsUnique_otherEnd x).exists.choose_spec.1 (congrArg Subtype.val e),
    (h.existsUnique_otherEnd x).exists.choose_spec.2.2⟩

/-- The gluing carries the other end to the other end. -/
theorem otherEnd_glue (x : {x // c x = x}) :
    (h.otherEnd ⟨g x.1, by rw [h.pair_glue, x.2]⟩).1 = g (h.otherEnd x).1 := by
  obtain ⟨hne, hxy⟩ := h.otherEnd_spec x
  exact congrArg Subtype.val (h.otherEndFun_eq
    (y := ⟨g (h.otherEnd x).1, by rw [h.pair_glue, (h.otherEnd x).2]⟩)
    (fun e => hne (Subtype.ext (g.injective (congrArg Subtype.val e)))) (h.chain_glue hxy))

omit h in
/-- The numbers of the points left in place. -/
noncomputable abbrev keptCount (c : Perm (Point count)) : Fin C.size → ℕ :=
  partCount fun x => c x = x

omit h in
/-- The gluing of the points left in place. -/
noncomputable def keptGlue (h : IsPairRemoval hc a c g) : Perm (Point (keptCount c)) :=
  (partEquiv fun x => c x = x).symm.permCongr
    (g.subtypePerm fun x => by
      simp only [h.pair_glue]
      exact ⟨fun e => g.injective e, congrArg g⟩)

/-- The gluing of a point left in place. -/
theorem oldPoint_keptGlue (q : Point (keptCount c)) :
    oldPoint (fun x => c x = x) (h.keptGlue q) = g (oldPoint (fun x => c x = x) q) := by
  simp only [keptGlue, Equiv.permCongr_apply, Equiv.symm_symm]
  exact congrArg Subtype.val ((partEquiv fun x => c x = x).apply_symm_apply _)

/-- The gluing leads to the glued dart. -/
theorem fst_keptGlue (q : Point (keptCount c)) : (h.keptGlue q).1 = C.glue q.1 := by
  show (oldPoint (fun x => c x = x) (h.keptGlue q)).1 = _
  rw [oldPoint_keptGlue, h.fst_glue_of_kept (keep_oldPoint _ q)]
  rfl

omit h in
/-- Points left in place on one dart are ordered as the old ones. -/
theorem oldPoint_lt {p q : Point (keptCount c)} (e : p.1 = q.1) (hlt : p.2.1 < q.2.1) :
    (oldPoint (fun x => c x = x) p).2.1 < (oldPoint (fun x => c x = x) q).2.1 := by
  obtain ⟨d, i⟩ := p
  obtain ⟨d', j⟩ := q
  subst e
  exact ((keptNumbers (fun x => c x = x) d).orderEmbOfFin rfl).lt_iff_lt.2 hlt

/-- Glued edges keep as many points. -/
theorem keptCount_glue (d : Fin C.size) : keptCount c (C.glue d) = keptCount c d :=
  count_eq_of_fst C.glue_glue h.keptGlue h.fst_keptGlue d

/-- The gluing of the points left in place is the reversal. -/
theorem keptGlue_eq (q : Point (keptCount c)) :
    h.keptGlue q = reversePoint C.glue C.glue_glue h.keptCount_glue q := by
  refine eq_reversePoint_of_antitone C.glue_glue _ h.keptGlue h.fst_keptGlue (fun p hp => ?_)
    (fun p r hp e hlt => ?_) q
  · refine oldPoint_injective _ ((h.oldPoint_keptGlue p).trans (h.glue_eq_self_of_kept
      (keep_oldPoint _ p) fun hk => ?_))
    exact (C.glue_ne_iff _).2 hk hp
  · have hfst : (h.keptGlue p).1 = (h.keptGlue r).1 := by rw [h.fst_keptGlue, h.fst_keptGlue, e]
    have := h.antitone _ _ (keep_oldPoint _ p) (keep_oldPoint _ r)
      ((C.glue_ne_iff _).1 hp) e (oldPoint_lt e hlt)
    rw [← h.oldPoint_keptGlue, ← h.oldPoint_keptGlue] at this
    rcases lt_trichotomy (h.keptGlue r).2.1 (h.keptGlue p).2.1 with h' | h' | h'
    · exact h'
    · rw [Point.ext_val hfst h'.symm] at this
      exact absurd this (lt_irrefl _)
    · exact absurd (oldPoint_lt hfst h') this.asymm

/-- The sides of an edge keep as many points, in reversed order. -/
theorem exists_keptCount_flip :
    ∃ hc' : ∀ d, keptCount c (C.flip d) = keptCount c d, ∀ q,
      oldPoint (fun x => c x = x) (reversePoint C.flip C.flip_flip hc' q) =
        reversePoint C.flip C.flip_flip hc (oldPoint (fun x => c x = x) q) :=
  oldPoint_reversePoint _ fun x => by
    rw [h.pair_flip]
    exact ⟨fun e => (reversePoint C.flip C.flip_flip hc).injective e, congrArg _⟩

omit h in
/-- **The pattern after the surgery.** -/
noncomputable def pattern (h : IsPairRemoval hc a c g) : C.Pattern where
  count := keptCount c
  count_flip := h.exists_keptCount_flip.1
  count_glue := h.keptCount_glue
  count_eq_zero_of_cap d hd := Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2
    fun i => absurd i.2 (by have := h.count_eq_zero_of_cap d hd; omega))
  arc := (partEquiv fun x => c x = x).symm.permCongr h.otherEnd
  arc_arc p := by
    have : ∀ x, h.otherEnd (h.otherEnd x) = x := fun x => h.otherEnd.symm_apply_apply x
    simp [Equiv.permCongr_apply, this]
  arc_ne p e := by
    refine (h.otherEnd_spec (partEquiv (fun x => c x = x) p)).1 ?_
    simpa [Equiv.permCongr_apply, Equiv.symm_apply_eq] using e
  sameRegion_arc p := by
    have := h.sameRegion_of_chain (h.otherEnd_spec (partEquiv (fun x => c x = x) p)).2
    rw [← (partEquiv fun x => c x = x).apply_symm_apply (h.otherEnd _)] at this
    exact this
  between_arc p q hb := by
    rw [between_oldPoint_iff] at hb ⊢
    set e := partEquiv fun x => c x = x
    have hold : ∀ r, oldPoint (fun x => c x = x) r = (e r).1 := fun r => rfl
    simp only [hold, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hb ⊢
    obtain ⟨hne, hxy⟩ := h.otherEnd_spec (e p)
    refine h.between_chain hxy (fun he => hne (Subtype.ext he.symm))
      (h.otherEnd_spec (e q)).2 (fun hpq => ?_) hb
    have hx : C.SameRegion (e p).1.1 (e p).1.1 := Perm.SameCycle.refl _ _
    rw [between_place_iff hx (h.sameRegion_of_chain hxy) hb.sameRegion] at hb
    by_cases hqp : e q = e p
    · rw [hqp] at hb
      omega
    · have heq : h.otherEnd (e p) = e q := h.otherEndFun_eq hqp hpq
      rw [heq] at hb
      omega
  arc_glue p := by
    rw [← h.keptGlue_eq, ← h.keptGlue_eq]
    refine oldPoint_injective (fun x => c x = x) ?_
    rw [h.oldPoint_keptGlue]
    set e := partEquiv fun x => c x = x
    have hold : ∀ r, oldPoint (fun x => c x = x) r = (e r).1 := fun r => rfl
    simp only [hold, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    have hg : e (h.keptGlue p) = ⟨g (e p).1, by rw [h.pair_glue, (e p).2]⟩ :=
      Subtype.ext (h.oldPoint_keptGlue p)
    rw [hg, h.otherEnd_glue]

/-- An arc joins the two points left in place of a chain. -/
theorem oldPoint_arc (q : Point h.pattern.count) :
    oldPoint (fun x => c x = x) (h.pattern.arc q) =
      (h.otherEnd (partEquiv (fun x => c x = x) q)).1 :=
  congrArg Subtype.val ((partEquiv fun x => c x = x).apply_symm_apply _)

/-- A point of the pattern seen from the other side. -/
theorem oldPoint_flipPoint (q : Point h.pattern.count) :
    oldPoint (fun x => c x = x) (h.pattern.flipPoint q) =
      reversePoint C.flip C.flip_flip hc (oldPoint (fun x => c x = x) q) :=
  h.exists_keptCount_flip.2 q

/-- A point of the pattern seen from the glued region. -/
theorem oldPoint_gluePoint (q : Point h.pattern.count) :
    oldPoint (fun x => c x = x) (h.pattern.gluePoint q) = g (oldPoint (fun x => c x = x) q) :=
  (congrArg _ (h.keptGlue_eq q).symm).trans (h.oldPoint_keptGlue q)

end IsPairRemoval

end NormalSurfaces.Knottedness.PatternedComplex
