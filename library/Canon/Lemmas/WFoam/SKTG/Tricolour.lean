import Canon.WFoam.Foam
import Canon.Lemmas.WFoam.Valid
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tricolourings of the diagrams of knotted graphs without vertices

The dihedral colourings with three colours of the Gauss word of a long knot: the colour
changes at every passage under a crossing, from `x` to `2 y - x` for the colour `y` of the
piece that passes over. Being coloured with more than one colour is invariant under the moves
of framed knotted graphs, so it tells knots apart that have the same framing.

## Main definitions

* `WFoamB.SKTG.IsColoured`: a word read with the colours of its passages.
* `WFoamB.SKTG.Tricolourable`: a colouring with more than one colour.

## Main results

* `WFoamB.SKTG.isTricolourableKnot_moveR1s`, `WFoamB.SKTG.isTricolourableKnot_moveR2`,
  `WFoamB.SKTG.isTricolourableKnot_moveR3`: the invariance under the moves.
-/

namespace WFoamB

namespace SKTG

open Diagram

theorem chord_over (c : ℕ) : (Mark.over c).chord = some c := rfl

theorem chord_under (c : ℕ) : (Mark.under c).chord = some c := rfl

/-- The word `w`, read from the colour `x`, is coloured by `g`: a passage over a crossing has
the current colour and a passage under one changes it from `x` to `2 (g z) - x`. -/
def IsColoured (g : Mark → ZMod 3) : ZMod 3 → List Mark → Prop
  | _, [] => True
  | x, Mark.over c :: t => x = g (Mark.over c) ∧ IsColoured g x t
  | x, Mark.under c :: t => IsColoured g (2 * g (Mark.under c) - x) t
  | x, Mark.wen :: t => IsColoured g x t

/-- The colour at the end of a word read from the colour `x`. -/
def lastColour (g : Mark → ZMod 3) : ZMod 3 → List Mark → ZMod 3
  | x, [] => x
  | x, Mark.over _ :: t => lastColour g x t
  | x, Mark.under c :: t => lastColour g (2 * g (Mark.under c) - x) t
  | x, Mark.wen :: t => lastColour g x t

theorem isColoured_append (g : Mark → ZMod 3) :
    ∀ (x : ZMod 3) (u v : List Mark), IsColoured g x (u ++ v) ↔
      IsColoured g x u ∧ IsColoured g (lastColour g x u) v
  | _, [], _ => by simp [IsColoured, lastColour]
  | x, Mark.over c :: t, v => by
    simp [IsColoured, lastColour, isColoured_append g x t v, and_assoc]
  | x, Mark.under c :: t, v => by
    simp [IsColoured, lastColour, isColoured_append g _ t v]
  | x, Mark.wen :: t, v => by simp [IsColoured, lastColour, isColoured_append g x t v]

theorem lastColour_append (g : Mark → ZMod 3) :
    ∀ (x : ZMod 3) (u v : List Mark),
      lastColour g x (u ++ v) = lastColour g (lastColour g x u) v
  | _, [], _ => rfl
  | x, Mark.over _ :: t, v => lastColour_append g x t v
  | _, Mark.under _ :: t, v => lastColour_append g _ t v
  | x, Mark.wen :: t, v => lastColour_append g x t v

theorem colouring_congr {g g' : Mark → ZMod 3} :
    ∀ (x : ZMod 3) (u : List Mark), (∀ z ∈ u, g z = g' z) →
      (IsColoured g x u ↔ IsColoured g' x u) ∧ lastColour g x u = lastColour g' x u
  | _, [], _ => ⟨Iff.rfl, rfl⟩
  | x, z :: t, h => by
    have hz := h z List.mem_cons_self
    have ht := fun y => colouring_congr y t fun w hw => h w (List.mem_cons_of_mem _ hw)
    match z with
    | Mark.over c => exact ⟨by simp [IsColoured, hz, (ht x).1], (ht x).2⟩
    | Mark.under c => exact ⟨by simp [IsColoured, hz, (ht _).1], by simp [lastColour, hz, (ht _).2]⟩
    | Mark.wen => exact ⟨(ht x).1, (ht x).2⟩

theorem colouring_map (g : Mark → ZMod 3) (h : ℕ → ℕ) :
    ∀ (x : ZMod 3) (u : List Mark),
      IsColoured g x (u.map (Mark.map h)) ↔ IsColoured (fun z => g (Mark.map h z)) x u
  | _, [] => Iff.rfl
  | x, Mark.over _ :: t => and_congr Iff.rfl (colouring_map g h x t)
  | _, Mark.under _ :: t => colouring_map g h _ t
  | x, Mark.wen :: t => colouring_map g h x t

/-- The colours of the passages given by the colours of the crossings. -/
def ofCrossings (f : ℕ → ZMod 3) (z : Mark) : ZMod 3 :=
  (z.chord.map f).getD 0

/-- A word with a crossing whose passages have the colour other than `x`, the first colour. -/
def Tricolourable (w : List Mark) : Prop :=
  ∃ (f : ℕ → ZMod 3) (x : ZMod 3), IsColoured (ofCrossings f) x w ∧
    ∃ c, (Mark.over c ∈ w ∨ Mark.under c ∈ w) ∧ f c ≠ x

theorem tricolourable_map_iff {w : List Mark} {h : ℕ → ℕ}
    (hh : ∀ c c', (Mark.over c ∈ w ∨ Mark.under c ∈ w) →
      (Mark.over c' ∈ w ∨ Mark.under c' ∈ w) → h c = h c' → c = c') :
    Tricolourable (w.map (Mark.map h)) ↔ Tricolourable w := by
  classical
  have hm : ∀ c, (Mark.over c ∈ w.map (Mark.map h) ∨ Mark.under c ∈ w.map (Mark.map h)) ↔
      ∃ a, (Mark.over a ∈ w ∨ Mark.under a ∈ w) ∧ h a = c := by
    intro c
    constructor
    · rintro (hc | hc) <;> obtain ⟨z, hz, e⟩ := List.mem_map.1 hc <;>
        match z with
        | Mark.over a => cases e <;> exact ⟨a, Or.inl hz, rfl⟩
        | Mark.under a => cases e <;> exact ⟨a, Or.inr hz, rfl⟩
        | Mark.wen => cases e
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl (List.mem_map.2 ⟨_, ha, rfl⟩)
      · exact Or.inr (List.mem_map.2 ⟨_, ha, rfl⟩)
  constructor
  · rintro ⟨f, x, hcol, c, hc, hne⟩
    obtain ⟨a, ha, rfl⟩ := (hm c).1 hc
    refine ⟨f ∘ h, x, ?_, a, ha, hne⟩
    refine ((colouring_congr x w ?_).1).1 ((colouring_map _ h x w).1 hcol)
    intro z _
    match z with
    | Mark.over b => rfl
    | Mark.under b => rfl
    | Mark.wen => rfl
  · rintro ⟨f, x, hcol, c, hc, hne⟩
    let f' : ℕ → ZMod 3 := fun k =>
      if e : ∃ a, (Mark.over a ∈ w ∨ Mark.under a ∈ w) ∧ h a = k then f e.choose else 0
    have hf : ∀ a, (Mark.over a ∈ w ∨ Mark.under a ∈ w) → f' (h a) = f a := by
      intro a ha
      have e : ∃ b, (Mark.over b ∈ w ∨ Mark.under b ∈ w) ∧ h b = h a := ⟨a, ha, rfl⟩
      simp only [f', dif_pos e]
      exact congrArg f (hh _ _ e.choose_spec.1 ha e.choose_spec.2)
    refine ⟨f', x, ?_, h c, (hm _).2 ⟨c, hc, rfl⟩, by rwa [hf c hc]⟩
    refine (colouring_map _ h x w).2 (((colouring_congr x w ?_).1).2 hcol)
    intro z hz
    match z with
    | Mark.over b => exact hf b (Or.inl hz)
    | Mark.under b => exact hf b (Or.inr hz)
    | Mark.wen => rfl

/-! ### Exchanging two passages that follow each other -/

theorem exists_pair_append {p q : Mark} {w : List Mark} (h : [p, q] <:+: w ∨ [q, p] <:+: w) :
    ∃ u v, w = u ++ [p, q] ++ v ∨ w = u ++ [q, p] ++ v := by
  rcases h with ⟨u, v, rfl⟩ | ⟨u, v, rfl⟩
  · exact ⟨u, v, Or.inl rfl⟩
  · exact ⟨u, v, Or.inr rfl⟩

/-- The exchange of two marks. -/
def swapMark (p q : Mark) (z : Mark) : Mark :=
  if z = p then q else if z = q then p else z

theorem swapMark_of_ne {p q z : Mark} (h1 : z ≠ p) (h2 : z ≠ q) : swapMark p q z = z := by
  simp [swapMark, h1, h2]

/-- An exchange of the pair `p q` in a word, with a change of the colours of the pair only,
keeps a colouring when it does so on the pair alone. -/
theorem isColoured_swapMark {g g' : Mark → ZMod 3} {p q : Mark} {w : List Mark}
    (hw : w.Nodup) (hpq : p ≠ q) (h : [p, q] <:+: w ∨ [q, p] <:+: w)
    (hg : ∀ z, z ≠ p → z ≠ q → g' z = g z)
    (h1 : ∀ y, IsColoured g y [p, q] →
      IsColoured g' y [q, p] ∧ lastColour g' y [q, p] = lastColour g y [p, q])
    (h2 : ∀ y, IsColoured g y [q, p] →
      IsColoured g' y [p, q] ∧ lastColour g' y [p, q] = lastColour g y [q, p])
    {x : ZMod 3} (hx : IsColoured g x w) : IsColoured g' x (w.map (swapMark p q)) := by
  obtain ⟨u, v, hw'⟩ := exists_pair_append h
  have step : ∀ a b : Mark, ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) → w = u ++ [a, b] ++ v →
      (∀ y, IsColoured g y [a, b] →
        IsColoured g' y [b, a] ∧ lastColour g' y [b, a] = lastColour g y [a, b]) →
      IsColoured g' x (w.map (swapMark p q)) := by
    rintro a b hab rfl hloc
    have hd := List.nodup_append.1 hw
    have hd' := List.nodup_append.1 hd.1
    have hu : ∀ z ∈ u, z ≠ p ∧ z ≠ q := fun z hz => by
      have e1 := hd'.2.2 z hz a List.mem_cons_self
      have e2 := hd'.2.2 z hz b (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨e1, e2⟩, ⟨e2, e1⟩]
    have hv : ∀ z ∈ v, z ≠ p ∧ z ≠ q := fun z hz => by
      have e1 := hd.2.2 a (List.mem_append_right _ List.mem_cons_self) z hz
      have e2 := hd.2.2 b
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) z hz
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨Ne.symm e1, Ne.symm e2⟩, ⟨Ne.symm e2, Ne.symm e1⟩]
    have eu : u.map (swapMark p q) = u :=
      (List.map_congr_left fun z hz => swapMark_of_ne (hu z hz).1 (hu z hz).2).trans
        (List.map_id u)
    have ev : v.map (swapMark p q) = v :=
      (List.map_congr_left fun z hz => swapMark_of_ne (hv z hz).1 (hv z hz).2).trans
        (List.map_id v)
    have eab : [a, b].map (swapMark p q) = [b, a] := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [swapMark, Ne.symm hpq]
    have cu := colouring_congr (g := g) (g' := g') x u
      fun z hz => (hg z (hu z hz).1 (hu z hz).2).symm
    have cv := fun y => colouring_congr (g := g) (g' := g') y v
      fun z hz => (hg z (hv z hz).1 (hv z hz).2).symm
    rw [List.map_append, List.map_append, eu, ev, eab]
    rw [List.append_assoc, isColoured_append, isColoured_append] at hx
    obtain ⟨hxu, hxp, hxv⟩ := hx
    obtain ⟨hp', he⟩ := hloc _ hxp
    rw [List.append_assoc, isColoured_append, isColoured_append]
    refine ⟨cu.1.1 hxu, ?_, ?_⟩
    · rw [← cu.2]
      exact hp'
    · rw [← cu.2, he]
      exact (cv _).1.1 hxv
  rcases hw' with e | e
  · exact step p q (Or.inl ⟨rfl, rfl⟩) e h1
  · exact step q p (Or.inr ⟨rfl, rfl⟩) e h2

/-- The colours of two passages over that follow each other agree. -/
theorem colour_eq_of_over_over {g : Mark → ZMod 3} {a b : ℕ} {w : List Mark}
    (h : [Mark.over a, Mark.over b] <:+: w ∨ [Mark.over b, Mark.over a] <:+: w) {x : ZMod 3}
    (hx : IsColoured g x w) : g (Mark.over a) = g (Mark.over b) := by
  rcases h with ⟨u, v, rfl⟩ | ⟨u, v, rfl⟩ <;>
    (rw [List.append_assoc, isColoured_append, isColoured_append] at hx
     obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := hx)
  · exact h1.symm.trans h2
  · exact h2.symm.trans h1

theorem map_swapMark_mem {p q : Mark} {w : List Mark} (hp : p ∈ w) (hq : q ∈ w)
    (z : Mark) : z ∈ w.map (swapMark p q) ↔ z ∈ w := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    unfold swapMark
    split_ifs
    exacts [hq, hp, hy]
  · intro h
    refine List.mem_map.2 ⟨swapMark p q z, ?_, ?_⟩
    · unfold swapMark
      split_ifs
      exacts [hq, hp, h]
    · unfold swapMark
      split_ifs <;> simp_all

theorem swapMark_involutive (p q : Mark) : Function.Involutive (swapMark p q) := by
  intro z
  unfold swapMark
  split_ifs <;> simp_all

theorem nodup_map_swapMark {p q : Mark} {w : List Mark} (hw : w.Nodup) :
    (w.map (swapMark p q)).Nodup :=
  hw.map (swapMark_involutive p q).injective

theorem infix_map_swapMark {p q a b : Mark} {w : List Mark} (h : [a, b] <:+: w ∨ [b, a] <:+: w)
    (ha : a ≠ p ∧ a ≠ q) (hb : b ≠ p ∧ b ≠ q) :
    [a, b] <:+: w.map (swapMark p q) ∨ [b, a] <:+: w.map (swapMark p q) := by
  have e1 := swapMark_of_ne ha.1 ha.2
  have e2 := swapMark_of_ne hb.1 hb.2
  rcases h with h | h
  · exact Or.inl (by simpa [e1, e2] using h.map (swapMark p q))
  · exact Or.inr (by simpa [e1, e2] using h.map (swapMark p q))

theorem infix_map_swapMark_self {p q : Mark} {w : List Mark}
    (h : [p, q] <:+: w ∨ [q, p] <:+: w) :
    [p, q] <:+: w.map (swapMark p q) ∨ [q, p] <:+: w.map (swapMark p q) := by
  have e : swapMark p q p = q ∧ swapMark p q q = p := by simp +contextual [swapMark]
  rcases h with h | h
  · exact Or.inr (by simpa [e.1, e.2] using h.map (swapMark p q))
  · exact Or.inl (by simpa [e.1, e.2] using h.map (swapMark p q))

/-- The spun first move keeps the colourings. -/
theorem tricolourable_kink {c : ℕ} {w : List Mark} (hw : w.Nodup)
    (h : [Mark.over c, Mark.under c] <:+: w ∨ [Mark.under c, Mark.over c] <:+: w)
    (ht : Tricolourable w) :
    Tricolourable (w.map (swapMark (Mark.over c) (Mark.under c))) := by
  obtain ⟨f, x, hx, k, hk, hne⟩ := ht
  have hmem : Mark.over c ∈ w ∧ Mark.under c ∈ w := by
    rcases h with h | h <;>
      exact ⟨h.subset (by simp), h.subset (by simp)⟩
  have hne' : Mark.over c ≠ Mark.under c := fun e => by cases e
  refine ⟨f, x, ?_, k, ?_, hne⟩
  · refine isColoured_swapMark hw hne' h (fun _ _ _ => rfl) ?_ ?_ hx <;>
      simp [IsColoured, lastColour, ofCrossings, Mark.chord] <;> grind
  · rwa [map_swapMark_mem hmem.1 hmem.2, map_swapMark_mem hmem.1 hmem.2]

/-- The third move keeps the colourings, for any order of the passages on the three pieces. -/
theorem tricolourable_triangle {a b c : ℕ} {w : List Mark} (hw : w.Nodup) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : [Mark.over a, Mark.over b] <:+: w ∨ [Mark.over b, Mark.over a] <:+: w)
    (h2 : [Mark.under a, Mark.over c] <:+: w ∨ [Mark.over c, Mark.under a] <:+: w)
    (h3 : [Mark.under b, Mark.under c] <:+: w ∨ [Mark.under c, Mark.under b] <:+: w)
    (ht : Tricolourable w) :
    Tricolourable (((w.map (swapMark (Mark.over a) (Mark.over b))).map
      (swapMark (Mark.under a) (Mark.over c))).map
        (swapMark (Mark.under b) (Mark.under c))) := by
  obtain ⟨f, x, hx, k, hk, hne⟩ := ht
  have ou : ∀ i j, Mark.over i ≠ Mark.under j := fun i j e => by cases e
  have oo : ∀ {i j : ℕ}, i ≠ j → Mark.over i ≠ Mark.over j := fun h e => h (by cases e; rfl)
  have uu : ∀ {i j : ℕ}, i ≠ j → Mark.under i ≠ Mark.under j := fun h e => h (by cases e; rfl)
  have heq : f a = f b := colour_eq_of_over_over h1 hx
  set w₁ := w.map (swapMark (Mark.over a) (Mark.over b)) with hw₁
  have n1 : w₁.Nodup := nodup_map_swapMark hw
  have i2 := infix_map_swapMark (p := Mark.over a) (q := Mark.over b) h2
    ⟨(ou a a).symm, (ou b a).symm⟩ ⟨oo hac.symm, oo hbc.symm⟩
  have i3 := infix_map_swapMark (p := Mark.over a) (q := Mark.over b) h3
    ⟨(ou a b).symm, (ou b b).symm⟩ ⟨(ou a c).symm, (ou b c).symm⟩
  have x1 : IsColoured (ofCrossings f) x w₁ := by
    refine isColoured_swapMark hw (oo hab) h1 (fun _ _ _ => rfl) ?_ ?_ hx <;>
      simp [IsColoured, lastColour, ofCrossings, Mark.chord, heq]
  set g : Mark → ZMod 3 := Function.update (ofCrossings f) (Mark.over c) (2 * f a - f c) with hg
  set w₂ := w₁.map (swapMark (Mark.under a) (Mark.over c)) with hw₂
  have n2 : w₂.Nodup := nodup_map_swapMark n1
  have i3' := infix_map_swapMark (p := Mark.under a) (q := Mark.over c) i3
    ⟨uu hab.symm, (ou c b).symm⟩ ⟨uu hac.symm, (ou c c).symm⟩
  have gu : ∀ i, g (Mark.under i) = f i := fun i => by
    rw [hg, Function.update_of_ne (ou c i).symm]
    rfl
  have go : g (Mark.over c) = 2 * f a - f c := Function.update_self ..
  have x2 : IsColoured g x w₂ := by
    refine isColoured_swapMark n1 (ou c a).symm i2
      (fun z _ hz => Function.update_of_ne hz _ _) ?_ ?_ x1 <;>
      simp [IsColoured, lastColour, gu, go, ofCrossings, Mark.chord] <;> grind
  set f' : ℕ → ZMod 3 := Function.update f c (2 * f a - f c) with hf'
  have hg' : ∀ z, z ≠ Mark.under b → z ≠ Mark.under c → ofCrossings f' z = g z := by
    intro z _ hzc
    match z with
    | Mark.over i =>
      by_cases hi : i = c
      · subst hi
        simp [ofCrossings, Mark.chord, hf', go]
      · rw [hg, Function.update_of_ne (oo hi)]
        simp [ofCrossings, Mark.chord, hf', Function.update_of_ne hi]
    | Mark.under i =>
      have hi : i ≠ c := fun e => hzc (e ▸ rfl)
      simp [ofCrossings, Mark.chord, hf', gu, Function.update_of_ne hi]
    | Mark.wen => simp [ofCrossings, Mark.chord, hg, Function.update_of_ne (show Mark.wen ≠
        Mark.over c from fun e => by cases e)]
  have fb : ofCrossings f' (Mark.under b) = f b := by
    simp [ofCrossings, Mark.chord, hf', Function.update_of_ne hbc]
  have fc : ofCrossings f' (Mark.under c) = 2 * f a - f c := by
    simp [ofCrossings, Mark.chord, hf']
  have x3 : IsColoured (ofCrossings f') x (w₂.map (swapMark (Mark.under b) (Mark.under c))) := by
    refine isColoured_swapMark n2 (uu hbc) i3' hg' ?_ ?_ x2 <;>
      simp [IsColoured, lastColour, fb, fc, gu, heq] <;> grind
  have mem : ∀ {p q : Mark} {u : List Mark}, ([p, q] <:+: u ∨ [q, p] <:+: u) → p ∈ u ∧ q ∈ u :=
    fun h => by rcases h with h | h <;> exact ⟨h.subset (by simp), h.subset (by simp)⟩
  have m3 : ∀ z, z ∈ w₂.map (swapMark (Mark.under b) (Mark.under c)) ↔ z ∈ w := fun z => by
    rw [map_swapMark_mem (mem i3').1 (mem i3').2, map_swapMark_mem (mem i2).1 (mem i2).2,
      map_swapMark_mem (mem h1).1 (mem h1).2]
  by_cases hxa : f a = x
  · by_cases hkc : k = c
    · refine ⟨f', x, x3, c, by rw [m3, m3]; exact hkc ▸ hk, ?_⟩
      rw [hf', Function.update_self, hxa]
      intro e
      exact hne (hkc ▸ by linear_combination -e)
    · refine ⟨f', x, x3, k, by rw [m3, m3]; exact hk, ?_⟩
      rwa [hf', Function.update_of_ne hkc]
  · refine ⟨f', x, x3, a, by rw [m3, m3]; exact Or.inl (mem h1).1, ?_⟩
    rwa [hf', Function.update_of_ne hac]

/-! ### The second move -/

/-- In a colouring with one colour under every crossing, every piece has that colour. -/
theorem colour_eq_of_under {g : Mark → ZMod 3} :
    ∀ {x : ZMod 3} {w : List Mark}, IsColoured g x w →
      (∀ c, Mark.under c ∈ w → g (Mark.under c) = x) → ∀ c, Mark.over c ∈ w → g (Mark.over c) = x
  | _, [], _, _, c, hc => absurd hc List.not_mem_nil
  | x, Mark.over b :: t, h, hu, c, hc => by
    rcases List.mem_cons.1 hc with e | e
    · cases e
      exact h.1.symm
    · exact colour_eq_of_under h.2 (fun k hk => hu k (List.mem_cons_of_mem _ hk)) c e
  | x, Mark.under b :: t, h, hu, c, hc => by
    have e : 2 * g (Mark.under b) - x = x := by rw [hu b List.mem_cons_self]; ring
    rcases List.mem_cons.1 hc with e' | e'
    · cases e'
    · have h' : IsColoured g x t := by
        have h0 : IsColoured g (2 * g (Mark.under b) - x) t := h
        rwa [e] at h0
      exact colour_eq_of_under h' (fun k hk => hu k (List.mem_cons_of_mem _ hk)) c e'
  | x, Mark.wen :: t, h, hu, c, hc => by
    rcases List.mem_cons.1 hc with e | e
    · cases e
    · exact colour_eq_of_under (w := t) h (fun k hk => hu k (List.mem_cons_of_mem _ hk)) c e

/-- A word without two marks that follow each other in it. -/
theorem exists_filter_pair {p q : Mark} {w : List Mark} (hw : w.Nodup)
    (h : [p, q] <:+: w ∨ [q, p] <:+: w) :
    ∃ u v, (w = u ++ [p, q] ++ v ∨ w = u ++ [q, p] ++ v) ∧
      w.filter (fun z => decide (z ≠ p ∧ z ≠ q)) = u ++ v ∧
      (∀ z ∈ u, z ≠ p ∧ z ≠ q) ∧ ∀ z ∈ v, z ≠ p ∧ z ≠ q := by
  obtain ⟨u, v, e⟩ := exists_pair_append h
  have hu : ∀ z ∈ u, z ≠ p ∧ z ≠ q := fun z hz => by
    rcases e with rfl | rfl <;>
      simp only [List.append_assoc, List.nodup_append, List.mem_append] at hw
    · exact ⟨hw.2.2 z hz p (by simp), hw.2.2 z hz q (by simp)⟩
    · exact ⟨hw.2.2 z hz p (by simp), hw.2.2 z hz q (by simp)⟩
  have hv : ∀ z ∈ v, z ≠ p ∧ z ≠ q := fun z hz => by
    rcases e with rfl | rfl <;>
      simp only [List.append_assoc, List.nodup_append, List.mem_append] at hw
    · exact ⟨(hw.2.1.2.2 p (by simp) z hz).symm, (hw.2.1.2.2 q (by simp) z hz).symm⟩
    · exact ⟨(hw.2.1.2.2 p (by simp) z hz).symm, (hw.2.1.2.2 q (by simp) z hz).symm⟩
  have fu : u.filter (fun z => decide (z ≠ p ∧ z ≠ q)) = u :=
    List.filter_eq_self.2 fun z hz => decide_eq_true (hu z hz)
  have fv : v.filter (fun z => decide (z ≠ p ∧ z ≠ q)) = v :=
    List.filter_eq_self.2 fun z hz => decide_eq_true (hv z hz)
  refine ⟨u, v, e, ?_, hu, hv⟩
  rcases e with rfl | rfl <;>
    simp only [List.filter_append, fu, fv, List.filter_cons, List.filter_nil, ne_eq,
      not_true_eq_false, false_and, and_false, decide_false, Bool.false_eq_true, if_false,
      List.append_nil]

/-- Two crossings of the same colours whose passages under follow each other cancel. -/
theorem isColoured_filter_under {g : Mark → ZMod 3} {a b : ℕ} {w : List Mark} (hw : w.Nodup)
    (hg : g (Mark.under a) = g (Mark.under b))
    (h : [Mark.under a, Mark.under b] <:+: w ∨ [Mark.under b, Mark.under a] <:+: w) (x : ZMod 3) :
    IsColoured g x (w.filter fun z => decide (z ≠ Mark.under a ∧ z ≠ Mark.under b)) ↔
      IsColoured g x w := by
  obtain ⟨u, v, e, ef, -, -⟩ := exists_filter_pair hw h
  rw [ef]
  rcases e with rfl | rfl <;>
    simp [List.append_assoc, isColoured_append, IsColoured, hg]

/-- The second move keeps the colourings. -/
theorem tricolourable_filter_iff {a b : ℕ} {w : List Mark} (hw : w.Nodup)
    (ho : [Mark.over a, Mark.over b] <:+: w ∨ [Mark.over b, Mark.over a] <:+: w)
    (hu : [Mark.under a, Mark.under b] <:+: w ∨ [Mark.under b, Mark.under a] <:+: w) :
    Tricolourable (w.filter fun z => decide (∀ c ∈ [a, b], z.chord ≠ some c)) ↔
      Tricolourable w := by
  set w₁ := w.filter (fun z => decide (z ≠ Mark.under a ∧ z ≠ Mark.under b)) with hw₁
  have n1 : w₁.Nodup := hw.filter _
  have hne : ∀ i j, Mark.over i ≠ Mark.under j := fun i j e => by cases e
  have io : [Mark.over a, Mark.over b] <:+: w₁ ∨ [Mark.over b, Mark.over a] <:+: w₁ := by
    rw [hw₁]
    rcases ho with h | h
    · exact Or.inl (by
        simpa [hne] using h.filter (fun z => decide (z ≠ Mark.under a ∧ z ≠ Mark.under b)))
    · exact Or.inr (by
        simpa [hne] using h.filter (fun z => decide (z ≠ Mark.under a ∧ z ≠ Mark.under b)))
  obtain ⟨u, v, e, ef, hu', hv'⟩ := exists_filter_pair n1 io
  have e2 : (w.filter fun z => decide (∀ c ∈ [a, b], z.chord ≠ some c)) = u ++ v := by
    rw [← ef, hw₁, List.filter_filter]
    refine List.filter_congr fun z _ => ?_
    match z with
    | Mark.over i => simp [Mark.chord, hne, show ∀ j, (Mark.over i = Mark.over j) = (i = j) from
        fun j => propext ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩]
    | Mark.under i => simp [Mark.chord, fun j k => (hne j k).symm, show ∀ j,
        (Mark.under i = Mark.under j) = (i = j) from
        fun j => propext ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩]
    | Mark.wen => simp [Mark.chord, show ∀ j, Mark.wen ≠ Mark.over j ∧ Mark.wen ≠ Mark.under j from
        fun j => ⟨fun e => by (cases e), fun e => by (cases e)⟩]
  have huv : ∀ c, (Mark.over c ∈ u ++ v ∨ Mark.under c ∈ u ++ v) ↔
      (Mark.over c ∈ w ∨ Mark.under c ∈ w) ∧ c ∉ [a, b] := fun c => by
    rw [← e2]
    simp [List.mem_filter, Mark.chord]
    tauto
  rw [e2]
  constructor
  · rintro ⟨f, x, hx, k, hk, hk'⟩
    set y := lastColour (ofCrossings f) x u
    set f' : ℕ → ZMod 3 := Function.update (Function.update f a y) b y with hf'
    have fa : f' a = y := by by_cases hab : a = b <;> simp [f', hab]
    have fb : f' b = y := by simp [f']
    have hz : ∀ z ∈ u ++ v, ofCrossings f' z = ofCrossings f z := by
      intro z hz
      match z with
      | Mark.over i =>
        have hi := ((huv i).1 (Or.inl hz)).2
        simp [ofCrossings, Mark.chord, f', Function.update_apply] at hi ⊢
        simp [hi]
      | Mark.under i =>
        have hi := ((huv i).1 (Or.inr hz)).2
        simp [ofCrossings, Mark.chord, f', Function.update_apply] at hi ⊢
        simp [hi]
      | Mark.wen => rfl
    have hx' := (colouring_congr x (u ++ v) hz).1.2 hx
    have hy : lastColour (ofCrossings f') x u = y :=
      (colouring_congr x u fun z h => hz z (List.mem_append_left _ h)).2
    rw [isColoured_append, hy] at hx'
    have h1 : IsColoured (ofCrossings f') x w₁ := by
      rcases e with e | e <;> rw [e] <;>
        simp [List.append_assoc, isColoured_append, IsColoured, hy, ofCrossings, chord_over, fa, fb,
          hx'.1, hx'.2]
    have hk2 := (huv k).1 hk
    refine ⟨f', x, (isColoured_filter_under hw (by simp [ofCrossings, chord_under, fa, fb]) hu
      x).1 h1, k, hk2.1, ?_⟩
    have := hk2.2
    simp [f', Function.update_apply] at this ⊢
    simpa [this] using hk'
  · rintro ⟨f, x, hx, k, hk, hk'⟩
    have hab : f a = f b := colour_eq_of_over_over ho hx
    have h1 : IsColoured (ofCrossings f) x w₁ :=
      (isColoured_filter_under hw (by simp [ofCrossings, chord_under, hab]) hu x).2 hx
    have h2 : IsColoured (ofCrossings f) x (u ++ v) := by
      rcases e with e | e <;> rw [e] at h1 <;>
        simp [List.append_assoc, isColoured_append, IsColoured] at h1 <;>
        exact (isColoured_append ..).2 ⟨h1.1, h1.2.2.2⟩
    by_cases hex : ∃ c, (Mark.over c ∈ u ++ v ∨ Mark.under c ∈ u ++ v) ∧ f c ≠ x
    · obtain ⟨c, hc, hc'⟩ := hex
      exact ⟨f, x, h2, c, hc, hc'⟩
    exfalso
    push Not at hex
    have ha : f a = x := by
      have hm : Mark.over a ∈ w₁ := by
        rcases io with h | h <;> exact h.subset (by simp)
      refine colour_eq_of_under h1 (fun c hc => ?_) a hm
      obtain ⟨hc1, hc2⟩ := List.mem_filter.1 hc
      refine hex c ((huv c).2 ⟨Or.inr hc1, ?_⟩)
      simp only [ne_eq, decide_eq_true_eq] at hc2
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hc2.1 (e ▸ rfl), fun e => hc2.2 (e ▸ rfl)⟩
    by_cases hk2 : k ∈ [a, b]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
      rcases hk2 with rfl | rfl
      exacts [hk' ha, hk' (hab ▸ ha)]
    · exact hk' (hex k ((huv k).2 ⟨hk, hk2⟩))

/-! ### Invariance under the moves -/

/-- A diagram of a long knot, a strand without vertices and circles, that is tricolourable. -/
def IsTricolourableKnot (d : Diagram Bool) : Prop :=
  d.strands.length = 1 ∧ d.loops = [] ∧ d.vertices = [] ∧ Tricolourable d.marks

theorem nodup_marks_of_valid {d : Diagram Bool} (h : d.Valid) (hwen : Mark.wen ∉ d.marks) :
    d.marks.Nodup := by
  have hf : d.marks.filter (fun x => x ≠ Mark.wen) = d.marks :=
    List.filter_eq_self.2 fun x hx => decide_eq_true fun e => hwen (e ▸ hx)
  refine (hf ▸ h.2).nodup_iff.2 (List.nodup_flatMap.2 ⟨fun c _ => ?_, ?_⟩)
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    intro e
    cases e
  · refine List.nodup_range.imp fun {c c'} hne x hx hx' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with e | e <;> cases e <;> exact hne rfl

/-- In a diagram with a single word, consecutive marks are consecutive among all the marks. -/
theorem adjacent_marks {d : Diagram Bool} (hs : d.strands.length = 1) (hl : d.loops = [])
    {x y : Mark} (h : Adjacent x y d) : [x, y] <:+: d.marks ∨ [y, x] <:+: d.marks := by
  have hw : ∀ w ∈ d.words, w = d.marks := by
    intro w hw
    obtain ⟨s, hs⟩ := List.length_eq_one_iff.1 hs
    simp [words, marks, hs, hl] at hw ⊢
    exact hw
  rcases h with ⟨w, hm, hi⟩ | ⟨w, hm, hi⟩
  · exact Or.inl (hw w hm ▸ hi)
  · exact Or.inr (hw w hm ▸ hi)

theorem ne_of_infix {x y : Mark} {w : List Mark} (hw : w.Nodup)
    (h : [x, y] <:+: w ∨ [y, x] <:+: w) : x ≠ y := by
  rintro rfl
  rcases h with h | h <;> exact absurd (List.Nodup.sublist h.sublist hw) (by simp)

theorem marks_compact (d : Diagram Bool) :
    (compact d).marks = d.marks.map (Mark.map (shiftDown ((List.range d.chords.length).filter
      fun c => decide (Mark.over c ∉ d.marks ∧ Mark.under c ∉ d.marks)))) :=
  marks_mapMarks _ d

theorem shape_mapMarks (f : Mark → Mark) (d : Diagram Bool) :
    (d.mapMarks f).strands.length = d.strands.length ∧
      ((d.mapMarks f).loops = [] ↔ d.loops = []) ∧ (d.mapMarks f).vertices = d.vertices :=
  ⟨List.length_map _, List.map_eq_nil_iff, rfl⟩

theorem marks_swapMarks (x y : Mark) (d : Diagram Bool) :
    (d.swapMarks x y).marks = d.marks.map (swapMark x y) :=
  marks_mapMarks _ d

/-- Listing the edges in another order keeps the tricolourable knots. -/
theorem isTricolourableKnot_perm {d d' : Diagram Bool} (hv : d'.vertices = d.vertices)
    (hs : d'.strands.Perm d.strands) (hl : d'.loops.length = d.loops.length) :
    IsTricolourableKnot d ↔ IsTricolourableKnot d' := by
  have hl' : d'.loops = [] ↔ d.loops = [] := by
    rw [← List.length_eq_zero_iff, hl, List.length_eq_zero_iff]
  unfold IsTricolourableKnot
  rw [hv, hl', hs.length_eq]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  obtain ⟨s, e⟩ := List.length_eq_one_iff.1 h1
  have e' : d'.strands = [s] := List.perm_singleton.1 (e ▸ hs)
  simp [marks, words, e, e', h2, hl'.2 h2]

theorem isTricolourableKnot_renumber {d d' : Diagram Bool} (h : Renumber d d') :
    IsTricolourableKnot d ↔ IsTricolourableKnot d' := by
  obtain ⟨a, -, b, -, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ :=
    shape_mapMarks (Mark.map fun c => if c = a then b else if c = b then a else c) d
  refine and_congr (iff_of_eq (congrArg (· = 1) h1.symm)) (and_congr h2.symm
    (and_congr (iff_of_eq (congrArg (· = []) h3.symm)) ?_))
  have e : (d.swapChords a b).marks =
      d.marks.map (Mark.map fun c => if c = a then b else if c = b then a else c) :=
    marks_mapMarks _ d
  rw [e, tricolourable_map_iff]
  intro c c' _ _
  split_ifs <;> omega

theorem isTricolourableKnot_moveR1s {d d' : Diagram Bool} (hd : d.Valid) (hwen : Mark.wen ∉ d.marks)
    (h : MoveR1s d d') : IsTricolourableKnot d ↔ IsTricolourableKnot d' := by
  obtain ⟨c, -, hadj, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := shape_mapMarks
    (fun z => if z = Mark.over c then Mark.under c else if z = Mark.under c then Mark.over c
      else z) d
  unfold IsTricolourableKnot
  rw [marks_swapMarks]
  refine ⟨fun ⟨e1, e2, e3, e4⟩ => ⟨h1.trans e1, h2.2 e2, h3.trans e3, ?_⟩,
    fun ⟨e1, e2, e3, e4⟩ => ?_⟩
  · exact tricolourable_kink (nodup_marks_of_valid hd hwen) (adjacent_marks e1 e2 hadj) e4
  · refine ⟨h1.symm.trans e1, h2.1 e2, h3.symm.trans e3, ?_⟩
    have hi := adjacent_marks (h1.symm.trans e1) (h2.1 e2) hadj
    have hn := nodup_marks_of_valid hd hwen
    have := tricolourable_kink (nodup_map_swapMark hn) (infix_map_swapMark_self hi) e4
    rwa [List.map_map, (swapMark_involutive _ _).comp_self, List.map_id] at this

theorem swapMark_three_involutive {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Involutive fun z => swapMark (Mark.under b) (Mark.under c)
      (swapMark (Mark.under a) (Mark.over c) (swapMark (Mark.over a) (Mark.over b) z)) := by
  intro z
  have ou : ∀ i j, Mark.over i ≠ Mark.under j := fun i j e => by cases e
  have oo : ∀ i j, (Mark.over i = Mark.over j) ↔ i = j := fun i j =>
    ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩
  have uu : ∀ i j, (Mark.under i = Mark.under j) ↔ i = j := fun i j =>
    ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩
  by_cases z = Mark.over a <;> by_cases z = Mark.over b <;> by_cases z = Mark.under a <;>
    by_cases z = Mark.over c <;> by_cases z = Mark.under b <;> by_cases z = Mark.under c <;>
    simp_all [swapMark, fun i j => (ou i j).symm, hab.symm, hac.symm, hbc.symm]

theorem isTricolourableKnot_moveR3 {d d' : Diagram Bool} (hd : d.Valid) (hwen : Mark.wen ∉ d.marks)
    (h : MoveR3 d d') : IsTricolourableKnot d ↔ IsTricolourableKnot d' := by
  obtain ⟨a, -, b, -, c, -, hac, g1, g2, g3, -, -, rfl⟩ := h
  set d' := ((d.swapMarks (Mark.over a) (Mark.over b)).swapMarks (Mark.under a)
    (Mark.over c)).swapMarks (Mark.under b) (Mark.under c) with hd'
  have hs : d'.strands.length = d.strands.length := by
    simp [hd', swapMarks, mapMarks, setStrands, setLoops, strands, mk]
  have hl : d'.loops = [] ↔ d.loops = [] := by
    simp [hd', swapMarks, mapMarks, setStrands, setLoops, loops, mk]
  have hn := nodup_marks_of_valid hd hwen
  have hm : d'.marks = ((d.marks.map (swapMark (Mark.over a) (Mark.over b))).map
      (swapMark (Mark.under a) (Mark.over c))).map (swapMark (Mark.under b) (Mark.under c)) := by
    rw [hd', marks_swapMarks, marks_swapMarks, marks_swapMarks]
  have key : d.strands.length = 1 → d.loops = [] →
      (Tricolourable d.marks ↔ Tricolourable d'.marks) := by
    intro e1 e2
    have i1 := adjacent_marks e1 e2 g1
    have i2 := adjacent_marks e1 e2 g2
    have i3 := adjacent_marks e1 e2 g3
    have hab : a ≠ b := fun e => ne_of_infix hn i1 (e ▸ rfl)
    have hbc : b ≠ c := fun e => ne_of_infix hn i3 (e ▸ rfl)
    rw [hm]
    refine ⟨tricolourable_triangle hn hab hac hbc i1 i2 i3, fun ht => ?_⟩
    have ou : ∀ i j, Mark.over i ≠ Mark.under j := fun i j e => by cases e
    have oo : ∀ {i j : ℕ}, i ≠ j → Mark.over i ≠ Mark.over j := fun h e =>
      h (by cases e; rfl)
    have uu : ∀ {i j : ℕ}, i ≠ j → Mark.under i ≠ Mark.under j := fun h e =>
      h (by cases e; rfl)
    have j1 := infix_map_swapMark (p := Mark.under b) (q := Mark.under c)
      (infix_map_swapMark (p := Mark.under a) (q := Mark.over c) (infix_map_swapMark_self i1)
        ⟨ou a a, oo hac⟩ ⟨ou b a, oo hbc⟩) ⟨ou a b, ou a c⟩ ⟨ou b b, ou b c⟩
    have j2 := infix_map_swapMark (p := Mark.under b) (q := Mark.under c)
      (infix_map_swapMark_self (infix_map_swapMark (p := Mark.over a) (q := Mark.over b) i2
        ⟨(ou a a).symm, (ou b a).symm⟩ ⟨oo hac.symm, oo hbc.symm⟩))
      ⟨uu hab, uu hac⟩ ⟨ou c b, ou c c⟩
    have j3 := infix_map_swapMark_self (infix_map_swapMark (p := Mark.under a) (q := Mark.over c)
      (infix_map_swapMark (p := Mark.over a) (q := Mark.over b) i3
        ⟨(ou a b).symm, (ou b b).symm⟩ ⟨(ou a c).symm, (ou b c).symm⟩)
      ⟨uu hab.symm, (ou c b).symm⟩ ⟨uu hac.symm, (ou c c).symm⟩)
    have := tricolourable_triangle (nodup_map_swapMark (nodup_map_swapMark
      (nodup_map_swapMark hn))) hab hac hbc j1 j2 j3 ht
    simp only [List.map_map] at this
    refine Eq.mp (congrArg _ ((List.map_congr_left fun z _ => ?_).trans (List.map_id _))) this
    exact swapMark_three_involutive hab hac hbc z
  unfold IsTricolourableKnot
  rw [hs, hl, show d'.vertices = d.vertices from rfl]
  exact and_congr_right fun e1 => and_congr_right fun e2 => and_congr_right fun _ => key e1 e2

theorem isTricolourableKnot_moveR2 {d d' : Diagram Bool} (hd : d.Valid) (hwen : Mark.wen ∉ d.marks)
    (h : MoveR2 d d') : IsTricolourableKnot d ↔ IsTricolourableKnot d' := by
  obtain ⟨a, -, b, -, -, g1, g2, rfl⟩ := h
  have hs : (d.removeChords [a, b]).strands.length = d.strands.length := by
    simp [removeChords, compact, mapMarks, setChords, setStrands, setLoops, strands, mk]
  have hl : (d.removeChords [a, b]).loops = [] ↔ d.loops = [] := by
    simp [removeChords, compact, mapMarks, setChords, setStrands, setLoops, loops, mk]
  have hn := nodup_marks_of_valid hd hwen
  have key : d.strands.length = 1 → d.loops = [] →
      (Tricolourable d.marks ↔ Tricolourable (d.removeChords [a, b]).marks) := by
    intro e1 e2
    set p : Mark → Bool := fun x => decide (∀ c ∈ [a, b], x.chord ≠ some c) with hp
    set e := ((d.setStrands (d.strands.map fun s => (s.1, s.2.1.filter p, s.2.2))).setLoops
      (d.loops.map fun w => w.filter p)) with he
    have hm : e.marks = d.marks.filter p := by
      simp [he, marks, words, setStrands, setLoops, strands, loops, mk, List.filter_flatten,
        Function.comp_def]
    set q : ℕ → Bool := fun c => decide (Mark.over c ∉ e.marks ∧ Mark.under c ∉ e.marks) with hq
    have hr : (d.removeChords [a, b]).marks =
        (d.marks.filter p).map (Mark.map (shiftDown ((List.range d.chords.length).filter q))) := by
      rw [show d.removeChords [a, b] = compact e from rfl, ← hm]
      exact marks_compact e
    rw [hr, ← tricolourable_filter_iff hn (adjacent_marks e1 e2 g1) (adjacent_marks e1 e2 g2),
      tricolourable_map_iff]
    have hmem : ∀ c, (Mark.over c ∈ d.marks.filter p ∨ Mark.under c ∈ d.marks.filter p) →
        c ∈ (List.range d.chords.length).filter fun c => !q c := by
      intro c hc
      refine List.mem_filter.2 ⟨?_, by simpa [hq, hm, imp_iff_not_or] using hc⟩
      have hc' : Mark.over c ∈ d.marks ∨ Mark.under c ∈ d.marks :=
        hc.imp (fun g => (List.mem_filter.1 g).1) fun g => (List.mem_filter.1 g).1
      rcases hc' with g | g
      · exact mem_flatMap_over.1 (hd.2.mem_iff.1
          (List.mem_filter.2 ⟨g, decide_eq_true fun e => by cases e⟩))
      · exact mem_flatMap_under.1 (hd.2.mem_iff.1
          (List.mem_filter.2 ⟨g, decide_eq_true fun e => by cases e⟩))
    intro c c' hc hc' he
    have hnd := map_shiftDown_filter (fun c => !q c) d.chords.length
    simp only [Bool.not_not] at hnd
    exact List.inj_on_of_nodup_map (hnd ▸ List.nodup_range) (hmem c hc) (hmem c' hc') he
  unfold IsTricolourableKnot
  rw [hs, hl, show (d.removeChords [a, b]).vertices = d.vertices from rfl]
  exact and_congr_right fun e1 => and_congr_right fun e2 => and_congr_right fun _ => key e1 e2

end SKTG

end WFoamB
