import Canon.Other.Proofs.Lemmas.DiagramAlgebra.BracketTransfer
import Canon.Other.Proofs.Lemmas.Knot.GridCable.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Loops as sums over letters

Points lie in blocks, in order within each block. A pairing `f` of the points and a planar pairing
`g` inside the blocks form loops. The number of loops is a sum over letters on the points when the
arcs of `g` carry the cup weight of the bracket vertex model and the pairing `f` carries suitable
weights: this survives bringing in two neighbours that `f` joins, with the cap weight on them.
-/

namespace Canon.QHolonomicity.Loops

open BracketTransfer

variable {Y ι : Type*} [DecidableEq Y]

/-- A pairing of the points of `s` within their blocks without crossings. -/
structure IsPlanarPairing (s : Finset Y) (blk : Y → ι) (p : Y → ℤ) (g : Y → Y) : Prop where
  mem : ∀ x ∈ s, g x ∈ s
  apply_apply : ∀ x ∈ s, g (g x) = x
  ne : ∀ x ∈ s, g x ≠ x
  blk_eq : ∀ x ∈ s, blk (g x) = blk x
  injOn : ∀ x ∈ s, ∀ y ∈ s, blk x = blk y → p x = p y → x = y
  noncrossing : ∀ x ∈ s, ∀ y ∈ s, blk x = blk y →
    ¬ (p x < p y ∧ p y < p (g x) ∧ p (g x) < p (g y))

/-- The number of loops of two pairings on a set of points. -/
noncomputable def loops (f g : Y → Y) (s : Finset Y) : ℕ :=
  Nat.card (Quotient (Relation.EqvGen.setoid fun a b : s => f a = b ∨ g a = b))

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The weight of the arcs of `g` at the letters `t`, the set of points with letter `true`. -/
def arcProduct (s : Finset Y) (p : Y → ℤ) (g : Y → Y) (t : Finset Y) : R :=
  ∏ z ∈ s, if p z < p (g z) then cupWeight A (decide (z ∈ t)) (decide (g z ∈ t)) else 1

/-- Every planar pairing in the blocks has as loop value the sum over letters weighted by `Ω`. -/
def IsLoopWeight (f : Y → Y) (s : Finset Y) (blk : Y → ι) (p : Y → ℤ) (Ω : Finset Y → R) :
    Prop :=
  ∀ g, IsPlanarPairing s blk p g →
    (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ loops f g s = ∑ t ∈ s.powerset, arcProduct A s p g t * Ω t

/-- Lying strictly between two values. -/
def Between (u v a : ℤ) : Prop := (u < a ∧ a < v) ∨ (v < a ∧ a < u)

variable {f g : Y → Y} {s : Finset Y} {blk : Y → ι} {p : Y → ℤ}

omit [DecidableEq Y] in
theorem IsPlanarPairing.lt_or_gt (hg : IsPlanarPairing s blk p g) {x y : Y} (hx : x ∈ s)
    (hy : y ∈ s) (hb : blk x = blk y) (hne : x ≠ y) : p x < p y ∨ p y < p x :=
  lt_or_gt_of_ne fun h => hne (hg.injOn x hx y hy hb h)

omit [DecidableEq Y] in
/-- A chord has both or none of the ends of another one between its ends. -/
theorem IsPlanarPairing.between_iff (hg : IsPlanarPairing s blk p g) {x a : Y} (hx : x ∈ s)
    (ha : a ∈ s) (hb : blk x = blk a) (h : a ≠ x) (h' : a ≠ g x) :
    Between (p x) (p (g x)) (p a) ↔ Between (p x) (p (g x)) (p (g a)) := by
  have hgx := hg.mem x hx
  have hga := hg.mem a ha
  have e1 := hg.apply_apply x hx
  have e2 := hg.apply_apply a ha
  have b1 := hg.blk_eq x hx
  have b2 := hg.blk_eq a ha
  have n1 : g a ≠ x := fun e => h' (by rw [← e2, e])
  have n2 : g a ≠ g x := fun e => h (by rw [← e2, e, e1])
  have t1 := hg.lt_or_gt ha hx hb.symm h
  have t2 := hg.lt_or_gt ha hgx (hb.symm.trans b1.symm) h'
  have t3 := hg.lt_or_gt hga hx (b2.trans hb.symm) n1
  have t4 := hg.lt_or_gt hga hgx (b2.trans (hb.symm.trans b1.symm)) n2
  have c1 := hg.noncrossing x hx a ha hb
  have c2 := hg.noncrossing a ha x hx hb.symm
  have c3 := hg.noncrossing (g x) hgx a ha (b1.trans hb)
  have c4 := hg.noncrossing a ha (g x) hgx (hb.symm.trans b1.symm)
  have c5 := hg.noncrossing x hx (g a) hga (hb.trans b2.symm)
  have c6 := hg.noncrossing (g a) hga x hx (b2.trans hb.symm)
  have c7 := hg.noncrossing (g x) hgx (g a) hga (b1.trans (hb.trans b2.symm))
  have c8 := hg.noncrossing (g a) hga (g x) hgx (b2.trans (hb.symm.trans b1.symm))
  simp only [e1, e2] at c1 c2 c3 c4 c5 c6 c7 c8
  unfold Between
  omega

/-- The chord between the other ends of two chords at neighbours, replacing the two. -/
def bridge (g : Y → Y) (x y : Y) : Y → Y :=
  Function.update (Function.update g (g x) (g y)) (g y) (g x)

variable {x y : Y}

section Step

variable (hg : IsPlanarPairing (insert x (insert y s)) blk p g) (hxs : x ∉ s) (hys : y ∉ s)
  (hd : x ≠ y)
include hg hxs hys hd

theorem other_mem (hne : g x ≠ y) :
    g x ∈ s ∧ g y ∈ s ∧ g x ≠ g y ∧
      ∀ a ∈ s, a ≠ g x → a ≠ g y → g a ∈ s ∧ g a ≠ g x ∧ g a ≠ g y := by
  have hxS : x ∈ insert x (insert y s) := Finset.mem_insert_self _ _
  have hyS : y ∈ insert x (insert y s) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have e1 := hg.apply_apply x hxS
  have e2 := hg.apply_apply y hyS
  have hne' : g y ≠ x := fun e => hne (by rw [← e, e2])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hg.mem x hxS
    simp [hne, hg.ne x hxS] at this
    exact this
  · have := hg.mem y hyS
    simp [hne', hg.ne y hyS] at this
    exact this
  · intro e
    exact hd (by rw [← e1, e, e2])
  · intro a ha h1 h2
    have haS : a ∈ insert x (insert y s) := by simp [ha]
    have e3 := hg.apply_apply a haS
    have n1 : g a ≠ x := fun e => h1 (by rw [← e, e3])
    have n2 : g a ≠ y := fun e => h2 (by rw [← e, e3])
    have := hg.mem a haS
    simp [n1, n2] at this
    exact ⟨this, fun e => hxs (by rwa [← e1, ← e, e3]), fun e => hys (by rwa [← e2, ← e, e3])⟩

theorem isPlanarPairing_bridge (hb : blk x = blk y) (hlt : p x < p y)
    (hadj : ∀ a ∈ s, blk a = blk x → p a < p x ∨ p y < p a) (hne : g x ≠ y) :
    IsPlanarPairing s blk p (bridge g x y) := by
  have hxS : x ∈ insert x (insert y s) := Finset.mem_insert_self _ _
  have hyS : y ∈ insert x (insert y s) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hS : ∀ a ∈ s, a ∈ insert x (insert y s) := fun a ha => by simp [ha]
  obtain ⟨hz, hz', hzz, hrest⟩ := other_mem hg hxs hys hd hne
  have bz := hg.blk_eq x hxS
  have bz' := hg.blk_eq y hyS
  have v1 : bridge g x y (g y) = g x := by simp [bridge]
  have v2 : bridge g x y (g x) = g y := by simp [bridge, hzz]
  have v3 : ∀ a, a ≠ g x → a ≠ g y → bridge g x y a = g a := fun a h1 h2 => by
    simp [bridge, h1, h2]
  -- a chord that does not meet the four points does not cross the new one
  have key : ∀ a ∈ s, a ≠ g x → a ≠ g y → blk a = blk x →
      (Between (p (g x)) (p (g y)) (p a) ↔ Between (p (g x)) (p (g y)) (p (g a))) := by
    intro a ha h1 h2 hab
    obtain ⟨hga, n1, n2⟩ := hrest a ha h1 h2
    have ax : a ≠ x := fun e => hxs (e ▸ ha)
    have ay : a ≠ y := fun e => hys (e ▸ ha)
    have i1 := hg.between_iff hxS (hS a ha) hab.symm ax h1
    have i2 := hg.between_iff hyS (hS a ha) (hb.symm.trans hab.symm) ay h2
    have o1 := hadj a ha hab
    have o2 := hadj (g a) hga ((hg.blk_eq a (hS a ha)).trans hab)
    have o3 := hadj (g x) hz bz
    have o4 := hadj (g y) hz' (bz'.trans hb.symm)
    have t1 := hg.lt_or_gt (hS a ha) (hS _ hz) (hab.trans bz.symm) h1
    have t2 := hg.lt_or_gt (hS a ha) (hS _ hz') (hab.trans (hb.trans bz'.symm)) h2
    have t3 := hg.lt_or_gt (hS _ hga) (hS _ hz)
      ((hg.blk_eq a (hS a ha)).trans (hab.trans bz.symm)) n1
    have t4 := hg.lt_or_gt (hS _ hga) (hS _ hz')
      ((hg.blk_eq a (hS a ha)).trans (hab.trans (hb.trans bz'.symm))) n2
    unfold Between at *
    omega
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
    fun a ha b hb' => hg.injOn a (hS a ha) b (hS b hb'), fun a ha b hb' hab => ?_⟩
  · rcases eq_or_ne a (g y) with rfl | h2
    · rwa [v1]
    rcases eq_or_ne a (g x) with rfl | h1
    · rwa [v2]
    rw [v3 a h1 h2]; exact (hrest a ha h1 h2).1
  · rcases eq_or_ne a (g y) with rfl | h2
    · rw [v1, v2]
    rcases eq_or_ne a (g x) with rfl | h1
    · rw [v2, v1]
    obtain ⟨-, n1, n2⟩ := hrest a ha h1 h2
    rw [v3 a h1 h2, v3 _ n1 n2, hg.apply_apply a (hS a ha)]
  · rcases eq_or_ne a (g y) with rfl | h2
    · rw [v1]; exact hzz
    rcases eq_or_ne a (g x) with rfl | h1
    · rw [v2]; exact hzz.symm
    rw [v3 a h1 h2]; exact hg.ne a (hS a ha)
  · rcases eq_or_ne a (g y) with rfl | h2
    · rw [v1, bz, bz', hb]
    rcases eq_or_ne a (g x) with rfl | h1
    · rw [v2, bz, bz', hb]
    rw [v3 a h1 h2]; exact hg.blk_eq a (hS a ha)
  · rcases eq_or_ne a b with rfl | hne'
    · omega
    by_cases ea : a = g x ∨ a = g y
    · by_cases eb : b = g x ∨ b = g y
      · rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;>
          first | exact absurd rfl hne' | (simp only [v1, v2]; omega)
      push Not at eb
      rw [v3 b eb.1 eb.2]
      rcases ea with rfl | rfl
      · rw [v2]; have := key b hb' eb.1 eb.2 (hab.symm.trans bz)
        unfold Between at this; omega
      · rw [v1]; have := key b hb' eb.1 eb.2 ((hab.symm.trans bz').trans hb.symm)
        unfold Between at this; omega
    push Not at ea
    rw [v3 a ea.1 ea.2]
    by_cases eb : b = g x ∨ b = g y
    · rcases eb with rfl | rfl
      · rw [v2]; have := key a ha ea.1 ea.2 (hab.trans bz)
        unfold Between at this; omega
      · rw [v1]; have := key a ha ea.1 ea.2 ((hab.trans bz').trans hb.symm)
        unfold Between at this; omega
    push Not at eb
    rw [v3 b eb.1 eb.2]
    exact hg.noncrossing a (hS a ha) b (hS b hb') hab

omit hys hd in
theorem isPlanarPairing_erase (hyx : y ∉ s) (he : g x = y) : IsPlanarPairing s blk p g := by
  have hS : ∀ a ∈ s, a ∈ insert x (insert y s) := fun a ha => by simp [ha]
  have e := hg.apply_apply x (Finset.mem_insert_self _ _)
  rw [he] at e
  refine ⟨fun a ha => ?_, fun a ha => hg.apply_apply a (hS a ha), fun a ha => hg.ne a (hS a ha),
    fun a ha => hg.blk_eq a (hS a ha), fun a ha b hb => hg.injOn a (hS a ha) b (hS b hb),
    fun a ha b hb => hg.noncrossing a (hS a ha) b (hS b hb)⟩
  have e3 := hg.apply_apply a (hS a ha)
  have n1 : g a ≠ x := fun h => hyx (by rwa [← he, ← h, e3])
  have n2 : g a ≠ y := fun h => hxs (by rwa [← e, ← h, e3])
  have := hg.mem a (hS a ha)
  simp [n1, n2] at this
  exact this

theorem loops_erase (hf : f.Involutive) (hxy : f x = y) (he : g x = y) :
    loops f g (insert x (insert y s)) = loops f g s + 1 := by
  classical
  have ey : g y = x := he ▸ hg.apply_apply x (Finset.mem_insert_self _ _)
  have fy : f y = x := hxy ▸ hf x
  have hpair : ∀ a, a = x ∨ a = y → ∀ b, f a = b ∨ g a = b → b = x ∨ b = y := by
    rintro a (rfl | rfl) b (h | h) <;> simp_all
  have hclosed : ∀ a, a ∈ insert x (insert y s) → ∀ b, f a = b ∨ g a = b →
      ((a = x ∨ a = y) ↔ (b = x ∨ b = y)) := by
    intro a ha b h
    refine ⟨fun h' => hpair a h' b h, fun h' => hpair b h' a ?_⟩
    rcases h with h | h
    · exact .inl (h ▸ hf a)
    · exact .inr (h ▸ hg.apply_apply a ha)
  let S := {a // a ∈ insert x (insert y s)}
  let rs := Relation.EqvGen.setoid fun a b : s => f a = b ∨ g a = b
  let F : S → Option (Quotient rs) := fun a =>
    if h : (a : Y) = x ∨ (a : Y) = y then none
    else some (Quotient.mk rs ⟨a, ((Finset.mem_insert.1 a.2).resolve_left fun e => h (.inl e)) |>
      fun m => (Finset.mem_insert.1 m).resolve_left fun e => h (.inr e)⟩)
  have hF : ∀ a b : S, f a = b ∨ g a = b → F a = F b := by
    intro a b h
    have := hclosed a a.2 b h
    by_cases h' : (a : Y) = x ∨ (a : Y) = y
    · simp [F, h', this.1 h']
    · simp only [F, dif_neg h', dif_neg (this.not.1 h')]
      exact congrArg some (Quotient.sound (.rel _ _ h))
  have hFinv : ∀ a b : S, Relation.EqvGen (fun a b : S => f a = b ∨ g a = b) a b → F a = F b := by
    intro a b h
    induction h with
    | rel a b h => exact hF a b h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  have hinj : ∀ a b : S, F a = F b → Relation.EqvGen (fun a b : S => f a = b ∨ g a = b) a b := by
    intro a b h
    by_cases ha : (a : Y) = x ∨ (a : Y) = y <;> by_cases hb : (b : Y) = x ∨ (b : Y) = y
    · rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [Subtype.ext (ha.trans hb.symm)]; exact .refl _
      · exact .rel _ _ (.inl (by rw [ha, hb, hxy]))
      · exact .rel _ _ (.inl (by rw [ha, hb, fy]))
      · rw [Subtype.ext (ha.trans hb.symm)]; exact .refl _
    · simp [F, ha, hb] at h
    · simp [F, ha, hb] at h
    · simp only [F, dif_neg ha, dif_neg hb, Option.some.injEq] at h
      have := Quotient.exact h
      have lift : ∀ c d : s, Relation.EqvGen (fun a b : s => f a = b ∨ g a = b) c d →
          Relation.EqvGen (fun a b : S => f a = b ∨ g a = b) ⟨c, by simp [c.2]⟩
            ⟨d, by simp [d.2]⟩ := by
        intro c d hcd
        induction hcd with
        | rel c d h => exact .rel _ _ h
        | refl => exact .refl _
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
      exact lift _ _ this
  rw [loops, loops, ← Finite.card_option]
  refine Nat.card_eq_of_bijective (Quotient.lift F hFinv) ⟨?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ h
    exact Quotient.sound (hinj a b h)
  · rintro (_ | ⟨⟨a, ha⟩⟩)
    · exact ⟨⟦⟨x, by simp⟩⟧, by simp [F]⟩
    · refine ⟨⟦⟨a, by simp [ha]⟩⟧, ?_⟩
      have : ¬ (a = x ∨ a = y) := by rintro (rfl | rfl) <;> tauto
      simp [F, this]
      rfl

theorem loops_bridge (hf : f.Involutive) (hxy : f x = y) (hne : g x ≠ y) :
    loops f g (insert x (insert y s)) = loops f (bridge g x y) s := by
  obtain ⟨hz, hz', hzz, hrest⟩ := other_mem hg hxs hys hd hne
  have fy : f y = x := hxy ▸ hf x
  have e1 := hg.apply_apply x (Finset.mem_insert_self _ _)
  have e2 := hg.apply_apply y (by simp)
  let G : {a // a ∈ insert x (insert y s)} → s := fun a =>
    if h : (a : Y) = x then ⟨g x, hz⟩ else if h' : (a : Y) = y then ⟨g y, hz'⟩ else
      ⟨a, (Finset.mem_insert.1 ((Finset.mem_insert.1 a.2).resolve_left h)).resolve_left h'⟩
  have Gx : ∀ h, G ⟨x, h⟩ = ⟨g x, hz⟩ := fun h => by simp [G]
  have hyx : y ≠ x := hd.symm
  have Gy : ∀ h, G ⟨y, h⟩ = ⟨g y, hz'⟩ := fun h => by simp [G, hyx]
  have Gs : ∀ a : s, ∀ h, G ⟨a, h⟩ = a := fun a h => by
    have h1 : (a : Y) ≠ x := fun e => hxs (e ▸ a.2)
    have h2 : (a : Y) ≠ y := fun e => hys (e ▸ a.2)
    simp [G, h1, h2]
  have mem_cases : ∀ a : {a // a ∈ insert x (insert y s)},
      (a : Y) = x ∨ (a : Y) = y ∨ (a : Y) ∈ s :=
    fun a => (Finset.mem_insert.1 a.2).imp_right Finset.mem_insert.1
  refine card_quotient_eq_of_inverse G (fun a => ⟨a, by simp [a.2]⟩) (Setoid.eqvGen_le ?_)
    (Setoid.eqvGen_le ?_) ?_ fun a => by rw [Gs]
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    change f a = b ∨ g a = b at h
    show Relation.EqvGen _ (G _) (G _)
    have bz : Relation.EqvGen (fun a b : s => f a = b ∨ bridge g x y a = b) ⟨g x, hz⟩ ⟨g y, hz'⟩ :=
      .rel _ _ (.inr (by simp [bridge, hzz]))
    rcases (Finset.mem_insert.1 ha).imp_right Finset.mem_insert.1 with rfl | rfl | has
    · rcases h with rfl | rfl
      · subst hxy; rw [Gx, Gy]; exact bz
      · rw [Gx, Gs ⟨g a, hz⟩]; exact .refl _
    · rcases h with rfl | rfl
      · subst fy; rw [Gy, Gx]; exact .symm _ _ bz
      · rw [Gy, Gs ⟨g a, hz'⟩]; exact .refl _
    · rw [Gs ⟨a, has⟩]
      rcases h with rfl | rfl
      · have h1 : f a ≠ x := fun e => hys (by rw [← hxy, ← e, hf a]; exact has)
        have h2 : f a ≠ y := fun e => hxs (by rw [← fy, ← e, hf a]; exact has)
        rw [Gs ⟨f a, by simpa [h1, h2] using hb⟩]
        exact .rel _ _ (.inl rfl)
      · rcases eq_or_ne a (g x) with rfl | h1
        · simp only [e1] at *
          rw [Gx]; exact .refl _
        rcases eq_or_ne a (g y) with rfl | h2
        · simp only [e2] at *
          rw [Gy]; exact .refl _
        rw [Gs ⟨g a, (hrest a has h1 h2).1⟩]
        exact .rel _ _ (.inr (by simp [bridge, h1, h2]))
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    change f a = b ∨ bridge g x y a = b at h
    show Relation.EqvGen _ _ _
    rcases h with h | h
    · exact .rel _ _ (.inl h)
    have step : Relation.EqvGen (fun a b : {a // a ∈ insert x (insert y s)} => f a = b ∨ g a = b)
        ⟨g x, by simp [hz]⟩ ⟨g y, by simp [hz']⟩ :=
      .trans _ ⟨x, by simp⟩ _ (.rel _ _ (.inr e1))
        (.trans _ ⟨y, by simp⟩ _ (.rel _ _ (.inl hxy)) (.rel _ _ (.inr rfl)))
    rcases eq_or_ne a (g y) with rfl | h2
    · obtain rfl : g x = b := by simpa [bridge] using h
      exact .symm _ _ step
    rcases eq_or_ne a (g x) with rfl | h1
    · obtain rfl : g y = b := by simpa [bridge, h2] using h
      exact step
    exact .rel _ _ (.inr (by simpa [bridge, h1, h2] using h))
  · rintro ⟨a, ha⟩
    show Relation.EqvGen _ _ _
    rcases (Finset.mem_insert.1 ha).imp_right Finset.mem_insert.1 with rfl | rfl | has
    · exact .rel _ _ (.inr (by rw [Gx]; exact e1))
    · exact .rel _ _ (.inr (by rw [Gy]; exact e2))
    · rw [Gs ⟨a, has⟩]; exact .refl _

end Step

/-- The weight of the two ends of one arc. -/
def pairWeight (p : Y → ℤ) (a b : Y) (u v : Bool) : R :=
  if p a < p b then cupWeight A u v else cupWeight A v u

omit [DecidableEq Y] in
theorem sum_cap_pairWeight {a b : Y} {u v : Bool} (hlt : p x < p y)
    (ha : p a < p x ∨ p y < p a) (hb : p b < p x ∨ p y < p b)
    (hnest : p a < p x → p b < p x → p b < p a) (hnest' : p y < p a → p y < p b → p b < p a)
    (hcross : ¬ (p y < p a ∧ p b < p x)) :
    ∑ i, ∑ k, capWeight A i k * (pairWeight A p a x u i * pairWeight A p b y v k) =
      pairWeight A p a b u v := by
  unfold pairWeight
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have := hnest ha hb
    simp only [if_pos ha, if_pos (hb.trans hlt), if_neg this.not_gt]
    cases u <;> cases v <;> simp [cupWeight, capWeight]
  · simp only [if_pos ha, if_neg hb.not_gt, if_pos ((ha.trans hlt).trans hb)]
    cases u <;> cases v <;> simp [cupWeight, capWeight]
  · exact absurd ⟨ha, hb⟩ hcross
  · have := hnest' ha hb
    simp only [if_neg (hlt.trans ha).not_gt, if_neg hb.not_gt, if_neg this.not_gt]
    cases u <;> cases v <;> simp [cupWeight, capWeight]

theorem arcProduct_split (hg : IsPlanarPairing s blk p g) {a : Y} (ha : a ∈ s) (t : Finset Y) :
    arcProduct A s p g t = pairWeight A p a (g a) (decide (a ∈ t)) (decide (g a ∈ t)) *
      arcProduct A ((s.erase a).erase (g a)) p g t := by
  have hga : g a ∈ s.erase a := Finset.mem_erase.2 ⟨hg.ne a ha, hg.mem a ha⟩
  unfold arcProduct
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ hga, ← mul_assoc]
  congr 1
  rw [hg.apply_apply a ha, pairWeight]
  rcases hg.lt_or_gt (hg.mem a ha) ha (hg.blk_eq a ha) (hg.ne a ha) with h | h
  · rw [if_neg h.not_gt, if_pos h, if_neg h.not_gt, one_mul]
  · rw [if_pos h, if_neg h.not_gt, if_pos h, mul_one]

theorem arcProduct_congr {s' : Finset Y} {g' : Y → Y} {t t' : Finset Y} (hs : s = s')
    (hg : ∀ z ∈ s', g z = g' z) (ht : ∀ z ∈ s', (z ∈ t ↔ z ∈ t') ∧ (g' z ∈ t ↔ g' z ∈ t')) :
    arcProduct A s p g t = arcProduct A s' p g' t' := by
  subst hs
  refine Finset.prod_congr rfl fun z hz => ?_
  rw [hg z hz, decide_eq_decide.2 (ht z hz).1, decide_eq_decide.2 (ht z hz).2]

theorem sum_insert_insert (hxs : x ∉ s) (hys : y ∉ s) (hd : x ≠ y) (G : Finset Y → R) :
    ∑ t ∈ (insert x (insert y s)).powerset, G t =
      ∑ t ∈ s.powerset, ∑ i : Bool, ∑ k : Bool,
        G ((if i then {x} else ∅) ∪ (if k then {y} else ∅) ∪ t) := by
  rw [Finset.sum_powerset_insert (by simp [hxs, hd]), Finset.sum_powerset_insert hys,
    Finset.sum_powerset_insert hys, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Finset.insert_eq,
    Finset.union_assoc, Finset.empty_union]
  abel

set_option maxHeartbeats 800000 in
-- many cases of the letters at the four points concerned
/-- Two neighbours in a block that `f` joins may be brought in, with the cap weight on them. -/
theorem IsLoopWeight.insert_pair {Ω Ω' : Finset Y → R} (h : IsLoopWeight A f s blk p Ω)
    (hf : f.Involutive) (hxs : x ∉ s) (hys : y ∉ s) (hd : x ≠ y) (hxy : f x = y)
    (hb : blk x = blk y) (hlt : p x < p y)
    (hadj : ∀ a ∈ s, blk a = blk x → p a < p x ∨ p y < p a)
    (hΩ : ∀ t, t ⊆ insert x (insert y s) →
      Ω' t = capWeight A (decide (x ∈ t)) (decide (y ∈ t)) * Ω ((t.erase x).erase y)) :
    IsLoopWeight A f (insert x (insert y s)) blk p Ω' := by
  intro g hg
  have hxS : x ∈ insert x (insert y s) := Finset.mem_insert_self _ _
  have hyS : y ∈ insert x (insert y s) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  -- a set of letters with given letters at the two new points
  set U : Bool → Bool → Finset Y → Finset Y :=
    fun i k t => (if i then {x} else ∅) ∪ (if k then {y} else ∅) ∪ t with hU
  have facts : ∀ t ∈ s.powerset, ∀ i k, decide (x ∈ U i k t) = i ∧ decide (y ∈ U i k t) = k ∧
      ((U i k t).erase x).erase y = t ∧ U i k t ⊆ insert x (insert y s) ∧
      ∀ z ∈ s, (z ∈ U i k t ↔ z ∈ t) := by
    intro t ht i k
    rw [Finset.mem_powerset] at ht
    have ex : x ∉ t := fun e => hxs (ht e)
    have ey : y ∉ t := fun e => hys (ht e)
    refine ⟨by cases i <;> cases k <;> simp [hU, ex, hd],
      by cases i <;> cases k <;> simp [hU, ey, hd.symm], ?_, ?_, fun z hz => ?_⟩
    · ext z
      by_cases e1 : z = x <;> by_cases e2 : z = y <;> cases i <;> cases k <;>
        simp_all
    · intro z hz
      cases i <;> cases k <;> simp [hU] at hz <;> simp <;> tauto
    · have e1 : z ≠ x := fun e => hxs (e ▸ hz)
      have e2 : z ≠ y := fun e => hys (e ▸ hz)
      cases i <;> cases k <;> simp [hU, e1, e2]
  rw [sum_insert_insert hxs hys hd]
  have hS : ∀ a ∈ s, a ∈ insert x (insert y s) := fun a ha => by simp [ha]
  by_cases he : g x = y
  · have hg' := isPlanarPairing_erase hg hxs hys he
    rw [loops_erase hg hxs hys hd hf hxy he, pow_succ, h g hg', Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hterm : ∀ i k, arcProduct A (insert x (insert y s)) p g (U i k t) * Ω' (U i k t) =
        (capWeight A i k * cupWeight A i k) * (arcProduct A s p g t * Ω t) := by
      intro i k
      obtain ⟨fx, fy', fe, fs, fz⟩ := facts t ht i k
      rw [hΩ _ fs, fx, fy', fe, arcProduct_split A hg hxS, he, pairWeight, if_pos hlt, fx, fy',
        arcProduct_congr A (s' := s) (g' := g) (t' := t) ?_ (fun _ _ => rfl) ?_]
      · ring
      · ext z
        by_cases e1 : z = x <;> by_cases e2 : z = y <;> simp_all
      · exact fun z hz => ⟨fz z hz, fz _ (hg'.mem z hz)⟩
    simp only [hU] at hterm ⊢
    simp only [Fintype.sum_bool, hterm]
    simp [cupWeight, capWeight]
    ring
  · have hg' := isPlanarPairing_bridge hg hxs hys hd hb hlt hadj he
    obtain ⟨hz, hz', hzz, hrest⟩ := other_mem hg hxs hys hd he
    rw [loops_bridge hg hxs hys hd hf hxy he, h _ hg']
    refine Finset.sum_congr rfl fun t ht => ?_
    have v : bridge g x y (g x) = g y := by simp [bridge, hzz]
    set s₀ := (s.erase (g x)).erase (g y)
    have hterm : ∀ i k, arcProduct A (insert x (insert y s)) p g (U i k t) * Ω' (U i k t) =
        capWeight A i k * (pairWeight A p (g x) x (decide (g x ∈ t)) i *
          pairWeight A p (g y) y (decide (g y ∈ t)) k) * (arcProduct A s₀ p g t * Ω t) := by
      intro i k
      obtain ⟨fx, fy', fe, fs, fz⟩ := facts t ht i k
      have hgS : IsPlanarPairing (insert x (insert y s)) blk p g := hg
      have e1 := hg.apply_apply x hxS
      have e2 := hg.apply_apply y hyS
      have hy1 : y ∈ ((insert x (insert y s)).erase (g x)).erase x := by
        simp [hd.symm, Ne.symm he]
      have split2 : arcProduct A (((insert x (insert y s)).erase (g x)).erase x) p g (U i k t) =
          pairWeight A p (g y) y (decide (g y ∈ U i k t)) (decide (y ∈ U i k t)) *
            arcProduct A s₀ p g (U i k t) := by
        have hgy : g y ∈ (((insert x (insert y s)).erase (g x)).erase x).erase y := by
          have q1 : g y ≠ x := fun e => he (by rw [← e, e2])
          simp [hg.ne y hyS, q1, hzz.symm, hz']
        unfold arcProduct
        rw [← Finset.mul_prod_erase _ _ hy1, ← Finset.mul_prod_erase _ _ hgy, ← mul_assoc]
        congr 1
        · rw [e2, pairWeight]
          rcases hg.lt_or_gt (hS _ hz') hyS (hg.blk_eq y hyS) (hg.ne y hyS) with q | q
          · rw [if_neg q.not_gt, if_pos q, if_pos q, one_mul]
          · rw [if_pos q, if_neg q.not_gt, if_neg q.not_gt, mul_one]
        · refine Finset.prod_congr ?_ fun _ _ => rfl
          ext z
          have q1 : z ∈ s → z ≠ x ∧ z ≠ y := fun q => ⟨fun e => hxs (e ▸ q), fun e => hys (e ▸ q)⟩
          simp only [s₀, Finset.mem_erase, Finset.mem_insert]
          tauto
      rw [hΩ _ fs, fx, fy', fe, arcProduct_split A hg (hS _ hz), e1, split2, fx, fy',
        decide_eq_decide.2 (fz _ hz), decide_eq_decide.2 (fz _ hz'),
        arcProduct_congr A (s := s₀) (s' := s₀) (g' := g) (t' := t) rfl (fun _ _ => rfl) ?_]
      · ring
      · intro z hz0
        simp only [s₀, Finset.mem_erase] at hz0
        exact ⟨fz z hz0.2.2, fz _ (hrest z hz0.2.2 hz0.2.1 hz0.1).1⟩
    rw [arcProduct_split A hg' hz, v, arcProduct_congr A (s' := s₀) (g' := g) (t' := t) rfl
      (fun z hz0 => by simp only [s₀, Finset.mem_erase] at hz0; simp [bridge, hz0.1, hz0.2.1])
      (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)]
    simp only [hU] at hterm ⊢
    simp only [hterm, ← Finset.sum_mul]
    rw [sum_cap_pairWeight A hlt (hadj _ hz (hg.blk_eq x hxS))
      (hadj _ hz' ((hg.blk_eq y hyS).trans hb.symm))]
    · ring
    all_goals
      have c1 := hg.noncrossing (g x) (hS _ hz) (g y) (hS _ hz')
        ((hg.blk_eq x hxS).trans (hb.trans (hg.blk_eq y hyS).symm))
      have c3 := hg.noncrossing x hxS y hyS hb
      have c4 := hg.noncrossing (g y) (hS _ hz') x hxS ((hg.blk_eq y hyS).trans hb.symm)
      simp only [hg.apply_apply x hxS, hg.apply_apply y hyS] at c1 c3 c4
      have c5 := hg.lt_or_gt (hS _ hz) (hS _ hz')
        ((hg.blk_eq x hxS).trans (hb.trans (hg.blk_eq y hyS).symm)) hzz
      omega

/-- A bundle of nested pairs that `f` joins may be brought in between two neighbours. -/
theorem IsLoopWeight.insert_bundle {Ω Ω' : Finset Y → R} {n : ℕ} (a b : Fin n → Y)
    (h : IsLoopWeight A f s blk p Ω) (hf : f.Involutive) (hab : ∀ i, f (a i) = b i)
    (ha : ∀ i, a i ∉ s) (hb : ∀ i, b i ∉ s) (hne : ∀ i k, a i ≠ b k)
    (hblk : ∀ i, blk (a i) = blk (b i)) (hblk' : ∀ i k, blk (a i) = blk (a k))
    (hlt : ∀ i k, p (a i) < p (b k))
    (hnest : ∀ i k, i < k → p (a i) < p (a k) ∧ p (b k) < p (b i))
    (hadj : ∀ i, ∀ c ∈ s, blk c = blk (a i) → p c < p (a i) ∨ p (b i) < p c)
    (hΩ : ∀ t, t ⊆ s ∪ (Finset.univ.image a ∪ Finset.univ.image b) →
      Ω' t = (∏ i, capWeight A (decide (a i ∈ t)) (decide (b i ∈ t))) * Ω (t ∩ s))
    (hΩs : ∀ t, Ω (t ∩ s) = Ω t) :
    IsLoopWeight A f (s ∪ (Finset.univ.image a ∪ Finset.univ.image b)) blk p Ω' := by
  induction n generalizing s Ω Ω' with
  | zero =>
    intro g hg
    simp only [Finset.univ_eq_empty, Finset.image_empty, Finset.union_empty] at hg ⊢
    rw [h g hg]
    refine Finset.sum_congr rfl fun t ht => congrArg _ ?_
    rw [hΩ t (by simpa using ht), hΩs]
    simp
  | succ n ih =>
    have hbne : b 0 ∉ s := hb 0
    have h1 := h.insert_pair A hf (ha 0) (hb 0) (hne 0 0) (hab 0) (hblk 0) (hlt 0 0)
      (hadj 0) (Ω' := fun t =>
        capWeight A (decide (a 0 ∈ t)) (decide (b 0 ∈ t)) * Ω ((t.erase (a 0)).erase (b 0)))
      fun _ _ => rfl
    have ainj : ∀ i k, i < k → a i ≠ a k := fun i k hik e => by
      have := (hnest i k hik).1; rw [e] at this; omega
    have binj : ∀ i k, i < k → b i ≠ b k := fun i k hik e => by
      have := (hnest i k hik).2; rw [e] at this; omega
    have hset : s ∪ (Finset.univ.image a ∪ Finset.univ.image b) = insert (a 0) (insert (b 0) s) ∪
        (Finset.univ.image (fun i => a (Fin.succ i)) ∪
          Finset.univ.image (fun i => b (Fin.succ i))) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.exists_fin_succ]
      tauto
    rw [hset]
    refine ih (fun i => a i.succ) (fun i => b i.succ) h1 (fun i => hab _) (fun i => ?_)
      (fun i => ?_)
      (fun i k => hne _ _) (fun i => hblk _) (fun i k => hblk' _ _) (fun i k => hlt _ _)
      (fun i k hik => hnest _ _ (Fin.succ_lt_succ_iff.2 hik)) (fun i c hc hcb => ?_)
      (fun t ht => ?_) fun t => ?_
    · simp only [Finset.mem_insert, not_or]
      exact ⟨(ainj 0 _ i.succ_pos).symm, hne _ _, ha _⟩
    · simp only [Finset.mem_insert, not_or]
      exact ⟨(hne _ _).symm, (binj 0 _ i.succ_pos).symm, hb _⟩
    · rcases Finset.mem_insert.1 hc with rfl | hc
      · exact .inl (hnest 0 _ i.succ_pos).1
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact .inr (hnest 0 _ i.succ_pos).2
      · exact hadj _ c hc hcb
    · have e1 : a 0 ∈ insert (a 0) (insert (b 0) s) := Finset.mem_insert_self _ _
      have e2 : b 0 ∈ insert (a 0) (insert (b 0) s) := by simp
      rw [hΩ t (hset ▸ ht), Fin.prod_univ_succ, decide_eq_decide.2 (show a 0 ∈ t ↔
        a 0 ∈ t ∩ insert (a 0) (insert (b 0) s) by simp [e1]), decide_eq_decide.2 (show b 0 ∈ t ↔
        b 0 ∈ t ∩ insert (a 0) (insert (b 0) s) by simp [e2]), ← hΩs ((( t ∩ _).erase _).erase _)]
      have : ((t ∩ insert (a 0) (insert (b 0) s)).erase (a 0)).erase (b 0) ∩ s = t ∩ s := by
        ext z
        have q1 : z ∈ s → z ≠ a 0 ∧ z ≠ b 0 := fun q =>
          ⟨fun e => ha 0 (e ▸ q), fun e => hb 0 (e ▸ q)⟩
        simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
        tauto
      rw [this]
      ring
    · rw [← hΩs (((t ∩ _).erase _).erase _), ← hΩs ((t.erase _).erase _)]
      congr 1
      · simp
      · congr 1
        ext z
        have q1 : z ∈ s → z ≠ a 0 ∧ z ≠ b 0 := fun q =>
          ⟨fun e => ha 0 (e ▸ q), fun e => hb 0 (e ▸ q)⟩
        simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
        tauto

omit [DecidableEq Y] in
/-- Two orders and two systems of blocks with the same pairings of points within blocks: the second
system may be finer, its blocks not interlacing in the first. -/
theorem IsPlanarPairing.of_refines {κ : Type*} {blk' : Y → κ} {p' : Y → ℤ}
    (hg : IsPlanarPairing s blk' p' g)
    (hb : ∀ a ∈ s, ∀ b ∈ s, blk' a = blk' b → blk a = blk b)
    (hp : ∀ a ∈ s, ∀ b ∈ s, blk' a = blk' b → (p a < p b ↔ p' a < p' b))
    (hinj : ∀ a ∈ s, ∀ b ∈ s, blk a = blk b → p a = p b → a = b)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, blk' a = blk' c → blk' b = blk' d →
      blk a = blk b → blk' a ≠ blk' b → ¬ (p a < p b ∧ p b < p c ∧ p c < p d)) :
    IsPlanarPairing s blk p g := by
  refine ⟨hg.mem, hg.apply_apply, hg.ne,
    fun a ha => hb _ (hg.mem a ha) a ha (hg.blk_eq a ha), hinj, fun a ha b hb' hab h => ?_⟩
  have ea := hg.blk_eq a ha
  have eb := hg.blk_eq b hb'
  have hga := hg.mem a ha
  have hgb := hg.mem b hb'
  by_cases hab' : blk' a = blk' b
  · exact hg.noncrossing a ha b hb' hab' ⟨(hp a ha b hb' hab').1 h.1,
      (hp b hb' _ hga (hab'.symm.trans ea.symm)).1 h.2.1,
      (hp _ hga _ hgb ((ea.trans hab').trans eb.symm)).1 h.2.2⟩
  · exact hsep a ha b hb' _ hga _ hgb ea.symm eb.symm hab hab' h

theorem IsLoopWeight.of_refines {κ : Type*} {blk' : Y → κ} {p' : Y → ℤ} {Ω : Finset Y → R}
    (h : IsLoopWeight A f s blk p Ω)
    (hb : ∀ a ∈ s, ∀ b ∈ s, blk' a = blk' b → blk a = blk b)
    (hp : ∀ a ∈ s, ∀ b ∈ s, blk' a = blk' b → (p a < p b ↔ p' a < p' b))
    (hinj : ∀ a ∈ s, ∀ b ∈ s, blk a = blk b → p a = p b → a = b)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, blk' a = blk' c → blk' b = blk' d →
      blk a = blk b → blk' a ≠ blk' b → ¬ (p a < p b ∧ p b < p c ∧ p c < p d)) :
    IsLoopWeight A f s blk' p' Ω := fun g hg => by
  rw [h g (hg.of_refines hb hp hinj hsep)]
  refine Finset.sum_congr rfl fun t _ => congrArg (· * Ω t) (Finset.prod_congr rfl fun z hz => ?_)
  rw [if_congr (hp z hz _ (hg.mem z hz) (hg.blk_eq z hz).symm) rfl rfl]

/-- Without points there is one state of letters and no loop. -/
theorem isLoopWeight_empty {Ω : Finset Y → R} (hΩ : Ω ∅ = 1) :
    IsLoopWeight A f ∅ blk p Ω := by
  intro g _
  have : IsEmpty (∅ : Finset Y) := ⟨fun a => Finset.notMem_empty (a : Y) a.2⟩
  have h0 : loops f g ∅ = 0 := by
    rw [loops, Nat.card_eq_zero]
    exact .inl ⟨fun q => Quotient.inductionOn q fun a => isEmptyElim a⟩
  simp [h0, arcProduct, hΩ]

/-- The factor that an arc gains at a letter when that end is taken from first to last. -/
def turnWeight (u : Bool) : Rˣ := if u then (-A ^ 2)⁻¹ else -A ^ 2

theorem cupWeight_swap (u v : Bool) :
    cupWeight A v u = cupWeight A u v * (turnWeight A u : R) := by
  have h1 := A.mul_inv
  cases u <;> cases v <;> simp [cupWeight, turnWeight] <;> grind

theorem cupWeight_mul_turnWeight_mul (u v : Bool) :
    cupWeight A u v * ((turnWeight A u : R) * turnWeight A v) = cupWeight A u v := by
  have h1 := A.mul_inv
  cases u <;> cases v <;> simp [cupWeight, turnWeight, ← mul_pow, h1]

/-- An initial part `M` of every block may be moved to the ends of the blocks. -/
theorem IsLoopWeight.rotate {Ω : Finset Y → R} (h : IsLoopWeight A f s blk p Ω) {M : Finset Y}
    (hM : M ⊆ s) (N : ℤ) (hN : ∀ a ∈ s, ∀ b ∈ s, p a < p b + N)
    (hinit : ∀ a ∈ M, ∀ b ∈ s, b ∉ M → blk a = blk b → p a < p b) :
    IsLoopWeight A f s blk (fun z => if z ∈ M then p z + N else p z)
      fun t => Ω t * ∏ z ∈ M, (((turnWeight A (decide (z ∈ t)))⁻¹ : Rˣ) : R) := by
  intro g hg
  set q : Y → ℤ := fun z => if z ∈ M then p z + N else p z with hq
  have hcmp : ∀ a ∈ s, ∀ b ∈ s, blk a = blk b → (q a < q b ↔
      if a ∈ M ↔ b ∈ M then p a < p b else b ∈ M) := by
    intro a ha b hb hab
    by_cases ma : a ∈ M <;> by_cases mb : b ∈ M <;> simp only [hq, ma, mb, if_true, if_false,
      iff_self, iff_false, iff_true, not_true_eq_false]
    · omega
    · have := hN b hb a ha; simp; omega
    · have := hN a ha b hb; simp; omega
  have hg' : IsPlanarPairing s blk p g := by
    refine ⟨hg.mem, hg.apply_apply, hg.ne, hg.blk_eq,
      fun a ha b hb hab e => hg.injOn a ha b hb hab ?_,
      fun a ha b hb hab => ?_⟩
    · by_cases ma : a ∈ M <;> by_cases mb : b ∈ M
      · simp [hq, ma, mb, e]
      · have := hinit a ma b hb mb hab; omega
      · have := hinit b mb a ha ma hab.symm; omega
      · simp [hq, ma, mb, e]
    · have ga := hg.mem a ha
      have gb := hg.mem b hb
      have ea := hg.blk_eq a ha
      have eb := hg.blk_eq b hb
      have n1 := hg.noncrossing a ha b hb hab
      have n2 := hg.noncrossing b hb (g a) ga (hab.symm.trans ea.symm)
      have n3 := hg.noncrossing (g a) ga (g b) gb (ea.trans (hab.trans eb.symm))
      have n4 := hg.noncrossing (g b) gb a ha (eb.trans hab.symm)
      simp only [hg.apply_apply a ha, hg.apply_apply b hb] at n2 n3 n4
      have i1 := fun m m' => hinit a m b hb m' hab
      have i2 := fun m m' => hinit b m (g a) ga m' (hab.symm.trans ea.symm)
      have i3 := fun m m' => hinit (g a) m (g b) gb m' (ea.trans (hab.trans eb.symm))
      rintro ⟨h1, h2, h3⟩
      simp only [hq] at n1 n2 n3 n4
      by_cases m1 : a ∈ M <;> by_cases m2 : b ∈ M <;> by_cases m3 : g a ∈ M <;>
        by_cases m4 : g b ∈ M <;>
        simp only [m1, m2, m3, m4, if_true, if_false] at n1 n2 n3 n4 <;>
        have q1 := hN a ha (g b) gb <;> have q2 := hN (g b) gb a ha <;>
        (try have := i1 m1 m2) <;> (try have := i2 m2 m3) <;> (try have := i3 m3 m4) <;>
        (try (have := hinit b m2 a ha m1 hab.symm)) <;>
        (try (have := hinit (g a) m3 b hb m2 (ea.trans hab))) <;>
        (try (have := hinit (g b) m4 (g a) ga m3 (eb.trans (hab.symm.trans ea.symm)))) <;>
        omega
  rw [h g hg']
  refine Finset.sum_congr rfl fun t _ => ?_
  have key : arcProduct A s q g t =
      arcProduct A s p g t * ∏ z ∈ M, ((turnWeight A (decide (z ∈ t)) : Rˣ) : R) := by
    let w : Y → Bool := fun z => decide (z ∈ t)
    have hsplit : ∀ (F : Y → R), ∏ z ∈ s, F z =
        ∏ z ∈ s.filter (fun z => p z < p (g z)), F z * F (g z) := by
      intro F
      rw [← Finset.prod_filter_mul_prod_filter_not s (fun z => p z < p (g z)),
        Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_nbij' g g ?_ ?_ ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        refine ⟨hg.mem z hz.1, ?_⟩
        rw [hg.apply_apply z hz.1]
        exact (hg'.lt_or_gt hz.1 (hg.mem z hz.1) (hg.blk_eq z hz.1).symm
          (hg.ne z hz.1).symm).resolve_left hz.2
      · intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        refine ⟨hg.mem z hz.1, ?_⟩
        rw [hg.apply_apply z hz.1]
        exact hz.2.not_gt
      · intro z hz; simp only [Finset.mem_filter] at hz; exact hg.apply_apply z hz.1
      · intro z hz; simp only [Finset.mem_filter] at hz; exact hg.apply_apply z hz.1
      · intro z hz; simp only [Finset.mem_filter] at hz; rw [hg.apply_apply z hz.1]
    have hMprod : ∏ z ∈ M, ((turnWeight A (decide (z ∈ t)) : Rˣ) : R) =
        ∏ z ∈ s, if z ∈ M then ((turnWeight A (w z) : Rˣ) : R) else 1 := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hM]
    rw [hMprod, arcProduct, arcProduct, hsplit, hsplit, hsplit, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z hz => ?_
    simp only [Finset.mem_filter] at hz
    obtain ⟨hzs, hlt⟩ := hz
    have hgz := hg.mem z hzs
    have eb := hg.blk_eq z hzs
    have k1 := hcmp z hzs _ hgz eb.symm
    have k2 := hcmp _ hgz z hzs eb
    rw [hg.apply_apply z hzs, if_pos hlt, if_neg hlt.not_gt, mul_one]
    by_cases mz : z ∈ M <;> by_cases mg : g z ∈ M
    · simp only [mz, mg, iff_self, if_true] at k1 k2
      rw [if_pos (k1.2 hlt), if_neg (fun e => hlt.not_gt (k2.1 e)), if_pos mz, if_pos mg, mul_one,
        cupWeight_mul_turnWeight_mul]
    · simp only [mz, mg, iff_false, not_true_eq_false, if_false, iff_true] at k1 k2
      rw [if_neg k1, if_pos k2, if_pos mz, if_neg mg, one_mul, mul_one,
        cupWeight_swap]
    · have := hinit _ mg z hzs mz eb
      omega
    · simp only [mz, mg, iff_self, if_true] at k1 k2
      rw [if_pos (k1.2 hlt), if_neg (fun e => hlt.not_gt (k2.1 e)), if_neg mz, if_neg mg]
      simp
  rw [key, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  simp

end Canon.QHolonomicity.Loops
