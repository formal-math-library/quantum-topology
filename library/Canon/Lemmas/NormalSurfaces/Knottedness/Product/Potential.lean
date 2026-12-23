/-
Potentials on the darts of a surface of polygons that see a boundary circle.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potentials that see a boundary circle

A surface of polygons is given by the turn `σ` round the polygons and the involution `g` that
pairs their sides, whose fixed points are the sides at the boundary; the corners round a vertex
follow by `τ = σ * g`. A boundary side is seen by potentials at the corners with inverse steps
across paired sides and trivial steps at the other boundary sides, when the surface has a second
boundary circle or, by its double cover, when it is connected with one circle and is no disc.

## Main results

* `exists_sub_apply_eq`: a function without sum on each cycle is a difference along the cycles.
* `exists_potential_of_eqvGen`: potentials from a path between two boundary sides.
* `exists_noncoboundary`: a class modulo two on a surface that is no disc.
* `exists_cover_potential`: potentials from the double cover.
-/

namespace NormalSurfaces.Knottedness

open Equiv Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A function whose sum on each cycle is zero is a difference along the cycles. -/
theorem exists_sub_apply_eq {A : Type*} [AddCommGroup A] (τ : Perm X) (f : X → A)
    (hf : ∀ z, ∑ x with τ.SameCycle z x, f x = 0) : ∃ c : X → A, ∀ x, c x - c (τ x) = f x := by
  classical
  let rep : X → X := fun x => (Quotient.mk (Perm.SameCycle.setoid τ) x).out
  have hex : ∀ x, ∃ n : ℕ, (τ ^ n) x = rep x := fun x =>
    Perm.SameCycle.exists_nat_pow_eq
      (Quotient.mk_out (s := Perm.SameCycle.setoid τ) x : τ.SameCycle (rep x) x).symm
  have hrep : ∀ x, rep (τ x) = rep x := fun x =>
    congrArg Quotient.out (Quotient.sound (s := Perm.SameCycle.setoid τ)
      (Perm.SameCycle.refl τ x).apply_left)
  refine ⟨fun x => ∑ i ∈ range (Nat.find (hex x)), f ((τ ^ i) x), fun x => ?_⟩
  set k := Nat.find (hex (τ x)) with hkdef
  have hk : (τ ^ k) (τ x) = rep x := (Nat.find_spec (hex (τ x))).trans (hrep x)
  have hkmin : ∀ m < k, (τ ^ m) (τ x) ≠ rep x := fun m hm e =>
    Nat.find_min (hex (τ x)) hm (e.trans (hrep x).symm)
  have hsum : ∑ i ∈ range k, f ((τ ^ i) (τ x)) + f x = ∑ i ∈ range (k + 1), f ((τ ^ i) x) := by
    rw [sum_range_succ']
    exact congrArg (· + f x) (sum_congr rfl fun i _ => by rw [pow_succ, Perm.mul_apply])
  rcases eq_or_ne (rep x) x with hx | hx
  · rw [hx] at hk hkmin
    have hper : (τ ^ (k + 1)) x = x := by rw [pow_succ, Perm.mul_apply, hk]
    have hlt : ∀ i j, i < j → j < k + 1 → (τ ^ i) x ≠ (τ ^ j) x := by
      intro i j hij hj e
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      rw [show i + d + 1 = i + (d + 1) by ring, pow_add, Perm.mul_apply, pow_succ,
        Perm.mul_apply] at e
      exact hkmin d (by omega) ((τ ^ i).injective e).symm
    have hzero : ∑ i ∈ range (k + 1), f ((τ ^ i) x) = 0 := by
      refine (sum_bij (fun i _ => (τ ^ i) x) (fun i _ => ?_) ?_ ?_ fun i _ => rfl).trans (hf x)
      · exact mem_filter.2 ⟨mem_univ _, ⟨i, by simp⟩⟩
      · intro i hi j hj e
        simp only [mem_range] at hi hj
        rcases lt_trichotomy i j with h | h | h
        · exact absurd e (hlt i j h hj)
        · exact h
        · exact absurd e.symm (hlt j i h hi)
      · intro y hy
        obtain ⟨n, rfl⟩ := (mem_filter.1 hy).2.exists_nat_pow_eq
        refine ⟨n % (k + 1), mem_range.2 (Nat.mod_lt _ k.succ_pos), ?_⟩
        conv_rhs => rw [← Nat.mod_add_div n (k + 1), pow_add, pow_mul, Perm.mul_apply,
          Perm.pow_apply_eq_self_of_apply_eq_self hper]
    have h0 : Nat.find (hex x) = 0 := (Nat.find_eq_zero (hex x)).2 hx.symm
    simp only [h0, range_zero, sum_empty, zero_sub]
    exact (eq_neg_of_add_eq_zero_right (hsum.trans hzero)).symm
  · have hm : Nat.find (hex x) = k + 1 := by
      refine (Nat.find_eq_iff (hex x)).2 ⟨by rw [pow_succ, Perm.mul_apply, hk], fun n hn e => ?_⟩
      rcases n with _ | n
      · exact hx e.symm
      · rw [pow_succ, Perm.mul_apply] at e
        exact hkmin n (by omega) e
    simp only [hm, ← hsum]
    exact add_sub_cancel_left _ _

variable (g τ : Perm X)

/-- A chain on paired sides from one side to another. -/
theorem exists_chain (hg : ∀ x, g (g x) = x) {a b : X}
    (hab : Relation.EqvGen (fun x y => y = g x ∨ y = τ x) a b) :
    ∃ e : X → ℤ, (∀ x, e (g x) = -e x) ∧ ∀ z, ∑ x with τ.SameCycle z x, e x =
      (if τ.SameCycle z b then 1 else 0) - if τ.SameCycle z a then 1 else 0 := by
  induction hab with
  | rel x y h =>
    rcases h with rfl | rfl
    · refine ⟨fun u => (if u = g x then 1 else 0) - if u = x then 1 else 0, fun u => ?_,
        fun z => ?_⟩
      · have h₁ : g u = g x ↔ u = x := g.injective.eq_iff
        have h₂ : g u = x ↔ u = g x := ⟨fun e => by rw [← e, hg], fun e => by rw [e, hg]⟩
        simp only [h₁, h₂]
        ring
      · simp [sum_sub_distrib]
    · exact ⟨0, by simp, fun z => by simp [Perm.sameCycle_apply_right]⟩
  | refl x => exact ⟨0, by simp, fun z => by simp⟩
  | symm x y _ ih =>
    obtain ⟨e, he, hd⟩ := ih
    exact ⟨-e, fun u => by simp [he u], fun z => by simp [sum_neg_distrib, hd z]⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨e, he, hd⟩ := ih
    obtain ⟨e', he', hd'⟩ := ih'
    refine ⟨e + e', fun u => by simp [he u, he' u]; ring, fun q => ?_⟩
    simp only [Pi.add_apply, sum_add_distrib, hd q, hd' q]
    ring

/-- **Potentials from a path between two boundary sides.** -/
theorem exists_potential_of_eqvGen (hg : ∀ x, g (g x) = x) {a b : X} (ha : g a = a) (hb : g b = b)
    (hab : Relation.EqvGen (fun x y => y = g x ∨ y = τ x) a b) :
    ∃ c : X → ℤ, (∀ x, g x ≠ x → c (g x) - c (τ (g x)) + (c x - c (τ x)) = 0) ∧
      ∀ x, g x = x → c x - c (τ x) = (if x = a then 1 else 0) - if x = b then 1 else 0 := by
  obtain ⟨e, he, hd⟩ := exists_chain g τ hg hab
  obtain ⟨c, hc⟩ := exists_sub_apply_eq τ
    (fun x => e x + ((if x = a then 1 else 0) - if x = b then 1 else 0)) fun z => by
      simp [sum_add_distrib, sum_sub_distrib, hd z]
  refine ⟨c, fun x hx => ?_, fun x hx => ?_⟩
  · have h₁ : x ≠ a ∧ x ≠ b := ⟨fun e => hx (e ▸ ha), fun e => hx (e ▸ hb)⟩
    have h₂ : g x ≠ a ∧ g x ≠ b :=
      ⟨fun e => h₁.1 (by rw [← hg x, e, ha]), fun e => h₁.2 (by rw [← hg x, e, hb])⟩
    rw [hc, hc, he]
    simp [h₁, h₂]
  · have := he x
    rw [hx] at this
    rw [hc, show e x = 0 by omega, zero_add]

/-- A function without sum on all cycles but one has no sum off that one. -/
private theorem sum_filter_not_sameCycle_eq_zero {A : Type*} [AddCommMonoid A] {w : X} {F : X → A}
    (hI : ∀ z, ¬ τ.SameCycle w z → ∑ x with τ.SameCycle z x, F x = 0) :
    ∑ x with ¬ τ.SameCycle w x, F x = 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (t := univ)
    (g := fun x => Quotient.mk (Perm.SameCycle.setoid τ) x) fun x _ => mem_univ _]
  refine sum_eq_zero fun q _ => ?_
  induction q using Quotient.inductionOn with
  | _ u =>
    by_cases hu : τ.SameCycle w u
    · refine sum_eq_zero fun x hx => ?_
      simp only [mem_filter] at hx
      exact absurd (hu.trans (Quotient.exact hx.2).symm) hx.1.2
    · rw [← hI u hu]
      refine sum_congr (Finset.ext fun x => ?_) fun x _ => rfl
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => (Quotient.exact h.2).symm,
        fun h => ⟨fun e => hu (e.trans h.symm), Quotient.sound h.symm⟩⟩

/-- **A class modulo two on a surface that is no disc**: with one boundary circle and at most as
many inner vertices and faces as paired sides. -/
theorem exists_noncoboundary (σ : Perm X) (hg : ∀ x, g (g x) = x) {w : X}
    (hcount : Nat.card {q : Quotient (Perm.SameCycle.setoid τ) // q ≠ ⟦w⟧} +
        Nat.card {x : X // g x = x} + Nat.card (Quotient (Perm.SameCycle.setoid σ)) ≤
      Nat.card (Quotient (Perm.SameCycle.setoid g))) :
    ∃ ω : X → ZMod 2, (∀ x, ω (g x) = ω x) ∧ (∀ x, g x = x → ω x = 0) ∧
      (∀ z, ∑ x with τ.SameCycle z x, ω x = 0) ∧
      ¬ ∃ f : X → ZMod 2, (∀ x, f (σ x) = f x) ∧ ∀ x, g x ≠ x → ω x = f x + f (g x) := by
  classical
  let G := Quotient (Perm.SameCycle.setoid g)
  let S := Quotient (Perm.SameCycle.setoid σ)
  let I := {q : Quotient (Perm.SameCycle.setoid τ) // q ≠ ⟦w⟧}
  let L := {x : X // g x = x}
  let Φ : (G → ZMod 2) → (I → ZMod 2) × (L → ZMod 2) := fun F =>
    (fun q => ∑ x with τ.SameCycle q.1.out x, F ⟦x⟧, fun x => F ⟦x.1⟧)
  let δ : (S → ZMod 2) → G → ZMod 2 := fun f q =>
    if g q.out = q.out then 0 else f ⟦q.out⟧ + f ⟦g q.out⟧
  suffices h : ∃ F, Φ F = 0 ∧ ∀ f, δ f ≠ F by
    obtain ⟨F, hF, hδ⟩ := h
    have hzero : ∀ x, g x = x → F ⟦x⟧ = 0 := fun x hx => congrFun (congrArg Prod.snd hF) ⟨x, hx⟩
    have hsym : ∀ x, F ⟦g x⟧ = F ⟦x⟧ := fun x =>
      congrArg F (Quotient.sound (s := Perm.SameCycle.setoid g)
        (Perm.SameCycle.refl g x).apply_left)
    have hI : ∀ z, ¬ τ.SameCycle w z → ∑ x with τ.SameCycle z x, F ⟦x⟧ = 0 := by
      intro z hz
      have := congrFun (congrArg Prod.fst hF) ⟨⟦z⟧, fun e => hz (Quotient.exact e).symm⟩
      simp only [Φ, Prod.fst_zero, Pi.zero_apply] at this
      rw [← this]
      refine sum_congr (filter_congr fun x _ => ?_) fun x _ => rfl
      exact ⟨fun h => (Quotient.mk_out (s := Perm.SameCycle.setoid τ) z).trans h,
        fun h => (Quotient.mk_out (s := Perm.SameCycle.setoid τ) z).symm.trans h⟩
    refine ⟨fun x => F ⟦x⟧, hsym, hzero, fun z => ?_, ?_⟩
    · by_cases hz : τ.SameCycle w z
      · have htot : ∑ x, F ⟦x⟧ = (0 : ZMod 2) :=
          sum_involution (fun x _ => g x)
            (fun x _ => by rw [hsym]; exact CharTwo.add_self_eq_zero _)
            (fun x _ hne e => hne (hzero x e)) (fun x _ => mem_univ _) fun x _ => hg x
        have hout : ∑ x with ¬ τ.SameCycle w x, F ⟦x⟧ = (0 : ZMod 2) :=
          sum_filter_not_sameCycle_eq_zero τ hI
        rw [← sum_filter_add_sum_filter_not univ (τ.SameCycle w), hout, add_zero] at htot
        rw [← htot]
        exact sum_congr (filter_congr fun x _ => ⟨hz.trans, hz.symm.trans⟩) fun x _ => rfl
      · exact hI z hz
    · rintro ⟨f, hfσ, hf⟩
      refine hδ (fun q => f q.out) (funext fun q => ?_)
      have hfq : ∀ x, f (Quotient.mk (Perm.SameCycle.setoid σ) x).out = f x := by
        intro x
        obtain ⟨n, hn⟩ :=
          (Quotient.mk_out (s := Perm.SameCycle.setoid σ) x).symm.exists_nat_pow_eq
        rw [← hn]
        clear hn
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Perm.mul_apply, hfσ, ih]
      simp only [δ, hfq]
      conv_rhs => rw [← Quotient.out_eq q]
      split
      · exact (hzero _ (by assumption)).symm
      · exact (hf _ (by assumption)).symm
  by_contra hcon
  push Not at hcon
  have hfib : ∀ p ∈ univ.image Φ,
      ({F ∈ univ | Φ F = p} : Finset (G → ZMod 2)).card ≤ (univ.image δ).card := by
    intro p hp
    obtain ⟨F₀, -, rfl⟩ := mem_image.1 hp
    refine card_le_card_of_injOn (fun F => F - F₀) (fun F hF => ?_) fun F _ F' _ e =>
      sub_left_injective e
    have hΦ : Φ (F - F₀) = 0 := by
      have := (mem_filter.1 hF).2
      simp only [Φ, Prod.mk.injEq, funext_iff] at this
      simp only [Φ, Prod.mk_eq_zero, funext_iff, Pi.zero_apply, Pi.sub_apply, sum_sub_distrib,
        sub_eq_zero]
      exact this
    obtain ⟨f, hf⟩ := hcon _ hΦ
    exact mem_coe.2 (mem_image.2 ⟨f, mem_univ _, hf⟩)
  have hlt : (univ.image δ).card < 2 ^ Fintype.card S := by
    have hne : ¬ Function.Injective δ := fun hinj => by
      have e : δ 0 = δ 1 := funext fun q => by
        simp only [δ, Pi.zero_apply, Pi.one_apply]
        split <;> decide
      exact zero_ne_one (congrFun (hinj e) ⟦w⟧)
    refine lt_of_le_of_ne (card_image_le.trans (by simp)) fun e => hne ?_
    exact fun x y => injOn_of_card_image_eq (s := univ) (f := δ) (by simpa using e) (mem_univ x)
      (mem_univ y)
  have hle := card_le_mul_card_image (univ : Finset (G → ZMod 2)) _ hfib
  have himg : (univ.image Φ).card ≤ 2 ^ Fintype.card I * 2 ^ Fintype.card L :=
    (card_le_univ _).trans (by simp)
  simp only [card_univ, Fintype.card_fun, ZMod.card] at hle
  simp only [Nat.card_eq_fintype_card] at hcount
  have : (univ.image δ).card * (univ.image Φ).card <
      2 ^ Fintype.card S * (2 ^ Fintype.card I * 2 ^ Fintype.card L) :=
    Nat.mul_lt_mul_of_lt_of_le hlt himg (by positivity)
  rw [← pow_add, ← pow_add] at this
  have := hle.trans_lt this
  rw [Nat.pow_lt_pow_iff_right (by norm_num)] at this
  simp only [G, S, I, L] at this
  omega

/-- The map of the two sheets that shifts them by `s` and moves each by `f`. -/
def sheetShift (s : ZMod 2) (f : ZMod 2 → ℤ) : Perm (ZMod 2 × ℤ) where
  toFun p := (p.1 + s, p.2 + f (p.1 + s))
  invFun p := (p.1 - s, p.2 - f p.1)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype X] [DecidableEq X] in
/-- A path of the surface lifts to the double cover from each sheet, all lifts shifted alike. -/
private theorem exists_lift_eqvGen {ω : X → ZMod 2} {g' τ' : X × ZMod 2 → X × ZMod 2}
    (hg' : ∀ p, g' p = (g p.1, p.2 + ω p.1)) (hτ' : ∀ p, τ' p = (τ p.1, p.2 + ω p.1)) {x y : X}
    (hxy : Relation.EqvGen (fun x y => y = g x ∨ y = τ x) x y) (b : ZMod 2) :
    let R := fun p q : X × ZMod 2 => q = g' p ∨ q = τ' p
    ∃ b', Relation.EqvGen R (x, b) (y, b') ∧
      ∀ d, Relation.EqvGen R (x, b + d) (y, b' + d) := by
  intro R
  have h2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  revert b
  suffices h : (∀ b, ∃ b', ∀ d, Relation.EqvGen R (x, b + d) (y, b' + d)) ∧
      ∀ b, ∃ b', ∀ d, Relation.EqvGen R (y, b + d) (x, b' + d) by
    intro b
    obtain ⟨b', hb'⟩ := h.1 b
    exact ⟨b', by simpa using hb' 0, hb'⟩
  induction hxy with
  | rel x y h =>
    have key : ∀ b, Relation.EqvGen R (x, b) (y, b + ω x) := by
      intro b
      rcases h with rfl | rfl
      · exact .rel _ _ (.inl (hg' (x, b)).symm)
      · exact .rel _ _ (.inr (hτ' (x, b)).symm)
    refine ⟨fun b => ⟨b + ω x, fun d => ?_⟩, fun b => ⟨b + ω x, fun d => ?_⟩⟩
    · rw [add_right_comm]
      exact key _
    · refine .symm _ _ ?_
      have := key (b + ω x + d)
      rwa [show b + ω x + d + ω x = b + d by
        rw [add_right_comm (b + ω x), add_assoc b, h2, add_zero]] at this
  | refl x => exact ⟨fun b => ⟨b, fun d => .refl _⟩, fun b => ⟨b, fun d => .refl _⟩⟩
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' =>
    refine ⟨fun b => ?_, fun b => ?_⟩
    · obtain ⟨b₁, h₁⟩ := ih.1 b
      obtain ⟨b₂, h₂⟩ := ih'.1 b₁
      exact ⟨b₂, fun d => (h₁ d).trans _ _ _ (h₂ d)⟩
    · obtain ⟨b₁, h₁⟩ := ih'.2 b
      obtain ⟨b₂, h₂⟩ := ih.2 b₁
      exact ⟨b₂, fun d => (h₁ d).trans _ _ _ (h₂ d)⟩

/-- **Potentials from the double cover** of a connected surface with a class that is no
coboundary. -/
theorem exists_cover_potential (σ : Perm X) (hτ : ∀ x, σ (g x) = τ x) (hg : ∀ x, g (g x) = x)
    {w : X} (hw : g w = w) (hconn : ∀ x, Relation.EqvGen (fun x y => y = g x ∨ y = τ x) w x)
    (ω : X → ZMod 2) (hsym : ∀ x, ω (g x) = ω x) (hzero : ∀ x, g x = x → ω x = 0)
    (hsum : ∀ z, ∑ x with τ.SameCycle z x, ω x = 0)
    (hω : ¬ ∃ f : X → ZMod 2, (∀ x, f (σ x) = f x) ∧ ∀ x, g x ≠ x → ω x = f x + f (g x)) :
    ∃ c : X → Perm (ZMod 2 × ℤ),
      (∀ x, g x ≠ x → c (g x) * (c (τ (g x)))⁻¹ * (c x * (c (τ x))⁻¹) = 1) ∧
      (∀ x, g x = x → x ≠ w → c x * (c (τ x))⁻¹ = 1) ∧
      ∀ k : ℤ, (c w * (c (τ w))⁻¹) ^ k = 1 → k = 0 := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  obtain ⟨s, hs⟩ := exists_sub_apply_eq τ ω hsum
  let g' : Perm (X × ZMod 2) := Function.Involutive.toPerm (fun p => (g p.1, p.2 + ω p.1))
    fun p => by simp [hg, hsym, add_assoc, h2]
  let τ' : Perm (X × ZMod 2) := g'.trans (σ.prodCongr (Equiv.refl _))
  have hg' : ∀ p, g' p = (g p.1, p.2 + ω p.1) := fun p => rfl
  have hτ' : ∀ p, τ' p = (τ p.1, p.2 + ω p.1) := fun p => by
    rw [← hτ]
    rfl
  let R := fun p q : X × ZMod 2 => q = g' p ∨ q = τ' p
  have hlift : ∀ x y, Relation.EqvGen (fun x y => y = g x ∨ y = τ x) x y → ∀ b,
      ∃ b', Relation.EqvGen R (x, b) (y, b') ∧
        ∀ d, Relation.EqvGen R (x, b + d) (y, b' + d) :=
    fun x y hxy b => exists_lift_eqvGen g τ hg' hτ' hxy b
  have hjoin : Relation.EqvGen R (w, 1) (w, 0) := by
    by_contra hne
    choose f hf hfd using fun x => hlift w x (hconn x) 0
    have huniq : ∀ x b, Relation.EqvGen R (w, 0) (x, b) → b = f x := by
      intro x b hb
      by_contra hbne
      have e : f x + 1 = b :=
        (by decide : ∀ u v : ZMod 2, v ≠ u → u + 1 = v) (f x) b hbne
      have := hfd x 1
      rw [zero_add, e] at this
      exact hne (this.trans _ _ _ (hb.symm _ _))
    have hgx : ∀ x, f (g x) = f x + ω x := fun x =>
      (huniq _ _ ((hf x).trans _ _ _ (.rel _ _ (.inl (hg' (x, f x)).symm)))).symm
    refine hω ⟨f, fun x => ?_, fun x _ => ?_⟩
    · refine (huniq (σ x) (f x) ?_).symm
      have h₁ : Relation.EqvGen R (w, 0) (g x, f x + ω x) :=
        (hf x).trans _ _ _ (.rel _ _ (.inl (hg' (x, f x)).symm))
      refine h₁.trans _ _ _ (.rel _ _ (.inr ?_))
      rw [hτ', ← hτ, hg, hsym, add_assoc, h2, add_zero]
    · rw [hgx, ← add_assoc, h2, zero_add]
  have hw' : ∀ b, g' (w, b) = (w, b) := fun b => by rw [hg']; simp [hw, hzero w hw]
  obtain ⟨ĉ, hglued, hfree⟩ := exists_potential_of_eqvGen g' τ'
    (fun p => by rw [hg', hg']; simp [hg, hsym, add_assoc, h2]) (hw' 1) (hw' 0) hjoin
  refine ⟨fun x => sheetShift (s x) fun b => ĉ (x, b), ?_⟩
  have hE : ∀ x (p : ZMod 2 × ℤ),
      (sheetShift (s x) (fun b => ĉ (x, b)) * (sheetShift (s (τ x)) fun b => ĉ (τ x, b))⁻¹) p =
        (p.1 + ω x, p.2 + (ĉ (x, p.1 + ω x) - ĉ (τ' (x, p.1 + ω x)))) := by
    intro x p
    rw [hτ', Perm.mul_apply, Perm.inv_def]
    simp only [sheetShift, coe_fn_mk, coe_fn_symm_mk, add_assoc p.1, h2, add_zero]
    rw [show p.1 - s (τ x) + s x = p.1 + ω x by rw [← hs x]; ring]
    exact Prod.ext rfl (by ring)
  refine ⟨fun x hx => Equiv.ext fun p => ?_, fun x hx hxw => Equiv.ext fun p => ?_, fun k hk => ?_⟩
  · rw [Perm.mul_apply, hE, hE, Perm.one_apply]
    have := hglued (x, p.1 + ω x) fun e =>
      hx (congrArg Prod.fst ((hg' _).symm.trans e))
    rw [hg'] at this
    simp only [hsym, add_assoc p.1, h2, add_zero] at this ⊢
    exact Prod.ext rfl (by linarith)
  · rw [hE, Perm.one_apply, hzero x hx, add_zero,
      hfree _ (by rw [hg']; simp [hx, hzero x hx])]
    simp [hxw]
  · set E := sheetShift (s w) (fun b => ĉ (w, b)) * (sheetShift (s (τ w)) fun b => ĉ (τ w, b))⁻¹
    have hstep : ∀ m : ℤ, E (0, m) = (0, m - 1) := fun m => by
      rw [hE]
      simp only [hzero w hw, add_zero]
      rw [hfree _ (hw' 0)]
      simp [sub_eq_add_neg]
    have hpow : ∀ (j : ℤ) (m : ℤ), (E ^ j) (0, m) = (0, m - j) := by
      intro j
      induction j using Int.induction_on with
      | zero => simp
      | succ i ih => intro m; rw [zpow_add_one, Perm.mul_apply, hstep, ih]; simp [sub_sub, add_comm]
      | pred i ih =>
        intro m
        have := hstep (m + 1)
        rw [add_sub_cancel_right] at this
        rw [zpow_sub_one, Perm.mul_apply, Perm.inv_def, (Equiv.symm_apply_eq E).2 this.symm, ih]
        exact Prod.ext rfl (by ring)
    have := hpow k 0
    rw [hk] at this
    simpa using this

end NormalSurfaces.Knottedness
