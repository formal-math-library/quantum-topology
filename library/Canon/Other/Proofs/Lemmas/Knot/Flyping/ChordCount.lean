import Canon.Other.Proofs.Lemmas.Knot.Flyping.Frame
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Counting the pieces of discs cut along chords

The boundaries of discs are the cycles of a permutation of gaps, chord ends sit behind some of
the gaps, and the gaps round the pieces are followed by stepping across each chord. There are at
most as many pieces as discs and chords together, with equality when each chord has a parity
that jumps at its ends alone and agrees at the ends of every other chord.

## Main results

* `Canon.Flyping.two_mul_classCount_cut_le`
* `Canon.Flyping.two_mul_classCount_cut_eq`
* `Canon.Flyping.two_mul_classCount_step_eq`: the same for the steps across seams and chords.
-/

namespace Canon.Flyping

open Relation

variable {γ ι : Type*} [Finite γ] [Finite ι] (σ τ : Equiv.Perm γ) (pos : ι → γ)
  (m : Equiv.Perm ι)

section

variable {σ τ pos m}
variable (hτ : ∀ p, τ (pos p) = σ (pos (m p))) (hτ' : ∀ g, (∀ p, pos p ≠ g) → τ g = σ g)
  (hinv : ∀ p, m (m p) = p) (hsame : ∀ p, EqvGen (fun a b => σ a = b) (pos p) (pos (m p)))

/-- The jumps of a function on pieces across the ends of chords. -/
noncomputable def jumpMap (σ τ : Equiv.Perm γ) (pos : ι → γ) :
    (Quotient (EqvGen.setoid fun a b => τ a = b) → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun x p := x (Quotient.mk _ (pos p)) + x (Quotient.mk _ (σ (pos p)))
  map_add' x y := by ext p; simp only [Pi.add_apply]; abel
  map_smul' c x := by ext p; simp [mul_add]

omit [Finite γ] [Finite ι] in
include hτ hinv in
/-- The jumps at the two ends of a chord agree. -/
theorem jumpMap_mate (x : Quotient (EqvGen.setoid fun a b => τ a = b) → ZMod 2) (p : ι) :
    jumpMap σ τ pos x (m p) = jumpMap σ τ pos x p := by
  have key : ∀ q, (Quotient.mk _ (σ (pos q)) : Quotient (EqvGen.setoid fun a b => τ a = b)) =
      Quotient.mk _ (pos (m q)) := fun q =>
    Quotient.sound (EqvGen.symm _ _ (EqvGen.rel _ _ (by rw [hτ (m q), hinv])))
  simp only [jumpMap, LinearMap.coe_mk, AddHom.coe_mk, key, hinv]
  exact add_comm _ _

omit [Finite γ] [Finite ι] in
include hτ' in
/-- A function on pieces without jumps is constant round each disc. -/
theorem ker_jumpMap_eq {x : Quotient (EqvGen.setoid fun a b => τ a = b) → ZMod 2}
    (hx : jumpMap σ τ pos x = 0) {a b : γ} (h : EqvGen (fun a b => σ a = b) a b) :
    x (Quotient.mk _ a) = x (Quotient.mk _ b) := by
  induction h with
  | rel a b hab =>
    subst hab
    by_cases ha : ∃ p, pos p = a
    · obtain ⟨p, rfl⟩ := ha
      exact CharTwo.add_eq_zero.1 (congrFun hx p)
    · push Not at ha
      exact congrArg x (Quotient.sound (EqvGen.rel _ _ (hτ' a ha)))
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- Functions on the ends of chords that agree on the two ends of each. -/
private theorem card_half (hne : ∀ p, m p ≠ p) (hinv : ∀ p, m (m p) = p) :
    ∃ H : Finset ι, 2 * H.card = Nat.card ι ∧ ∀ p, p ∈ H ↔ m p ∉ H := by
  classical
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨Finset.univ.filter fun p => e p < e (m p), ?_, fun p => ?_⟩
  · have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (fun p => e p < e (m p))
    have h2 : (Finset.univ.filter fun p => ¬ e p < e (m p)).card =
        (Finset.univ.filter fun p => e p < e (m p)).card := by
      refine Finset.card_bij (fun p _ => m p) (fun p hp => ?_) (fun p _ q _ h => m.injective h)
        fun p hp => ⟨m p, ?_, hinv p⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv, not_lt] at hp ⊢
        exact lt_of_le_of_ne hp fun h => hne p (e.injective h)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv, not_lt] at hp ⊢
        exact hp.le
    rw [Finset.card_univ, h2] at h1
    rw [Nat.card_eq_fintype_card]
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h fun h' => hne p (e.injective h').symm⟩

include hτ hτ' hinv in
/-- There are at most as many pieces as discs and chords. -/
theorem two_mul_classCount_cut_le (hne : ∀ p, m p ≠ p) :
    2 * classCount (fun a b => τ a = b) ≤
      Nat.card ι + 2 * classCount (fun a b => σ a = b) := by
  classical
  obtain ⟨H, hH, hH'⟩ := card_half hne hinv
  let Qτ := Quotient (EqvGen.setoid fun a b => τ a = b)
  let Qσ := Quotient (EqvGen.setoid fun a b => σ a = b)
  have := Fintype.ofFinite Qτ
  have := Fintype.ofFinite Qσ
  let f : LinearMap.ker (jumpMap σ τ pos) →ₗ[ZMod 2] (Qσ → ZMod 2) :=
    { toFun := fun x q => x.1 (Quotient.mk _ q.out)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine Subtype.ext (funext fun q => ?_)
    induction q using Quotient.ind with
    | _ a =>
      exact (ker_jumpMap_eq hτ' (LinearMap.mem_ker.1 x.2)
        (EqvGen.symm _ _ (Quotient.exact (s := EqvGen.setoid _) (Quotient.out_eq
          (Quotient.mk (EqvGen.setoid fun a b => σ a = b) a))))).trans (congrFun hx _)
  let g : LinearMap.range (jumpMap σ τ pos) →ₗ[ZMod 2] (H → ZMod 2) :=
    { toFun := fun y p => y.1 p.1
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, x, rfl⟩ hy
    refine Subtype.ext (funext fun p => ?_)
    by_cases hp : p ∈ H
    · exact congrFun hy ⟨p, hp⟩
    · exact (jumpMap_mate hτ hinv x p).symm.trans
        (congrFun hy ⟨m p, by by_contra h; exact hp ((hH' p).2 h)⟩)
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 := LinearMap.finrank_le_finrank_of_injective hg
  have h3 := (jumpMap σ τ pos).finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1 h2 h3
  have e1 : classCount (fun a b => τ a = b) = Fintype.card Qτ := Nat.card_eq_fintype_card
  have e2 : classCount (fun a b => σ a = b) = Fintype.card Qσ := Nat.card_eq_fintype_card
  simp only [Qτ, Qσ] at *
  omega

omit [Finite ι] in
include hsame in
/-- Going round a disc from just after one end of a chord, the other end comes before that end
again: a parity that jumps at these two ends alone agrees across the chord. -/
theorem parity_across {x : γ → ZMod 2} {p : ι}
    (hx : ∀ g, g ≠ pos p → g ≠ pos (m p) → x (σ g) = x g)
    (hp : x (σ (pos p)) = x (pos p) + 1) : x (pos (m p)) = x (pos p) + 1 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (σ ^ k) (σ (pos p)) = pos (m p) := by
    have hcyc : ∀ a b, EqvGen (fun a b => σ a = b) a b → σ.SameCycle a b := by
      intro a b h
      induction h with
      | rel a b hab => exact hab ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
      | refl => exact .refl _ _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    obtain ⟨i, hi⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
      ((Equiv.Perm.sameCycle_apply_left).2 (hcyc _ _ (hsame p)))
    exact ⟨i, hi⟩
  -- the first of the two ends met from there
  have hex : ∃ j, (σ ^ j) (σ (pos p)) = pos p ∨ (σ ^ j) (σ (pos p)) = pos (m p) := ⟨k, .inr hk⟩
  set j := Nat.find hex with hj
  have hconst : ∀ i ≤ j, x ((σ ^ i) (σ (pos p))) = x (pos p) + 1 := by
    intro i
    induction i with
    | zero => exact fun _ => hp
    | succ i ih =>
      intro hi
      have := Nat.find_min hex (lt_of_lt_of_le (Nat.lt_succ_self i) hi)
      push Not at this
      rw [pow_succ', Equiv.Perm.mul_apply, hx _ this.1 this.2]
      exact ih (Nat.le_of_succ_le hi)
  rcases Nat.find_spec hex with h | h
  · exfalso
    have := hconst j le_rfl
    rw [h] at this
    exact one_ne_zero (add_left_cancel (a := x (pos p)) (by simpa using this.symm))
  · rw [← h]
    exact hconst j le_rfl

include hτ hτ' hinv hsame in
/-- With a parity for each chord that jumps at its ends alone and agrees at the two ends of every
other chord there are exactly as many pieces as discs and chords. -/
theorem two_mul_classCount_cut_eq (hne : ∀ p, m p ≠ p) (hinj : Function.Injective pos)
    (hparity : ∀ p, ∃ x : γ → ZMod 2, x (σ (pos p)) = x (pos p) + 1 ∧
      x (σ (pos (m p))) = x (pos (m p)) + 1 ∧
      (∀ g, g ≠ pos p → g ≠ pos (m p) → x (σ g) = x g) ∧
      ∀ q, q ≠ p → q ≠ m p → x (pos (m q)) = x (pos q)) :
    2 * classCount (fun a b => τ a = b) =
      Nat.card ι + 2 * classCount (fun a b => σ a = b) := by
  classical
  refine le_antisymm (two_mul_classCount_cut_le hτ hτ' hinv hne) ?_
  obtain ⟨H, hH, hH'⟩ := card_half hne hinv
  let Qτ := Quotient (EqvGen.setoid fun a b => τ a = b)
  let Qσ := Quotient (EqvGen.setoid fun a b => σ a = b)
  have := Fintype.ofFinite Qτ
  have := Fintype.ofFinite Qσ
  -- functions of the discs are functions of the pieces without jumps
  have hσ : ∀ a b, τ a = b →
      (Quotient.mk _ a : Qσ) = Quotient.mk _ b := by
    rintro a _ rfl
    by_cases ha : ∃ p, pos p = a
    · obtain ⟨p, rfl⟩ := ha
      rw [hτ]
      exact Quotient.sound (EqvGen.trans _ _ _ (hsame p) (EqvGen.rel _ _ rfl))
    · push Not at ha
      rw [hτ' a ha]
      exact Quotient.sound (EqvGen.rel _ _ rfl)
  let lift : (Qσ → ZMod 2) →ₗ[ZMod 2] (Qτ → ZMod 2) :=
    { toFun := fun x => Quotient.lift (fun a => x (Quotient.mk _ a)) fun a b h => by
        induction h with
        | rel a b hab => exact congrArg x (hσ a b hab)
        | refl => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih ih' => exact ih.trans ih'
      map_add' := fun x y => funext fun q => by induction q using Quotient.ind with | _ a => rfl
      map_smul' := fun c x => funext fun q => by induction q using Quotient.ind with | _ a => rfl }
  let g : (Qτ → ZMod 2) →ₗ[ZMod 2] (H → ZMod 2) :=
    { toFun := fun x p => jumpMap σ τ pos x p.1
      map_add' := fun x y => by ext p; simp
      map_smul' := fun c x => by ext p; simp }
  have hsurj : LinearMap.range g = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) H).span_eq, Submodule.span_le]
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    obtain ⟨x, hx1, hx2, hx, hxq⟩ := hparity p
    have hmid := parity_across hsame hx hx1
    have hresp : ∀ a b, τ a = b → x a = x b := by
      rintro a _ rfl
      by_cases ha : ∃ q, pos q = a
      · obtain ⟨q, rfl⟩ := ha
        rw [hτ]
        by_cases hqp : q = p
        · subst hqp
          rw [hx2, hmid, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        by_cases hqm : q = m p
        · subst hqm
          rw [hinv, hx1, hmid]
        · rw [hx _ (fun h => hqm ((m.injective ((hinj h).trans (hinv p).symm))))
            (fun h => hqp (m.injective (hinj h))), hxq q hqp hqm]
      · push Not at ha
        rw [hτ' a ha, hx a (fun h => ha p h.symm) fun h => ha (m p) h.symm]
    refine ⟨Quotient.lift x fun a b h => by
      induction h with
      | rel a b hab => exact hresp a b hab
      | refl => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih', funext fun q => ?_⟩
    obtain ⟨q, hq⟩ := q
    simp only [g, jumpMap, LinearMap.coe_mk, AddHom.coe_mk, Quotient.lift_mk, Pi.basisFun_apply,
      Pi.single_apply, Subtype.mk.injEq]
    by_cases hqp : q = p
    · subst hqp
      rw [if_pos rfl, hx1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · have hqm : q ≠ m p := fun h => (hH' p).1 hp (h ▸ hq)
      rw [if_neg hqp, hx _ (fun h => hqp (hinj h)) (fun h => hqm (hinj h)),
        CharTwo.add_self_eq_zero]
  have hker : LinearMap.range lift ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun p => ?_)
    have : (Quotient.mk _ (σ (pos p.1)) : Qσ) = Quotient.mk _ (pos p.1) :=
      Quotient.sound (EqvGen.symm _ _ (EqvGen.rel _ _ rfl))
    simp only [g, lift, jumpMap, LinearMap.coe_mk, AddHom.coe_mk, Quotient.lift_mk, this]
    exact CharTwo.add_self_eq_zero _
  have hinjL : Function.Injective lift := fun x y h => funext fun q => by
    induction q using Quotient.ind with
    | _ a => exact congrFun h (Quotient.mk _ a)
  have h1 := LinearMap.finrank_range_of_inj hinjL
  have h2 := Submodule.finrank_mono hker
  have h3 := g.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top] at h3
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1 h3
  have e1 : classCount (fun a b => τ a = b) = Fintype.card Qτ := Nat.card_eq_fintype_card
  have e2 : classCount (fun a b => σ a = b) = Fintype.card Qσ := Nat.card_eq_fintype_card
  simp only [Qτ, Qσ] at *
  omega

end

/-- Pieces followed across seams, where no chord ends, and across chords: with parities there
are exactly as many as discs and chords. -/
theorem two_mul_classCount_step_eq (σ : Equiv.Perm γ) {pos : ι → γ} {m : Equiv.Perm ι}
    {seam : γ → γ → Prop} (hinj : Function.Injective pos)
    (hseam : ∀ g g', seam g g' ↔ σ g = g' ∧ ∀ p, pos p ≠ g)
    (hinv : ∀ p, m (m p) = p) (hne : ∀ p, m p ≠ p)
    (hsame : ∀ p, EqvGen (fun a b => σ a = b) (pos p) (pos (m p)))
    (hparity : ∀ p, ∃ x : γ → ZMod 2, x (σ (pos p)) = x (pos p) + 1 ∧
      x (σ (pos (m p))) = x (pos (m p)) + 1 ∧
      (∀ g g', seam g g' → x g = x g') ∧
      ∀ q, q ≠ p → q ≠ m p → x (σ (pos q)) = x (pos q) ∧ x (pos (m q)) = x (pos q)) :
    2 * classCount (fun g g' => seam g g' ∨ ∃ p, g = pos p ∧ g' = σ (pos (m p))) =
      Nat.card ι + 2 * classCount (fun a b => σ a = b) := by
  classical
  let f : γ → γ := fun g => if h : ∃ p, pos p = g then σ (pos (m h.choose)) else σ g
  have hf : ∀ p, f (pos p) = σ (pos (m p)) := fun p => by
    have h : ∃ q, pos q = pos p := ⟨p, rfl⟩
    simp only [f, dif_pos h, hinj h.choose_spec]
  have hf' : ∀ g, (∀ p, pos p ≠ g) → f g = σ g := fun g hg => dif_neg fun ⟨p, hp⟩ => hg p hp
  have hfinj : Function.Injective f := by
    intro a b h
    by_cases ha : ∃ p, pos p = a <;> by_cases hb : ∃ p, pos p = b
    · obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      rw [hf, hf] at h
      rw [m.injective (hinj (σ.injective h))]
    · obtain ⟨p, rfl⟩ := ha
      push Not at hb
      rw [hf, hf' b hb] at h
      exact absurd (σ.injective h) (hb _)
    · obtain ⟨q, rfl⟩ := hb
      push Not at ha
      rw [hf, hf' a ha] at h
      exact absurd (σ.injective h).symm (ha _)
    · push Not at ha hb
      rw [hf' a ha, hf' b hb] at h
      exact σ.injective h
  let τ : Equiv.Perm γ := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  have hstep : (fun g g' => seam g g' ∨ ∃ p, g = pos p ∧ g' = σ (pos (m p))) =
      fun g g' => τ g = g' := by
    ext g g'
    constructor
    · rintro (h | ⟨p, rfl, rfl⟩)
      · obtain ⟨rfl, hg⟩ := (hseam _ _).1 h
        exact hf' g hg
      · exact hf p
    · rintro rfl
      by_cases hg : ∃ p, pos p = g
      · obtain ⟨p, rfl⟩ := hg
        exact .inr ⟨p, rfl, hf p⟩
      · push Not at hg
        exact .inl ((hseam _ _).2 ⟨(hf' g hg).symm, hg⟩)
  rw [hstep]
  refine two_mul_classCount_cut_eq (τ := τ) hf hf' hinv hsame hne hinj fun p => ?_
  obtain ⟨x, h1, h2, hs, hq⟩ := hparity p
  refine ⟨x, h1, h2, fun g hgp hgm => ?_, fun q hqp hqm => (hq q hqp hqm).2⟩
  by_cases hg : ∃ q, pos q = g
  · obtain ⟨q, rfl⟩ := hg
    exact (hq q (fun h => hgp (h ▸ rfl)) fun h => hgm (h ▸ rfl)).1
  · push Not at hg
    exact (hs _ _ ((hseam _ _).2 ⟨rfl, hg⟩)).symm

end Canon.Flyping
