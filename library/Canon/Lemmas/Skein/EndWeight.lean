import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The weight of a system of arcs with ordered, labelled ends

A system of `m` arcs has `2 m` ends, indexed by `Fin m × Bool`; every end carries a height, a real
number, and a label `ε = ±1`. The weight of the system in a commutative ring `R` with a chosen
element `c` is

`c ^ m * ∏ i, (ε (i, false) - ε (i, true)) * vsign (heights)`,

where `vsign v = ∏ i < j, sign (v j - v i)` is the sign of the Vandermonde product of the
heights, the ends being listed arc by arc. This file is the algebra of these weights: they do not
change when the ends are renamed along the arcs, they change sign when two heights are
exchanged, they satisfy a three term relation for the three ways of joining four ends in pairs,
and an arc whose ends are consecutive in the order of the heights splits off as a factor.

## Main definitions

* `Skein.EndWeight.endIdx m`: the listing `Fin m × Bool ≃ Fin (2 * m)` of the ends.
* `Skein.EndWeight.vsign v`: the sign of the Vandermonde product of a tuple of reals.
* `Skein.EndWeight.weight c m h ε`: the weight of `m` arcs with heights `h` and labels `ε`.

## Main results

* `Skein.EndWeight.vsign_comp_perm`, `Skein.EndWeight.vsign_cons`: the sign of the Vandermonde
  product under a permutation and for a tuple with a new first entry.
* `Skein.EndWeight.weight_comp_perm_heights`: permuting the heights multiplies the weight by the
  sign of the permutation.
* `Skein.EndWeight.weight_comp_equiv`: renaming the ends along the arcs keeps the weight.
* `Skein.EndWeight.weight_add_swap_add_swap`: the three term relation.
* `Skein.EndWeight.weight_succ`: an arc with consecutive ends splits off.
-/

open Finset

noncomputable section

namespace Skein.EndWeight

/-- The end `(i, b)` of the `i`-th arc has the index `2 i` (`b = false`) or `2 i + 1`. -/
def endIdx (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) where
  toFun e := ⟨2 * (e.1 : ℕ) + (bif e.2 then 1 else 0), by
    have := e.1.2
    cases e.2
    · rw [cond_false]
      omega
    · rw [cond_true]
      omega⟩
  invFun k := (⟨(k : ℕ) / 2, by have := k.2; omega⟩, decide ((k : ℕ) % 2 = 1))
  left_inv e := by
    obtain ⟨i, b⟩ := e
    cases b
    · refine Prod.ext (Fin.ext ?_) ?_
      · change (2 * (i : ℕ) + 0) / 2 = i
        omega
      · change decide ((2 * (i : ℕ) + 0) % 2 = 1) = false
        rw [decide_eq_false_iff_not]
        omega
    · refine Prod.ext (Fin.ext ?_) ?_
      · change (2 * (i : ℕ) + 1) / 2 = i
        omega
      · change decide ((2 * (i : ℕ) + 1) % 2 = 1) = true
        rw [decide_eq_true_eq]
        omega
  right_inv k := by
    apply Fin.ext
    change 2 * ((k : ℕ) / 2) + (bif decide ((k : ℕ) % 2 = 1) then 1 else 0) = k
    rcases Nat.mod_two_eq_zero_or_one (k : ℕ) with h | h
    · have h1 : decide ((k : ℕ) % 2 = 1) = false := by
        rw [decide_eq_false_iff_not]
        omega
      rw [h1, cond_false]
      omega
    · have h1 : decide ((k : ℕ) % 2 = 1) = true := by
        rw [decide_eq_true_eq]
        exact h
      rw [h1, cond_true]
      omega

/-- The sign of the Vandermonde product of a tuple of reals. -/
def vsign {n : ℕ} (v : Fin n → ℝ) : ℤ :=
  ∏ i, ∏ j ∈ Ioi i, (SignType.sign (v j - v i) : ℤ)

variable {R : Type*} [CommRing R]

/-- The weight of `m` arcs with heights `h` and labels `ε` of their ends. -/
def weight (c : R) (m : ℕ) (h : Fin m × Bool → ℝ) (ε : Fin m × Bool → ℤˣ) : R :=
  c ^ m * (∏ i : Fin m, (((ε (i, false) : ℤ) : R) - ((ε (i, true) : ℤ) : R))) *
    ((vsign (h ∘ (endIdx m).symm) : ℤ) : R)

/-- Permuting the entries of a tuple multiplies the sign of its Vandermonde product by the sign
of the permutation. -/
theorem vsign_comp_perm {n : ℕ} (v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    vsign (v ∘ π) = Equiv.Perm.sign π * vsign v := by
  have h := Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod π
    (f := fun i j => ((SignType.sign (v j - v i) : SignType) : ℤ)) (fun i j => by
      rw [← neg_sub (v i) (v j), Left.sign_neg, SignType.coe_neg])
  exact h

/-- The sign of the Vandermonde product of a tuple with a new first entry `x`: the signs of the
differences with `x` times the sign for the old tuple. -/
theorem vsign_cons {n : ℕ} (x : ℝ) (v : Fin n → ℝ) :
    vsign (Fin.cons x v : Fin (n + 1) → ℝ) = (∏ j, (SignType.sign (v j - x) : ℤ)) * vsign v := by
  rw [vsign, Fin.prod_univ_succ, Fin.prod_Ioi_zero, vsign]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_Ioi_succ]
  simp

/-- (W0) no arcs. -/
theorem weight_zero (c : R) (h : Fin 0 × Bool → ℝ) (ε : Fin 0 × Bool → ℤˣ) :
    weight c 0 h ε = 1 := by
  have hv : vsign (h ∘ (endIdx 0).symm) = 1 := by
    rw [vsign]
    exact Finset.prod_eq_one fun i _ => i.elim0
  rw [weight, hv]
  simp

/-- (W4) the weight depends on the heights only through their order. -/
theorem weight_congr_order (c : R) {m : ℕ} {h h' : Fin m × Bool → ℝ} (ε : Fin m × Bool → ℤˣ)
    (hh : ∀ e e', h e < h e' ↔ h' e < h' e') : weight c m h ε = weight c m h' ε := by
  have key : ∀ e e', SignType.sign (h e' - h e) = SignType.sign (h' e' - h' e) := by
    intro e e'
    rcases lt_trichotomy (h e) (h e') with h1 | h1 | h1
    · rw [sign_pos (sub_pos.mpr h1), sign_pos (sub_pos.mpr ((hh e e').mp h1))]
    · have h2 : h' e = h' e' := by
        rcases lt_trichotomy (h' e) (h' e') with h3 | h3 | h3
        · exact absurd ((hh e e').mpr h3) (by rw [h1]; exact lt_irrefl _)
        · exact h3
        · exact absurd ((hh e' e).mpr h3) (by rw [h1]; exact lt_irrefl _)
      rw [h1, h2, sub_self, sub_self]
    · rw [sign_neg (sub_neg.mpr h1), sign_neg (sub_neg.mpr ((hh e' e).mp h1))]
  have hv : vsign (h ∘ (endIdx m).symm) = vsign (h' ∘ (endIdx m).symm) := by
    rw [vsign, vsign]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply, key]
  rw [weight, weight, hv]

/-- (W6) permuting the heights alone multiplies the weight by the sign of the permutation. -/
theorem weight_comp_perm_heights (c : R) {m : ℕ} (h : Fin m × Bool → ℝ) (ε : Fin m × Bool → ℤˣ)
    (π : Equiv.Perm (Fin m × Bool)) :
    weight c m (h ∘ π) ε = ((Equiv.Perm.sign π : ℤˣ) : ℤ) * weight c m h ε := by
  have hv : vsign ((h ∘ π) ∘ (endIdx m).symm) =
      ((Equiv.Perm.sign π : ℤˣ) : ℤ) * vsign (h ∘ (endIdx m).symm) := by
    have h1 : (h ∘ π) ∘ (endIdx m).symm =
        (h ∘ (endIdx m).symm) ∘ ((endIdx m).permCongr π) := by
      funext x
      simp [Equiv.permCongr_apply]
    rw [h1, vsign_comp_perm, Equiv.Perm.sign_permCongr]
  rw [weight, weight, hv]
  push_cast
  ring

/-- A bijection of ends that maps the two ends of every arc but at most one to the two ends of
one arc does so for every arc. -/
theorem fst_apply_false_eq_fst_apply_true {m m' : ℕ} (g : Fin m × Bool ≃ Fin m' × Bool)
    (hg : ∀ i j : Fin m, i ≠ j → (g (i, false)).1 = (g (i, true)).1 ∨
      (g (j, false)).1 = (g (j, true)).1) (i : Fin m) :
    (g (i, false)).1 = (g (i, true)).1 := by
  by_contra hne
  have bne : ∀ a b : Bool, a ≠ b → a = !b := by decide
  obtain ⟨⟨j, b⟩, hx⟩ := g.surjective ((g (i, false)).1, !(g (i, false)).2)
  by_cases hji : j = i
  · subst hji
    cases b
    · have h1 := congrArg Prod.snd hx
      simp at h1
    · exact hne (congrArg Prod.fst hx).symm
  · have hjj : (g (j, false)).1 = (g (j, true)).1 := (hg i j (Ne.symm hji)).resolve_left hne
    have key : ∀ c : Bool, (g (j, c)).1 = (g (i, false)).1 := by
      have h1 : (g (j, b)).1 = (g (i, false)).1 := by rw [hx]
      intro c
      have h2 : (g (j, c)).1 = (g (j, b)).1 := by
        cases c <;> cases b
        · rfl
        · exact hjj
        · exact hjj.symm
        · rfl
      exact h2.trans h1
    have h2 : g (j, !b) = g (i, false) := by
      apply Prod.ext (key _)
      by_contra h3
      have h4 : g (j, !b) = g (j, b) := by
        rw [hx]
        exact Prod.ext (key _) (bne _ _ h3)
      have h5 := g.injective h4
      simp at h5
    exact hji (congrArg Prod.fst (g.injective h2))

/-- (W1') a bijection of ends that respects all arcs but at most one, the heights and the labels
respects the weight. -/
theorem weight_comp_equiv (c : R) {m m' : ℕ} (h' : Fin m' × Bool → ℝ) (ε' : Fin m' × Bool → ℤˣ)
    (g : Fin m × Bool ≃ Fin m' × Bool)
    (hg : ∀ i j : Fin m, i ≠ j → (g (i, false)).1 = (g (i, true)).1 ∨
      (g (j, false)).1 = (g (j, true)).1) :
    weight c m (h' ∘ g) (ε' ∘ g) = weight c m' h' ε' := by
  obtain rfl : m = m' := by
    have h1 := Fintype.card_congr g
    simpa using h1
  have hsame := fst_apply_false_eq_fst_apply_true g hg
  have bne : ∀ a b : Bool, a ≠ b → a = !b := by decide
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin m → Fin m, ∀ i, τ i = (g (i, false)).1 := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin m → Bool, ∀ i, β i = (g (i, false)).2 := ⟨_, fun _ => rfl⟩
  have hgf : ∀ i, g (i, false) = (τ i, β i) := fun i => Prod.ext (hτ i).symm (hβ i).symm
  have hgt : ∀ i, g (i, true) = (τ i, !β i) := by
    intro i
    refine Prod.ext ((hsame i).symm.trans (hτ i).symm) ?_
    by_contra hne
    have h1 : g (i, true) = g (i, false) := by
      refine Prod.ext (hsame i).symm ?_
      rw [← hβ i, bne _ _ hne, Bool.not_not]
    have h2 := g.injective h1
    simp at h2
  have hτinj : Function.Injective τ := by
    intro i j hij
    by_contra hne
    by_cases hb : β j = β i
    · have h1 : g (j, false) = g (i, false) := by rw [hgf j, hgf i, hij, hb]
      exact hne (congrArg Prod.fst (g.injective h1)).symm
    · have h1 : g (j, false) = g (i, true) := by
        rw [hgf j, hgt i, hij, bne _ _ hb]
      have h2 := g.injective h1
      simp at h2
  let τe : Equiv.Perm (Fin m) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)
  have hgdec : g = (Equiv.prodCongrRight
      (fun i => if β i then Equiv.swap false true else 1)).trans
      (Equiv.prodCongrLeft (fun _ : Bool => τe)) := by
    ext1 ⟨i, b⟩
    cases b
    · rw [hgf]
      cases h2 : β i <;> simp [τe, h2]
    · rw [hgt]
      cases h2 : β i <;> simp [τe, h2]
  have hsign : ((Equiv.Perm.sign g : ℤˣ) : ℤ) = ∏ i, (if β i then (-1 : ℤ) else 1) := by
    rw [hgdec, Equiv.Perm.sign_trans, Equiv.Perm.sign_prodCongrLeft,
      Equiv.Perm.sign_prodCongrRight]
    simp only [Fintype.prod_bool, Int.units_mul_self, one_mul, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hprod : ∏ i, (((ε' (g (i, false)) : ℤ) : R) - ((ε' (g (i, true)) : ℤ) : R)) =
      ((∏ i, (if β i then (-1 : ℤ) else 1) : ℤ) : R) *
        ∏ i, (((ε' (i, false) : ℤ) : R) - ((ε' (i, true) : ℤ) : R)) := by
    rw [← Equiv.prod_comp τe (fun i => ((ε' (i, false) : ℤ) : R) - ((ε' (i, true) : ℤ) : R)),
      Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hgf, hgt]
    change _ = _ * (((ε' (τ i, false) : ℤ) : R) - ((ε' (τ i, true) : ℤ) : R))
    cases β i <;> simp
  have hsq : ((∏ i, (if β i then (-1 : ℤ) else 1) : ℤ) : R) *
      ((∏ i, (if β i then (-1 : ℤ) else 1) : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Finset.prod_mul_distrib]
    have h1 : ∀ i, (if β i then (-1 : ℤ) else 1) * (if β i then (-1 : ℤ) else 1) = 1 := by
      intro i
      split_ifs <;> simp
    simp [h1]
  rw [weight_comp_perm_heights, hsign, weight, weight]
  simp only [Function.comp_apply]
  rw [hprod]
  linear_combination (c ^ m * (∏ i, (((ε' (i, false) : ℤ) : R) - ((ε' (i, true) : ℤ) : R))) *
    ((vsign (h' ∘ (endIdx m).symm) : ℤ) : R)) * hsq

/-- (W2) the three ways of joining four ends in pairs. -/
theorem weight_add_swap_add_swap (c : R) {m : ℕ} (h : Fin m × Bool → ℝ) (ε : Fin m × Bool → ℤˣ)
    {j k : Fin m} (hjk : j ≠ k) (b b' : Bool) :
    weight c m h ε +
      weight c m (h ∘ Equiv.swap (j, !b) (k, b')) (ε ∘ Equiv.swap (j, !b) (k, b')) +
      weight c m (h ∘ Equiv.swap (j, !b) (k, !b')) (ε ∘ Equiv.swap (j, !b) (k, !b')) = 0 := by
  have hs : ∀ (e e' : Fin m × Bool) (ε₀ : Fin m × Bool → ℤˣ), e ≠ e' →
      weight c m (h ∘ Equiv.swap e e') ε₀ = -weight c m h ε₀ := by
    intro e e' ε₀ hne
    rw [weight_comp_perm_heights, Equiv.Perm.sign_swap hne]
    simp
  have hne : ∀ a a' : Bool, (j, a) ≠ (k, a') := fun a a' he => hjk (congrArg Prod.fst he)
  rw [hs _ _ _ (hne _ _), hs _ _ _ (hne _ _)]
  have hsplit : ∀ ε₀ : Fin m × Bool → ℤˣ,
      ∏ i, (((ε₀ (i, false) : ℤ) : R) - ((ε₀ (i, true) : ℤ) : R)) =
        (((ε₀ (j, false) : ℤ) : R) - ((ε₀ (j, true) : ℤ) : R)) *
          ((((ε₀ (k, false) : ℤ) : R) - ((ε₀ (k, true) : ℤ) : R)) *
            ∏ i ∈ (univ.erase j).erase k,
              (((ε₀ (i, false) : ℤ) : R) - ((ε₀ (i, true) : ℤ) : R))) := by
    intro ε₀
    have hk : k ∈ (univ : Finset (Fin m)).erase j := by simp [hjk.symm]
    exact ((Finset.mul_prod_erase univ
      (fun i => ((ε₀ (i, false) : ℤ) : R) - ((ε₀ (i, true) : ℤ) : R)) (mem_univ j)).symm.trans
      (congrArg _ (Finset.mul_prod_erase (univ.erase j)
        (fun i => ((ε₀ (i, false) : ℤ) : R) - ((ε₀ (i, true) : ℤ) : R)) hk).symm))
  have hrest : ∀ a a' : Bool,
      ∏ i ∈ (univ.erase j).erase k,
          ((((ε ∘ Equiv.swap (j, a) (k, a')) (i, false) : ℤ) : R) -
            (((ε ∘ Equiv.swap (j, a) (k, a')) (i, true) : ℤ) : R)) =
        ∏ i ∈ (univ.erase j).erase k, (((ε (i, false) : ℤ) : R) - ((ε (i, true) : ℤ) : R)) := by
    intro a a'
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have h1 : ∀ a'' : Bool, Equiv.swap (j, a) (k, a') (i, a'') = (i, a'') := fun a'' =>
      Equiv.swap_apply_of_ne_of_ne (fun he => hij (congrArg Prod.fst he))
        (fun he => hik (congrArg Prod.fst he))
    rw [Function.comp_apply, Function.comp_apply, h1, h1]
  simp only [weight]
  rw [hsplit ε, hsplit (ε ∘ Equiv.swap (j, !b) (k, b')),
    hsplit (ε ∘ Equiv.swap (j, !b) (k, !b')), hrest, hrest]
  cases b <;> cases b' <;>
    simp [Equiv.swap_apply_def, hjk, hjk.symm] <;> ring

/-- The inverse of the indexing of ends, for the first arc and for the later arcs. -/
theorem endIdx_succ_symm (m : ℕ) :
    ((endIdx (m + 1)).symm (0 : Fin (2 * m + 1 + 1)) = (0, false)) ∧
      ((endIdx (m + 1)).symm (1 : Fin (2 * m + 1 + 1)) = (0, true)) ∧
        ∀ k : Fin (2 * m), (endIdx (m + 1)).symm (k.succ.succ : Fin (2 * m + 1 + 1)) =
          (((endIdx m).symm k).1.succ, ((endIdx m).symm k).2) := by
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [Equiv.symm_apply_eq]
    apply Fin.ext
    simp [endIdx]
  · rw [Equiv.symm_apply_eq]
    apply Fin.ext
    simp [endIdx]
  · rw [Equiv.symm_apply_eq]
    apply Fin.ext
    have h1 := congrArg Fin.val ((endIdx m).apply_symm_apply k)
    simp only [endIdx, Equiv.coe_fn_mk, Fin.val_succ] at h1 ⊢
    omega

/-- (W3') a first arc whose two ends are consecutive in the order of heights. -/
theorem weight_succ (c : R) {m : ℕ} (h : Fin (m + 1) × Bool → ℝ) (ε : Fin (m + 1) × Bool → ℤˣ)
    (hb : ∀ e : Fin m × Bool, h (e.1.succ, e.2) ∉ Set.uIcc (h (0, false)) (h (0, true))) :
    weight c (m + 1) h ε =
      c * ((((ε (0, false) : ℤ) : R) - ((ε (0, true) : ℤ) : R)) *
        ((SignType.sign (h (0, true) - h (0, false)) : ℤ) : R)) *
        weight c m (fun e => h (e.1.succ, e.2)) (fun e => ε (e.1.succ, e.2)) := by
  obtain ⟨h0, h1, h2⟩ := endIdx_succ_symm m
  have hcons : (h ∘ (endIdx (m + 1)).symm : Fin (2 * m + 1 + 1) → ℝ) =
      Fin.cons (h (0, false)) (Fin.cons (h (0, true))
        ((fun e : Fin m × Bool => h (e.1.succ, e.2)) ∘ (endIdx m).symm)) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [Function.comp_apply, h0, Fin.cons_zero]
    · refine Fin.cases ?_ (fun k => ?_) k
      · rw [Function.comp_apply, Fin.cons_succ, Fin.cons_zero]
        exact congrArg h h1
      · rw [Function.comp_apply, Fin.cons_succ, Fin.cons_succ, Function.comp_apply, h2]
  have hone : ∀ j : Fin (2 * m),
      ((SignType.sign (((fun e : Fin m × Bool => h (e.1.succ, e.2)) ∘ (endIdx m).symm) j -
          h (0, false)) : SignType) : ℤ) *
        ((SignType.sign (((fun e : Fin m × Bool => h (e.1.succ, e.2)) ∘ (endIdx m).symm) j -
          h (0, true)) : SignType) : ℤ) = 1 := by
    intro j
    have hx := hb ((endIdx m).symm j)
    rw [Set.mem_uIcc] at hx
    rw [Function.comp_apply]
    rcases lt_or_ge (h (((endIdx m).symm j).1.succ, ((endIdx m).symm j).2)) (h (0, false))
      with h3 | h3 <;>
    rcases lt_or_ge (h (((endIdx m).symm j).1.succ, ((endIdx m).symm j).2)) (h (0, true))
      with h4 | h4
    · rw [sign_neg (sub_neg.mpr h3), sign_neg (sub_neg.mpr h4)]
      simp
    · exact absurd (Or.inr ⟨h4, h3.le⟩) hx
    · exact absurd (Or.inl ⟨h3, h4.le⟩) hx
    · have h3' := lt_of_le_of_ne h3 (fun he => hx (Or.inr ⟨h4, he.symm.le⟩))
      have h4' := lt_of_le_of_ne h4 (fun he => hx (Or.inl ⟨h3, he.symm.le⟩))
      rw [sign_pos (sub_pos.mpr h3'), sign_pos (sub_pos.mpr h4')]
      simp
  have hv : vsign (h ∘ (endIdx (m + 1)).symm) =
      (SignType.sign (h (0, true) - h (0, false)) : ℤ) *
        vsign ((fun e : Fin m × Bool => h (e.1.succ, e.2)) ∘ (endIdx m).symm) := by
    change vsign (n := 2 * m + 1 + 1) (h ∘ (endIdx (m + 1)).symm) = _
    rw [hcons, vsign_cons, vsign_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [mul_assoc, ← mul_assoc (∏ j : Fin (2 * m), _), ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl (fun j _ => hone j), Finset.prod_const_one, one_mul]
  rw [weight, weight, hv, Fin.prod_univ_succ, pow_succ]
  push_cast
  ring

end Skein.EndWeight
