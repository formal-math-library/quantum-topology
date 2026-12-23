import Canon.Lemmas.ToricCode.Peierls
import Canon.Lemmas.ToricCode.Torus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Optimal decoding and the random-bond Ising model

For perfect syndromes the posterior probabilities of the four classes of chains with a given
syndrome are the partition functions of the random-bond Ising model on the Nishimori line with
the bonds flipped along the four classes of cycles.  The optimal decoder fails with probability
tending to zero exactly when the domain-wall free energy diverges in probability.
-/

open Finset EdgeTrail

namespace TorusChain

variable {L : ℕ} [NeZero L]

/-- The probability of a chain of independent errors. -/
def chainProb (p : ℝ) (z : Edge L → ZMod 2) : ℝ := chainWeight p (support z)

/-- The probability of the class of a chain up to boundaries of faces, each element counted
once for each set of faces that gives it. -/
noncomputable def classWeight (p : ℝ) (z : Edge L → ZMod 2) : ℝ :=
  ∑ x : Site L → ZMod 2, chainProb p (z + faceBoundary x)

/-- A cycle with given winding numbers. -/
def rep (k : Fin 2 → ZMod 2) (e : Edge L) : ZMod 2 :=
  if ![e.1.2, e.1.1] e.2 = 0 then k e.2 else 0

/-- The winding numbers of a chain. -/
def wind (z : Edge L → ZMod 2) (b : Fin 2) : ZMod 2 := ∑ e, z e * seam b 0 e

/-- The chains whose class is at most `exp M` times as likely as another class with the same
syndrome. -/
def Unclear (p M : ℝ) (z : Edge L → ZMod 2) : Prop :=
  ∃ k, k ≠ 0 ∧ classWeight p z ≤ Real.exp M * classWeight p (z + rep k)

/-- A decoder fails on a chain when the chain and the correction differ by no boundary. -/
def Fails (D : (Site L → ZMod 2) → Edge L → ZMod 2) (z : Edge L → ZMod 2) : Prop :=
  ¬ ∃ x, faceBoundary x = z + D (boundary src tgt z)

variable {p : ℝ}

omit [NeZero L] in
/-- The boundary of a set of faces is additive. -/
theorem faceBoundary_add (x y : Site L → ZMod 2) :
    faceBoundary (x + y) = faceBoundary x + faceBoundary y := by
  funext e
  simp only [faceBoundary, Pi.add_apply]
  ring

/-- The boundary is additive, as a function of the sites. -/
theorem boundary_add' (x y : Edge L → ZMod 2) :
    boundary src tgt (x + y) = boundary src tgt x + boundary src tgt y :=
  funext fun v => boundary_add x y v

/-- The representing cycles have no boundary. -/
theorem boundary_rep (k : Fin 2 → ZMod 2) : boundary src tgt (rep (L := L) k) = 0 := by
  funext v
  rw [boundary_eq]
  simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_sub, Prod.snd_sub, sub_zero,
    Pi.zero_apply]
  exact (by decide : ∀ a b : ZMod 2, a + b + a + b = 0) _ _

/-- The representing cycles have the given winding numbers. -/
theorem wind_rep (k : Fin 2 → ZMod 2) : wind (rep (L := L) k) = k := by
  funext b
  rw [wind, seam_pairing]
  rw [sum_eq_single 0] <;> fin_cases b <;> simp +contextual [rep, place]

/-- Winding numbers are additive. -/
theorem wind_add (x y : Edge L → ZMod 2) : wind (x + y) = wind x + wind y := by
  funext b
  simp [wind, add_mul, sum_add_distrib]

/-- The boundary of a set of faces does not wind. -/
theorem wind_faceBoundary (x : Site L → ZMod 2) : wind (faceBoundary x) = 0 :=
  funext fun b => winding_faceBoundary x b 0

omit [NeZero L] in
/-- The representing cycles are additive. -/
theorem rep_add (j k : Fin 2 → ZMod 2) : rep (L := L) (j + k) = rep j + rep k := by
  funext e
  simp only [rep, Pi.add_apply]
  split_ifs <;> simp

/-- The class does not change by a boundary of faces. -/
theorem classWeight_add_faceBoundary (z : Edge L → ZMod 2) (y : Site L → ZMod 2) :
    classWeight p (z + faceBoundary y) = classWeight p z := by
  rw [classWeight, classWeight, ← Equiv.sum_comp (Equiv.addLeft y)
    fun x => chainProb p (z + faceBoundary x)]
  simp [faceBoundary_add, add_assoc]

/-- A cycle shifts the class as the representative with its winding numbers does. -/
theorem classWeight_add_cycle {c : Edge L → ZMod 2} (hc : boundary src tgt c = 0)
    (z : Edge L → ZMod 2) : classWeight p (z + c) = classWeight p (z + rep (wind c)) := by
  obtain ⟨x, hx⟩ := exists_faceBoundary_eq (z := c + rep (wind c))
    (fun v => by simp [boundary_add', hc, boundary_rep])
    (fun b => by
      have := congrFun (wind_add c (rep (wind c))) b
      rw [wind_rep, Pi.add_apply, CharTwo.add_self_eq_zero] at this
      exact this)
  rw [← classWeight_add_faceBoundary (z + rep (wind c)) x, hx]
  congr 1
  funext e
  simp only [Pi.add_apply]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- Every class has positive weight. -/
theorem classWeight_pos (h0 : 0 < p) (h1 : p < 1) (z : Edge L → ZMod 2) :
    0 < classWeight p z :=
  sum_pos (fun _ _ => mul_pos (pow_pos h0 _) (pow_pos (sub_pos.mpr h1) _)) univ_nonempty

/-- A sum over chains of an event weighted by the probability, regrouped by classes. -/
theorem card_mul_sum_chainProb (P : (Edge L → ZMod 2) → Prop) [DecidablePred P]
    (hP : ∀ z x, P (z + faceBoundary x) ↔ P z) :
    (Fintype.card (Site L → ZMod 2) * Fintype.card (Fin 2 → ZMod 2) : ℝ) *
        ∑ z with P z, chainProb p z =
      ∑ z, ∑ k with P (z + rep k), classWeight p (z + rep k) := by
  simp only [sum_filter, classWeight]
  rw [sum_comm]
  have hk : ∀ k : Fin 2 → ZMod 2,
      ∑ z, (if P (z + rep k) then ∑ x, chainProb p (z + rep k + faceBoundary x) else 0) =
        ∑ z, if P z then ∑ x, chainProb p (z + faceBoundary x) else 0 := fun k =>
    Equiv.sum_comp (Equiv.addRight (rep k))
      fun z => if P z then ∑ x, chainProb p (z + faceBoundary x) else 0
  have hx : ∀ x : Site L → ZMod 2,
      ∑ z, (if P z then chainProb p (z + faceBoundary x) else 0) =
        ∑ z, if P z then chainProb p z else 0 := fun x => by
    rw [← Equiv.sum_comp (Equiv.addRight (faceBoundary x))
      fun z => if P z then chainProb p z else 0]
    simp [hP]
  have hd : ∀ z : Edge L → ZMod 2, (if P z then ∑ x, chainProb p (z + faceBoundary x) else 0) =
      ∑ x, if P z then chainProb p (z + faceBoundary x) else 0 := fun z => by
    split_ifs <;> simp
  rw [sum_congr rfl fun k _ => hk k]
  simp only [hd]
  rw [sum_comm (s := univ) (t := (univ : Finset (Site L → ZMod 2)))]
  simp only [hx, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- The spin of a number modulo two. -/
def spin (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- The probability of a chain is a product over the edges. -/
theorem chainProb_eq_prod (p : ℝ) (z : Edge L → ZMod 2) :
    chainProb p z = ∏ e, if z e = 1 then p else 1 - p := by
  rw [prod_ite, prod_const, prod_const, chainProb, chainWeight]
  congr 3
  ext e
  simp [support]

/-- **Nishimori's identity.** With `exp (-2 * β) = p / (1 - p)` the probability of a class is,
up to a positive constant, the partition function of the Ising model with the bonds of the
chain flipped. -/
theorem classWeight_eq_ising (h0 : 0 < p) (h1 : p < 1) {β : ℝ}
    (hβ : Real.exp (-2 * β) = p / (1 - p)) (z : Edge L → ZMod 2) :
    classWeight p z = Real.sqrt (p * (1 - p)) ^ Fintype.card (Edge L) *
      ∑ x : Site L → ZMod 2, Real.exp (β * ∑ e, spin (z e) *
        (spin (x e.1) * spin (x (e.1 - ![(0, 1), (1, 0)] e.2)))) := by
  have hq : 0 < 1 - p := sub_pos.mpr h1
  have hexp : Real.exp (-β) = Real.sqrt (p / (1 - p)) := by
    rw [← hβ, show -2 * β = -β + -β by ring, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  have hminus : Real.sqrt (p * (1 - p)) * Real.exp (-β) = p := by
    rw [hexp, ← Real.sqrt_mul (mul_pos h0 hq).le, show p * (1 - p) * (p / (1 - p)) = p ^ 2 by
      field_simp, Real.sqrt_sq h0.le]
  have hplus : Real.sqrt (p * (1 - p)) * Real.exp β = 1 - p := by
    have hne : Real.exp (-β) ≠ 0 := (Real.exp_pos _).ne'
    refine mul_right_cancel₀ hne ?_
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, hexp,
      ← Real.sqrt_sq hq.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le]
    congr 1
    field_simp
  rw [classWeight, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [chainProb_eq_prod, mul_sum, Real.exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  simp only [Pi.add_apply, faceBoundary]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (z e) with a | a <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x e.1) with b | b <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x (e.1 - ![(0, 1), (1, 0)] e.2))
      with c | c <;>
    simp [a, b, c, spin, hplus, hminus, CharTwo.add_self_eq_zero]

open Classical in
/-- **Every decoder fails as often as the class is unclear**, up to the factor `1 + exp M`. -/
theorem sum_unclear_le (h0 : 0 < p) (h1 : p < 1) (M : ℝ)
    (D : (Site L → ZMod 2) → Edge L → ZMod 2) :
    ∑ z : Edge L → ZMod 2 with Unclear p M z, chainProb p z ≤
      (1 + Real.exp M) * ∑ z : Edge L → ZMod 2 with Fails D z, chainProb p z := by
  have hc : (0 : ℝ) < Fintype.card (Site L → ZMod 2) * Fintype.card (Fin 2 → ZMod 2) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  refine le_of_mul_le_mul_left ?_ hc
  rw [mul_left_comm, card_mul_sum_chainProb (L := L), card_mul_sum_chainProb (L := L), mul_sum]
  rotate_left
  · intro z x
    simp only [Fails, boundary_add', funext (boundary_faceBoundary x)]
    rw [show (fun _ : Site L => (0 : ZMod 2)) = 0 from rfl, add_zero]
    constructor <;> rintro h ⟨y, hy⟩ <;> refine h ⟨y + x, ?_⟩ <;>
      rw [faceBoundary_add, hy] <;> funext e <;> simp only [Pi.add_apply] <;> ring_nf <;>
      simp [CharTwo.two_eq_zero]
  · intro z x
    simp only [Unclear, classWeight_add_faceBoundary]
    simp [add_right_comm z (faceBoundary x), classWeight_add_faceBoundary]
  refine sum_le_sum fun z _ => ?_
  set k₀ := wind (z + D (boundary src tgt z)) with hk₀
  have hfail : ∀ k, k ≠ k₀ → Fails D (z + rep k) := by
    rintro k hk ⟨x, hx⟩
    rw [boundary_add', boundary_rep, add_zero, add_right_comm] at hx
    apply hk
    have := congrArg wind hx
    rw [wind_faceBoundary, wind_add, wind_rep, ← hk₀] at this
    funext b
    have hb := congrFun this b
    rw [Pi.zero_apply, Pi.add_apply, eq_comm, CharTwo.add_eq_zero] at hb
    exact hb.symm
  have hpos : ∀ k, 0 ≤ classWeight p (z + rep k) := fun k => (classWeight_pos h0 h1 _).le
  set A := fun k => classWeight p (z + rep k) with hA
  have hrest : ∑ k ∈ univ.erase k₀, A k ≤ ∑ k with Fails D (z + rep k), A k :=
    sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_filter.mpr ⟨mem_univ k, hfail k (ne_of_mem_erase hk)⟩)
      fun k _ _ => hpos k
  have h_erase : ∀ S : Finset (Fin 2 → ZMod 2), ∑ k ∈ S.erase k₀, A k ≤
      ∑ k ∈ univ.erase k₀, A k := fun S =>
    sum_le_sum_of_subset_of_nonneg (erase_subset_erase k₀ (subset_univ S)) fun k _ _ => hpos k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hrest (by positivity))
  have hnn : 0 ≤ Real.exp M * ∑ k ∈ univ.erase k₀, A k :=
    mul_nonneg (Real.exp_pos M).le (sum_nonneg fun k _ => hpos k)
  by_cases hm : k₀ ∈ univ.filter fun k => Unclear p M (z + rep k)
  · rw [← add_sum_erase _ _ hm]
    obtain ⟨k, hk, hle⟩ := (mem_filter.mp hm).2
    rw [add_assoc, ← rep_add] at hle
    have hmem : k₀ + k ∈ univ.erase k₀ := mem_erase.mpr ⟨by simpa using hk, mem_univ _⟩
    have h2 : A (k₀ + k) ≤ ∑ j ∈ univ.erase k₀, A j :=
      single_le_sum (fun j _ => hpos j) hmem
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos M).le
    have h3 := h_erase (univ.filter fun k => Unclear p M (z + rep k))
    simp only [hA] at *
    linarith
  · rw [← erase_eq_of_notMem hm]
    have h3 := h_erase (univ.filter fun k => Unclear p M (z + rep k))
    simp only [hA] at *
    linarith

/-- **There is a decoder that fails only when the class is unclear.** -/
theorem exists_decoder_fails_imp_unclear {M : ℝ} (hM : 0 ≤ M) (h0 : 0 < p) (h1 : p < 1) :
    ∃ D : (Site L → ZMod 2) → Edge L → ZMod 2,
      (∀ z, boundary src tgt (D (boundary src tgt z)) = boundary src tgt z) ∧
      ∀ z, Fails D z → Unclear p M z := by
  let z₀ : (Site L → ZMod 2) → Edge L → ZMod 2 := Function.invFun (boundary src tgt)
  have hz₀ : ∀ z, boundary src tgt (z₀ (boundary src tgt z)) = boundary src tgt z := fun z =>
    Function.invFun_eq ⟨z, rfl⟩
  choose best _ hbest using fun w : Edge L → ZMod 2 =>
    exists_max_image univ (fun k => classWeight p (w + rep k)) univ_nonempty
  refine ⟨fun d => z₀ d + rep (best (z₀ d)), fun z => ?_, fun z hfail => ?_⟩
  · simp [boundary_add', boundary_rep, hz₀]
  set w := z₀ (boundary src tgt z) with hw
  set c := z + w with hcdef
  have hc : boundary src tgt c = 0 := by
    funext v
    simp [hcdef, boundary_add', hw, hz₀, CharTwo.add_self_eq_zero]
  have hwz : w = z + c := by
    funext e
    simp only [hcdef, Pi.add_apply]
    ring_nf
    simp [CharTwo.two_eq_zero]
  refine ⟨wind (c + rep (best w)), fun hzero => hfail ?_, ?_⟩
  · refine exists_faceBoundary_eq (z := z + (w + rep (best w))) (fun v => ?_) fun b => ?_
    · rw [← add_assoc, ← hcdef, boundary_add', boundary_rep, add_zero, hc, Pi.zero_apply]
    · rw [← add_assoc, ← hcdef]
      exact congrFun hzero b
  have h := hbest w (wind c) (mem_univ _)
  have hcr : boundary src tgt (c + rep (best w)) = 0 := by
    simp [boundary_add', hc, boundary_rep]
  rw [← classWeight_add_cycle hcr, ← add_assoc, ← hwz]
  have hz : classWeight p z = classWeight p (w + rep (wind c)) := by
    rw [← classWeight_add_cycle hc, hwz]
    congr 1
    funext e
    simp only [Pi.add_apply]
    ring_nf
    simp [CharTwo.two_eq_zero]
  rw [hz]
  exact h.trans (le_mul_of_one_le_left (classWeight_pos h0 h1 _).le (Real.one_le_exp hM))

end TorusChain
