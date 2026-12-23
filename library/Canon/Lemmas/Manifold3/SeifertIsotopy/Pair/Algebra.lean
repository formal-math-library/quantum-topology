/-
The word that a closed curve reads at the crossings with a circle, with commutative quotient.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.PrimitiveRelator
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-!
# The crossing word of a closed curve

A closed curve on a torus with two marked points, cut along a circle into arcs numbered by
`i < N`, reads `x ^ n i` along the arc `i` and `b ^ ±1` at the crossing that ends it, the sign by
`e i`. If the free group on `b`, `x` modulo this word is commutative, then the exponent sums are
coprime unless both vanish; if both vanish, then the sums of the `n i` over the arcs of one level
do not all vanish; and if the letters `b` do not cancel and the sums are coprime, all crossings
have one sign. A proper power is no such word.

## Main definitions

* `Manifold3.SeifertIsotopy.crossingWord`

## Main results

* `Manifold3.SeifertIsotopy.gcd_eq_one_of_commutator_mem`
* `Manifold3.SeifertIsotopy.exists_rowSum_ne_zero`
* `Manifold3.SeifertIsotopy.crossing_sign_eq`
* `Manifold3.SeifertIsotopy.not_commutator_mem_pow`
-/

open FreeGroup
open scoped commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The word of a cut curve: along the arc `i` the letter `x` to the power `n i`, then `b` or its
inverse as `e i` says. The letter `b` is `false` and `x` is `true`. -/
def crossingWord (N : ℕ) (n : ℕ → ℤ) (e : ℕ → Bool) : FreeGroup Bool :=
  ((List.range N).map fun i => FreeGroup.of true ^ n i * mk [(false, e i)]).prod

variable {N : ℕ} {n : ℕ → ℤ} {e : ℕ → Bool}

theorem crossingWord_zero : crossingWord 0 n e = 1 := rfl

theorem crossingWord_succ : crossingWord (N + 1) n e =
    crossingWord N n e * (FreeGroup.of true ^ n N * mk [(false, e N)]) := by
  simp [crossingWord, List.range_succ]

/-- The exponent of the sign. -/
def signExp (s : Bool) : ℤ := if s then 1 else -1

theorem mk_false_eq (s : Bool) : mk [(false, s)] = FreeGroup.of false ^ signExp s := by
  cases s <;> simp [signExp] <;> rfl

theorem falseSum_crossingWord :
    (falseSum (crossingWord N n e)).toAdd = ∑ i ∈ Finset.range N, signExp (e i) := by
  induction N with
  | zero => simp [crossingWord_zero]
  | succ N ih => simp [crossingWord_succ, Finset.sum_range_succ, ih, mk_false_eq]

theorem trueSum_crossingWord :
    (trueSum (crossingWord N n e)).toAdd = ∑ i ∈ Finset.range N, n i := by
  induction N with
  | zero => simp [crossingWord_zero]
  | succ N ih => simp [crossingWord_succ, Finset.sum_range_succ, ih, mk_false_eq]

section Heisenberg

variable (d : ℕ)

/-- The shear and translation `(u, v) ↦ (u + a, v + c + k u)`. -/
def shearPerm (k a c : ZMod d) : Equiv.Perm (ZMod d × ZMod d) where
  toFun p := (p.1 + a, p.2 + c + k * p.1)
  invFun p := (p.1 - a, p.2 - c - k * (p.1 - a))
  left_inv p := by ext <;> simp; ring
  right_inv p := by ext <;> simp; ring

theorem shearPerm_mul (k a c k' a' c' : ZMod d) :
    shearPerm d k a c * shearPerm d k' a' c' =
      shearPerm d (k + k') (a + a') (c + c' + k * a') := by
  refine Equiv.ext fun p => ?_
  simp only [Equiv.Perm.mul_apply, shearPerm, Equiv.coe_fn_mk]
  ext <;> simp <;> ring

theorem shearPerm_zero : shearPerm d 0 0 0 = 1 := Equiv.ext fun p => by simp [shearPerm]

/-- The letters as the shear and the translation. -/
def heisenbergHom : FreeGroup Bool →* Equiv.Perm (ZMod d × ZMod d) :=
  FreeGroup.lift fun i => if i then shearPerm d 0 1 0 else shearPerm d 1 0 0

theorem exists_heisenbergHom_eq (g : FreeGroup Bool) : ∃ c : ZMod d,
    heisenbergHom d g = shearPerm d ((falseSum g).toAdd : ℤ) ((trueSum g).toAdd : ℤ) c := by
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp [shearPerm_zero]⟩
  | of i => exact ⟨0, by cases i <;> simp [heisenbergHom]⟩
  | inv_of i ih =>
    refine ⟨0, ?_⟩
    rw [_root_.map_inv, inv_eq_iff_mul_eq_one]
    cases i <;> simp [heisenbergHom, shearPerm_mul, shearPerm_zero]
  | mul a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    exact ⟨c + c' + ((falseSum a).toAdd : ℤ) * ((trueSum b).toAdd : ℤ),
      by simp [hc, hc', shearPerm_mul]⟩

end Heisenberg

/-- **The exponent sums are coprime** when the quotient is commutative, unless both vanish. -/
theorem gcd_eq_one_of_commutator_mem {r : FreeGroup Bool}
    (hne : (falseSum r).toAdd ≠ 0 ∨ (trueSum r).toAdd ≠ 0)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈
      Subgroup.normalClosure ({r} : Set (FreeGroup Bool))) :
    Int.gcd (falseSum r).toAdd (trueSum r).toAdd = 1 := by
  set p := (falseSum r).toAdd
  set q := (trueSum r).toAdd
  set d := Int.gcd p q
  let Φ := (heisenbergHom d).prod (falseSum.prod trueSum)
  obtain ⟨c, hc⟩ := exists_heisenbergHom_eq d r
  have hp : ((p : ℤ) : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.gcd_dvd_left _ _)
  have hq : ((q : ℤ) : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.gcd_dvd_right _ _)
  rw [hp, hq] at hc
  have hcentral : ∀ g, Φ r * Φ g = Φ g * Φ r := fun g => by
    obtain ⟨c', hc'⟩ := exists_heisenbergHom_eq d g
    refine Prod.ext ?_ (mul_comm _ _)
    change heisenbergHom d r * heisenbergHom d g = heisenbergHom d g * heisenbergHom d r
    rw [hc, hc', shearPerm_mul, shearPerm_mul]
    congr 1 <;> ring
  have hle : Subgroup.normalClosure ({r} : Set (FreeGroup Bool)) ≤
      (Subgroup.zpowers (Φ r)).comap Φ := by
    have : ((Subgroup.zpowers (Φ r)).comap Φ).Normal := ⟨fun g hg h => ?_⟩
    · exact Subgroup.normalClosure_le_normal
        (Set.singleton_subset_iff.2 (Subgroup.mem_zpowers _))
    obtain ⟨k, hk⟩ := Subgroup.mem_comap.1 hg
    refine Subgroup.mem_comap.2 ⟨k, ?_⟩
    change Φ r ^ k = _
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, ← (show Φ r ^ k = Φ g from hk)]
    have hc : Commute (Φ r ^ k) (Φ h) := Commute.zpow_left (hcentral h) k
    rw [← hc.eq, mul_inv_cancel_right]
  obtain ⟨k, hk⟩ := hle hcomm
  change Φ r ^ k = _ at hk
  have h1 := congrArg (fun z => z.2.1.toAdd) hk
  have h2 := congrArg (fun z => z.2.2.toAdd) hk
  have h1' : k * p = 0 := by simpa [Φ, p, commutatorElement_def, -mul_eq_zero] using h1
  have h2' : k * q = 0 := by simpa [Φ, q, commutatorElement_def, -mul_eq_zero] using h2
  have hk0 : k = 0 := by
    rcases hne with h | h
    exacts [(mul_eq_zero.1 h1').resolve_right h, (mul_eq_zero.1 h2').resolve_right h]
  rw [hk0, zpow_zero] at hk
  have h3 : heisenbergHom d ⁅FreeGroup.of false, FreeGroup.of true⁆ = 1 :=
    (congrArg Prod.fst hk).symm
  rw [commutatorElement_def, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul] at h3
  have h4 := congrArg (fun s : Equiv.Perm (ZMod d × ZMod d) => (s (0, 0)).2) h3
  simp [heisenbergHom, shearPerm] at h4
  have : Subsingleton (ZMod d) := subsingleton_iff_zero_eq_one.1 h4.symm
  rcases Nat.lt_or_ge 1 d with hd | hd
  · have : Fact (1 < d) := ⟨hd⟩
    exact absurd h4 one_ne_zero
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h | h
    · obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.1 h
      exact absurd hne (by simp [h1, h2])
    · exact h

/-- The lamplighter: `b` shifts a function on `ℤ` and `x` adds one at the origin. -/
def lampHom : FreeGroup Bool →* Equiv.Perm (ℤ → ℤ) :=
  FreeGroup.lift fun i =>
    if i then Equiv.addRight (Pi.single 0 1) else (Equiv.addLeft (1 : ℤ)).arrowCongr (Equiv.refl ℤ)

theorem lampHom_shift (k : ℤ) (f : ℤ → ℤ) (j : ℤ) :
    lampHom (FreeGroup.of false ^ k) f j = f (j - k) := by
  induction k generalizing f j with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, _root_.map_mul, Equiv.Perm.mul_apply, ih]
    simp [lampHom, Equiv.arrowCongr]
    ring_nf
  | pred k ih =>
    rw [zpow_sub_one, _root_.map_mul, _root_.map_inv, Equiv.Perm.mul_apply, ih]
    simp [lampHom, Equiv.arrowCongr, Equiv.Perm.inv_def]
    ring_nf

theorem lampHom_lamp (k : ℤ) (f : ℤ → ℤ) :
    lampHom (FreeGroup.of true ^ k) f = f + Pi.single 0 k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, _root_.map_mul, Equiv.Perm.mul_apply, ih]
    funext x
    simp [lampHom, Pi.single_apply]
    split_ifs <;> ring
  | pred k ih =>
    rw [zpow_sub_one, _root_.map_mul, _root_.map_inv, Equiv.Perm.mul_apply, ih]
    funext x
    simp [lampHom, Equiv.Perm.inv_def, Pi.single_apply]
    split_ifs <;> ring

/-- **Some level counts.** If the curve returns to the level it started from and the quotient is
commutative, the exponents of `x` do not cancel on every level. -/
theorem exists_rowSum_ne_zero (m : ℕ → ℤ) (he : ∀ i < N, m (i + 1) = m i + signExp (e i))
    (hm : m N = m 0)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈
      Subgroup.normalClosure ({crossingWord N n e} : Set (FreeGroup Bool))) :
    ∃ r, ∑ i ∈ (Finset.range N).filter (fun i => m i = r), n i ≠ 0 := by
  by_contra hall
  push Not at hall
  have key : ∀ M ≤ N, ∀ f j, lampHom (crossingWord M n e) f j = f (j - (m M - m 0)) +
      ∑ i ∈ (Finset.range M).filter (fun i => m i = m 0 + j), n i := by
    intro M
    induction M with
    | zero => intro _ f j; simp [crossingWord_zero]
    | succ M ih =>
      intro hM f j
      rw [crossingWord_succ, _root_.map_mul, Equiv.Perm.mul_apply, ih (by omega), _root_.map_mul,
        Equiv.Perm.mul_apply, lampHom_lamp, mk_false_eq, Pi.add_apply, lampHom_shift,
        he M (by omega), Finset.range_add_one, Finset.filter_insert]
      rw [show j - (m M - m 0) - signExp (e M) = j - (m M + signExp (e M) - m 0) by ring,
        Pi.single_apply]
      by_cases hj : m M = m 0 + j
      · rw [if_pos hj, if_pos (by omega), Finset.sum_insert (by simp)]
        ring
      · rw [if_neg hj, if_neg (by omega)]
        ring
  have h1 : lampHom (crossingWord N n e) = 1 := by
    refine Equiv.ext fun f => funext fun j => ?_
    simpa [key N le_rfl, hm] using hall (m 0 + j)
  have h2 := Subgroup.normalClosure_le_normal (N := lampHom.ker)
    (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 h1)) hcomm
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
  have h3 := congrArg (fun s : Equiv.Perm (ℤ → ℤ) => s 0 1) h2
  simp [lampHom, Equiv.arrowCongr] at h3

/-- A crossing word as a list of letters. -/
def crossingLetters (N : ℕ) (n : ℕ → ℤ) (e : ℕ → Bool) : List (Bool × Bool) :=
  (List.range N).flatMap fun i =>
    List.replicate (n i).natAbs (true, decide (0 < n i)) ++ [(false, e i)]

theorem mk_replicate (k : ℕ) (x : Bool × Bool) : mk (List.replicate k x) = mk [x] ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', ← ih, mul_mk]; rfl

theorem mk_crossingLetters : mk (crossingLetters N n e) = crossingWord N n e := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [crossingLetters, List.range_succ, List.flatMap_append, ← mul_mk, crossingWord_succ,
      ← crossingLetters, ih, List.flatMap_singleton, ← mul_mk, mk_replicate]
    congr 2
    rcases lt_trichotomy (n N) 0 with h | h | h
    · have hk : n N = -((n N).natAbs : ℤ) := by omega
      rw [decide_eq_false (by omega)]
      conv_rhs => rw [hk, zpow_neg, zpow_natCast, ← inv_pow]
      rfl
    · simp [h]
    · have hk : n N = ((n N).natAbs : ℤ) := by omega
      rw [decide_eq_true h]
      conv_rhs => rw [hk, zpow_natCast]
      rfl

/-- **One sign at all crossings.** If the letters `b` of the cut curve do not cancel and its
quotient is commutative with an exponent sum non-zero, all crossings have the same sign. -/
theorem crossing_sign_eq (hn : ∀ i, n (i + N) = n i) (he : ∀ i, e (i + N) = e i)
    (hne : ∀ i, e i ≠ e (i + 1) → n (i + 1) ≠ 0)
    (h0 : (falseSum (crossingWord N n e)).toAdd ≠ 0 ∨
      (trueSum (crossingWord N n e)).toAdd ≠ 0)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈
      Subgroup.normalClosure ({crossingWord N n e} : Set (FreeGroup Bool)))
    {i j : ℕ} (hi : i < N) (hj : j < N) : e i = e j := by
  have hmem : ∀ i < N, (false, e i) ∈ crossingLetters N n e := fun i hi =>
    List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_right _ (by simp)⟩
  have hgcd := gcd_eq_one_of_commutator_mem h0 hcomm
  rw [← mk_crossingLetters] at hgcd hcomm
  refine sign_eq_of_commutator_mem_normalClosure ?_ hgcd hcomm (hmem i hi) (hmem j hj) rfl
  -- the spelling is cyclically reduced
  let B : ℕ → List (Bool × Bool) := fun i =>
    List.replicate (n i).natAbs (true, decide (0 < n i)) ++ [(false, e i)]
  have hlast : ∀ i, (B i).getLast? = some (false, e i) := fun i => List.getLast?_concat ..
  have hhead : ∀ i, ∀ b ∈ (B (i + 1)).head?, (false, e i).1 = b.1 → (false, e i).2 = b.2 := by
    intro i b hb hab
    cases h : (n (i + 1)).natAbs with
    | zero =>
      simp only [B, h, List.replicate_zero, List.nil_append, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hb
      subst hb
      by_contra hs
      exact hne i hs (by omega)
    | succ k =>
      simp only [B, h, List.replicate_succ, List.cons_append, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hb
      subst hb
      simp at hab
  have hred : ∀ i, IsReduced (B i) := by
    intro i
    refine List.IsChain.append (List.isChain_replicate_of_rel _ fun _ => rfl)
      (List.isChain_singleton _) fun a ha b hb hab => ?_
    simp only [List.getLast?_replicate, Option.mem_def] at ha
    split_ifs at ha
    obtain rfl := Option.some.inj ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    simp at hab
  have chain : ∀ M, IsReduced ((List.range M).flatMap B) ∧
      ∀ a ∈ ((List.range M).flatMap B).getLast?, ∃ i, i + 1 = M ∧ a = (false, e i) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ⟨List.IsChain.append ih.1 (hred M) fun a ha b hb => ?_, fun a ha => ⟨M, rfl, ?_⟩⟩
      · obtain ⟨i, rfl, rfl⟩ := ih.2 a ha
        exact hhead i b hb
      · rw [List.getLast?_append, hlast] at ha
        simpa using ha.symm
  refine ⟨(chain N).1, fun a ha b hb => ?_⟩
  obtain ⟨i, rfl, rfl⟩ := (chain N).2 a ha
  refine hhead i b ?_
  have hB : B (i + 1) = B 0 := by
    have h1 := hn 0
    have h2 := he 0
    rw [zero_add] at h1 h2
    simp [B, h1, h2]
  rw [hB]
  unfold crossingLetters at hb
  rw [List.range_succ_eq_map, List.flatMap_cons, List.head?_append] at hb
  have hs : ∃ c, (B 0).head? = some c := by
    rcases hb0 : (B 0) with _ | ⟨c, l⟩
    · simp [B] at hb0
    · exact ⟨c, rfl⟩
  obtain ⟨c, hc⟩ := hs
  simp only [B] at hc ⊢
  rw [hc] at hb ⊢
  simpa using hb

/-- **No proper power.** Equal exponents and equal signs at two or more crossings give a quotient
that is not commutative. -/
theorem not_commutator_mem_pow (hN : 2 ≤ N) {k : ℤ} {s : Bool} :
    ⁅FreeGroup.of false, FreeGroup.of true⁆ ∉ Subgroup.normalClosure
      ({crossingWord N (fun _ => k) (fun _ => s)} : Set (FreeGroup Bool)) := by
  intro hcomm
  let u : Equiv.Perm (ZMod N ⊕ Unit) := (Equiv.addRight (1 : ZMod N)).sumCongr (Equiv.refl Unit)
  let g : Equiv.Perm (ZMod N ⊕ Unit) := Equiv.swap (Sum.inl 0) (Sum.inr ())
  let b : Equiv.Perm (ZMod N ⊕ Unit) := (g ^ (-k) * u) ^ signExp s
  let ψ : FreeGroup Bool →* Equiv.Perm (ZMod N ⊕ Unit) :=
    FreeGroup.lift fun i => if i then g else b
  have hstep : ψ (FreeGroup.of true ^ k * mk [(false, s)]) = u := by
    rw [_root_.map_mul, _root_.map_zpow, mk_false_eq, _root_.map_zpow]
    simp only [ψ, lift_apply_of, if_true, Bool.false_eq_true, if_false, b]
    rw [← zpow_mul, show signExp s * signExp s = 1 by cases s <;> rfl, zpow_one, zpow_neg,
      mul_inv_cancel_left]
  have hpow : ∀ M, ψ (crossingWord M (fun _ => k) (fun _ => s)) = u ^ M := by
    intro M
    induction M with
    | zero => simp [crossingWord_zero]
    | succ M ih => rw [crossingWord_succ, _root_.map_mul, ih, hstep, pow_succ]
  have hu : ∀ M : ℕ, ∀ a, (u ^ M) (Sum.inl a) = Sum.inl (a + M) ∧
      (u ^ M) (Sum.inr ()) = Sum.inr () := by
    intro M a
    induction M generalizing a with
    | zero => simp
    | succ M ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      simp only [u, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_addRight,
        Equiv.refl_apply]
      exact ⟨by rw [(ih (a + 1)).1]; push_cast; ring_nf, (ih a).2⟩
  have h1 : ψ (crossingWord N (fun _ => k) (fun _ => s)) = 1 := by
    rw [hpow]
    refine Equiv.ext fun a => ?_
    rcases a with a | a
    · rw [(hu N a).1, ZMod.natCast_self, add_zero]; rfl
    · exact (hu N 0).2
  have h2 := Subgroup.normalClosure_le_normal (N := ψ.ker)
    (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 h1)) hcomm
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
  have hcg : Commute g u := by
    have hgb : Commute g b := by
      simpa [ψ, lift_apply_of] using (show Commute (ψ (FreeGroup.of true)) (ψ (FreeGroup.of false))
        from h2.symm)
    have h3 : Commute g (g ^ (-k) * u) := by
      cases s
      · simpa [b, signExp] using hgb.inv_right
      · simpa [b, signExp] using hgb
    simpa using ((Commute.refl g).zpow_right k).mul_right h3
  have h4 := congrArg (fun p : Equiv.Perm (ZMod N ⊕ Unit) => p (Sum.inr ())) hcg.eq
  have : Fact (1 < N) := ⟨hN⟩
  simp [Equiv.Perm.mul_apply, g, u] at h4

end Manifold3.SeifertIsotopy

end
