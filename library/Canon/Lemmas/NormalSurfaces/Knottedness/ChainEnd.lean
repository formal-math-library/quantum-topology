/-
The far end of a chain made by two involutions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered

/-!
# Ends of chains

Let `f` and `g` be involutions of a finite set, `f` without fixed point. A class of the two that
holds a fixed point of `g` is a chain with exactly two ends, the fixed points of `g` in it. In a
patterned complex the chains run through the darts of one edge of the complex, and the ends are
the darts of the two boundary regions at it.

## Main definitions

* `NormalSurfaces.Knottedness.chainEnd`: the other end of the chain; points moved by `g` are kept.

## Main results

* `NormalSurfaces.Knottedness.chainEnd_ne`, `NormalSurfaces.Knottedness.chainEnd_chainEnd`.
* `NormalSurfaces.Knottedness.eq_or_eq_chainEnd`: a chain has no third end.
* `NormalSurfaces.Knottedness.exists_apply_eq_chainEnd`: what holds at an end and is kept by the
  steps holds one `f` before the other end.
-/

open Equiv StateCircles

namespace NormalSurfaces.Knottedness

variable {H : Type*} {f g : Perm H} {d : H}

variable [Finite H]

open Classical in
/-- The other end of the chain at a fixed point of `g`; other points are kept. -/
noncomputable def chainEnd (f g : Perm H) (hf : ∀ x, f (f x) = x) (hf' : ∀ x, f x ≠ x)
    (hg : ∀ x, g (g x) = x) (d : H) : H :=
  if hd : g d = d then (existsUnique_other_fixed hf hf' hg hd).choose else d

variable (hf : ∀ x, f (f x) = x) (hf' : ∀ x, f x ≠ x) (hg : ∀ x, g (g x) = x)

/-- The defining properties of the other end. -/
theorem chainEnd_spec (hd : g d = d) : chainEnd f g hf hf' hg d ≠ d ∧
    g (chainEnd f g hf hf' hg d) = chainEnd f g hf hf' hg d ∧
    circleSetoid f g d (chainEnd f g hf hf' hg d) := by
  rw [chainEnd, dif_pos hd]
  exact (existsUnique_other_fixed hf hf' hg hd).choose_spec.1

/-- An end differs from the other one. -/
theorem chainEnd_ne (hd : g d = d) : chainEnd f g hf hf' hg d ≠ d :=
  (chainEnd_spec hf hf' hg hd).1

/-- The other end is an end. -/
theorem apply_chainEnd (hd : g d = d) :
    g (chainEnd f g hf hf' hg d) = chainEnd f g hf hf' hg d :=
  (chainEnd_spec hf hf' hg hd).2.1

/-- The two ends are of one chain. -/
theorem circleSetoid_chainEnd (hd : g d = d) :
    circleSetoid f g d (chainEnd f g hf hf' hg d) :=
  (chainEnd_spec hf hf' hg hd).2.2

/-- **A chain has no third end.** -/
theorem eq_or_eq_chainEnd (hd : g d = d) {e : H} (he : g e = e) (h : circleSetoid f g d e) :
    e = d ∨ e = chainEnd f g hf hf' hg d :=
  or_iff_not_imp_left.2 fun hne =>
    (existsUnique_other_fixed hf hf' hg hd).unique ⟨hne, he, h⟩ (chainEnd_spec hf hf' hg hd)

/-- Points that are no ends are kept. -/
theorem chainEnd_of_ne (hd : g d ≠ d) : chainEnd f g hf hf' hg d = d :=
  dif_neg hd

/-- Going to the other end twice returns. -/
theorem chainEnd_chainEnd (d : H) :
    chainEnd f g hf hf' hg (chainEnd f g hf hf' hg d) = d := by
  by_cases hd : g d = d
  · obtain ⟨h1, h2, h3⟩ := chainEnd_spec hf hf' hg hd
    exact ((existsUnique_other_fixed hf hf' hg h2).unique ⟨h1.symm, hd, Setoid.symm' _ h3⟩
      (chainEnd_spec hf hf' hg h2)).symm
  · rw [chainEnd_of_ne hf hf' hg hd, chainEnd_of_ne hf hf' hg hd]

/-- **Walking a chain**: what holds at an end and is kept by the steps that stay inside the chain
holds at the point that `f` sends to the other end. -/
theorem exists_apply_eq_chainEnd (hd : g d = d) {P : H → Prop} (h0 : P d)
    (hstep : ∀ x, P x → g (f x) ≠ f x → P (g (f x))) :
    ∃ x, P x ∧ f x = chainEnd f g hf hf' hg d := by
  classical
  obtain ⟨he', hge, hcl⟩ := chainEnd_spec hf hf' hg hd
  have hwalk := apply_walk_of_fixed hg hf hd
  have hinv : g * f = (f * g)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (Equiv.ext fun x => by simp [hf, hg])).symm
  obtain ⟨k, hk⟩ : ∃ k : ℤ, chainEnd f g hf hf' hg d = ((g * f) ^ k) d := by
    suffices ∀ x y, circleSetoid f g x y →
        ((∃ k : ℤ, x = ((f * g) ^ k) d) ↔ ∃ k : ℤ, y = ((f * g) ^ k) d) by
      obtain ⟨k, hk⟩ := (this _ _ hcl).1 ⟨0, by simp⟩
      exact ⟨-k, by rw [hk, hinv, inv_zpow', neg_neg]⟩
    intro x y hxy
    induction hxy with
    | rel u v e =>
      rcases e with rfl | rfl
      · exact ⟨fun ⟨k, hk⟩ => ⟨1 - k, by rw [hk, (hwalk k).2]⟩,
          fun ⟨k, hk⟩ => ⟨1 - k, by rw [← hf u, hk, (hwalk k).2]⟩⟩
      · exact ⟨fun ⟨k, hk⟩ => ⟨-k, by rw [hk, (hwalk k).1]⟩,
          fun ⟨k, hk⟩ => ⟨-k, by rw [← hg u, hk, (hwalk k).1]⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hfix : ∀ i : ℕ, ((g * f) ^ (i + 1)) d = g (f (((g * f) ^ i) d)) := fun i => by
    rw [pow_succ']; rfl
  have hex : ∃ j : ℕ, g (f (((g * f) ^ j) d)) = f (((g * f) ^ j) d) := by
    obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (g * f))
    refine ⟨m - 1, ?_⟩
    have h1 : g (f (((g * f) ^ (m - 1)) d)) = d := by
      rw [← hfix, Nat.sub_add_cancel (by omega), hpow, Perm.one_apply]
    rw [h1]
    exact (g.injective (h1.trans hd.symm)).symm
  have hP : ∀ i ≤ Nat.find hex, P (((g * f) ^ i) d) := by
    intro i
    induction i with
    | zero => intro; simpa using h0
    | succ i ih =>
      intro hi
      rw [hfix]
      exact hstep _ (ih (by omega)) (Nat.find_min hex (by omega))
  refine ⟨_, hP _ le_rfl, ?_⟩
  set j := Nat.find hex with hj
  have hspec : g (f (((g * f) ^ j) d)) = f (((g * f) ^ j) d) := Nat.find_spec hex
  have hclass : circleSetoid f g d (f (((g * f) ^ j) d)) := by
    suffices ∀ i : ℕ, circleSetoid f g d (((g * f) ^ i) d) from
      Setoid.trans' _ (this j) (Relation.EqvGen.rel _ _ (Or.inl rfl))
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hfix]
      exact Setoid.trans' _ ih <| Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.rel _ _ (Or.inr rfl))
  refine (eq_or_eq_chainEnd hf hf' hg hd hspec hclass).resolve_left fun e => ?_
  have hper : ((g * f) ^ ((j + 1 : ℕ) : ℤ)) d = d := by
    rw [zpow_natCast, hfix, hspec, e]
  have hk' : ((g * f) ^ (k % ((j + 1 : ℕ) : ℤ))) d = chainEnd f g hf hf' hg d := by
    have hall : ∀ q : ℤ, ((g * f) ^ (((j + 1 : ℕ) : ℤ) * q)) d = d := fun q => by
      rw [zpow_mul]
      exact Perm.zpow_apply_eq_self_of_apply_eq_self hper q
    rw [hk]
    conv_rhs => rw [← Int.emod_add_ediv_mul k ((j + 1 : ℕ) : ℤ), zpow_add, Perm.mul_apply,
      mul_comm _ ((j + 1 : ℕ) : ℤ), hall]
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le
    (Int.emod_nonneg k (show ((j + 1 : ℕ) : ℤ) ≠ 0 by omega))
  have hlt : i < j + 1 := by
    have := Int.emod_lt_of_pos k (show (0 : ℤ) < ((j + 1 : ℕ) : ℤ) by omega)
    omega
  rw [hi, zpow_natCast] at hk'
  rcases i with _ | i
  · exact he' (by simpa using hk'.symm)
  · have h1 : g (f (((g * f) ^ i) d)) = chainEnd f g hf hf' hg d := by rw [← hfix, hk']
    refine Nat.find_min hex (show i < j by omega) ?_
    rw [h1]
    exact (g.injective (h1.trans hge.symm)).symm

end NormalSurfaces.Knottedness
