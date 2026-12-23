import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineWeylGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterExpansion

/-!
# Weights inside the walls of the affine Weyl group

A weight lies inside the walls at `l` when each of its images under the Weyl group has the absolute
values of its coordinates below the multiples `l'_i` of the translations. An orbit of the affine
Weyl group has at most one strictly dominant such weight: a translation moving one of them to the
other has coordinates `0` or `± l'_i` in all its images, and the only such translation is zero,
since a simple reflection would make the coefficients of a non-zero one smaller.

## Main statements

* `Canon.CartanDatum.IsFiniteType.eq_zero_of_abs_weylGroup_le`
* `Canon.CartanDatum.IsFiniteType.eq_of_mem_affineWeylGroup_of_abs_lt`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {l : ℕ}

/-- A translation is a combination of simple roots with coefficients divisible by the `l'_i`, and
its coordinates are divisible by them. -/
lemma exists_rootHom_eq_of_mem_affineTranslations {t : I → ℤ} (ht : t ∈ D.affineTranslations l) :
    (∃ u : I →₀ ℤ, t = D.weightLattice.rootHom u ∧
      ∀ i, (D.translationMultiple l i : ℤ) ∣ u i) ∧
      ∀ i, (D.translationMultiple l i : ℤ) ∣ t i := by
  induction ht using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨⟨single j (D.translationMultiple l j : ℤ), by rw [RootDatum.rootHom_single],
      fun i => ?_⟩, fun i => ?_⟩
    · classical
      rw [single_apply]
      split_ifs with h
      · rw [h]
      · exact dvd_zero _
    · simp only
      rw [Pi.smul_apply, show D.weightLattice.root j i = D.a i j from rfl, smul_eq_mul]
      refine D.translationMultiple_dvd ?_
      rw [mul_assoc, mul_comm (D.a i j), D.div_symmetriserGcd_symmetrizable i j, ← mul_assoc]
      exact (D.dvd_translationMultiple_mul j).mul_right _
  | zero => exact ⟨⟨0, by simp, fun i => dvd_zero _⟩, fun i => dvd_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨u, rfl, hu⟩, hx'⟩ := hx
    obtain ⟨⟨v, rfl, hv⟩, hy'⟩ := hy
    exact ⟨⟨u + v, by rw [map_add], fun i => dvd_add (hu i) (hv i)⟩,
      fun i => dvd_add (hx' i) (hy' i)⟩
  | neg x _ hx =>
    obtain ⟨⟨u, rfl, hu⟩, hx'⟩ := hx
    exact ⟨⟨-u, by rw [map_neg], fun i => (hu i).neg_right⟩, fun i => (hx' i).neg_right⟩

/-- A multiple of a positive number that is less than twice it in absolute value is at most it. -/
lemma abs_le_of_dvd_of_abs_lt_two_mul {n a : ℤ} (hd : n ∣ a) (h : |a| < 2 * n) : |a| ≤ n := by
  obtain ⟨q, rfl⟩ := hd
  have hn : 0 < n := by nlinarith [abs_nonneg (n * q)]
  rw [abs_mul, abs_of_pos hn] at h ⊢
  have hq : |q| < 2 := lt_of_mul_lt_mul_left (by linarith) hn.le
  exact mul_le_of_le_one_right hn.le (by omega)

/-- A translation whose images under the Weyl group have all coordinates at most `l'_i` in
absolute value is zero. -/
theorem IsFiniteType.eq_zero_of_abs_weylGroup_le (h : D.IsFiniteType) {t : I → ℤ}
    (ht : t ∈ D.affineTranslations l)
    (hb : ∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w t i| ≤ D.translationMultiple l i) : t = 0 := by
  obtain ⟨⟨u, rfl, hu⟩, -⟩ := exists_rootHom_eq_of_mem_affineTranslations ht
  suffices u = 0 by rw [this, map_zero]
  induction hN : ∑ i, (u i).natAbs using Nat.strong_induction_on generalizing u with
  | _ N ih =>
  by_contra hne
  have hpos := h.2 u hne
  rw [← D.weightPairing_rootHom, weightPairing, linearCombination_apply,
    sum_fintype _ _ (fun i => by simp)] at hpos
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℤ)) (by simpa using hpos)
  set t := D.weightLattice.rootHom u
  set n : ℤ := (D.translationMultiple l i : ℤ)
  have hd : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
  have hut : 0 < u i * t i := by
    by_contra hle
    nlinarith
  have hti : |t i| ≤ n := by simpa using hb 1 (one_mem _) i
  have hn : n ≤ |t i| :=
    Int.le_of_dvd (abs_pos.2 fun e => by simp [e] at hut)
      ((dvd_abs _ _).2 ((exists_rootHom_eq_of_mem_affineTranslations ht).2 i))
  have hnu : n ≤ |u i| :=
    Int.le_of_dvd (abs_pos.2 fun e => by simp [e] at hut) ((dvd_abs _ _).2 (hu i))
  have hs : D.weightLattice.rootHom (u - single i (t i)) = D.weightLattice.reflection i t := by
    rw [map_sub, RootDatum.rootHom_single, RootDatum.reflection_apply]
    rfl
  have hmem : D.weightLattice.reflection i ∈ D.weightLattice.weylGroup :=
    Subgroup.subset_closure ⟨i, rfl⟩
  have hu' : ∀ j, (D.translationMultiple l j : ℤ) ∣ (u - single i (t i) : I →₀ ℤ) j := by
    classical
    intro j
    rw [Finsupp.sub_apply, single_apply]
    refine dvd_sub (hu j) ?_
    split_ifs with e
    · exact e ▸ (exists_rootHom_eq_of_mem_affineTranslations ht).2 i
    · exact dvd_zero _
  have hlt : ∑ j, ((u - single i (t i) : I →₀ ℤ) j).natAbs < N := by
    classical
    rw [← hN]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [Finsupp.sub_apply, single_eq_same]
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul hut.ne') with hu0 | hu0
        · have := neg_of_mul_pos_right hut hu0.le
          rw [abs_of_neg hu0] at hnu; rw [abs_of_neg this] at hn hti; omega
        · have := pos_of_mul_pos_right hut hu0.le
          rw [abs_of_pos hu0] at hnu; rw [abs_of_pos this] at hn hti; omega
      · rw [Finsupp.sub_apply, single_eq_of_ne hj, sub_zero]
    · rw [Finsupp.sub_apply, single_eq_same]
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hut.ne') with hu0 | hu0
      · have := neg_of_mul_pos_right hut hu0.le
        rw [abs_of_neg hu0] at hnu; rw [abs_of_neg this] at hn hti; omega
      · have := pos_of_mul_pos_right hut hu0.le
        rw [abs_of_pos hu0] at hnu; rw [abs_of_pos this] at hn hti; omega
  have ht' : D.weightLattice.rootHom (u - single i (t i)) ∈ D.affineTranslations l :=
    hs ▸ D.map_mem_affineTranslations hmem ht
  have h0 := ih _ hlt _ hu' ht' (fun w hw j => by
    rw [hs, ← LinearEquiv.mul_apply]; exact hb _ (mul_mem hw hmem) j) rfl
  rw [h0, map_zero] at hs
  exact hne (h.eq_zero_of_rootHom_eq_zero
    ((D.weightLattice.reflection i).map_eq_zero_iff.1 hs.symm))

/-- Only the identity of the affine Weyl group moves a strictly dominant weight inside the walls
to one of them. -/
theorem IsFiniteType.eq_one_of_mem_affineWeylGroup_of_abs_lt (h : D.IsFiniteType) {x y : I → ℤ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxb : ∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w x i| < D.translationMultiple l i)
    (hyb : ∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w y i| < D.translationMultiple l i)
    {a : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (ha : a ∈ D.affineWeylGroup l) (e : a x = y) : a = 1 := by
  obtain ⟨hv, ht⟩ := D.mem_affineWeylGroup_iff.1 ha
  have happ : ∀ z, a z = a.linear z + a 0 := fun z => by simpa using a.map_vadd 0 z
  have h0 : a 0 = 0 := by
    refine h.eq_zero_of_abs_weylGroup_le ht fun w hw i =>
      abs_le_of_dvd_of_abs_lt_two_mul
        ((exists_rootHom_eq_of_mem_affineTranslations (D.map_mem_affineTranslations hw ht)).2 i) ?_
    have e' : w (a 0) = w y - (w * a.linear) x := by
      rw [LinearEquiv.mul_apply, ← map_sub, ← e, happ x, add_sub_cancel_left]
    rw [e', Pi.sub_apply, two_mul]
    exact (abs_sub _ _).trans_lt (add_lt_add (hyb w hw i) (hxb _ (mul_mem hw hv) i))
  rw [happ, h0, add_zero] at e
  refine AffineEquiv.ext fun z => ?_
  rw [happ, h0, add_zero, h.eq_one_of_apply_pos hv hx (e ▸ hy)]
  rfl

/-- An orbit of the affine Weyl group has at most one strictly dominant weight inside the
walls. -/
theorem IsFiniteType.eq_of_mem_affineWeylGroup_of_abs_lt (h : D.IsFiniteType) {x y : I → ℤ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxb : ∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w x i| < D.translationMultiple l i)
    (hyb : ∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w y i| < D.translationMultiple l i)
    {a : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (ha : a ∈ D.affineWeylGroup l) (e : a x = y) : x = y := by
  rw [h.eq_one_of_mem_affineWeylGroup_of_abs_lt hx hy hxb hyb ha e] at e
  exact e

end Canon.CartanDatum

end
