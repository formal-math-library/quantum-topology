/-
The parameters of the irreducible representations of the Dehn fillings of the figure-eight knot.
-/
import Canon.Lemmas.Skein.DehnFillingCount.FigureEight.RootCount

/-!
# The parameters of the irreducible representations

A parameter of the `p / q` filling of the figure-eight knot is a pair `(m, t)` of complex numbers
with `m ≠ 0`, `m ^ 2 ≠ 1`, Riley's relation and `m ^ p * l ^ q = 1`, where `l` is the eigenvalue of
the longitude.

The main results are `Skein.FigureEightFilling.linearDet_ne_zero`, which says that the two equations
meet transversally at every parameter, and `Skein.FigureEightFilling.ncard_parameters_add`: there
are `2 max |p| (4 |q|) - 2 [p odd]` parameters.
-/

open Polynomial

namespace Skein

namespace FigureEightFilling

/-- The parameters `(m, t)` of the irreducible representations of the `p / q` filling. -/
def parameters (p q : ℤ) : Set (ℂ × ℂ) :=
  {x | x.1 ≠ 0 ∧ x.1 ^ 2 ≠ 1 ∧ rileyRel x.1 x.1⁻¹ x.2 = 0 ∧
    x.1 ^ p * longitudeEntry x.1 x.1⁻¹ x.2 ^ q = 1}

variable {p q : ℤ}

/-- A parameter comes from a root of `fillingPoly ℂ p q`. -/
theorem exists_isRoot_of_rileyRel (hpq : IsCoprime p q) {m n t : ℂ} (hmn : m * n = 1)
    (hφ : rileyRel m n t = 0) (hs : m ^ p * longitudeEntry m n t ^ q = 1) :
    ∃ z : ℂ, (fillingPoly ℂ p q).IsRoot z ∧ z ^ (-q) = m ∧ z ^ q = n ∧
      z ^ p = longitudeEntry m n t := by
  have hm : m ≠ 0 := left_ne_zero_of_mul_eq_one hmn
  have hll := longitudeEntry_mul_swap_eq_one hmn hφ
  obtain ⟨z, hz, hzq, hzp⟩ := exists_zpow_eq hpq hm (left_ne_zero_of_mul_eq_one hll) hs
  have hn : z ^ q = n := by
    rw [← neg_neg q, zpow_neg, hzq]
    exact inv_eq_of_mul_eq_one_right hmn
  refine ⟨z, ?_, hzq, hn, hzp⟩
  have hl' : z ^ (-p) = longitudeEntry n m t := by
    rw [zpow_neg, hzp]
    exact inv_eq_of_mul_eq_one_right hll
  rw [IsRoot, eval_fillingPoly hz, hzq, hn, hzp, hl']
  refine mul_eq_zero_of_right _ ?_
  linear_combination longitudeEntry_add_swap m n t hmn + (2 * (m * n) + 2) * hmn

/-- The meridian eigenvalue of a parameter is an algebraic integer, and so is its inverse. -/
theorem isIntegral_sq_add_sq (hpq : IsCoprime p q) (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|)
    {m n t : ℂ} (hmn : m * n = 1) (hφ : rileyRel m n t = 0)
    (hs : m ^ p * longitudeEntry m n t ^ q = 1) : IsIntegral ℤ (m ^ 2 + n ^ 2) := by
  obtain ⟨z, hz, hzq, hn, -⟩ := exists_isRoot_of_rileyRel hpq hmn hφ hs
  have hl' : n ^ p * longitudeEntry n m t ^ q = 1 := by
    have h : (m * n) ^ p * (longitudeEntry m n t * longitudeEntry n m t) ^ q = 1 := by
      rw [hmn, longitudeEntry_mul_swap_eq_one hmn hφ, one_zpow, one_zpow, one_mul]
    rw [mul_zpow, mul_zpow] at h
    linear_combination h - n ^ p * longitudeEntry n m t ^ q * hs
  obtain ⟨w, hw, hwq, hm, -⟩ :=
    exists_isRoot_of_rileyRel hpq (by rwa [mul_comm]) (by rwa [rileyRel_swap]) hl'
  have hi : IsIntegral ℤ z := isIntegral_of_isRoot hp h4 hz
  have hi' : IsIntegral ℤ w := isIntegral_of_isRoot hp h4 hw
  refine (IsIntegral.pow ?_ 2).add (IsIntegral.pow ?_ 2)
  · rcases Int.natAbs_eq q with h | h <;> generalize q.natAbs = k at h <;> subst h
    · simpa [← hm] using hi'.pow k
    · simpa [← hzq] using hi.pow k
  · rcases Int.natAbs_eq q with h | h <;> generalize q.natAbs = k at h <;> subst h
    · simpa [← hn] using hi.pow k
    · simpa [← hwq] using hi'.pow k

/-- At every parameter the linearised equations of Riley's relation and of the slope have only the
zero solution: their determinant does not vanish. -/
theorem linearDet_ne_zero (hpq : IsCoprime p q) (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|)
    {m n t : ℂ} (hmn : m * n = 1) (hm2 : m ^ 2 ≠ 1) (hφ : rileyRel m n t = 0)
    (hs : m ^ p * longitudeEntry m n t ^ q = 1) :
    ((p : ℂ) * longitudeEntry m n t +
        q * (-4 * n ^ 4 + 4 * n ^ 2 + 2 * m ^ 2 - 2 * (n ^ 2 + m ^ 2) * t)) *
        (2 * t - 3 + (m ^ 2 + n ^ 2)) +
      2 * q * (t - 1) * (m ^ 2 - n ^ 2) ^ 2 ≠ 0 := by
  intro h0
  have hid : (-4 * n ^ 4 + 4 * n ^ 2 + 2 * m ^ 2 - 2 * (n ^ 2 + m ^ 2) * t) *
      (2 * t - 3 + (m ^ 2 + n ^ 2)) + 2 * (t - 1) * (m ^ 2 - n ^ 2) ^ 2 +
        2 * (2 * (m ^ 2 + n ^ 2) - 1) * longitudeEntry m n t =
      -4 * (m ^ 2 + n ^ 2) * rileyRel m n t := by
    unfold longitudeEntry rileyRel
    grind
  rw [hφ, mul_zero] at hid
  have hK : longitudeEntry m n t * ((p : ℂ) * (2 * t - 3 + (m ^ 2 + n ^ 2)) -
      2 * q * (2 * (m ^ 2 + n ^ 2) - 1)) = 0 := by
    linear_combination h0 - q * hid
  have hl := left_ne_zero_of_mul_eq_one (longitudeEntry_mul_swap_eq_one hmn hφ)
  have hK' := (mul_eq_zero.1 hK).resolve_left hl
  rcases eq_or_ne q 0 with rfl | hq
  · have hp1 : p = 1 ∨ p = -1 := Int.isUnit_iff.1 (isCoprime_zero_right.1 hpq)
    rw [zpow_zero, mul_one] at hs
    rcases hp1 with rfl | rfl
    · rw [zpow_one] at hs
      exact hm2 (by rw [hs, one_pow])
    · rw [zpow_neg_one, inv_eq_one] at hs
      exact hm2 (by rw [hs, one_pow])
  · refine sq_mul_ne_of_isIntegral hpq hp hq h4 (isIntegral_sq_add_sq hpq hp h4 hmn hφ hs) ?_
    have hsq : (2 * t - 3 + (m ^ 2 + n ^ 2)) ^ 2 =
        (m ^ 2 + n ^ 2 - 3) * (m ^ 2 + n ^ 2 + 1) := by
      unfold rileyRel at hφ
      linear_combination 4 * hφ
    linear_combination ((p : ℂ) * (2 * t - 3 + (m ^ 2 + n ^ 2)) +
      2 * q * (2 * (m ^ 2 + n ^ 2) - 1)) * hK' - (p : ℂ) ^ 2 * hsq

/-- The parameters over a root `z` of `fillingPoly ℂ p q` with `z ≠ -1`. -/
theorem ncard_fibre (hpq : IsCoprime p q) (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|) {z : ℂ}
    (hz : (fillingPoly ℂ p q).IsRoot z) (hne : z ≠ -1) :
    {x ∈ parameters p q | x.1 = z ^ (-q) ∧ longitudeEntry x.1 x.1⁻¹ x.2 = z ^ p}.Finite ∧
    {x ∈ parameters p q | x.1 = z ^ (-q) ∧ longitudeEntry x.1 x.1⁻¹ x.2 = z ^ p}.ncard =
      (fillingPoly ℂ p q).rootMultiplicity z := by
  have hz0 := ne_zero_of_isRoot hp h4 hz
  have hm0 : z ^ (-q) ≠ 0 := zpow_ne_zero _ hz0
  have hinv : (z ^ (-q))⁻¹ = z ^ q := by rw [← zpow_neg, neg_neg]
  have hmn : z ^ (-q) * z ^ q = 1 := by rw [← zpow_add₀ hz0, neg_add_cancel, zpow_zero]
  have hm2 : (z ^ (-q)) ^ 2 ≠ 1 := by
    intro h
    refine hne (eq_neg_one_of_sq_eq_one hpq hp h4 hz ?_).1
    linear_combination -(z ^ q) ^ 2 * h + (z ^ (-q) * z ^ q + 1) * hmn
  have hslope : (z ^ (-q)) ^ p * (z ^ p) ^ q = 1 := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ hz0, show -q * p + p * q = 0 by ring, zpow_zero]
  have hmem : ∀ t : ℂ, rileyRel (z ^ (-q)) (z ^ q) t = 0 →
      longitudeEntry (z ^ (-q)) (z ^ q) t = z ^ p → (z ^ (-q), t) ∈ parameters p q := by
    intro t hφ hl
    refine ⟨hm0, hm2, ?_, ?_⟩
    · rw [hinv]
      exact hφ
    · simp only [hinv, hl]
      exact hslope
  rw [rootMultiplicity_fillingPoly hpq hp h4 hz]
  split_ifs with hn
  · obtain ⟨hm, hl, -⟩ := zpow_eq_of_pow_four_eq_one hp h4 hz hn
    have hn2 : (z ^ q) ^ 2 = -1 := by
      rcases sq_eq_one_iff.1 (show ((z ^ q) ^ 2) ^ 2 = 1 by linear_combination hn) with h | h
      · exact absurd (eq_neg_one_of_sq_eq_one hpq hp h4 hz h).1 hne
      · exact h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ℂ) two_pos
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    have hφ : ∀ t : ℂ, rileyRel (z ^ (-q)) (z ^ q) t =
        (t - (5 + s) / 2) * (t - (5 - s) / 2) := fun t => by
      unfold rileyRel
      rw [hm, hn2]
      linear_combination hs / 4
    have hlt : ∀ t : ℂ, longitudeEntry (z ^ (-q)) (z ^ q) t = z ^ p := fun t => by
      unfold longitudeEntry
      rw [hl, hm, hn2, show (z ^ q) ^ 4 = ((z ^ q) ^ 2) ^ 2 by ring, hn2]
      ring
    have hS : {x ∈ parameters p q | x.1 = z ^ (-q) ∧ longitudeEntry x.1 x.1⁻¹ x.2 = z ^ p} =
        {(z ^ (-q), (5 + s) / 2), (z ^ (-q), (5 - s) / 2)} := by
      ext ⟨m, t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, -, h, -⟩, rfl, -⟩
        simp only [hinv, hφ, mul_eq_zero, sub_eq_zero] at h
        exact h.imp (fun h => ⟨rfl, h⟩) (fun h => ⟨rfl, h⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨hmem _ (by rw [hφ]; ring) (hlt _), rfl, by rw [hinv, hlt]⟩
    rw [hS]
    refine ⟨Set.toFinite _, Set.ncard_pair fun h => hs0 ?_⟩
    linear_combination (Prod.mk.inj h).2
  · have hβ : (z ^ q) ^ 2 - (z ^ (-q)) ^ 2 ≠ 0 := fun h => hn <| by
      linear_combination (z ^ q) ^ 2 * h + (z ^ (-q) * z ^ q + 1) * hmn
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℂ, longitudeEntry (z ^ (-q)) (z ^ q) t₀ = z ^ p := by
      refine ⟨(z ^ p - ((z ^ q) ^ 4 - 2 * (z ^ q) ^ 2 - 1 + (z ^ (-q)) ^ 2)) /
        ((z ^ q) ^ 2 - (z ^ (-q)) ^ 2), ?_⟩
      unfold longitudeEntry
      rw [mul_div_cancel₀ _ hβ]
      ring
    have hφ : rileyRel (z ^ (-q)) (z ^ q) t₀ = 0 := by
      have h1 := longitudeEntry_mul_swap _ _ t₀ hmn
      have h2 := longitudeEntry_add_swap _ _ t₀ hmn
      rw [← add_inv_eq_of_isRoot hp h4 hz, ht₀] at h2
      rw [add_left_cancel h2, ht₀, ← zpow_add₀ hz0, add_neg_cancel, zpow_zero] at h1
      have h3 : ((z ^ q) ^ 2 - (z ^ (-q)) ^ 2) ^ 2 * rileyRel (z ^ (-q)) (z ^ q) t₀ = 0 := by
        linear_combination h1
      exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hβ)
    have hS : {x ∈ parameters p q | x.1 = z ^ (-q) ∧ longitudeEntry x.1 x.1⁻¹ x.2 = z ^ p} =
        {(z ^ (-q), t₀)} := by
      ext ⟨m, t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨-, rfl, h⟩
        rw [hinv, ← ht₀] at h
        unfold longitudeEntry at h
        exact ⟨rfl, mul_left_cancel₀ hβ (add_left_cancel h)⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hmem _ hφ ht₀, rfl, by rw [hinv, ht₀]⟩
    rw [hS]
    exact ⟨Set.toFinite _, Set.ncard_singleton _⟩

/-- Every parameter lies over a root of `fillingPoly ℂ p q` different from `-1`. -/
theorem exists_root_of_mem_parameters (hpq : IsCoprime p q) {x : ℂ × ℂ}
    (hx : x ∈ parameters p q) :
    ∃ z : ℂ, ((fillingPoly ℂ p q).IsRoot z ∧ z ≠ -1) ∧
      x.1 = z ^ (-q) ∧ longitudeEntry x.1 x.1⁻¹ x.2 = z ^ p := by
  obtain ⟨hm, hm2, hφ, hs⟩ := hx
  obtain ⟨z, hz, hzq, -, hzp⟩ := exists_isRoot_of_rileyRel hpq (mul_inv_cancel₀ hm) hφ hs
  refine ⟨z, ⟨hz, ?_⟩, hzq.symm, hzp.symm⟩
  rintro rfl
  refine hm2 ?_
  rw [← hzq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  norm_num

/-- The parameters are finite, and together with twice the parity of `p` there are
`2 max |p| (4 |q|)` of them. -/
theorem ncard_parameters_add (hpq : IsCoprime p q) (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|) :
    (parameters p q).Finite ∧
      (parameters p q).ncard + (if Odd p then 2 else 0) = 2 * halfDegree p q := by
  classical
  have hF := fillingPoly_ne_zero (q := q) hp h4
  set Z : Finset ℂ := (fillingPoly ℂ p q).roots.toFinset.erase (-1) with hZ
  have hmemZ : ∀ z, z ∈ Z ↔ (fillingPoly ℂ p q).IsRoot z ∧ z ≠ -1 := fun z => by
    rw [hZ, Finset.mem_erase, Multiset.mem_toFinset, mem_roots hF, and_comm]
  have hfin : (parameters p q).Finite := by
    refine (Z.finite_toSet.biUnion fun z hz =>
      (ncard_fibre hpq hp h4 ((hmemZ z).1 hz).1 ((hmemZ z).1 hz).2).1).subset fun x hx => ?_
    obtain ⟨z, hz, h1, h2⟩ := exists_root_of_mem_parameters hpq hx
    exact Set.mem_biUnion ((hmemZ z).2 hz) ⟨hx, h1, h2⟩
  refine ⟨hfin, ?_⟩
  choose! g hg using fun x (hx : x ∈ parameters p q) => exists_root_of_mem_parameters hpq hx
  have hsum : (parameters p q).ncard =
      ∑ z ∈ Z, (fillingPoly ℂ p q).roots.count z := by
    rw [Set.ncard_eq_toFinset_card _ hfin,
      Finset.card_eq_sum_card_fiberwise (f := g) (t := Z) fun x hx =>
        (hmemZ _).2 (hg x (hfin.mem_toFinset.1 hx)).1]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := (hmemZ z).1 hz
    rw [count_roots, ← (ncard_fibre hpq hp h4 hz1 hz2).2, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun x => ?_)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    refine and_congr_right fun hx => ⟨fun h => h ▸ (hg x hx).2, fun h => ?_⟩
    exact eq_of_zpow_eq hpq (ne_zero_of_isRoot hp h4 (hg x hx).1.1)
      (ne_zero_of_isRoot hp h4 hz1) ((hg x hx).2.1.symm.trans h.1)
      ((hg x hx).2.2.symm.trans h.2)
  have hall : ∑ z ∈ Z, (fillingPoly ℂ p q).roots.count z +
      (fillingPoly ℂ p q).roots.count (-1) = 2 * halfDegree p q := by
    rw [← natDegree_fillingPoly hp h4,
      ← IsAlgClosed.card_roots_eq_natDegree (p := fillingPoly ℂ p q),
      ← Multiset.toFinset_sum_count_eq, hZ]
    by_cases h : (-1 : ℂ) ∈ (fillingPoly ℂ p q).roots.toFinset
    · exact Finset.sum_erase_add _ _ h
    · rw [Finset.erase_eq_of_notMem h,
        Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.2 h), add_zero]
  rw [hsum, ← hall, count_roots]
  refine congrArg (∑ z ∈ Z, (fillingPoly ℂ p q).roots.count z + ·) ?_
  by_cases hodd : Odd p
  · rw [if_pos hodd, rootMultiplicity_fillingPoly hpq hp h4 (isRoot_neg_one hodd q), if_pos]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  · rw [if_neg hodd]
    refine (rootMultiplicity_eq_zero fun h => hodd ?_).symm
    refine (eq_neg_one_of_sq_eq_one hpq hp h4 h ?_).2
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num

end FigureEightFilling

end Skein
