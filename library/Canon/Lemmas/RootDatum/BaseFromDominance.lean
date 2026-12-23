/-
A based root datum is determined by its dominant cone and its positive semigroup.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Simple roots and coroots from dominance

On a lattice `X` let two finite independent families of simple roots be given, each with simple
coroots of Cartan type. If they span the same positive semigroup and cut out the same dominant
cone, then up to re-indexing they are the same. This is Zhu's Lemma 5.3.19, left there as an
exercise; the proof does not use the Weyl group.

## Main results

* `RootDatum.exists_pos_orthogonal`: dual vectors to independent integral functionals.
* `RootDatum.mem_range_of_closure_eq`: simple roots from the positive semigroup.
* `RootDatum.coroot_eq_of_dominant_iff`: simple coroots from the dominant cone.
* `RootDatum.exists_equiv_of_closure_eq_of_dominant_iff`: both at once.
-/

noncomputable section

namespace RootDatum

variable {X : Type*} [AddCommGroup X]

/-- For independent integral functionals some vector is positive on one of them and zero on the
others. -/
theorem exists_pos_orthogonal {I : Type*} [Fintype I] (c : I → Module.Dual ℤ X)
    (hc : LinearIndependent ℤ c) (i : I) :
    ∃ x, 0 < c i x ∧ ∀ j, j ≠ i → c j x = 0 := by
  classical
  let val : X → I → ℚ := fun x j => (c j x : ℚ)
  have htop : Submodule.span ℚ (Set.range val) = ⊤ := by
    by_contra hne
    obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne)
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hv
    let q : I → ℚ := fun j => f (Pi.single j 1)
    have hfq : ∀ w, f w = ∑ j, w j * q j := fun w => by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    let N : ℕ := ∏ j, (q j).den
    let z : I → ℤ := fun j => (q j).num * ∏ l ∈ Finset.univ.erase j, ((q l).den : ℤ)
    have hz : ∀ j, (z j : ℚ) = (N : ℚ) * q j := fun j => by
      have hN : (N : ℚ) = (q j).den * ∏ l ∈ Finset.univ.erase j, ((q l).den : ℚ) := by
        simp only [N, Nat.cast_prod]
        exact (Finset.mul_prod_erase Finset.univ (fun l => ((q l).den : ℚ))
          (Finset.mem_univ j)).symm
      rw [hN, mul_comm ((q j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
      simp [z, mul_comm]
    have hrel : ∑ j, z j • c j = 0 := LinearMap.ext fun x => by
      have hx : f (val x) = 0 := hle (Submodule.subset_span ⟨x, rfl⟩)
      apply Int.cast_injective (α := ℚ)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Int.cast_sum,
        Int.cast_mul, hz, LinearMap.zero_apply, Int.cast_zero]
      rw [hfq] at hx
      rw [← mul_zero (N : ℚ), ← hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hq : ∀ j, q j = 0 := fun j => by
      have h := hz j
      rw [Fintype.linearIndependent_iff.1 hc z hrel j, Int.cast_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left
        (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l _ => (q l).den_ne_zero))
    exact hf (by simp [hfq, hq])
  have hmem : (Pi.single i 1 : I → ℚ) ∈ Submodule.span ℚ (Set.range val) :=
    htop ▸ Submodule.mem_top
  obtain ⟨d, hd, x, hx⟩ : ∃ d : ℤ, 0 < d ∧ ∃ x, ∀ j,
      (c j x : ℚ) = (d : ℚ) * (Pi.single i 1 : I → ℚ) j := by
    generalize (Pi.single i 1 : I → ℚ) = v at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      exact ⟨1, one_pos, x, fun j => by simp [val]⟩
    | zero => exact ⟨1, one_pos, 0, fun j => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨d, hd, x, hx⟩ := hu
      obtain ⟨e, he, y, hy⟩ := hv
      refine ⟨d * e, mul_pos hd he, e • x + d • y, fun j => ?_⟩
      simp only [map_add, map_smul, smul_eq_mul, Int.cast_add, Int.cast_mul, hx, hy, Pi.add_apply]
      ring
    | smul r v _ hv =>
      obtain ⟨d, hd, x, hx⟩ := hv
      refine ⟨d * r.den, mul_pos hd (by exact_mod_cast r.pos), r.num • x, fun j => ?_⟩
      simp only [map_smul, smul_eq_mul, Int.cast_mul, Int.cast_natCast, hx, Pi.smul_apply]
      rw [← Rat.mul_den_eq_num]
      ring
  refine ⟨x, ?_, fun j hj => ?_⟩
  · have h := hx i
    rw [Pi.single_eq_same, mul_one] at h
    rw [Int.cast_injective h]
    exact hd
  · have h := hx j
    rw [Pi.single_eq_of_ne hj, mul_zero, ← Int.cast_zero] at h
    exact Int.cast_injective h

variable {I I' : Type*} [Fintype I] [Fintype I'] {α : I → X} {α' : I' → X}

/-- An element of the semigroup of a finite family is a natural combination of it. -/
theorem exists_nat_combination {J : Type*} [Fintype J] {β : J → X} {x : X}
    (hx : x ∈ AddSubmonoid.closure (Set.range β)) : ∃ n : J → ℕ, x = ∑ j, (n j : ℤ) • β j := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨Pi.single j 1, by simp [Pi.single_apply, Finset.sum_ite_eq']⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨n, rfl⟩ := hy
    obtain ⟨m, rfl⟩ := hz
    exact ⟨n + m, by simp [add_smul, Finset.sum_add_distrib]⟩

/-- Independent generators of a semigroup occur in every other independent generating family. -/
theorem mem_range_of_closure_eq (hα : LinearIndependent ℤ α)
    (h : AddSubmonoid.closure (Set.range α) = AddSubmonoid.closure (Set.range α')) (i : I) :
    α i ∈ Set.range α' := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_combination (h ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩ :
    α i ∈ AddSubmonoid.closure (Set.range α'))
  have hM : ∀ j, ∃ m : I → ℕ, α' j = ∑ l, (m l : ℤ) • α l := fun j =>
    exists_nat_combination (h.symm ▸ AddSubmonoid.subset_closure ⟨j, rfl⟩ :
      α' j ∈ AddSubmonoid.closure (Set.range α))
  choose m hm using hM
  have hcoef : ∀ l, ∑ j, n j * m j l = if l = i then 1 else 0 := fun l => by
    have hrel : ∑ l, ((∑ j, n j * m j l : ℕ) - (if l = i then 1 else 0 : ℕ) : ℤ) • α l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_smul, Nat.cast_mul,
        mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← hm, ← hn, sub_eq_zero]
      simp [apply_ite Nat.cast, ite_smul]
    exact_mod_cast sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hα _ hrel l)
  obtain ⟨j, hj⟩ : ∃ j, 0 < n j * m j i := by
    by_contra hall
    simp only [not_exists, not_lt, Nat.le_zero] at hall
    simpa [Finset.sum_eq_zero fun j _ => hall j] using hcoef i
  refine ⟨j, (hm j).trans ?_⟩
  have hn0 : n j ≠ 0 := fun h0 => by simp [h0] at hj
  have hle : n j * m j i ≤ 1 := by
    have := hcoef i
    rw [if_pos rfl] at this
    exact this ▸ Finset.single_le_sum (f := fun j => n j * m j i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have h1 : m j i = 1 := (Nat.eq_one_of_mul_eq_one_left (le_antisymm hle hj))
  rw [Finset.sum_eq_single i (fun l _ hl => ?_) (fun hi => absurd (Finset.mem_univ i) hi), h1]
  · simp
  · have h0 := hcoef l
    rw [if_neg hl, Finset.sum_eq_zero_iff] at h0
    simp [(mul_eq_zero.1 (h0 j (Finset.mem_univ j))).resolve_left hn0]

/-- With the same simple roots, the dominant cone determines the simple coroots. -/
theorem coroot_eq_of_dominant_iff (c c' : I → Module.Dual ℤ X)
    (hc : LinearIndependent ℤ c) (hc' : LinearIndependent ℤ c')
    (htwo : ∀ i, c i (α i) = 2) (htwo' : ∀ i, c' i (α i) = 2)
    (hneg : ∀ i j, i ≠ j → c i (α j) ≤ 0)
    (hdom : ∀ x, (∀ i, 0 ≤ c i x) ↔ ∀ i, 0 ≤ c' i x) : c = c' := by
  classical
  choose ω hω hω0 using exists_pos_orthogonal c hc
  choose ω' hω' hω0' using exists_pos_orthogonal c' hc'
  have key : ∀ (c c' : I → Module.Dual ℤ X) (ω : I → X), (∀ i, 0 < c i (ω i)) →
      (∀ i j, j ≠ i → c j (ω i) = 0) → (∀ x, (∀ i, 0 ≤ c i x) → ∀ i, 0 ≤ c' i x) →
      ∀ j, ∃ (d : ℤ) (a : I → ℤ), 0 < d ∧ (∀ i, 0 ≤ a i) ∧ d • c' j = ∑ i, a i • c i := by
    intro c c' ω hω hω0 hsub j
    refine ⟨∏ i, c i (ω i), fun i => (∏ l ∈ Finset.univ.erase i, c l (ω l)) * c' j (ω i),
      Finset.prod_pos fun i _ => hω i,
      fun i => mul_nonneg (Finset.prod_nonneg fun l _ => (hω l).le) (hsub _ (fun l => ?_) j),
      LinearMap.ext fun x => ?_⟩
    · by_cases hl : l = i
      · exact hl ▸ (hω i).le
      · rw [hω0 i l hl]
    set D := ∏ i, c i (ω i) with hD
    set y := D • x - ∑ i, ((∏ l ∈ Finset.univ.erase i, c l (ω l)) * c i x) • ω i with hy
    have hy0 : ∀ l, c l y = 0 := fun l => by
      rw [hy, map_sub, map_smul, map_sum, Finset.sum_eq_single l
        (fun i _ hi => by rw [map_smul, hω0 i l (Ne.symm hi), smul_zero])
        (fun h => absurd (Finset.mem_univ l) h), map_smul, smul_eq_mul, smul_eq_mul, hD,
        ← Finset.mul_prod_erase Finset.univ (fun i => c i (ω i)) (Finset.mem_univ l)]
      ring
    have h1 := hsub y (fun l => (hy0 l).ge) j
    have h2 := hsub (-y) (fun l => by rw [map_neg, hy0, neg_zero]) j
    rw [map_neg, neg_nonneg] at h2
    have h0 : c' j y = 0 := le_antisymm h2 h1
    rw [hy, map_sub, map_smul, map_sum, sub_eq_zero] at h0
    rw [LinearMap.smul_apply, h0, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  funext i
  obtain ⟨d', b, hd', hb, hci⟩ := key c' c ω' hω' hω0' (fun x h => (hdom x).2 h) i
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    simp only [hall, zero_smul, Finset.sum_const_zero] at hci
    have h := LinearMap.congr_fun hci (α i)
    rw [LinearMap.smul_apply, htwo, LinearMap.zero_apply, smul_eq_mul] at h
    omega
  obtain ⟨d, a, hd, ha, hcj⟩ := key c c' ω hω hω0 (fun x h => (hdom x).1 h) j
  have hzero : ∀ l, l ≠ i → a l = 0 := fun l hl => by
    have h1 := LinearMap.congr_fun hcj (ω l)
    have h2 := LinearMap.congr_fun hci (ω l)
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, hω0 l i (Ne.symm hl),
      mul_zero] at h1 h2
    have hcz : c' j (ω l) = 0 :=
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg (hb m)
        ((hdom (ω l)).1 (fun n => by
          by_cases hn : n = l
          · exact hn ▸ (hω l).le
          · rw [hω0 l n hn]) m)).1 h2.symm j (Finset.mem_univ j))).resolve_left hj
    rw [hcz, mul_zero, Finset.sum_eq_single l
      (fun m _ hm => by rw [hω0 l m hm, mul_zero])
      (fun h => absurd (Finset.mem_univ l) h)] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (hω l).ne'
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [hzero l hl, zero_smul])
    (fun h => absurd (Finset.mem_univ i) h)] at hcj
  have hval := LinearMap.congr_fun hcj (α j)
  rw [LinearMap.smul_apply, htwo', LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hval
  have hij : i = j := by
    by_contra hij
    nlinarith [hneg i j hij, ha i]
  subst hij
  rw [htwo] at hval
  have hai : a i = d := by omega
  rw [hai] at hcj
  exact (smul_right_injective (Module.Dual ℤ X) hd.ne' hcj).symm

/-- The positive semigroup and the dominant cone determine the simple roots and coroots. -/
theorem exists_equiv_of_closure_eq_of_dominant_iff {c : I → Module.Dual ℤ X}
    {c' : I' → Module.Dual ℤ X} (hα : LinearIndependent ℤ α) (hα' : LinearIndependent ℤ α')
    (hc : LinearIndependent ℤ c) (hc' : LinearIndependent ℤ c')
    (htwo : ∀ i, c i (α i) = 2) (htwo' : ∀ i, c' i (α' i) = 2)
    (hneg : ∀ i j, i ≠ j → c i (α j) ≤ 0)
    (h : AddSubmonoid.closure (Set.range α) = AddSubmonoid.closure (Set.range α'))
    (hdom : ∀ x, (∀ i, 0 ≤ c i x) ↔ ∀ i, 0 ≤ c' i x) :
    ∃ e : I ≃ I', (∀ i, α' (e i) = α i) ∧ ∀ i, c' (e i) = c i := by
  classical
  choose f hf using fun i => mem_range_of_closure_eq hα h i
  choose g hg using fun j => mem_range_of_closure_eq hα' h.symm j
  let e : I ≃ I' :=
    ⟨f, g, fun i => hα.injective (by rw [hg, hf]), fun j => hα'.injective (by rw [hf, hg])⟩
  refine ⟨e, hf, fun i => ?_⟩
  have := coroot_eq_of_dominant_iff (α := α) c (c' ∘ e) hc (hc'.comp e e.injective) htwo
    (fun i => by rw [Function.comp_apply, ← hf i]; exact htwo' (e i)) hneg
    (fun x => (hdom x).trans ⟨fun hh i => hh (e i), fun hh j => by
      simpa using hh (e.symm j)⟩)
  exact (congrFun this i).symm

end RootDatum
