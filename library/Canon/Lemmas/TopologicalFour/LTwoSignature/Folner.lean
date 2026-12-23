/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Følner sets in solvable groups

A discrete group has Følner sets if for every finite set `S` there are finite nonempty sets which
are almost invariant under left multiplication by `S`. Commutative groups have them because the
number of products of at most `n` elements of `S` grows polynomially in `n`, and the property is
inherited by extensions, so every group with a finite subnormal series with abelian quotients has
them.

## Main results

* `TopologicalFour.hasFolnerSets_of_series`: Følner sets of a group with such a series.
-/

namespace TopologicalFour

open Finset Function

open Classical in
/-- For each finite `S` and each `N` there is a finite nonempty set which left multiplication by
an element of `S` moves off itself by at most one part in `N`. -/
def HasFolnerSets (G : Type*) [Group G] : Prop :=
  ∀ (S : Finset G) (N : ℕ), ∃ F : Finset G, F.Nonempty ∧
    ∀ s ∈ S, N * (F.filter fun x => s * x ∉ F).card ≤ F.card

/-- Commutative groups have Følner sets. -/
theorem hasFolnerSets_of_commGroup (G : Type*) [CommGroup G] : HasFolnerSets G := by
  intro S N
  classical
  let B : ℕ → Finset G := fun M =>
    (Fintype.piFinset fun _ : S => range (M + 1)).image fun e => ∏ s : S, (s : G) ^ e s
  have hpos : ∀ M, (B M).Nonempty := fun M =>
    ⟨1, mem_image.2 ⟨0, Fintype.mem_piFinset.2 fun _ => by simp, by simp⟩⟩
  have hmono : ∀ M, B M ⊆ B (M + 1) := fun M =>
    image_subset_image fun e he => Fintype.mem_piFinset.2 fun a => by
      have := mem_range.1 (Fintype.mem_piFinset.1 he a)
      exact mem_range.2 (by omega)
  have hmul : ∀ M, ∀ t ∈ S, ∀ x ∈ B M, t * x ∈ B (M + 1) := by
    intro M t ht x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    refine mem_image.2 ⟨e + Pi.single ⟨t, ht⟩ 1, Fintype.mem_piFinset.2 fun a => ?_, ?_⟩
    · have := mem_range.1 (Fintype.mem_piFinset.1 he a)
      refine mem_range.2 ?_
      by_cases ha : a = ⟨t, ht⟩
      · subst ha; simp; omega
      · simp [ha]; omega
    · simp only [Pi.add_apply, pow_add, prod_mul_distrib]
      rw [mul_comm]
      congr 1
      rw [Fintype.prod_eq_single (⟨t, ht⟩ : S) fun a ha => by simp [ha]]
      simp
  have hcard : ∀ M, (B M).card ≤ (M + 1) ^ S.card := fun M =>
    card_image_le.trans (by simp)
  obtain ⟨M, hM⟩ : ∃ M, N * (B (M + 1)).card ≤ (N + 1) * (B M).card := by
    by_contra! hne
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using hne 0
    have hgrow : ∀ M, (((N : ℝ) + 1) / N) ^ M ≤ ((B M).card : ℝ) := by
      intro M
      induction M with
      | zero => simpa using (hpos 0).card_pos
      | succ M ih =>
        have h1 : ((N : ℝ) + 1) * (B M).card ≤ N * (B (M + 1)).card := by
          exact_mod_cast (hne M).le
        rw [pow_succ]
        refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by exact_mod_cast hN)]
        linarith
    have hone : 1 < ((N : ℝ) + 1) / N := by
      rw [one_lt_div (by exact_mod_cast hN)]
      linarith
    set c := ((N : ℝ) + 1) / N
    have hlim := (tendsto_pow_const_div_const_pow_of_one_lt S.card hone).comp
      (Filter.tendsto_add_atTop_nat 1)
    obtain ⟨M, hM⟩ := (hlim.eventually_lt_const (inv_pos.2 (zero_lt_one.trans hone))).exists
    have h2 : c ^ M ≤ ((M + 1 : ℕ) : ℝ) ^ S.card :=
      (hgrow M).trans (by exact_mod_cast hcard M)
    simp only [Function.comp_apply, pow_succ] at hM
    rw [div_lt_iff₀ (by positivity), ← mul_assoc, mul_comm (c⁻¹), mul_assoc,
      inv_mul_cancel₀ (by positivity), mul_one] at hM
    exact hM.not_ge h2
  refine ⟨B M, hpos M, fun s hs => ?_⟩
  have hsub : ((B M).filter fun x => s * x ∉ B M).image (s * ·) ⊆ B (M + 1) \ B M := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [mem_filter] at hx
    exact mem_sdiff.2 ⟨hmul M s hs x hx.1, hx.2⟩
  have := card_le_card hsub
  rw [card_image_of_injective _ (mul_right_injective s),
    card_sdiff_of_subset (hmono M)] at this
  calc N * ((B M).filter fun x => s * x ∉ B M).card
      ≤ N * ((B (M + 1)).card - (B M).card) := Nat.mul_le_mul_left _ this
    _ = N * (B (M + 1)).card - N * (B M).card := Nat.mul_sub _ _ _
    _ ≤ (B M).card := by rw [add_one_mul] at hM; omega

/-- Følner sets pass to isomorphic groups. -/
theorem HasFolnerSets.of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (h : HasFolnerSets G) : HasFolnerSets G' := by
  intro S N
  classical
  obtain ⟨F, hF, hS⟩ := h (S.map e.symm.toEquiv.toEmbedding) N
  refine ⟨F.map e.toEquiv.toEmbedding, hF.map, fun s hs => ?_⟩
  rw [filter_map, card_map, card_map]
  refine le_of_eq_of_le ?_ (hS (e.symm s) (mem_map_of_mem _ hs))
  congr 2
  refine filter_congr fun x _ => ?_
  simp [map_mul]

/-- Følner sets are inherited by extensions. -/
theorem HasFolnerSets.extension {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Surjective f) (hQ : HasFolnerSets Q) (hK : HasFolnerSets f.ker) : HasFolnerSets G := by
  intro S N
  classical
  let s := surjInv hf
  have hs : ∀ q, f (s q) = q := surjInv_eq hf
  let c : G → Q → f.ker := fun g q =>
    ⟨(s (f g * q))⁻¹ * (g * s q), by simp [MonoidHom.mem_ker, hs]⟩
  obtain ⟨A, hA, hAS⟩ := hQ (S.image f) (2 * N)
  obtain ⟨B, hB, hBS⟩ := hK ((S ×ˢ A).image fun p => c p.1 p.2) (2 * N)
  let ι : Q × f.ker ↪ G := ⟨fun p => s p.1 * p.2, fun p p' h => by
    have h' := congrArg f h
    simp only [map_mul, hs, MonoidHom.mem_ker.1 p.2.2, MonoidHom.mem_ker.1 p'.2.2, mul_one] at h'
    refine Prod.ext h' (Subtype.ext ?_)
    simp only [h'] at h
    exact mul_left_cancel h⟩
  refine ⟨(A ×ˢ B).map ι, (hA.product hB).map, fun g hg => ?_⟩
  have hι : ∀ q, ∀ a : f.ker, g * ι (q, a) = ι (f g * q, c g q * a) := fun q a => by
    change g * (s q * a) = s (f g * q) * ((s (f g * q))⁻¹ * (g * s q) * a)
    group
  have hsub : ((A ×ˢ B).map ι).filter (fun x => g * x ∉ (A ×ˢ B).map ι) ⊆
      ((A.filter fun q => f g * q ∉ A) ×ˢ B ∪
        A.biUnion fun q => ({q} : Finset Q) ×ˢ B.filter fun a => c g q * a ∉ B).map ι := by
    intro x hx
    rw [mem_filter, mem_map] at hx
    obtain ⟨⟨⟨q, a⟩, hqa, rfl⟩, hout⟩ := hx
    rw [hι, mem_map', mem_product, not_and_or] at hout
    rw [mem_product] at hqa
    rw [mem_map', mem_union, mem_product, mem_filter, mem_biUnion]
    rcases hout with h | h
    · exact Or.inl ⟨⟨hqa.1, h⟩, hqa.2⟩
    · exact Or.inr ⟨q, hqa.1, by simp [hqa.2, h]⟩
  have h1 := (card_le_card hsub).trans ((card_map _).trans_le (card_union_le _ _))
  rw [card_product] at h1
  have h2 : 2 * N * (A.biUnion fun q =>
      ({q} : Finset Q) ×ˢ B.filter fun a => c g q * a ∉ B).card ≤ A.card * B.card := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun q hq => ?_).trans_eq (by rw [sum_const, smul_eq_mul])
    rw [card_product, card_singleton, one_mul]
    convert! hBS (c g q) (mem_image.2 ⟨(g, q), mem_product.2 ⟨hg, hq⟩, rfl⟩)
  have h3 := Nat.mul_le_mul_right B.card (hAS _ (mem_image_of_mem f hg))
  rw [card_map, card_product]
  nlinarith

/-- A group with a finite subnormal series with abelian quotients has Følner sets. -/
theorem hasFolnerSets_of_series {G : Type*} [Group G] (N : ℕ) (H : ℕ → Subgroup G)
    (h0 : H 0 = ⊤) (hN : H N = ⊥) (hle : ∀ i < N, H (i + 1) ≤ H i)
    (hnormal : ∀ i < N, ((H (i + 1)).subgroupOf (H i)).Normal)
    (hcomm : ∀ i < N, ∀ a ∈ H i, ∀ b ∈ H i, (a * b)⁻¹ * (b * a) ∈ H (i + 1)) :
    HasFolnerSets G := by
  suffices h : ∀ d i, d + i = N → HasFolnerSets (H i) by
    have := h N 0 (add_zero N)
    rw [h0] at this
    exact this.of_mulEquiv Subgroup.topEquiv
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = N := by omega
    have : Subsingleton (H i) := by
      rw [hN]
      infer_instance
    let : CommGroup (H i) :=
      { (inferInstance : Group (H i)) with mul_comm := fun _ _ => Subsingleton.elim _ _ }
    exact hasFolnerSets_of_commGroup _
  | succ d ih =>
    intro i hi
    have hiN : i < N := by omega
    let K := (H (i + 1)).subgroupOf (H i)
    have := hnormal i hiN
    let : CommGroup (H i ⧸ K) :=
      { (inferInstance : Group (H i ⧸ K)) with
        mul_comm := fun x y => by
          induction x using QuotientGroup.induction_on with
          | H a =>
            induction y using QuotientGroup.induction_on with
            | H b => exact QuotientGroup.eq.2 (hcomm i hiN a a.2 b b.2) }
    refine HasFolnerSets.extension (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
      (hasFolnerSets_of_commGroup _) ?_
    exact (ih (i + 1) (by omega)).of_mulEquiv ((Subgroup.subgroupOfEquivOfLe (hle i hiN)).symm.trans
      (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K).symm))

end TopologicalFour
