import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Positivity

/-!
# Clusters of approximate codewords

If every light vector with small syndrome is, up to the stabilisers, still lighter, then the
vectors with small syndrome fall into clusters that are far apart and small. A weight on them is
either concentrated on one cluster or splits into two parts that are far apart.
-/

namespace Quantum.NLTS

open Finset

/-- A weight on a finite set with an equivalence relation is either concentrated on one class or
splits into two unrelated parts of weight at least `μ`. -/
theorem exists_split_or_concentrated {V : Type*} [DecidableEq V] (G : Finset V) (w : V → ℝ)
    (rel : V → V → Prop) [DecidableRel rel]
    (refl : ∀ a ∈ G, rel a a) (symm : ∀ a ∈ G, ∀ b ∈ G, rel a b → rel b a)
    (trans : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, rel a b → rel b c → rel a c)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ) (hG : 2 * μ + M ≤ ∑ z ∈ G, w z) :
    (∃ z ∈ G, M < ∑ y ∈ G.filter (rel z), w y) ∨
      ∃ A B : Finset V, A ⊆ G ∧ B ⊆ G ∧ μ ≤ ∑ z ∈ A, w z ∧ μ ≤ ∑ z ∈ B, w z ∧
        ∀ a ∈ A, ∀ b ∈ B, ¬ rel a b := by
  classical
  by_cases hcon : ∃ z ∈ G, M < ∑ y ∈ G.filter (rel z), w y
  · exact Or.inl hcon
  push Not at hcon
  set F := G.powerset.filter fun A ↦
    μ ≤ ∑ z ∈ A, w z ∧ ∀ a ∈ A, ∀ b ∈ G, rel a b → b ∈ A with hF
  have hne : F.Nonempty := by
    refine ⟨G, mem_filter.2 ⟨mem_powerset_self G, ?_, fun a _ b hb _ ↦ hb⟩⟩
    linarith
  obtain ⟨A, hA, hmin⟩ := F.exists_min_image card hne
  rw [hF, mem_filter, mem_powerset] at hA
  obtain ⟨hAG, hAμ, hclosed⟩ := hA
  obtain ⟨z, hz⟩ : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hAμ
    linarith
  set A' := A \ G.filter (rel z) with hA'
  have hsmall : ∑ y ∈ A', w y < μ := by
    by_contra h
    have hmem : A' ∈ F := mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans hAG), not_lt.1 h, ?_⟩
    · have hlt : A'.card < A.card := by
        refine card_lt_card (ssubset_iff_of_subset sdiff_subset |>.2 ⟨z, hz, ?_⟩)
        simp [hAG hz, refl z (hAG hz)]
      exact absurd (hmin A' hmem) (not_le.2 hlt)
    · intro a ha b hb hab
      simp only [hA', mem_sdiff, mem_filter, not_and] at ha ⊢
      exact ⟨hclosed a ha.1 b hb hab, fun _ hzb ↦ ha.2 (hAG ha.1)
        (trans z (hAG hz) b hb a (hAG ha.1) hzb (symm a (hAG ha.1) b hb hab))⟩
  have hbound : ∑ y ∈ A, w y ≤ μ + M := by
    have hsub : G.filter (rel z) ⊆ A := fun b hb ↦
      hclosed z hz b (mem_filter.1 hb).1 (mem_filter.1 hb).2
    rw [← sum_sdiff hsub]
    exact add_le_add hsmall.le (hcon z (hAG hz))
  refine Or.inr ⟨A, G \ A, hAG, sdiff_subset, hAμ, ?_, fun a ha b hb hab ↦
    (mem_sdiff.1 hb).2 (hclosed a ha b (mem_sdiff.1 hb).1 hab)⟩
  rw [← sum_sdiff hAG] at hG
  linarith

variable {κ ρ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [Fintype σ]

omit [DecidableEq κ] in
/-- The Hamming weight is subadditive. -/
lemma hammingNorm_add_le' (x y : κ → ZMod 2) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  classical
  refine (card_le_card fun i hi ↦ ?_).trans (card_union_le _ _)
  simp only [mem_union, mem_filter, mem_univ, true_and, Pi.add_apply, ne_eq] at hi ⊢
  by_contra! h
  exact hi (by rw [h.1, h.2, add_zero])

/-- The ball of relative radius `1 / 256` has at most `2 ^ (n / 16)` points. -/
theorem card_ball_le :
    (univ.filter fun x : κ → ZMod 2 ↦ 256 * hammingNorm x ≤ Fintype.card κ).card ^ 32 ≤
      2 ^ (2 * Fintype.card κ) := by
  set n := Fintype.card κ with hn
  set B := univ.filter fun x : κ → ZMod 2 ↦ 256 * hammingNorm x ≤ n with hB
  have hwt : ∀ x : κ → ZMod 2,
      ∏ i, (if x i = 0 then 64 else 1) = (64 : ℕ) ^ (n - hammingNorm x) := by
    intro x
    rw [prod_ite, prod_const, prod_const, one_pow, mul_one]
    congr 1
    have h := card_filter_add_card_filter_not (s := (univ : Finset κ)) (fun i ↦ x i = 0)
    rw [card_univ, ← hn] at h
    simp only [hammingNorm, ne_eq]
    omega
  have htotal : ∑ x : κ → ZMod 2, (64 : ℕ) ^ (n - hammingNorm x) = 65 ^ n := by
    simp only [← hwt]
    rw [← Fintype.prod_sum fun _ (b : ZMod 2) ↦ if b = 0 then (64 : ℕ) else 1]
    rw [show (∑ b : ZMod 2, if b = 0 then (64 : ℕ) else 1) = 65 from rfl, prod_const, card_univ]
  have h₁ : B.card * 64 ^ (n - n / 256) ≤ 65 ^ n := by
    rw [← htotal, ← smul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun x hx ↦ ?_) (sum_le_univ_sum_of_nonneg fun x ↦ Nat.zero_le _)
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have := (mem_filter.1 hx).2
    omega
  have h₂ : B.card * 64 ^ n ≤ 65 ^ n * 64 ^ (n / 256) := by
    calc B.card * 64 ^ n = B.card * 64 ^ (n - n / 256) * 64 ^ (n / 256) := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.div_le_self _ _)]
      _ ≤ _ := Nat.mul_le_mul_right _ h₁
  have h₃ : (64 ^ (n / 256)) ^ 32 ≤ (2 : ℕ) ^ n := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₄ : (65 ^ n) ^ 32 ≤ (2 : ℕ) ^ n * (64 ^ n) ^ 32 := by
    rw [← pow_mul, ← pow_mul, mul_comm n 32, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) n
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (64 ^ n) ^ 32)
  calc B.card ^ 32 * (64 ^ n) ^ 32 = (B.card * 64 ^ n) ^ 32 := (mul_pow _ _ _).symm
    _ ≤ (65 ^ n * 64 ^ (n / 256)) ^ 32 := Nat.pow_le_pow_left h₂ _
    _ ≤ (2 ^ n * (64 ^ n) ^ 32) * 2 ^ n := by rw [mul_pow]; exact Nat.mul_le_mul h₄ h₃
    _ = 2 ^ (2 * n) * (64 ^ n) ^ 32 := by rw [two_mul, pow_add]; ring

/-- **Split or concentration.** A weight that is mostly carried by the vectors of syndrome at most
`δ n` is either carried by one small cluster of them or has two parts at distance beyond
`c₂ n`. -/
theorem cluster_dichotomy (H : Matrix ρ κ (ZMod 2)) (S : Matrix σ κ (ZMod 2))
    (hHS : H * S.transpose = 0) {c₁ c₂ δ : ℝ} (hc₁ : 0 ≤ c₁)
    (hcluster : ∀ x : κ → ZMod 2, (hammingNorm x : ℝ) ≤ c₂ * Fintype.card κ →
      ∃ u : σ → ZMod 2, (hammingNorm (x + Matrix.vecMul u S) : ℝ) ≤
        c₁ * hammingNorm (H.mulVec x))
    (hδ : 4 * c₁ * δ ≤ c₂) (hδ' : 512 * c₁ * δ ≤ 1) (hδ0 : 0 ≤ δ)
    (w : (κ → ZMod 2) → ℝ)
    (hmass : (49 / 50 : ℝ) ≤
      ∑ z with (hammingNorm (H.mulVec z) : ℝ) ≤ δ * Fintype.card κ, w z) :
    (∃ T : Finset (κ → ZMod 2), (9 / 10 : ℝ) < ∑ z ∈ T, w z ∧
        T.card ≤ 2 ^ Fintype.card σ *
          (univ.filter fun x : κ → ZMod 2 ↦ 256 * hammingNorm x ≤ Fintype.card κ).card) ∨
      ∃ A B : Finset (κ → ZMod 2), (1 / 50 : ℝ) ≤ ∑ z ∈ A, w z ∧ (1 / 50 : ℝ) ≤ ∑ z ∈ B, w z ∧
        ∀ a ∈ A, ∀ b ∈ B, c₂ * Fintype.card κ < (hammingDist a b : ℝ) := by
  classical
  set n := (Fintype.card κ : ℝ) with hn
  set G := univ.filter fun z : κ → ZMod 2 ↦ (hammingNorm (H.mulVec z) : ℝ) ≤ δ * n with hG
  set rel : (κ → ZMod 2) → (κ → ZMod 2) → Prop := fun a b ↦
    ∃ u : σ → ZMod 2, (hammingNorm (a + b + Matrix.vecMul u S) : ℝ) ≤ c₂ * n with hrel
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have add_self : ∀ x : κ → ZMod 2, x + x = 0 := fun x ↦ funext fun i ↦ CharTwo.add_self_eq_zero _
  have hsyn : ∀ u : σ → ZMod 2, H.mulVec (Matrix.vecMul u S) = 0 := fun u ↦ by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hHS, Matrix.zero_mulVec]
  have refine_rel : ∀ a ∈ G, ∀ b ∈ G, rel a b →
      ∃ u : σ → ZMod 2, (hammingNorm (a + b + Matrix.vecMul u S) : ℝ) ≤ 2 * c₁ * δ * n := by
    rintro a ha b hb ⟨u, hu⟩
    obtain ⟨u', hu'⟩ := hcluster _ hu
    refine ⟨u + u', ?_⟩
    rw [Matrix.add_vecMul, ← add_assoc]
    refine hu'.trans ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hsyn, add_zero]
    have hab := hammingNorm_add_le' (H.mulVec a) (H.mulVec b)
    have hab' : (hammingNorm (H.mulVec a + H.mulVec b) : ℝ) ≤
        hammingNorm (H.mulVec a) + hammingNorm (H.mulVec b) := by exact_mod_cast hab
    have := (mem_filter.1 ha).2
    have := (mem_filter.1 hb).2
    calc c₁ * (hammingNorm (H.mulVec a + H.mulVec b) : ℝ) ≤ c₁ * (2 * δ * n) :=
          mul_le_mul_of_nonneg_left (by linarith) hc₁
      _ = 2 * c₁ * δ * n := by ring
  have hr : 2 * (2 * c₁ * δ * n) ≤ c₂ * n := by
    calc _ = 4 * c₁ * δ * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ hn0
  have htri : ∀ x y : κ → ZMod 2,
      (hammingNorm (x + y) : ℝ) ≤ hammingNorm x + hammingNorm y := fun x y ↦ by
    exact_mod_cast hammingNorm_add_le' x y
  have hrefl : ∀ a ∈ G, rel a a := fun a _ ↦ ⟨0, by
    have : 0 ≤ 2 * c₁ * δ * n := by positivity
    rw [add_self, Matrix.zero_vecMul, add_zero, hammingNorm_zero, Nat.cast_zero]
    linarith⟩
  rcases exists_split_or_concentrated G w rel hrefl
      (fun a _ b _ ⟨u, hu⟩ ↦ ⟨u, by rwa [add_comm b a]⟩)
      (fun a ha b hb c hc h h' ↦ by
        obtain ⟨u, hu⟩ := refine_rel a ha b hb h
        obtain ⟨u', hu'⟩ := refine_rel b hb c hc h'
        refine ⟨u + u', ?_⟩
        have e : a + c + Matrix.vecMul (u + u') S =
            (a + b + Matrix.vecMul u S) + (b + c + Matrix.vecMul u' S) := by
          rw [Matrix.add_vecMul]
          calc a + c + (Matrix.vecMul u S + Matrix.vecMul u' S)
              = a + c + (Matrix.vecMul u S + Matrix.vecMul u' S) + (b + b) := by
                rw [add_self b, add_zero]
            _ = _ := by abel
        rw [e]
        exact (htri _ _).trans (by linarith))
      (M := 9 / 10) (μ := 1 / 50) (by norm_num) (by norm_num) (by linarith) with
    ⟨z, hz, hbig⟩ | ⟨A, B, hA, hB, hAμ, hBμ, hfar⟩
  · refine Or.inl ⟨G.filter (rel z), hbig, ?_⟩
    refine le_trans (card_le_card (t := ((univ : Finset (σ → ZMod 2)) ×ˢ univ.filter
      fun x : κ → ZMod 2 ↦ 256 * hammingNorm x ≤ Fintype.card κ).image
        fun q ↦ z + Matrix.vecMul q.1 S + q.2) fun y hy ↦ ?_) ?_
    · obtain ⟨hyG, hyz⟩ := mem_filter.1 hy
      obtain ⟨u, hu⟩ := refine_rel z hz y hyG hyz
      refine mem_image.2 ⟨(u, z + y + Matrix.vecMul u S), mem_product.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have h512 : 512 * c₁ * δ * n ≤ 1 * n := mul_le_mul_of_nonneg_right hδ' hn0
        have : (256 * hammingNorm (z + y + Matrix.vecMul u S) : ℝ) ≤ n := by linarith
        rw [hn] at this
        exact_mod_cast this
      · calc z + Matrix.vecMul u S + (z + y + Matrix.vecMul u S)
            = y + ((z + z) + (Matrix.vecMul u S + Matrix.vecMul u S)) := by abel
          _ = y := by rw [add_self, add_self, add_zero, add_zero]
    · refine card_image_le.trans (le_of_eq ?_)
      rw [card_product, card_univ, Fintype.card_pi, prod_const, card_univ, ZMod.card]
  · refine Or.inr ⟨A, B, hAμ, hBμ, fun a ha b hb ↦ lt_of_not_ge fun hle ↦ hfar a ha b hb ⟨0, ?_⟩⟩
    rw [Matrix.zero_vecMul, add_zero]
    have e : hammingDist a b = hammingNorm (a + b) := by
      rw [hammingDist_eq_hammingNorm]
      exact congrArg _ (funext fun i ↦ by
        simp only [Pi.add_apply, Pi.neg_apply, CharTwo.neg_eq])
    rwa [← e]

end Quantum.NLTS
