/-
Series of objects on a normalised curve which extend across the smoothed nodes.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Series across smoothed nodes

An object on the normalised curve of a curve with nodes, a vector field `a(z, w) z d/dz` or a form
`a(z, w) dz / z` near the node `z w = t`, extends over the smoothed curves as a series `∑ t ^ k u k`
if at the two branches of each node the coefficient of degree `-n` of `u k` is minus the one of
degree `n` at the other branch of the order `k - n` in that node.  With objects `e b n` which have
the one principal part of degree `-n` at the branch `b`, the series exists, and it grows at most
geometrically as soon as the coefficients of the `e b n` do.

## Main definitions

* `FarTopology.ConformalBlocks.otherBranch`: the other branch of a node.
* `FarTopology.ConformalBlocks.lowerOrder`: a multi-order lowered at one node.

## Main results

* `FarTopology.ConformalBlocks.exists_nodalSeries`: the series, with its growth.
* `FarTopology.ConformalBlocks.nodalSeries_coeff`: its coefficients at the branches match.
* `FarTopology.ConformalBlocks.exists_oneNodeSeries`: the case of one node, in one parameter.
-/

noncomputable section

open Finset

namespace FarTopology.ConformalBlocks

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The other branch of the node of a branch. -/
def otherBranch (b : ν × Bool) : ν × Bool :=
  (b.1, !b.2)

/-- The orders lowered by `n` at the node `j`. -/
def lowerOrder (k : ν → ℕ) (j : ν) (n : ℕ) : ν → ℕ :=
  Function.update k j (k j - n)

/-- Lowering by a positive amount at a node lowers the total order by it. -/
theorem sum_lowerOrder_add {k : ν → ℕ} {j : ν} {n : ℕ} (hn : n ≤ k j) :
    ∑ i, lowerOrder k j n i + n = ∑ i, k i := by
  rw [lowerOrder, Finset.sum_update_of_mem (Finset.mem_univ j),
    ← Finset.sum_sdiff (Finset.subset_univ ({j} : Finset ν)), Finset.sum_singleton]
  omega

/-- **The series across the nodes.**  For objects `e b n`, functionals `c b n` and an object `u₀`
there is a series with the orders `u k = -∑ c (other b) n (u (k - n)) • e b n`, `1 ≤ n`, beside
`u 0 = u₀`.  If the coefficients `c b n` are at most `M ρ ^ n` on `u₀` and `M ρ ^ n R ^ N` on
`e b' N`, every functional bounded alike on these grows at most geometrically on the series. -/
theorem exists_nodalSeries (c : ν × Bool → ℤ → W →ₗ[ℂ] ℂ) (e : ν × Bool → ℕ → W) (u₀ : W) :
    ∃ u : (ν → ℕ) → W, u 0 = u₀ ∧
      (∀ k, u k = (if k = 0 then u₀ else 0) - ∑ b : ν × Bool, ∑ n ∈ Icc 1 (k b.1),
        c (otherBranch b) n (u (lowerOrder k b.1 n)) • e b n) ∧
      ∀ {M ρ R : ℝ}, 0 ≤ M → 0 < ρ → 0 < R →
        (∀ b (n : ℕ), 1 ≤ n → ‖c b n u₀‖ ≤ M * ρ ^ n) →
        (∀ b (n : ℕ) b' (N : ℕ), 1 ≤ n → 1 ≤ N → ‖c b n (e b' N)‖ ≤ M * ρ ^ n * R ^ N) →
        ∀ (F : W →ₗ[ℂ] ℂ) (A : ℝ), ‖F u₀‖ ≤ A → (∀ b N, 1 ≤ N → ‖F (e b N)‖ ≤ A * R ^ N) →
          ∀ k, ‖F (u k)‖ ≤
            A * (ρ * R * (1 + 2 * Fintype.card ν * M)) ^ (∑ i, k i) := by
  classical
  let step : ((ν → ℕ) → W) → (ν → ℕ) → W := fun v k => (if k = 0 then u₀ else 0) -
    ∑ b : ν × Bool, ∑ n ∈ Icc 1 (k b.1), c (otherBranch b) n (v (lowerOrder k b.1 n)) • e b n
  let iter : ℕ → (ν → ℕ) → W := fun n => step^[n] 0
  have hiter : ∀ n k, iter (n + 1) k = step (iter n) k := fun n k =>
    congrFun (Function.iterate_succ_apply' step n 0) k
  have hstable : ∀ N, ∀ k : ν → ℕ, ∑ i, k i < N → iter (N + 1) k = iter N k := by
    intro N
    induction N with
    | zero => exact fun k hk => absurd hk (Nat.not_lt_zero _)
    | succ N ih =>
      intro k hk
      rw [hiter (N + 1), hiter N]
      refine congrArg _ (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n hn => ?_)
      rw [Finset.mem_Icc] at hn
      have := sum_lowerOrder_add hn.2
      rw [ih _ (by omega)]
  have hge : ∀ N M, ∀ k : ν → ℕ, ∑ i, k i < N → N ≤ M → iter M k = iter N k := by
    intro N M k hk hNM
    induction M, hNM using Nat.le_induction with
    | base => rfl
    | succ M hM ih => rw [hstable M k (lt_of_lt_of_le hk hM), ih]
  set u : (ν → ℕ) → W := fun k => iter (∑ i, k i + 1) k with hu
  have hrec : ∀ k, u k = step u k := fun k => by
    refine (hiter _ k).trans (congrArg _ (Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun n hn => ?_))
    rw [Finset.mem_Icc] at hn
    have := sum_lowerOrder_add hn.2
    rw [hu, hge (∑ i, lowerOrder k b.1 n i + 1) (∑ i, k i) _ (by omega) (by omega)]
  refine ⟨u, ?_, hrec, ?_⟩
  · rw [hrec 0]
    simp [step]
  intro M ρ R hM hρ hR h0 he
  set B : ℝ := 2 * Fintype.card ν * M with hB
  set S : ℝ := ρ * R * (1 + B) with hS
  have hB0 : 0 ≤ B := by positivity
  suffices main : ∀ m (F : W →ₗ[ℂ] ℂ) (A : ℝ), ‖F u₀‖ ≤ A →
      (∀ b N, 1 ≤ N → ‖F (e b N)‖ ≤ A * R ^ N) → ∀ k : ν → ℕ, ∑ i, k i = m →
        ‖F (u k)‖ ≤ A * S ^ m from fun F A hF0 hFe k => main _ F A hF0 hFe k rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F A hF0 hFe k hm
    subst hm
    have hA : 0 ≤ A := (norm_nonneg _).trans hF0
    by_cases hk : k = 0
    · subst hk
      rw [hrec 0]
      simpa [step] using hF0
    rw [hrec k]
    simp only [step, if_neg hk, zero_sub, map_neg, norm_neg, map_sum, map_smul, smul_eq_mul]
    have hterm : ∀ b : ν × Bool, ∀ n ∈ Icc 1 (k b.1),
        ‖c (otherBranch b) n (u (lowerOrder k b.1 n)) * F (e b n)‖ ≤
          M * A * S ^ (∑ i, k i) * (1 / (1 + B)) ^ n := fun b n hn => by
      rw [Finset.mem_Icc] at hn
      have hlow := sum_lowerOrder_add hn.2
      have hc := ih (∑ i, lowerOrder k b.1 n i) (by omega) (c (otherBranch b) n) (M * ρ ^ n)
        (h0 _ n hn.1) (fun b' N hN => he _ n b' N hn.1 hN) (lowerOrder k b.1 n) rfl
      rw [norm_mul]
      refine (mul_le_mul hc (hFe b n hn.1) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [← hlow, pow_add, one_div, inv_pow]
      simp only [hS, mul_pow]
      field_simp
    have hclosed : ∀ K : ℕ, B * ∑ n ∈ Icc 1 K, (1 / (1 + B)) ^ n = 1 - (1 / (1 + B)) ^ K :=
      fun K => by
        induction K with
        | zero => simp
        | succ K ih' =>
          rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih', pow_succ]
          field_simp
          ring
    have hgeom : ∀ K : ℕ, B * ∑ n ∈ Icc 1 K, (1 / (1 + B)) ^ n ≤ 1 := fun K => by
      rw [hclosed]
      exact sub_le_self _ (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum (hterm b))).trans ?_)
    simp only [← Finset.mul_sum]
    rcases eq_or_lt_of_le hM with rfl | hM'
    · simp
      positivity
    · have hb : ∀ b : ν × Bool, ∑ n ∈ Icc 1 (k b.1), (1 / (1 + B)) ^ n ≤ 1 / B := fun b => by
        have hBpos : 0 < B := by
          have : 0 < Fintype.card ν := Fintype.card_pos_iff.2 ⟨b.1⟩
          positivity
        rw [le_div_iff₀ hBpos, mul_comm]
        exact hgeom _
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hb b) (by positivity)).trans ?_
      rcases Nat.eq_zero_or_pos (Fintype.card ν) with h | h
      · simp [h]
        positivity
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, hB]
        field_simp
        exact le_refl _

/-- **The coefficients at the branches match.**  If at the branches the objects `e b n` have no
coefficient of degree at most zero but a one of degree `-n` at `b`, the series has no such
coefficient beside the reflected ones, and those of `u₀`. -/
theorem nodalSeries_coeff {c : ν × Bool → ℤ → W →ₗ[ℂ] ℂ} {e : ν × Bool → ℕ → W} {u₀ : W}
    {u : (ν → ℕ) → W}
    (hu : ∀ k, u k = (if k = 0 then u₀ else 0) - ∑ b : ν × Bool, ∑ n ∈ Icc 1 (k b.1),
      c (otherBranch b) n (u (lowerOrder k b.1 n)) • e b n)
    (he : ∀ b' b (N : ℕ), 1 ≤ N → ∀ n : ℤ, n ≤ 0 →
      c b' n (e b N) = if b' = b ∧ n = -(N : ℤ) then 1 else 0)
    (k : ν → ℕ) (b : ν × Bool) (n : ℕ) :
    c b (-(n : ℤ)) (u k) = (if k = 0 then c b (-(n : ℤ)) u₀ else 0) -
      if 1 ≤ n ∧ n ≤ k b.1 then c (otherBranch b) n (u (lowerOrder k b.1 n)) else 0 := by
  rw [hu k, map_sub, map_sum, apply_ite (c b (-(n : ℤ))), map_zero]
  refine congrArg _ ?_
  have hterm : ∀ b' : ν × Bool, ∀ N ∈ Icc 1 (k b'.1),
      c b (-(n : ℤ)) (c (otherBranch b') N (u (lowerOrder k b'.1 N)) • e b' N) =
        if b = b' ∧ n = N then c (otherBranch b') N (u (lowerOrder k b'.1 N)) else 0 :=
    fun b' N hN => by
      rw [map_smul, he b b' N (Finset.mem_Icc.1 hN).1 _ (by omega), smul_eq_mul]
      simp
  simp only [map_sum]
  rw [Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl (hterm b'),
    Finset.sum_eq_single b (fun b' _ hb => Finset.sum_eq_zero fun N _ =>
      if_neg fun h => hb h.1.symm) (by simp)]
  simp only [true_and, Finset.sum_ite_eq, Finset.mem_Icc]

/-- The orders of one node lowered. -/
theorem lowerOrder_const (k n : ℕ) :
    lowerOrder (fun _ : Unit => k) () n = fun _ => k - n :=
  funext fun _ => by simp [lowerOrder]

/-- **One node.**  With the branches `p`, `q` of one node the series `u k` has the coefficients
`a i k` of degree `i - k` at `p` and `b k i` at `q`, none of lower degree, and `a + b` is that of
`u₀` in degree zero and otherwise zero. -/
theorem exists_oneNodeSeries (c : Bool → ℤ → W →ₗ[ℂ] ℂ) (e : Bool → ℕ → W) (u₀ : W)
    (he : ∀ b' b (N : ℕ), 1 ≤ N → ∀ n : ℤ, n ≤ 0 →
      c b' n (e b N) = if b' = b ∧ n = -(N : ℤ) then 1 else 0)
    (h₀ : ∀ b (n : ℕ), 1 ≤ n → c b (-(n : ℤ)) u₀ = 0) :
    ∃ u : ℕ → W, u 0 = u₀ ∧
      (∀ i j : ℕ, c false ((i : ℤ) - j) (u j) + c true ((j : ℤ) - i) (u i) =
        if i = 0 ∧ j = 0 then c false 0 u₀ + c true 0 u₀ else 0) ∧
      (∀ b (k : ℕ), ∀ n : ℤ, n < -(k : ℤ) → c b n (u k) = 0) ∧
      (∀ (k : ℕ), 1 ≤ k → u k ∈ Submodule.span ℂ (e false '' Icc 1 k ∪ e true '' Icc 1 k)) ∧
      ∀ {M ρ R : ℝ}, 0 ≤ M → 0 < ρ → 0 < R →
        (∀ b (n : ℕ), 1 ≤ n → ‖c b n u₀‖ ≤ M * ρ ^ n) →
        (∀ b (n : ℕ) b' (N : ℕ), 1 ≤ n → 1 ≤ N → ‖c b n (e b' N)‖ ≤ M * ρ ^ n * R ^ N) →
        ∀ (F : W →ₗ[ℂ] ℂ) (A : ℝ), ‖F u₀‖ ≤ A → (∀ b N, 1 ≤ N → ‖F (e b N)‖ ≤ A * R ^ N) →
          ∀ k, ‖F (u k)‖ ≤ A * (ρ * R * (1 + 2 * M)) ^ k := by
  obtain ⟨u, hu0, hu, hbd⟩ :=
    exists_nodalSeries (fun b : Unit × Bool => c b.2) (fun b => e b.2) u₀
  have hk0 : ∀ k : ℕ, ((fun _ : Unit => k) = 0) ↔ k = 0 := fun k =>
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
  have hcoef : ∀ (b : Bool) (k n : ℕ), c b (-(n : ℤ)) (u fun _ => k) =
      (if k = 0 then c b (-(n : ℤ)) u₀ else 0) -
        if 1 ≤ n ∧ n ≤ k then c (!b) n (u fun _ => k - n) else 0 := fun b k n => by
    have h := nodalSeries_coeff (c := fun b : Unit × Bool => c b.2) (e := fun b => e b.2) hu
      (fun b' b N hN m hm => by
      simpa [Prod.ext_iff] using he b'.2 b.2 N hN m hm) (fun _ => k) ((), b) n
    simpa [hk0, otherBranch, lowerOrder_const] using h
  refine ⟨fun k => u fun _ => k, hu0, fun i j => ?_, fun b k n hn => ?_, fun k hk => ?_,
    fun hM hρ hR h1 h2 F A hA hF k => ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hij
    · have h := hcoef false j (j - i)
      rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, zero_sub,
        show j - (j - i) = i by omega, Bool.not_false,
        show ((j - i : ℕ) : ℤ) = (j : ℤ) - i by omega, neg_sub] at h
      rw [h, neg_add_cancel, if_neg (by omega)]
    · have h := hcoef false i 0
      have h' := hcoef true i 0
      simp only [Nat.cast_zero, neg_zero, if_neg (by omega : ¬(1 ≤ 0 ∧ 0 ≤ i)), sub_zero] at h h'
      rw [sub_self, h, h']
      by_cases hi : i = 0 <;> simp [hi]
    · have h := hcoef true i (i - j)
      rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, zero_sub,
        show i - (i - j) = j by omega, Bool.not_true,
        show ((i - j : ℕ) : ℤ) = (i : ℤ) - j by omega, neg_sub] at h
      rw [h, add_neg_cancel, if_neg (by omega)]
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = -(N : ℤ) := ⟨n.natAbs, by omega⟩
    rw [hcoef b k N, if_neg (show ¬(1 ≤ N ∧ N ≤ k) by omega), sub_zero]
    split_ifs with hk
    · exact h₀ b N (by omega)
    · rfl
  · show u (fun _ => k) ∈ _
    rw [hu, if_neg (fun h => by have := (hk0 k).1 h; omega), zero_sub]
    refine Submodule.neg_mem _ (sum_mem fun b _ => sum_mem fun n hn =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    rcases b with ⟨⟨⟩, _ | _⟩
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr ⟨n, hn, rfl⟩
  · simpa using hbd hM hρ hR (fun b => h1 b.2) (fun b n b' N => h2 b.2 n b'.2 N) F A hA
      (fun b => hF b.2) fun _ => k

end FarTopology.ConformalBlocks

end
