/-
Complexes over a field whose action is a shift.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MatrixHomology
import Canon.Lemmas.MonopoleFloer.Levels.Shift
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Complexes over a field whose action is a shift

Let the action of a complex `C` be onto and lower levels by one, and let the parts of `C` of bounded
levels be parts of complexes whose distance from a complex `K₀` grows less than the levels.  Over a
field no action on these complexes is needed: if the homology of `K₀` is finite, then so is that of
`C`, and a power of the action vanishes there.

## Main results

* `MonopoleFloer.LevelComplex.IsClose.exists_sum_mem_range`: complexes close to a finite one have a
  finite homology.
* `MonopoleFloer.LevelComplex.IsShift.exists_isHomologyEquiv_of_field`: the homology of `C`.
-/

open Filter

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {F : Type*} [Field F] {C K₀ K : LevelComplex N F} {S : Set ℤ} {k : ℤ}

/-- **Finite homology.**  In a complex close to a finite one, cycles whose number is larger than
that of its generators have a linear relation in the homology. -/
theorem IsClose.exists_sum_mem_range [Finite K.Generator] {c η : ℝ} (h : IsClose S c η K₀ K)
    {m : ℕ} (hm : Nat.card K.Generator ≤ m) (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k + 1 ∈ S)
    {y : Fin (m + 1) → K₀.Generator →₀ F} (hy : ∀ i, y i ∈ K₀.cycles k) :
    ∃ r : Fin (m + 1) → F, r ≠ 0 ∧ ∑ i, r i • y i ∈ LinearMap.range K₀.differential := by
  obtain ⟨T, G, H, -, hT, hG, hH, -⟩ := h
  have := Fintype.ofFinite K.Generator
  have h1 : ¬LinearIndependent F fun i => T (y i) := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Module.finrank_finsupp_self, Fintype.card_fin, ← Nat.card_eq_fintype_card] at h1
    omega
  obtain ⟨r, hr, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h1
  refine ⟨r, fun h => hi (congrFun h i), ?_⟩
  have h2 := hH.sub_eq_of_mem_cycles hk hk' hk'' (x := ∑ i, r i • y i)
    (sum_mem fun i _ => Submodule.smul_mem _ _ (hy i))
  have h3 : T (∑ i, r i • y i) = 0 := by simpa only [map_sum, map_smul] using hr
  rw [LinearMap.comp_apply, h3, map_zero, zero_sub] at h2
  exact neg_mem_iff.1 ⟨_, h2.symm⟩

namespace IsShift

variable (hU : C.IsShift)
include hU

/-- If the homology of `C` is finite, a power of the action vanishes there. -/
theorem pow_action_mem_range (hN : N ≠ 0) {m : ℕ} (hm : ∀ y : Fin (m + 1) → C.Generator →₀ F,
      (∀ i, y i ∈ C.cycles k) → ∃ r : Fin (m + 1) → F, r ≠ 0 ∧
        ∑ i, r i • y i ∈ LinearMap.range C.differential) {x} (hx : x ∈ C.cycles k) :
    (C.action ^ (N * m)) x ∈ LinearMap.range C.differential := by
  have hU' (e : ℕ) {v} (hv : v ∈ LinearMap.range C.differential) :
      (C.action ^ e) v ∈ LinearMap.range C.differential := by
    obtain ⟨v, rfl⟩ := hv
    exact ⟨_, (C.pow_action_differential e v).symm⟩
  obtain ⟨r, hr, h1⟩ := hm (fun i => (C.action ^ (N * i)) x) fun i => by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, ← pow_action_differential, LinearMap.mem_ker.1 hx.1,
        map_zero]
    · rw [C.chains_congr (l := k - 2 * (N * i : ℕ)) (by push_cast; simp)]
      exact pow_action_mem_chains _ hx.2
  obtain ⟨i, hi, hi'⟩ := wellFounded_lt.has_min {i | r i ≠ 0} (Function.ne_iff.1 hr)
  obtain ⟨b, hb⟩ := exists_mem_chainsBelow_of_mem_chains hx.2
  obtain ⟨M, hM⟩ := exists_nat_gt b
  -- all larger powers of the action map the cycle to boundaries
  have h2 (n e : ℕ) (he : N * i ≤ e) (hn : M ≤ e + n) :
      (C.action ^ e) x ∈ LinearMap.range C.differential := by
    induction n using Nat.strong_induction_on generalizing e with
    | _ n ih =>
      obtain hn0 | hn0 := Nat.eq_zero_or_pos n
      · rw [hU.pow_action_eq_zero (hM.trans_le (Nat.cast_le.2 (by omega))) hb]
        exact zero_mem _
      · have h3 := hU' (e - N * i) h1
        rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h3
        have h4 : ∑ j ∈ Finset.univ.erase i, (C.action ^ (e - N * i))
            (r j • (C.action ^ (N * j)) x) ∈ LinearMap.range C.differential := by
          refine sum_mem fun j hj => ?_
          rw [map_smul, ← Module.End.mul_apply, ← pow_add]
          obtain h5 | h5 := lt_or_ge j i
          · rw [not_not.1 fun h => hi' j h h5, zero_smul]
            exact zero_mem _
          · have h6 : (i : ℕ) + 1 ≤ j := lt_of_le_of_ne h5 (Finset.ne_of_mem_erase hj).symm
            have h7 := Nat.mul_le_mul_left N h6
            rw [mul_add, mul_one] at h7
            exact Submodule.smul_mem _ _ (ih (n - 1) (by omega) _ (by omega) (by omega))
        have h5 := (Submodule.add_mem_iff_left _ h4).1 h3
        rwa [map_smul, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel he,
          Submodule.smul_mem_iff _ hi] at h5
  exact h2 M _ (Nat.mul_le_mul_left N (Nat.lt_succ_iff.1 i.2)) (by omega)

/-- **From subcomplexes to the whole complex**, over a field, for complexes `K n` whose distance
from `K₀` grows, but less than the levels up to which `C` is a part of `K n`. -/
theorem exists_isHomologyEquiv_of_field (hN : N ≠ 0) {K : ℕ → LevelComplex N F} {a : ℕ → ℝ}
    (hS : ∀ k : ℤ, ∃ j ∈ S, (j : ZMod N) = k ∧ j - 2 ∈ S ∧ j - 1 ∈ S ∧ j + 1 ∈ S)
    (hbdd : ∃ V, ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V)
    {L : LevelComplex N F} [Finite L.Generator] {c ζ : ℝ} (hL : IsClose S c ζ K₀ L)
    (hclose : ∀ V : ℝ, ∀ᶠ n in atTop, ∃ η ≥ 0, V + 2 * η ≤ a n ∧ IsClose S (V + 2 * η) η K₀ (K n))
    (hC : ∀ (k : ℤ) b, ∀ x ∈ C.chainsBelow k b, C.differential x ∈ C.chainsBelow (k - 1) b)
    (hJ : ∀ᶠ n in atTop, ∃ J, IsCorrespondence C.withoutAction (K n) S (a n) J) :
    ∃ a₁, ∀ b, ∃ T, IsHomologyEquiv C.withoutAction K₀ S a₁ b T := by
  obtain ⟨V₀, hV₀⟩ := hbdd
  have hV {V : ℝ} (h : V₀ ≤ V) : ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V :=
    fun k hk => (hV₀ k hk).trans (K₀.chainsBelow_mono k h)
  have hn (V b : ℝ) {r : ℝ} (hr : 0 ≤ r) : ∃ n J, ∃ η ≥ 0, V + 2 * η + r ≤ a n ∧ b ≤ a n ∧
      IsClose S (V + 2 * η) η K₀ (K n) ∧ IsCorrespondence C.withoutAction (K n) S (a n) J := by
    obtain ⟨n, ⟨η, hη, ha, hcl⟩, ⟨η', hη', hb, -⟩, J, hJ⟩ :=
      ((hclose (V + r)).and ((hclose b).and hJ)).exists
    exact ⟨n, J, η, hη, by linarith, by linarith, hcl.mono subset_rfl (by linarith) le_rfl, hJ⟩
  -- the homology of `C` is finite
  have hCm {k : ℤ} {x} (hx : x ∈ C.cycles k) :
      (C.action ^ (N * Nat.card L.Generator)) x ∈ LinearMap.range C.differential := by
    refine hU.pow_action_mem_range hN (fun y hy => ?_) hx
    choose b hb using fun i => exists_mem_chainsBelow_of_mem_chains (hy i).2
    obtain ⟨b', hb'⟩ := (Set.finite_range b).bddAbove
    obtain ⟨n, J, η, hη, ha, hbn, hcl, hJ⟩ := hn (max V₀ (b' + 1)) b' zero_le_one
    obtain ⟨j, hj, hjk, -, hj1, hj'⟩ := hS k
    have hyb (i) : y i ∈ C.chainsBelow j b' := by
      rw [hU.chainsBelow_congr hjk]
      exact C.chainsBelow_mono _ (hb' ⟨i, rfl⟩) (hb i)
    have hcl' := hcl
    obtain ⟨F, G, -, H', hF, hG, -, hH'⟩ := hcl'
    obtain ⟨r, hr, h1⟩ := hL.exists_sum_mem_range le_rfl hj hj1 hj' (y := fun i => G (J (y i)))
      fun i => hG.mem_cycles hj hj1
        (hJ.mem_cycles hj hj1 (C.chainsBelow_mono _ hbn (hyb i)) (hy i).1)
    refine ⟨r, hr, ?_⟩
    have hxb : ∑ i, r i • y i ∈ C.chainsBelow j b' :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hyb i)
    have hx0 : C.differential (∑ i, r i • y i) = 0 :=
      LinearMap.mem_ker.1 (sum_mem fun i _ => Submodule.smul_mem _ _ (hy i).1)
    have hxa := C.chainsBelow_mono _ hbn hxb
    have h2 : (G ∘ₗ J) (∑ i, r i • y i) = ∑ i, r i • G (J (y i)) :=
      (map_sum (G ∘ₗ J) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (G ∘ₗ J) _ _)
    obtain ⟨z, -, hz⟩ := hJ.exists_differential_eq hη hcl (hV (le_max_left _ _)) hC ha hj hj1 hj'
      hxa ((K n).chainsBelow_mono _ (le_max_right _ _) (hJ.mem_chainsBelow hj hbn hxb))
      (hH'.mem_range hF hG hj hj1 hj' (hJ.mem_cycles hj hj1 hxa hx0) (h2 ▸ h1))
    exact ⟨z, hz⟩
  set m := N * Nat.card L.Generator
  refine ⟨m - 1, fun b => ?_⟩
  have hVm : (m : ℝ) ≤ max V₀ m := le_max_right _ _
  set V := max V₀ m
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  obtain ⟨n, J, η, hη, ha, hb, hcl, hJ⟩ := hn V b (add_nonneg hm0 zero_le_one)
  refine (hJ.exists_isHomologyEquiv hη hcl (hV (le_max_left _ _)) hC (by linarith) (by linarith)
    (fun k _ _ _ x hx => hU.exists_sub_mem hx.2 (hCm hx)) fun k _ _ _ x hx h => ?_).imp
      fun T hT => hT.mono hb
  obtain ⟨y, hy, h1⟩ := hU.exists_differential_eq hCm (by linarith) hx h
  exact ⟨y, C.chainsBelow_mono _ (by linarith) hy, h1⟩

end IsShift

end MonopoleFloer.LevelComplex
