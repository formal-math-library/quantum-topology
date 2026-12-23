/-
The homology of a complex whose action is a shift, and which lies in complexes whose distance grows.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Limit
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Complexes whose action is a shift

Let the action of a complex `C` be onto and lower levels by one, and let the part of `C` below the
level `a n` be a part of the complex `K n`.  Let the distance of `K n` from a complex `K₀` with
bounded levels grow less than `a n`.  Then a power of the action is zero on the homology of `K₀`, so
it is zero on that of `C`, whose classes have representatives of bounded levels, and `C` and `K₀`
have the same homology.

## Main definitions

* `MonopoleFloer.LevelComplex.IsShift C`: the action of `C` is onto and lowers levels by one.

## Main results

* `MonopoleFloer.LevelComplex.IsShift.exists_isHomologyEquiv`: the homology of `C`.
-/

open Filter

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {C K₀ K : LevelComplex N R} {S : Set ℤ} {k l : ℤ} {a : ℝ}

/-- The action of `C` is onto and lowers levels by one, and its kernel consists of the chains of
level zero. -/
structure IsShift (C : LevelComplex N R) : Prop where
  level_eq (x : C.Generator) (k l : ℤ) : C.level x k = C.level x l
  level_nonneg (x : C.Generator) (k : ℤ) : 0 ≤ C.level x k
  action_mem_iff {k : ℤ} {a : ℝ} (ha : -1 ≤ a) {x} (hx : x ∈ C.chains k) :
    C.action x ∈ C.chainsBelow (k - 2) a ↔ x ∈ C.chainsBelow k (a + 1)
  exists_action_eq {k : ℤ} {x} (hx : x ∈ C.chains (k - 2)) : ∃ y ∈ C.chains k, C.action y = x

theorem pow_action_differential (K : LevelComplex N R) (m : ℕ) (x : K.Generator →₀ R) :
    (K.action ^ m) (K.differential x) = K.differential ((K.action ^ m) x) :=
  DFunLike.congr_fun ((show Commute K.action K.differential from
    LinearMap.ext K.action_differential).pow_left m).eq x

theorem pow_action_mem_chains (m : ℕ) {x} (hx : x ∈ K.chains k) :
    (K.action ^ m) x ∈ K.chains (k - 2 * m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert action_mem_chains ih using 2
    push_cast
    ring

theorem chains_congr (K : LevelComplex N R) (h : (k : ZMod N) = l) : K.chains k = K.chains l := by
  rw [chains, chains, h]

namespace IsShift

variable (hU : C.IsShift)
include hU

theorem chainsBelow_congr (h : (k : ZMod N) = l) : C.chainsBelow k a = C.chainsBelow l a := by
  simp only [chainsBelow, h, hU.level_eq _ k l]

theorem pow_action_mem_iff (m : ℕ) (ha : -1 ≤ a) {x} (hx : x ∈ C.chains k) :
    (C.action ^ m) x ∈ C.chainsBelow (k - 2 * m) a ↔ x ∈ C.chainsBelow k (a + m) := by
  induction m generalizing k x with
  | zero => simp
  | succ m ih =>
    have h := ih (action_mem_chains hx)
    rw [hU.action_mem_iff (by linarith [m.cast_nonneg (α := ℝ)]) hx] at h
    rw [pow_succ, Module.End.mul_apply]
    push_cast
    rw [← add_assoc, ← h]
    ring_nf

theorem pow_action_eq_zero {m : ℕ} (ha : a < m) {x} (hx : x ∈ C.chainsBelow k a) :
    (C.action ^ m) x = 0 := by
  have h := (hU.pow_action_mem_iff m (le_max_right (a - m) (-1)) (C.chainsBelow_le _ _ hx)).2
    (C.chainsBelow_mono _ (by linarith [le_max_left (a - m) (-1)]) hx)
  by_contra h0
  obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.2 h0
  exact (max_lt (by linarith) (by norm_num)).not_ge ((hU.level_nonneg y _).trans (h hy).2)

theorem pow_action_mem_chainsBelow (m : ℕ) {x} (hx : x ∈ C.chainsBelow k a) :
    (C.action ^ m) x ∈ C.chainsBelow (k - 2 * m) a := by
  obtain ha | ha := lt_or_ge a m
  · rw [hU.pow_action_eq_zero ha hx]
    exact zero_mem _
  · have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    exact (hU.pow_action_mem_iff m (by linarith) (C.chainsBelow_le _ _ hx)).2
      (C.chainsBelow_mono _ (by linarith) hx)

theorem exists_pow_action_eq (m : ℕ) {x} (hx : x ∈ C.chains (k - 2 * m)) :
    ∃ y ∈ C.chains k, (C.action ^ m) y = x := by
  induction m generalizing k with
  | zero => exact ⟨x, by simpa using hx, rfl⟩
  | succ m ih =>
    obtain ⟨y, hy, rfl⟩ := ih (k := k - 2) (by convert hx using 2; push_cast; ring)
    obtain ⟨z, hz, rfl⟩ := hU.exists_action_eq hy
    exact ⟨z, hz, by rw [pow_succ, Module.End.mul_apply]⟩

/-- If a power of the action maps a chain to a boundary, the chain has a bounded level after the
addition of a boundary. -/
theorem exists_sub_mem {m : ℕ} {x} (hx : x ∈ C.chains k)
    (h : (C.action ^ m) x ∈ LinearMap.range C.differential) :
    ∃ y ∈ C.chains (k + 1), x - C.differential y ∈ C.chainsBelow k (m - 1) := by
  obtain ⟨z, hz, h1⟩ := exists_mem_chains_of_mem_range (pow_action_mem_chains m hx) h
  obtain ⟨y, hy, rfl⟩ := hU.exists_pow_action_eq (k := k + 1) m (by convert hz using 2; ring)
  refine ⟨y, hy, ?_⟩
  have h2 : x - C.differential y ∈ C.chains k :=
    sub_mem hx (by simpa using differential_mem_chains hy)
  rw [sub_eq_neg_add, ← hU.pow_action_mem_iff m le_rfl h2, map_sub, pow_action_differential, h1,
    sub_self]
  exact zero_mem _

/-- If a power of the action vanishes on the homology, then boundaries of bounded levels are those
of chains of bounded levels. -/
theorem exists_differential_eq {m : ℕ}
    (hm : ∀ {k x}, x ∈ C.cycles k → (C.action ^ m) x ∈ LinearMap.range C.differential)
    (ha : 0 ≤ a) {x} (hx : x ∈ C.chainsBelow k a) (h : x ∈ LinearMap.range C.differential) :
    ∃ y ∈ C.chainsBelow (k + 1) (m + a), C.differential y = x := by
  obtain ⟨z, hz, rfl⟩ := exists_mem_chains_of_mem_range (C.chainsBelow_le _ _ hx) h
  have h1 := hU.pow_action_eq_zero (m := ⌊a⌋₊ + 1)
    (by push_cast; exact Nat.lt_floor_add_one a) hx
  rw [pow_action_differential] at h1
  obtain ⟨y, hy, h2⟩ := hU.exists_sub_mem (m := m + (⌊a⌋₊ + 1)) hz (by
    rw [pow_add, Module.End.mul_apply]
    exact hm ⟨h1, pow_action_mem_chains _ hz⟩)
  refine ⟨_, C.chainsBelow_mono _ ?_ h2, by rw [map_sub, C.differential_differential, sub_zero]⟩
  push_cast
  linarith [Nat.floor_le ha]

/-- Correspondences and chain maps commute with the powers of the action on the homology. -/
theorem comp_pow_action_sub_mem_range
    (hS : ∀ k : ℤ, ∃ j ∈ S, (j : ZMod N) = k ∧ j - 2 ∈ S ∧ j - 1 ∈ S ∧ j + 1 ∈ S) {J G} {c η : ℝ}
    (hJ : IsCorrespondence C K S a J) (hG : IsChainMap K K₀ S c η G) (m : ℕ) {x}
    (hx : x ∈ C.chainsBelow k a) (h : C.differential x = 0) :
    (G ∘ₗ J) ((C.action ^ m) x) - (K₀.action ^ m) ((G ∘ₗ J) x) ∈
      LinearMap.range K₀.differential := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨j, hj, hjk, hj2, hj1, -⟩ := hS (k - 2 * m)
    have h1 := hU.pow_action_mem_chainsBelow m hx
    rw [← hU.chainsBelow_congr hjk] at h1
    obtain ⟨z, -, hz⟩ := hJ.exists_comp_action_sub hG hj hj1 hj2 h1
      (by rw [← pow_action_differential, h, map_zero])
    refine ⟨z + K₀.action y, ?_⟩
    rw [map_add, ← hz, ← K₀.action_differential, hy, map_sub, sub_add_sub_cancel, pow_succ',
      pow_succ', Module.End.mul_apply, Module.End.mul_apply]

/-- If the action of `C` is a shift and a large part of `C` is a part of a complex close to `K₀`,
then a power of the action of `K₀` is zero on the homology. -/
theorem exists_pow_action_mem_range
    (hS : ∀ k : ℤ, ∃ j ∈ S, (j : ZMod N) = k ∧ j - 2 ∈ S ∧ j - 1 ∈ S ∧ j + 1 ∈ S) {J} {V η : ℝ}
    (hη : 0 ≤ η) (hcl : IsClose S (V + 2 * η) η K₀ K)
    (hV : ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V)
    (hC : ∀ (k : ℤ) b, ∀ x ∈ C.chainsBelow k b, C.differential x ∈ C.chainsBelow (k - 1) b)
    (hJ : IsCorrespondence C K S a J) (ha : V + η + 1 ≤ a) :
    ∃ m : ℕ, ∀ k, ∀ y ∈ K₀.cycles k, (K₀.action ^ m) y ∈ LinearMap.range K₀.differential := by
  obtain ⟨F, G, H, -, hF, hG, hH, -⟩ := hcl
  obtain ⟨m, hm⟩ := exists_nat_gt (V + η + 1)
  refine ⟨m, fun k y hy => ?_⟩
  obtain ⟨j, hj, hjk, -, hj1, hj'⟩ := hS k
  have hyj : y ∈ K₀.cycles j := ⟨hy.1, K₀.chains_congr hjk ▸ hy.2⟩
  obtain ⟨x, hx, hx0, h1⟩ := hJ.exists_eq_of_mem_cycles (hC j a) hj hj1 (by linarith)
    (hF.mem_chainsBelow hj (by linarith) (hV j hj hyj.2)) (hF.mem_cycles hj hj1 hyj).1
  have h2 := hU.comp_pow_action_sub_mem_range hS hJ hG m (C.chainsBelow_mono _ ha hx) hx0
  have h3 := congrArg (K₀.action ^ m) (hH.sub_eq_of_mem_cycles hj hj1 hj' hyj)
  rw [hU.pow_action_eq_zero hm hx, map_zero, zero_sub, neg_mem_iff, LinearMap.comp_apply, h1] at h2
  rw [map_sub, pow_action_differential, sub_eq_iff_eq_add, LinearMap.comp_apply] at h3
  rw [h3] at h2
  exact (Submodule.add_mem_iff_right _ (LinearMap.mem_range_self _ _)).1 h2

/-- **From subcomplexes to the whole complex**, for complexes `K n` whose distance from `K₀` grows,
but less than the levels up to which `C` is a part of `K n`.  The action of `C` is a shift. -/
theorem exists_isHomologyEquiv {K : ℕ → LevelComplex N R} {a : ℕ → ℝ}
    (hS : ∀ k : ℤ, ∃ j ∈ S, (j : ZMod N) = k ∧ j - 2 ∈ S ∧ j - 1 ∈ S ∧ j + 1 ∈ S)
    (hbdd : ∃ V, ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V)
    (hclose : ∀ V : ℝ, ∀ᶠ n in atTop, ∃ η ≥ 0, V + 2 * η ≤ a n ∧ IsClose S (V + 2 * η) η K₀ (K n))
    (hC : ∀ (k : ℤ) b, ∀ x ∈ C.chainsBelow k b, C.differential x ∈ C.chainsBelow (k - 1) b)
    (hJ : ∀ᶠ n in atTop, ∃ J, IsCorrespondence C (K n) S (a n) J) :
    ∃ a₁, ∀ b, ∃ T, IsHomologyEquiv C K₀ S a₁ b T := by
  obtain ⟨V₀, hV₀⟩ := hbdd
  have hV {V : ℝ} (h : V₀ ≤ V) : ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V :=
    fun k hk => (hV₀ k hk).trans (K₀.chainsBelow_mono k h)
  have hn (V b : ℝ) {r : ℝ} (hr : 0 ≤ r) : ∃ n J, ∃ η ≥ 0, V + 2 * η + r ≤ a n ∧ b ≤ a n ∧
      IsClose S (V + 2 * η) η K₀ (K n) ∧ IsCorrespondence C (K n) S (a n) J := by
    obtain ⟨n, ⟨η, hη, ha, hcl⟩, ⟨η', hη', hb, -⟩, J, hJ⟩ :=
      ((hclose (V + r)).and ((hclose b).and hJ)).exists
    exact ⟨n, J, η, hη, by linarith, by linarith, hcl.mono subset_rfl (by linarith) le_rfl, hJ⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ k, ∀ y ∈ K₀.cycles k,
      (K₀.action ^ m) y ∈ LinearMap.range K₀.differential := by
    obtain ⟨n, J, η, hη, ha, -, hcl, hJ⟩ := hn V₀ 0 zero_le_one
    exact hU.exists_pow_action_mem_range hS hη hcl hV₀ hC hJ (by linarith)
  -- this power of the action is zero on the homology of `C`
  have hCm {k : ℤ} {x} (hx : x ∈ C.cycles k) :
      (C.action ^ m) x ∈ LinearMap.range C.differential := by
    obtain ⟨b, hxb⟩ := exists_mem_chainsBelow_of_mem_chains hx.2
    obtain ⟨n, J, η, hη, ha, hb, hcl, hJ⟩ := hn (max V₀ (b + 1)) b zero_le_one
    obtain ⟨i, hi, hik, -, hi1, -⟩ := hS k
    obtain ⟨j, hj, hjk, -, hj1, hj'⟩ := hS (k - 2 * m)
    have hwb := hU.pow_action_mem_chainsBelow m hxb
    have hw0 : C.differential ((C.action ^ m) x) = 0 := by
      rw [← pow_action_differential, LinearMap.mem_ker.1 hx.1, map_zero]
    rw [← hU.chainsBelow_congr hik] at hxb
    rw [← hU.chainsBelow_congr hjk] at hwb
    have hxa := C.chainsBelow_mono _ hb hxb
    have hwa := C.chainsBelow_mono _ hb hwb
    have hcl' := hcl
    obtain ⟨F, G, -, H', hF, hG, -, hH'⟩ := hcl'
    have h1 := hm i _ (hG.mem_cycles hi hi1 (hJ.mem_cycles hi hi1 hxa hx.1))
    have h2 := hU.comp_pow_action_sub_mem_range hS hJ hG m hxa hx.1
    obtain ⟨z, -, hz⟩ := hJ.exists_differential_eq hη hcl (hV (le_max_left _ _)) hC ha hj hj1 hj'
      hwa ((K n).chainsBelow_mono _ (le_max_right _ _) (hJ.mem_chainsBelow hj hb hwb))
      (hH'.mem_range hF hG hj hj1 hj' (hJ.mem_cycles hj hj1 hwa hw0)
        ((Submodule.sub_mem_iff_left _ h1).1 h2))
    exact ⟨z, hz⟩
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
