/-
Complexes with levels whose differential has the signs of the degrees.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Chains
import Canon.Lemmas.MonopoleFloer.Levels.SignUnits
import Mathlib.Algebra.Ring.Periodic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Signs of the degrees

The differential of a complex may have a sign that depends on the degree, as that of the dual of a
complex has.  This does not change the homology.

## Main definition

* `MonopoleFloer.LevelComplex.twist K hs`: the complex with the signs `s` of the degrees.

## Main results

* `MonopoleFloer.LevelComplex.IsClose.twist`
* `MonopoleFloer.LevelComplex.nonempty_totalHomology_twist_equiv`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {s : ZMod N → Rˣ} {S : Set ℤ} {c η : ℝ}

/-- Chains with the signs of their degrees. -/
def signMap (K : LevelComplex N R) (s : ZMod N → Rˣ) : Module.End R (K.Generator →₀ R) :=
  linearCombination R fun x => single x (s (K.degree x) : R)

variable {K K' : LevelComplex N R}

theorem signMap_apply (x : K.Generator →₀ R) (y : K.Generator) :
    K.signMap s x y = s (K.degree y) * x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => rw [map_add, add_apply, add_apply, h, h', mul_add]
  | single z r =>
    obtain rfl | h := eq_or_ne z y
    · simp [signMap, mul_comm]
    · simp [signMap, h]

theorem signMap_signMap [Fact (∀ u : Rˣ, u * u = 1)] (x : K.Generator →₀ R) :
    K.signMap s (K.signMap s x) = x := by
  ext y
  rw [signMap_apply, signMap_apply, ← mul_assoc, sign_mul_self, one_mul]

/-- On chains of one degree the signs are equal. -/
theorem signMap_of_mem {k : ZMod N} {x : K.Generator →₀ R}
    (hx : x ∈ supported R R {y | K.degree y = k}) : K.signMap s x = (s k : R) • x := by
  ext y
  rw [signMap_apply, smul_apply, smul_eq_mul]
  by_cases h : K.degree y = k
  · rw [h]
  · rw [(mem_supported' R x).1 hx y h, mul_zero, mul_zero]

/-- The signs of a map that changes the degrees. -/
private theorem signMap_map {f : Module.End R (K.Generator →₀ R)} {d : ZMod N}
    (hf : ∀ z, f (single z 1) ∈ supported R R {y | K.degree y = K.degree z - d})
    (x : K.Generator →₀ R) : K.signMap s (f x) = f (K.signMap (fun k => s (k - d)) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | single z r =>
    have h (r : R) : single z r = r • single z 1 := by simp
    rw [h, map_smul, map_smul, signMap_of_mem (hf z), map_smul,
      signMap_of_mem (single_mem_supported R _ rfl), map_smul, map_smul]

/-- The signs of boundaries. -/
theorem signMap_differential (x : K.Generator →₀ R) :
    K.signMap s (K.differential x) = K.differential (K.signMap (fun k => s (k - 1)) x) :=
  signMap_map K.differential_mem x

/-- The signs commute with the action. -/
theorem signMap_action (hs : Function.Periodic s 2) (x : K.Generator →₀ R) :
    K.signMap s (K.action x) = K.action (K.signMap s x) := by
  simpa only [hs.sub_eq] using signMap_map (s := s) K.action_mem x

/-- The complex with the signs `s` of the degrees in the differential. -/
def twist (K : LevelComplex N R) (hs : Function.Periodic s 2) : LevelComplex N R where
  __ := K
  differential := K.differential ∘ₗ K.signMap s
  differential_mem x := by
    rw [LinearMap.comp_apply, signMap_of_mem (single_mem_supported R _ rfl), map_smul]
    exact Submodule.smul_mem _ _ (K.differential_mem x)
  differential_differential x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, signMap_differential,
      K.differential_differential]
  action_differential x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, K.action_differential, signMap_action hs]

theorem twist_differential_single (hs : Function.Periodic s 2) (x y : K.Generator) :
    (K.twist hs).differential (single x 1) y =
      s (K.degree x) * K.differential (single x 1) y := by
  change K.differential (K.signMap s (single x 1)) y = _
  rw [signMap_of_mem (single_mem_supported R _ rfl), map_smul, smul_apply, smul_eq_mul]

theorem differential_signMap {k : ℤ} {x : K.Generator →₀ R} (hx : x ∈ K.chains k) :
    K.differential (K.signMap s x) = (s k : R) • K.differential x := by
  rw [signMap_of_mem hx, map_smul]

theorem IsChainMap.twist [Fact (∀ u : Rˣ, u * u = 1)] (hs : Function.Periodic s 2)
    {F : (K.Generator →₀ R) →ₗ[R] (K'.Generator →₀ R)} (h : IsChainMap K K' S c η F) :
    IsChainMap (K.twist hs) (K'.twist hs) S c η F where
  mem_chains := h.mem_chains
  map_differential {k} hk hk' (x : K.Generator →₀ R) (hx : x ∈ K.chains k) := by
    change F (K.differential (K.signMap s x)) = K'.differential (K'.signMap s (F x))
    rw [differential_signMap hx, differential_signMap (h.mem_chains hk hx), map_smul,
      h.map_differential hk hk' hx]
  map_action {k} hk hk' hk'' (x : K.Generator →₀ R) hx := by
    have hxk : x ∈ K.chains k := hx.2
    have h1 (k : ZMod N) : (s k : R) * s k = 1 := sign_mul_self _
    have hx0 : K.differential x = 0 := by
      have h0 : K.differential (K.signMap s x) = 0 := hx.1
      rw [differential_signMap hxk] at h0
      rw [← one_smul R (K.differential x), ← h1 k, mul_smul, h0, smul_zero]
    obtain ⟨y, hy, h2⟩ := h.map_action hk hk' hk'' ⟨hx0, hxk⟩
    refine ⟨(s ((k - 1 : ℤ) : ZMod N) : R) • y, Submodule.smul_mem _ _ hy, h2.trans ?_⟩
    change _ = K'.differential (K'.signMap s _)
    rw [map_smul, map_smul, differential_signMap hy, smul_smul, h1, one_smul]
  mem_chainsBelow := h.mem_chainsBelow

theorem IsHomotopy.twist [Fact (∀ u : Rˣ, u * u = 1)] (hs : Function.Periodic s 2)
    {T H : Module.End R (K.Generator →₀ R)} (h : IsHomotopy K S c η T H) :
    IsHomotopy (K.twist hs) S c η T (H ∘ₗ K.signMap fun k => s (k + 1)) := by
  have h1 {k : ℤ} {x : K.Generator →₀ R} (hx : x ∈ K.chains k) :
      (H ∘ₗ K.signMap fun k => s (k + 1)) x = (s ((k + 1 : ℤ) : ZMod N) : R) • H x := by
    rw [LinearMap.comp_apply, signMap_of_mem hx, map_smul, Int.cast_add, Int.cast_one]
  have h2 (k : ZMod N) : (s k : R) * s k = 1 := sign_mul_self _
  refine ⟨fun {k} hk hk' (x : K.Generator →₀ R) (hx : x ∈ K.chains k) => ?_,
    fun {k} hk hk' hk'' (x : K.Generator →₀ R) (hx : x ∈ K.chains k) => ?_,
    fun {k} hk hk' a ha (x : K.Generator →₀ R) (hx : x ∈ K.chainsBelow k a) => ?_⟩
  · change (H ∘ₗ K.signMap fun k => s (k + 1)) x ∈ K.chains (k + 1)
    rw [h1 hx]
    exact Submodule.smul_mem _ _ (h.mem_chains hk hk' hx)
  · change T x - x = K.differential (K.signMap s ((H ∘ₗ K.signMap fun k => s (k + 1)) x)) +
      (H ∘ₗ K.signMap fun k => s (k + 1)) (K.differential (K.signMap s x))
    rw [h.sub_eq hk hk' hk'' hx, differential_signMap hx, h1 hx, map_smul, map_smul, map_smul,
      differential_signMap (h.mem_chains hk hk'' hx), h1 (differential_mem_chains hx),
      sub_add_cancel, smul_smul, smul_smul, h2, h2, one_smul, one_smul]
  · change (H ∘ₗ K.signMap fun k => s (k + 1)) x ∈ K.chainsBelow (k + 1) (a + η)
    rw [h1 (K.chainsBelow_le _ _ hx)]
    exact Submodule.smul_mem _ _ (h.mem_chainsBelow hk hk' ha hx)

/-- **Close complexes** are close with the signs of the degrees. -/
theorem IsClose.twist [Fact (∀ u : Rˣ, u * u = 1)] (hs : Function.Periodic s 2)
    (h : IsClose S c η K K') :
    IsClose S c η (K.twist hs) (K'.twist hs) := by
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  exact ⟨F, G, _, _, hF.twist hs, hG.twist hs, hH.twist hs, hH'.twist hs⟩

/-- The signs of the degrees do not change the cycles. -/
theorem ker_differential_comp_signMap [Fact (∀ u : Rˣ, u * u = 1)] (K : LevelComplex N R) :
    LinearMap.ker (K.differential ∘ₗ K.signMap s) = LinearMap.ker K.differential := by
  have h : K.signMap s = K.signMap fun k => s (k - 1 + 1) := by simp only [sub_add_cancel]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, h,
    ← signMap_differential (s := fun k => s (k + 1))]
  exact ⟨fun h => by rw [← signMap_signMap (s := fun k => s (k + 1)) (K.differential x), h,
    map_zero], fun h => by rw [h, map_zero]⟩

/-- The signs of the degrees do not change the boundaries. -/
theorem range_differential_comp_signMap [Fact (∀ u : Rˣ, u * u = 1)] (K : LevelComplex N R) :
    LinearMap.range (K.differential ∘ₗ K.signMap s) = LinearMap.range K.differential :=
  LinearMap.range_comp_of_range_eq_top _ <| LinearMap.range_eq_top.2 fun x => ⟨_, signMap_signMap x⟩

/-- **The homology** does not depend on the signs of the degrees. -/
theorem nonempty_totalHomology_twist_equiv [Fact (∀ u : Rˣ, u * u = 1)] (K : LevelComplex N R)
    (hs : Function.Periodic s 2) :
    Nonempty ((K.twist hs).totalHomology ≃ₗ[R] K.totalHomology) := by
  have h1 := K.ker_differential_comp_signMap (s := s)
  have h2 := K.range_differential_comp_signMap (s := s)
  exact ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ h1) (by
    ext x
    refine ⟨?_, fun hx => ⟨⟨x.1, h1.ge x.2⟩, h2.ge hx, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact h2.le hy)⟩

/-- For even `N` there are alternating signs of the degrees. -/
theorem exists_sign (hN : Even N) : ∃ s : ZMod N → Rˣ, ∀ k, s (k - 1) = -s k := by
  have h (k : ZMod 2) : (-1 : Rˣ) ^ (k - 1).val = -(-1) ^ k.val := by
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ : (k - 1).val = 1 ∧ k.val = 0 ∨ (k - 1).val = 0 ∧ k.val = 1 := by
      decide +revert
    all_goals simp [h, h']
  refine ⟨fun k => (-1) ^ (ZMod.castHom hN.two_dvd (ZMod 2) k).val, fun k => ?_⟩
  change (-1 : Rˣ) ^ (ZMod.castHom hN.two_dvd (ZMod 2) (k - 1)).val = _
  rw [map_sub, map_one, h]

/-- Alternating signs are equal for degrees that differ by two. -/
theorem periodic_two (hs : ∀ k, s (k - 1) = -s k) : Function.Periodic s 2 := fun k => by
  have h := hs (k + 2)
  rw [add_sub_assoc, show (2 - 1 : ZMod N) = 1 by norm_num] at h
  rw [← neg_neg (s (k + 2)), ← h, ← hs, add_sub_cancel_right]

end MonopoleFloer.LevelComplex
