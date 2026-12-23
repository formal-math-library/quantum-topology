/-
Closeness of complexes with levels in degrees of the same classes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Close

/-!
# Closeness in other degrees

The degrees of a complex with levels are classes modulo `N`.  So two complexes which are close in
finitely many degrees that represent all classes are close in all finite sets of degrees, if the
levels in degrees of one class have bounded distances.

## Main result

* `MonopoleFloer.LevelComplex.IsClose.of_degrees`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {K K' : LevelComplex N R} {S T : Set ℤ} {c η B : ℝ}

variable (K) in
private theorem chains_congr {k l : ℤ} (h : (k : ZMod N) = l) : K.chains k = K.chains l := by
  rw [chains, chains, h]

private theorem cast_add {k l : ℤ} (h : (k : ZMod N) = l) (n : ℤ) :
    ((k + n : ℤ) : ZMod N) = (l + n : ℤ) := by
  push_cast
  rw [h]

/-- Chains in a degree and in another one of the same class. -/
private theorem mem_chainsBelow_of_abs_le {k l : ℤ} (hkl : (k : ZMod N) = l)
    (hB : ∀ x, K.degree x = k → |K.level x k - K.level x l| ≤ B) {a : ℝ} {x : K.Generator →₀ R}
    (hx : x ∈ K.chainsBelow k a) : x ∈ K.chainsBelow l (a + B) :=
  (supported_mono fun x hx => ⟨hx.1.trans hkl, by
    linarith [(abs_le.1 (hB x hx.1)).1, (hx.2 : K.level x k ≤ a)]⟩ :
      K.chainsBelow k a ≤ K.chainsBelow l (a + B)) hx

variable (hS : ∀ k ∈ S, ∃ l : ℤ, (k : ZMod N) = l ∧ l ∈ T ∧ l - 1 ∈ T ∧ l - 2 ∈ T ∧ l + 1 ∈ T)
  (hB : ∀ k ∈ S, ∀ l ∈ T, (k : ZMod N) = l → ∀ x, K.degree x = k → |K.level x k - K.level x l| ≤ B)
  (hB' : ∀ k ∈ S, ∀ l ∈ T, (k : ZMod N) = l →
    ∀ x, K'.degree x = k → |K'.level x k - K'.level x l| ≤ B)
include hS hB

include hB' in
private theorem IsChainMap.of_degrees {F} (h : IsChainMap K K' T c η F) (hB0 : 0 ≤ B) :
    IsChainMap K K' S c (η + 2 * B) F where
  mem_chains {k} hk x hx := by
    obtain ⟨l, hl, h0, h1, h2, h3⟩ := hS k hk
    rw [K.chains_congr hl] at hx
    rw [K'.chains_congr hl]
    exact h.mem_chains h0 hx
  map_differential {k} hk _ x hx := by
    obtain ⟨l, hl, h0, h1, h2, h3⟩ := hS k hk
    exact h.map_differential h0 h1 (K.chains_congr hl ▸ hx)
  map_action {k} hk _ _ x hx := by
    obtain ⟨l, hl, h0, h1, h2, h3⟩ := hS k hk
    obtain ⟨y, hy, h4⟩ := h.map_action h0 h1 h2 (x := x) ⟨hx.1, K.chains_congr hl ▸ hx.2⟩
    exact ⟨y, K'.chains_congr (cast_add hl (-1)) ▸ hy, h4⟩
  mem_chainsBelow {k} hk a ha x hx := by
    obtain ⟨l, hl, h0, h1, h2, h3⟩ := hS k hk
    have h4 := h.mem_chainsBelow h0 (a := a + B) (by linarith)
      (mem_chainsBelow_of_abs_le hl (hB k hk l h0 hl) hx)
    have h5 := mem_chainsBelow_of_abs_le hl.symm (fun x hx => (abs_sub_comm _ _).trans_le
      (hB' k hk l h0 hl x (hx.trans hl.symm))) h4
    exact K'.chainsBelow_mono _ (by linarith) h5

private theorem IsHomotopy.of_degrees {T₀ H} (h : IsHomotopy K T c (2 * η) T₀ H) (hB0 : 0 ≤ B) :
    IsHomotopy K S c (2 * (η + 2 * B)) T₀ H where
  mem_chains {k} hk _ x hx := by
    obtain ⟨l, hl, h0, h1, h2, h3⟩ := hS k hk
    rw [K.chains_congr hl] at hx
    rw [K.chains_congr (cast_add hl 1)]
    exact h.mem_chains h0 h3 hx
  sub_eq {k} hk _ _ x hx := by
    obtain ⟨l, hl, h0, h1, h2, h3⟩ := hS k hk
    exact h.sub_eq h0 h1 h3 (K.chains_congr hl ▸ hx)
  mem_chainsBelow {k} hk hk' a ha x hx := by
    obtain ⟨l, hl, h0, h1, h2, h3⟩ := hS k hk
    have h4 := h.mem_chainsBelow h0 h3 (a := a + B) (by linarith)
      (mem_chainsBelow_of_abs_le hl (hB k hk l h0 hl) hx)
    have h5 := mem_chainsBelow_of_abs_le (cast_add hl 1).symm (fun x hx =>
      (abs_sub_comm _ _).trans_le (hB _ hk' _ h3 (cast_add hl 1) x (hx.trans (cast_add hl 1).symm)))
        h4
    exact K.chainsBelow_mono _ (by linarith) h5

include hB' in
/-- **Closeness in degrees which represent all classes** is closeness in other degrees. -/
theorem IsClose.of_degrees (h : IsClose T c η K K') (hB0 : 0 ≤ B) :
    IsClose S c (η + 2 * B) K K' := by
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  exact ⟨F, G, H, H', hF.of_degrees hS hB hB' hB0, hG.of_degrees hS hB' hB hB0,
    hH.of_degrees hS hB hB0, hH'.of_degrees hS hB' hB0⟩

end MonopoleFloer.LevelComplex
