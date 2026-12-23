/-
Sums of generators in one cluster, under maps that keep the clusters.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterMaps

/-!
# Sums of generators in a cluster

If two sums of generators agree on one label up to a boundary, then so do their images under a map
that keeps the labels, up to terms of lower action.

## Main result

* `MonopoleFloer.IsClusterMap.exists_eq_add`
-/

open Finsupp

namespace MonopoleFloer

variable {R Λ B B' : Type*} [CommRing R] {A : Λ → ℝ} {a : ℝ} {lab : B → Λ} {lab' : B' → Λ}
  {deg : B → ℤ} {deg' : B' → ℤ} {G : (B →₀ R) →ₗ[R] (B' →₀ R)} {e : ℤ} {l : Λ}

/-- Generators of lower action have no part with the label `l` in their image. -/
private theorem apply_eq_zero_of_lt (hG : IsClusterMap A a lab deg lab' deg' e G) (hl : A l ≤ a)
    {x : B →₀ R} (hx : ∀ g, x g ≠ 0 → A (lab g) < A l) {g' : B'} (hg : lab' g' = l) :
    G x g' = 0 := by
  refine apply_eq_zero_of_forall fun g h1 => by_contra fun h2 => ?_
  have h3 := hx g h1
  rcases hG g (h3.le.trans hl) g' h2 with ⟨h4, -⟩ | ⟨h4, -⟩
  · rw [← h4, hg] at h3
    exact h3.false
  · rw [hg] at h4
    exact lt_asymm h3 h4

/-- The image of generators with the label `l` has this label, up to terms of lower action. -/
private theorem eq_or_lt_of_apply_ne_zero (hG : IsClusterMap A a lab deg lab' deg' e G)
    (hl : A l ≤ a) {w : B →₀ R} (hw : ∀ g, w g ≠ 0 → lab g = l) {g' : B'} (hg : G w g' ≠ 0) :
    lab' g' = l ∨ A (lab' g') < A l := by
  by_contra! h1
  refine hg (apply_eq_zero_of_forall fun g h2 => by_contra fun h3 => ?_)
  obtain rfl := hw g h2
  rcases hG g hl g' h3 with ⟨h4, -⟩ | ⟨h4, -⟩
  exacts [h1.1 h4, h1.2.not_gt h4]

/-- A map of clusters carries two sums which agree on the label `l`, up to a boundary, to two such
sums. -/
theorem IsClusterMap.exists_eq_add {δ : Module.End R (B →₀ R)} {δ' : Module.End R (B' →₀ R)}
    (hG : IsClusterMap A a lab deg lab' deg' 0 G) (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    (hδ' : IsClusterMap A a lab' deg' lab' deg' (-1) δ')
    (hc : ∀ g, A (lab g) ≤ a → G (δ (single g 1)) = δ' (G (single g 1))) (hl : A l ≤ a)
    {x y w : B →₀ R} (hx : ∀ g, x g ≠ 0 → lab g = l ∨ A (lab g) < A l)
    (hy : ∀ g, y g ≠ 0 → lab g = l ∨ A (lab g) < A l) (hw : ∀ g, w g ≠ 0 → lab g = l)
    (h : ∀ g, lab g = l → x g = y g + δ w g) : ∃ w' : B' →₀ R, (∀ g, w' g ≠ 0 → lab' g = l) ∧
      ∀ g, lab' g = l → G x g = G y g + δ' w' g := by
  classical
  have h1 : G (δ w) = δ' (G w) := eqOn_supported (f := G ∘ₗ δ) (g := δ' ∘ₗ G)
    (s := {g | lab g = l}) (fun g hg => hc g (hg.symm ▸ hl)) fun g hg => hw g (mem_support_iff.1 hg)
  refine ⟨(G w).filter fun g => lab' g = l, fun g hg => by_contra fun h2 =>
    hg (filter_apply_neg _ _ h2), fun g hg => ?_⟩
  have h2 : G (x - y - δ w) g = 0 := by
    refine apply_eq_zero_of_lt hG hl (fun g h2 => ?_) hg
    obtain h3 | h3 := eq_or_ne (lab g) l
    · exact absurd (by simp [h g h3]) h2
    · by_contra h4
      have h5 : x g = 0 := by_contra fun h5 => (hx g h5).elim h3 h4
      have h6 : y g = 0 := by_contra fun h6 => (hy g h6).elim h3 h4
      have h7 : δ w g = 0 := by_contra fun h7 =>
        (eq_or_lt_of_apply_ne_zero hδ hl hw h7).elim h3 h4
      exact h2 (by simp [h5, h6, h7])
  have h3 : δ' (G w - (G w).filter fun g => lab' g = l) g = 0 := by
    refine apply_eq_zero_of_lt hδ' hl (fun g h3 => ?_) hg
    obtain h4 | h4 := eq_or_ne (lab' g) l
    · exact absurd (by simp [h4]) h3
    · exact (eq_or_lt_of_apply_ne_zero hG hl hw fun h5 => h3 (by simp [h4, h5])).resolve_left h4
  rw [map_sub, map_sub, h1, sub_apply, sub_apply, sub_eq_zero] at h2
  rw [map_sub, sub_apply, sub_eq_zero] at h3
  rw [← h3, ← h2, add_sub_cancel]

end MonopoleFloer
