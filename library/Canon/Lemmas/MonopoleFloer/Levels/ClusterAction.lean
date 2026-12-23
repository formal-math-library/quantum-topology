/-
The action between clusters of generators.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterEquiv
import Canon.Lemmas.MonopoleFloer.Levels.ClusterReduction

/-!
# The action between clusters

A homotopy equivalence joins a complex to one that has single generators `s` and `t` with two given
labels. A map of the second complex that leads from `s` to `t`, up to terms of positive inner
degrees, gives a map between the clusters with these labels.

## Main result

* `MonopoleFloer.IsClusterEquiv.functional_apply`: **the action between clusters**.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R Λ G B : Type*} [CommRing R] {A : Λ → ℝ} {a b : ℝ} {lab : G → Λ} {deg : G → ℤ}
  {lab' : B → Λ} {deg' : B → ℤ} {δ : Module.End R (G →₀ R)} {δ' U : Module.End R (B →₀ R)}
  {F : (B →₀ R) →ₗ[R] (G →₀ R)} {F' : (G →₀ R) →ₗ[R] (B →₀ R)}

/-- The functional of a contraction vanishes in positive inner degrees. -/
theorem IsClusterContraction.functional_eq_zero {l : Λ} {i p h}
    (hp : IsClusterContraction lab deg δ l i p h) {v : G →₀ R}
    (hv : v ∈ lowerChains R A lab deg b 1) : p v = 0 := by
  refine eqOn_supported (f := p) (g := 0) (fun g hg => by_contra fun h0 => ?_) hv
  have h1 := (hp.functional_single h0).2
  have h2 := hg.2
  omega

/-- The map `U` between single generators `s` and `t`, seen through a homotopy equivalence. -/
theorem IsClusterEquiv.functional_apply (hδ' : IsClusterMap A a lab' deg' lab' deg' (-1) δ')
    (hF : IsClusterEquiv A a lab' deg' lab deg δ' δ F F')
    (hU : ∀ v ∈ lowerChains R A lab' deg' a 1, U v ∈ lowerChains R A lab' deg' a 1) {s t : B}
    (hs : A (lab' s) ≤ a) (hs0 : deg' s = 0) (hs1 : ∀ g, lab' g = lab' s → g = s)
    (ht : A (lab' t) ≤ a) (ht0 : deg' t = 0) {u : R}
    (hst : U (single s 1) - u • single t 1 ∈ lowerChains R A lab' deg' a 1) {l p h}
    (hp : IsClusterContraction lab deg δ l (innerPart lab' lab F (single t 1)) p h) :
    p (F (U (F' (innerPart lab' lab F (single s 1))))) = u := by
  have hF0 {v} (hv : v ∈ lowerChains R A lab' deg' a 1) : F v ∈ lowerChains R A lab deg a 1 := by
    simpa using hF.isClusterMap.map_mem_lowerChains le_rfl hv
  have hF1 {s : B} (hs : A (lab' s) ≤ a) (hs0 : deg' s = 0) :
      F (single s 1) - innerPart lab' lab F (single s 1) ∈ lowerChains R A lab deg a 1 := by
    intro g hg
    have hg := mem_support_iff.1 hg
    rw [sub_apply] at hg
    have h1 : lab g ≠ lab' s := fun h1 => hg (sub_eq_zero.2 (innerPart_single_apply h1).symm)
    rw [innerPart_single_apply_of_ne h1, sub_zero] at hg
    obtain ⟨h2, h3⟩ := (hF.isClusterMap s hs g hg).resolve_left fun h2 => h1 h2.1
    exact ⟨h2.le.trans hs, by omega⟩
  have hX {e : ℤ} (he : e ≠ 0) {X : Module.End R (B →₀ R)}
      (hX : IsClusterMap A a lab' deg' lab' deg' e X) :
      X (single s 1) ∈ lowerChains R A lab' deg' a (e + 1) := by
    intro g hg
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hX s hs g (mem_support_iff.1 hg)
    · rw [hs1 g h1] at h2
      omega
    · exact ⟨h1.le.trans hs, by omega⟩
  obtain ⟨H, hH, h1⟩ := hF.exists_homotopy
  have h2 : F' (innerPart lab' lab F (single s 1)) - single s 1 ∈
      lowerChains R A lab' deg' a 1 := by
    have h3 := hF.isClusterMap_inverse.map_mem_lowerChains le_rfl (hF1 hs hs0)
    rw [map_sub, add_zero] at h3
    have h4 := hδ'.map_mem_lowerChains le_rfl (hX one_ne_zero hH)
    have h5 := hH.map_mem_lowerChains le_rfl (hX (by norm_num) hδ')
    norm_num at h4 h5
    rw [← sub_sub_sub_cancel_left _ _ (F' (F (single s 1))), h1 s hs]
    exact sub_mem (add_mem h4 h5) h3
  have h3 := hp.functional_eq_zero (hF0 (hU _ h2))
  have h4 := hp.functional_eq_zero (hF0 hst)
  have h5 := hp.functional_eq_zero (hF1 ht ht0)
  rw [map_sub, map_sub, map_sub, sub_eq_zero] at h3
  rw [map_sub, map_sub, sub_eq_zero] at h4
  rw [map_sub, sub_eq_zero, hp.functional_chain] at h5
  rw [h3, h4, map_smul, map_smul, h5, smul_eq_mul, mul_one]

end MonopoleFloer
