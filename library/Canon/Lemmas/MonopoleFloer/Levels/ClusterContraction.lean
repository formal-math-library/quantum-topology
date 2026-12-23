/-
Clusters of generators with the homology of a point.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterMaps

/-!
# Contractions of clusters

Let a complex be homotopy equivalent to one that has a single generator with a given label, by maps
that respect the clusters of generators.  Then the cluster with this label has the homology of one
generator.

## Main definition

* `MonopoleFloer.IsClusterContraction lab deg δ l i p h`: the chain `i`, the functional `p` and the
  homotopy `h` contract the cluster of the label `l` to one generator.

## Main results

* `MonopoleFloer.isClusterContraction_innerPart`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R Λ G G' : Type*} [CommRing R] {A : Λ → ℝ} {a : ℝ} {lab : G → Λ} {deg : G → ℤ}
  {lab' : G' → Λ} {deg' : G' → ℤ} {l : Λ}

/-- The chain `i`, the functional `p` and the homotopy `h` contract the cluster of the label `l` to
one generator of inner degree zero. The differential of the cluster is the inner part of `δ`. -/
structure IsClusterContraction (lab : G → Λ) (deg : G → ℤ) (δ : Module.End R (G →₀ R)) (l : Λ)
    (i : G →₀ R) (p : (G →₀ R) →ₗ[R] R) (h : Module.End R (G →₀ R)) : Prop where
  chain_apply {g} (hg : i g ≠ 0) : lab g = l ∧ deg g = 0
  functional_single {g} (hg : p (single g 1) ≠ 0) : lab g = l ∧ deg g = 0
  homotopy_single {g} (hg : lab g = l) {g'} (h0 : h (single g 1) g' ≠ 0) :
    lab g' = l ∧ deg g' = deg g + 1
  functional_chain : p i = 1
  differential_chain : innerPart lab lab δ i = 0
  functional_differential {g} (hg : lab g = l) : p (innerPart lab lab δ (single g 1)) = 0
  smul_sub {g} (hg : lab g = l) : p (single g 1) • i - single g 1 =
    innerPart lab lab δ (h (single g 1)) + h (innerPart lab lab δ (single g 1))

/-- **Clusters are contractible** if the complex is homotopy equivalent, by maps that respect the
clusters, to one with a single generator `s` of the label in question. -/
theorem isClusterContraction_innerPart {δ : Module.End R (G →₀ R)} {δ' : Module.End R (G' →₀ R)}
    {F : (G' →₀ R) →ₗ[R] (G →₀ R)} {P : (G →₀ R) →ₗ[R] (G' →₀ R)} {H : Module.End R (G →₀ R)}
    {H' : Module.End R (G' →₀ R)} (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    (hδ' : IsClusterMap A a lab' deg' lab' deg' (-1) δ')
    (hF : IsClusterMap A a lab' deg' lab deg 0 F) (hP : IsClusterMap A a lab deg lab' deg' 0 P)
    (hH : IsClusterMap A a lab deg lab deg 1 H) (hH' : IsClusterMap A a lab' deg' lab' deg' 1 H')
    (hFδ : ∀ g, A (lab' g) ≤ a → F (δ' (single g 1)) = δ (F (single g 1)))
    (hPδ : ∀ g, A (lab g) ≤ a → P (δ (single g 1)) = δ' (P (single g 1)))
    (hFP : ∀ g, A (lab g) ≤ a →
      F (P (single g 1)) - single g 1 = δ (H (single g 1)) + H (δ (single g 1)))
    (hPF : ∀ g, A (lab' g) ≤ a →
      P (F (single g 1)) - single g 1 = δ' (H' (single g 1)) + H' (δ' (single g 1)))
    {s : G'} (hs : A (lab' s) ≤ a) (hs0 : deg' s = 0) (hs1 : ∀ g, lab' g = lab' s → g = s) :
    IsClusterContraction lab deg δ (lab' s) (innerPart lab' lab F (single s 1))
      (lapply s ∘ₗ innerPart lab lab' P) (innerPart lab lab H) := by
  -- no map changes the degree within the cluster of the second complex
  have h0 {e : ℤ} (he : e ≠ 0) {X : Module.End R (G' →₀ R)}
      (hX : IsClusterMap A a lab' deg' lab' deg' e X) : innerPart lab' lab' X (single s 1) = 0 := by
    refine Finsupp.ext fun g => by_contra fun h => ?_
    obtain ⟨h1, h2⟩ := hX.innerPart_single_apply_ne_zero hs h
    rw [hs1 g h1] at h2
    omega
  have hP1 {g : G} (hg : lab g = lab' s) : innerPart lab lab' P (single g 1) =
      innerPart lab lab' P (single g 1) s • single s 1 := by
    refine Finsupp.ext fun g' => ?_
    obtain rfl | h := eq_or_ne g' s
    · simp
    · rw [smul_apply, single_eq_of_ne h, smul_zero]
      exact innerPart_single_apply_of_ne fun h' => h (hs1 g' (h'.trans hg))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := hF.innerPart_single_apply_ne_zero hs hg
    exact ⟨h1, by omega⟩
  · intro g hg
    have h1 : lab' s = lab g := by_contra fun h1 => hg (innerPart_single_apply_of_ne h1)
    obtain ⟨-, h2⟩ := hP.innerPart_single_apply_ne_zero (h1 ▸ hs) hg
    exact ⟨h1.symm, by omega⟩
  · intro g hg g' h1
    obtain ⟨h2, h3⟩ := hH.innerPart_single_apply_ne_zero (hg ▸ hs) h1
    exact ⟨h2.trans hg, h3⟩
  · have h2 := innerPart_single_congr (lab := lab') (lab' := lab') (F := P ∘ₗ F - .id)
      (F' := δ' ∘ₗ H' + H' ∘ₗ δ') (hPF s hs)
    rw [innerPart_sub, innerPart_id, innerPart_add, LinearMap.sub_apply, LinearMap.add_apply,
      hH'.innerPart_comp_apply hδ' hs,
      hδ'.innerPart_comp_apply hH' hs, h0 one_ne_zero hH', h0 (by norm_num) hδ', map_zero, map_zero,
      add_zero, hF.innerPart_comp_apply hP hs, LinearMap.id_apply] at h2
    rw [LinearMap.comp_apply, sub_eq_zero.1 h2, lapply_apply, single_eq_same]
  · rw [← hF.innerPart_comp_apply hδ hs,
      ← innerPart_single_congr (F := F ∘ₗ δ') (F' := δ ∘ₗ F) (hFδ s hs),
      hδ'.innerPart_comp_apply hF hs,
      h0 (by norm_num) hδ', map_zero]
  · intro g hg
    have hg' : A (lab g) ≤ a := hg ▸ hs
    rw [LinearMap.comp_apply, ← hδ.innerPart_comp_apply hP hg',
      innerPart_single_congr (F := P ∘ₗ δ) (F' := δ' ∘ₗ P) (hPδ g hg'),
      hP.innerPart_comp_apply hδ' hg', hP1 hg, map_smul, h0 (by norm_num) hδ', smul_zero, map_zero]
  · intro g hg
    have hg' : A (lab g) ≤ a := hg ▸ hs
    have h2 := innerPart_single_congr (lab := lab) (lab' := lab) (F := F ∘ₗ P - .id)
      (F' := δ ∘ₗ H + H ∘ₗ δ) (hFP g hg')
    rw [innerPart_sub, innerPart_id, innerPart_add, LinearMap.sub_apply, LinearMap.add_apply,
      hH.innerPart_comp_apply hδ hg',
      hδ.innerPart_comp_apply hH hg', hP.innerPart_comp_apply hF hg', hP1 hg, map_smul] at h2
    exact h2

end MonopoleFloer
