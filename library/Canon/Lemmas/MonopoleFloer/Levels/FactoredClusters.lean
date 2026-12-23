/-
Maps there and back between complexes with clusters of generators.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterInverse
import Canon.Lemmas.MonopoleFloer.Lines.HillMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Differential

/-!
# Maps there and back respect clusters

Let a chain map between the complexes of two data respect the clusters of their generators.  If
there are maps back and forth to larger complexes that are the inclusions up to homotopies, and the
larger complexes have no further generators of small action, then the chain map is an equivalence of
clusters.

## Main result

* `FurtherProofs.MonopoleKnot.CountedDatum.Enlargement.IsFactored.exists_isClusterEquiv`
-/

open Finsupp MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.CountedDatum.Enlargement

variable {N N' : CountedDatum} {X : N.Enlargement} {X' : N'.Enlargement} {η : ℝ} {F G H F' H'}
  {Λ : Type*} {A : Λ → ℝ} {a : ℝ} {l : N.CriticalClass → Λ} {deg : N.CriticalClass → ℤ}
  {l' : N'.CriticalClass → Λ} {deg' : N'.CriticalClass → ℤ} {l₁ : X.datum.CriticalClass → Λ}
  {l₁' : X'.datum.CriticalClass → Λ}

/-- The inclusion of the smaller complex is a chain map. -/
private theorem IsFactored.differential_map (h : X.IsFactored N' η F G H)
    (x : N.CriticalClass →₀ ℤ) : X.datum.differential (X.map x) = X.map (N.differential x) := by
  have h0 (N : CountedDatum) (x) : N.differential (N.differential x) = 0 :=
    LinearMap.congr_fun N.differential_comp_self x
  have h1 := congrArg X.datum.differential (h.comp_sub x)
  have h2 := h.comp_sub (N.differential x)
  rw [map_sub, map_add, h0 X.datum, zero_add] at h1
  rw [h0, map_zero, add_zero, h.map_differential, h.map_differential_right, ← h1] at h2
  exact (sub_right_injective h2).symm

/-- The generators of small action of the larger complex belong to the smaller one. -/
private theorem IsFactored.exists_retraction (h : X.IsFactored N' η F G H)
    (hl : ∀ g, A (l g) ≤ a ∨ A (l₁ (X.toClass g)) ≤ a → l₁ (X.toClass g) = l g)
    (hX : ∀ g, A (l₁ g) ≤ a → g ∈ range X.toClass) :
    ∃ p : (X.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (N.CriticalClass →₀ ℤ), (∀ x, p (X.map x) = x) ∧
      IsFilteredMap A a l₁ l p ∧ ∀ g, A (l₁ g) ≤ a → X.map (p (single g 1)) = single g 1 ∧
        p (X.datum.differential (single g 1)) = N.differential (p (single g 1)) := by
  have hi : Function.Injective X.toClass := .of_comp (f := Subtype.val) Subtype.val_injective
  have h1 := leftInverse_lcomapDomain_mapDomain (R := ℤ) (M := ℤ) X.toClass hi
  have h2 (g) : X.map (single g 1) = single (X.toClass g) 1 := mapDomain_single
  refine ⟨lcomapDomain X.toClass hi, h1, fun g hg g' h3 => ?_, fun g hg => ?_⟩
  · obtain rfl : X.toClass g' = g := by_contra fun h4 => h3 (single_eq_of_ne h4)
    rw [hl g' (.inr hg)]
  · obtain ⟨g, rfl⟩ := hX g hg
    rw [← h2, h.differential_map]
    exact ⟨congrArg _ (h1 _), (h1 _).trans (congrArg _ (h1 _).symm)⟩

/-- **There and back between complexes with clusters.** -/
theorem IsFactored.exists_isClusterEquiv (h : X.IsFactored N' η F G H)
    (h' : X'.IsFactored X.datum η G F' H')
    (hl : ∀ g, A (l g) ≤ a ∨ A (l₁ (X.toClass g)) ≤ a → l₁ (X.toClass g) = l g)
    (hl' : ∀ g, A (l' g) ≤ a ∨ A (l₁' (X'.toClass g)) ≤ a → l₁' (X'.toClass g) = l' g)
    (hX : ∀ g, A (l₁ g) ≤ a → g ∈ range X.toClass) (hX' : ∀ g, A (l₁' g) ≤ a → g ∈ range X'.toClass)
    (hδ : IsClusterMap A a l deg l deg (-1) N.differential)
    (hδ' : IsClusterMap A a l' deg' l' deg' (-1) N'.differential)
    (hF : IsClusterMap A a l deg l' deg' 0 F) (hG : IsFilteredMap A a l' l₁ G)
    (hF' : IsFilteredMap A a l₁ l₁' F') (hH : IsFilteredMap A a l l₁ H)
    (hH' : IsFilteredMap A a l' l₁' H') :
    ∃ F'', IsClusterEquiv A a l deg l' deg' N.differential N'.differential F F'' := by
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  obtain ⟨p, hp, hpA, hp1⟩ := h.exists_retraction hl hX
  obtain ⟨p', hp', hpA', hp1'⟩ := h'.exists_retraction hl' hX'
  have hG1 := hG.comp hpA
  have hF1 := hF.isFilteredMap
  have hL : IsFilteredMap A a l' l₁' (H' - (H' ∘ₗ F - F' ∘ₗ H) ∘ₗ p ∘ₗ G) :=
    hH'.sub (hG1.comp ((hF1.comp hH').sub (hH.comp hF')))
  have h0 {g} (hg : A (l' g) ≤ a) :
      p (G (N'.differential (single g 1))) = N.differential (p (G (single g 1))) := by
    rw [h.map_differential_right]
    exact hG.congr (X := p ∘ₗ X.datum.differential) (Y := N.differential ∘ₗ p)
      (fun g hg => (hp1 g hg).2) hg
  refine hδ.exists_isClusterEquiv (fun g _ => LinearMap.congr_fun N.differential_comp_self _) hδ'
    (fun g _ => LinearMap.congr_fun N'.differential_comp_self _) hF
    (fun g _ => h.map_differential _) hG1 (fun g hg => h0 hg) (hH.comp hpA) (fun g hg => ?_)
    (hL.comp hpA') fun g hg => ?_
  · have h1 := congrArg p (h.comp_sub (single g 1))
    rw [map_sub, hp, map_add] at h1
    exact h1.trans (congrArg (· + _) (hH.congr (X := p ∘ₗ X.datum.differential)
      (Y := N.differential ∘ₗ p) (fun g hg => (hp1 g hg).2) hg))
  · have h1 := h'.comp_sub (single g 1)
    have h2 := h'.comp_sub (F (p (G (single g 1))))
    have h3 := congrArg F' (h.comp_sub (p (G (single g 1))))
    have h4 := hG.congr (X := X.map ∘ₗ p) (Y := .id) (fun g hg => (hp1 g hg).1) hg
    rw [map_sub, map_add, h'.map_differential_right, show X.map (p (G _)) = _ from h4] at h3
    have h5 := hL.congr (X := p' ∘ₗ X'.datum.differential) (Y := N'.differential ∘ₗ p')
      (fun g hg => (hp1' g hg).2) hg
    refine .trans ?_ (congrArg (· + _) h5)
    refine (congrArg₂ (· - ·) (hp' _).symm (hp' _).symm).trans ?_
    rw [← map_sub]
    refine (congrArg p' ?_).trans (map_add p' _ _)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, h0 hg, map_sub, h.map_differential]
    linear_combination (norm := module) h1 - h2 + h3

end FurtherProofs.MonopoleKnot.CountedDatum.Enlargement
