/-
Chain maps with an inverse in low degrees.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Equivalence

/-!
# Maps which are inverse in low degrees

## Main results

* `MonopoleFloer.isEquivalenceBelow_of_inverse`: a chain map with an inverse in low degrees is an
  equivalence there.
-/

open Finsupp

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {G G' : Type*} {N : ℤ}

/-- An inclusion of complexes which is onto in degrees up to `N` is injective on the homology in
degrees below `N`. -/
private theorem mem_range_of_lmapDomain {deg : G → ℤ} {δ : Module.End R (G →₀ R)} {deg' : G' → ℤ}
    {δ' V' : Module.End R (G' →₀ R)} (h' : IsGradedComplex deg' δ' V') {i : G → G'}
    (hi : Function.Injective i) (hid : ∀ x, deg' (i x) = deg x)
    (hiN : ∀ y, deg' y ≤ N → y ∈ Set.range i)
    (hiδ : ∀ x, lmapDomain R R i (δ x) = δ' (lmapDomain R R i x)) {x : G →₀ R}
    (hx : x ∈ supported R R {x | deg x < N}) (h : lmapDomain R R i x ∈ LinearMap.range δ') :
    x ∈ LinearMap.range δ := by
  obtain ⟨z, hz⟩ := h
  have h1 : δ' z ∈ supported R R {y | deg' y ∈ Set.Iio N} := by
    rw [hz]
    refine supported_mono ?_ ((lmapDomain_supported R R i _).le ⟨x, hx, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact (hid x).trans_lt hx
  obtain ⟨w, hw, hwz⟩ := h'.hasDegree_differential.exists_apply_eq h1
  have h2 : w ∈ (supported R R Set.univ).map (lmapDomain R R i) := by
    rw [lmapDomain_supported, Set.image_univ]
    exact supported_mono (fun y (hy : deg' y + -1 < N) => hiN y (by omega)) hw
  obtain ⟨v, -, rfl⟩ := h2
  exact ⟨v, mapDomain_injective hi ((hiδ v).trans (hwz.trans hz))⟩

/-- A chain map `f` which has an inverse in low degrees is an **equivalence** there.  The inverse
`g` has values in a complex which contains the source of `f` and is equal to it in degrees up to
`N`, and `f'` extends `f` to that complex in the same way. -/
theorem isEquivalenceBelow_of_inverse {G₁ G₂ G₃ : Type*} {deg : G → ℤ}
    {δ V : Module.End R (G →₀ R)} {deg₁ : G₁ → ℤ} {δ₁ V₁ : Module.End R (G₁ →₀ R)}
    {deg₂ : G₂ → ℤ} {δ₂ V₂ : Module.End R (G₂ →₀ R)} (h₂ : IsGradedComplex deg₂ δ₂ V₂)
    {deg₃ : G₃ → ℤ} {δ₃ V₃ : Module.End R (G₃ →₀ R)} (h₃ : IsGradedComplex deg₃ δ₃ V₃)
    {i : G → G₂} (hi : Function.Injective i) (hid : ∀ x, deg₂ (i x) = deg x)
    (hiN : ∀ y, deg₂ y ≤ N → y ∈ Set.range i)
    (hiδ : ∀ x, lmapDomain R R i (δ x) = δ₂ (lmapDomain R R i x))
    {j : G₁ → G₃} (hj : Function.Injective j) (hjd : ∀ x, deg₃ (j x) = deg₁ x)
    (hjN : ∀ y, deg₃ y ≤ N → y ∈ Set.range j)
    (hjδ : ∀ x, lmapDomain R R j (δ₁ x) = δ₃ (lmapDomain R R j x))
    {f : (G →₀ R) →ₗ[R] (G₁ →₀ R)} (hf : HasDegree deg deg₁ 0 f) (hfδ : ∀ x, f (δ x) = δ₁ (f x))
    {g : (G₁ →₀ R) →ₗ[R] (G₂ →₀ R)} (hg : HasDegree deg₁ deg₂ 0 g)
    (hgδ : ∀ x, g (δ₁ x) = δ₂ (g x)) {f' : (G₂ →₀ R) →ₗ[R] (G₃ →₀ R)}
    (hV : ∀ x, δ x = 0 → f (V x) - V₁ (f x) ∈ LinearMap.range δ₁)
    (h : ∀ x, δ x = 0 → g (f x) - lmapDomain R R i x ∈ LinearMap.range δ₂)
    (h' : ∀ x, δ₁ x = 0 → f' (g x) - lmapDomain R R j x ∈ LinearMap.range δ₃)
    (hff : ∀ x, δ x = 0 → f' (lmapDomain R R i x) - lmapDomain R R j (f x) ∈ LinearMap.range δ₃) :
    IsEquivalenceBelow N deg δ V deg₁ δ₁ V₁ f where
  hasDegree := hf
  map_differential x _ := hfδ x
  mem_range x hx h0 hr := by
    obtain ⟨y, hy⟩ := hr
    refine mem_range_of_lmapDomain h₂ hi hid hiN hiδ hx ?_
    have h1 := h x h0
    rw [← hy, hgδ] at h1
    exact (Submodule.sub_mem_iff_right _ (LinearMap.mem_range_self _ _)).1 h1
  exists_sub_mem_range y hy h0 := by
    have h1 : g y ∈ (supported R R {x | deg x < N}).map (lmapDomain R R i) := by
      rw [lmapDomain_supported]
      refine hg.apply_mem (fun a (ha : deg₁ a < N) b hb => ?_) hy
      obtain ⟨x, rfl⟩ := hiN b (by omega)
      exact ⟨x, show deg x < N by rw [← hid]; omega, rfl⟩
    obtain ⟨x, hx, hxy⟩ := h1
    have hx0 : δ x = 0 := mapDomain_injective hi <| (hiδ x).trans <| by
      rw [hxy, ← hgδ, h0, map_zero, mapDomain_zero]
    refine ⟨x, hx, hx0, mem_range_of_lmapDomain h₃ hj hjd hjN hjδ (Submodule.sub_mem _
      (hf.apply_mem (fun a (ha : deg a < N) b hb => show deg₁ b < N by omega) hx) hy) ?_⟩
    have h2 := hff x hx0
    rw [hxy] at h2
    rw [map_sub]
    simpa using Submodule.sub_mem _ (h' y h0) h2
  map_action x _ h0 := hV x h0

end MonopoleFloer
