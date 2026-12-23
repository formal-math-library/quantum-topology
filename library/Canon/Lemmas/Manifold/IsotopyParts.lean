/-
Isotopies in disjoint sets and diffeomorphisms from families.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Manifold.CompactIsotopy

/-!
# Parts of an isotopy

An isotopy that moves points of disjoint closed sets only keeps each of them, because the path of a
point is connected.  So its stages can be used at different times in different sets: a smooth family
of diffeomorphisms which keeps a function gives one diffeomorphism, whose time is this function.

## Main results

* `Manifold.IsCompactlySupportedIsotopy.apply_mem_iff`
* `Manifold.exists_diffeomorph_apply_self`
-/

open Set Function
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **An isotopy in disjoint closed sets** keeps each of them. -/
theorem IsCompactlySupportedIsotopy.apply_mem_iff {ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hψ : IsCompactlySupportedIsotopy I ψ) {ι : Type*} [Finite ι] {K : ι → Set M}
    (hK : ∀ i, IsClosed (K i)) (hd : Pairwise (Disjoint on K))
    (hψK : ∀ t x, (∀ i, x ∉ K i) → ψ t x = x) (t : ℝ) {x : M} {i : ι} : ψ t x ∈ K i ↔ x ∈ K i := by
  have hc (x : M) : Continuous fun t => ψ t x :=
    hψ.1.continuous.comp (continuous_id.prodMk continuous_const)
  have key (x : M) (i : ι) (hx : x ∈ K i) : ψ t x ∈ K i := by
    have h1 (s : ℝ) : ∃ j, ψ s x ∈ K j := by
      by_contra! h
      have h2 : ψ s x = x := (ψ s).injective (hψK s _ h)
      exact h i (h2.symm ▸ hx)
    have h2 : {s | ψ s x ∈ K i}ᶜ = ⋃ j : {j // j ≠ i}, {s | ψ s x ∈ K j} := by
      ext s
      refine ⟨fun hs => ?_, fun hs hs' => ?_⟩
      · obtain ⟨j, hj⟩ := h1 s
        exact mem_iUnion.2 ⟨⟨j, fun h => hs (h ▸ hj)⟩, hj⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hs
        exact disjoint_left.1 (hd j.2) hj hs'
    have h3 : IsClopen {s | ψ s x ∈ K i} := by
      refine ⟨(hK i).preimage (hc x), isClosed_compl_iff.1 ?_⟩
      rw [h2]
      exact isClosed_iUnion_of_finite fun j => (hK j).preimage (hc x)
    have h4 : (0 : ℝ) ∈ {s | ψ s x ∈ K i} := by
      show ψ 0 x ∈ K i
      rwa [hψ.2.1]
    exact (h3.eq_univ ⟨0, h4⟩).ge (mem_univ t)
  refine ⟨fun h => ?_, key x i⟩
  by_cases hx : ∃ j, x ∈ K j
  · obtain ⟨j, hj⟩ := hx
    obtain rfl : j = i := by_contra fun hji => disjoint_left.1 (hd hji) (key x j hj) h
    exact hj
  · push Not at hx
    rwa [hψK t x hx] at h

/-- **A smooth family of diffeomorphisms which keeps the function `u`** gives a diffeomorphism,
which moves a point at the time `u`. -/
theorem exists_diffeomorph_apply_self [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] {θ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => θ q.1 q.2) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (h : ∀ t x, u (θ t x) = u x) :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ M, ∀ x, Φ x = θ (u x) x := by
  have h1 (x : M) : u ((θ (u x)).symm x) = u x := by
    rw [← h (u x), Diffeomorph.apply_symm_apply]
  exact ⟨{
    toFun := fun x => θ (u x) x
    invFun := fun x => (θ (u x)).symm x
    left_inv := fun x => by
      show (θ (u (θ (u x) x))).symm (θ (u x) x) = x
      rw [h, Diffeomorph.symm_apply_apply]
    right_inv := fun x => by
      show θ (u ((θ (u x)).symm x)) ((θ (u x)).symm x) = x
      rw [h1, Diffeomorph.apply_symm_apply]
    contMDiff_toFun := hθ.comp (hu.prodMk contMDiff_id)
    contMDiff_invFun := fun x => (contMDiffAt_symm_family hθ (t := u x) (y := x)
      BoundarylessManifold.isInteriorPoint).comp x (f := fun x => (u x, x))
        (hu.prodMk contMDiff_id x) }, fun _ => rfl⟩

end Manifold
