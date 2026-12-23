/-
Diffeomorphisms implanted into a manifold along a parametrisation which need not be injective.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Implanting a diffeomorphism which respects fibres

A map `q : N → M` which is a local diffeomorphism on an open set `W` of `N`, such as a covering of
part of `M`, need not be injective.  A diffeomorphism of `N` which preserves `W`, permutes the
fibres of `q` in `W` and moves no point over the complement of a closed subset of `q '' W` still
defines a diffeomorphism of `M`.

## Main result

* `Manifold.exists_diffeomorph_of_fibres`
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {q : N → M} {W : Set N} {K : Set M}

/-- A smooth self-map of `N` which preserves `W`, respects the fibres of `q` in `W` and moves no
point over the complement of the closed set `K` defines a smooth self-map of `M`. -/
theorem exists_contMDiff_of_fibres (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt J I ∞ q z) (hK : IsClosed K) (hKW : K ⊆ q '' W)
    {φ : N → N} (hφ : ContMDiff J J ∞ φ) (hmaps : MapsTo φ W W)
    (hfib : ∀ z ∈ W, ∀ z' ∈ W, q z = q z' → q (φ z) = q (φ z'))
    (hid : ∀ z ∈ W, q z ∉ K → φ z = z) :
    ∃ Φ : M → M, ContMDiff I I ∞ Φ ∧ (∀ z ∈ W, Φ (q z) = q (φ z)) ∧ ∀ x ∉ K, Φ x = x := by
  classical
  let Φ : M → M := fun x => if h : x ∈ q '' W then q (φ h.choose) else x
  have hΦ : ∀ z ∈ W, Φ (q z) = q (φ z) := fun z hz => by
    have h : q z ∈ q '' W := mem_image_of_mem q hz
    simp only [Φ, dif_pos h]
    exact hfib _ h.choose_spec.1 z hz h.choose_spec.2
  have hΦK : ∀ x ∉ K, Φ x = x := fun x hx => by
    by_cases h : x ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hΦ z hz, hid z hz hx]
    · exact dif_neg h
  refine ⟨Φ, fun x => ?_, hΦ, hΦK⟩
  by_cases hx : x ∈ K
  · obtain ⟨z, hz, rfl⟩ := hKW hx
    have hl := hq z hz
    have h0 : hl.localInverse (q z) = z := hl.localInverse_left_inv hl.localInverse_mem_target
    refine (((hq _ (hmaps hz)).contMDiffAt.comp z hφ.contMDiffAt).comp_of_eq
      hl.localInverse_contMDiffAt h0).congr_of_eventuallyEq ?_
    have hm : ∀ᶠ y in 𝓝 (q z), hl.localInverse y ∈ W :=
      hl.localInverse_contMDiffAt.continuousAt.eventually (by rw [h0]; exact hW.mem_nhds hz)
    filter_upwards [hm, hl.localInverse_eventuallyEq_right] with y hy hy'
    exact (congrArg Φ hy').symm.trans (hΦ _ hy)
  · exact contMDiffAt_id.congr_of_eventuallyEq
      (eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hΦK)

/-- **Diffeomorphisms implanted along fibres.** -/
theorem exists_diffeomorph_of_fibres (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt J I ∞ q z) (hK : IsClosed K) (hKW : K ⊆ q '' W)
    (φ : N ≃ₘ^∞⟮J, J⟯ N) (hmaps : ∀ z, φ z ∈ W ↔ z ∈ W)
    (hfib : ∀ z ∈ W, ∀ z' ∈ W, q (φ z) = q (φ z') ↔ q z = q z')
    (hid : ∀ z ∈ W, q z ∉ K → φ z = z) :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ M, (∀ z ∈ W, Φ (q z) = q (φ z)) ∧ ∀ x ∉ K, Φ x = x := by
  have hmaps' : MapsTo φ.symm W W := fun z hz => by
    rwa [← hmaps, φ.apply_symm_apply]
  obtain ⟨Φ, hΦ, h1, h2⟩ := exists_contMDiff_of_fibres hW hq hK hKW φ.contMDiff
    (fun z hz => (hmaps z).2 hz) (fun z hz z' hz' => (hfib z hz z' hz').2) hid
  obtain ⟨Ψ, hΨ, h3, h4⟩ := exists_contMDiff_of_fibres hW hq hK hKW φ.symm.contMDiff hmaps'
    (fun z hz z' hz' h => (hfib _ (hmaps' hz) _ (hmaps' hz')).1 (by simpa using h))
    fun z hz h => (congrArg φ.symm (hid z hz h)).symm.trans (φ.symm_apply_apply z)
  refine ⟨⟨⟨Φ, Ψ, fun x => ?_, fun x => ?_⟩, hΦ, hΨ⟩, h1, h2⟩ <;> by_cases hx : x ∈ q '' W
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [h1 z hz, h3 _ ((hmaps z).2 hz), φ.symm_apply_apply]
  · rw [h2 x fun h => hx (hKW h), h4 x fun h => hx (hKW h)]
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [h3 z hz, h1 _ (hmaps' hz), φ.apply_symm_apply]
  · rw [h4 x fun h => hx (hKW h), h2 x fun h => hx (hKW h)]

end Manifold
