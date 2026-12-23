/-
The members of a family of tori and the union of the family.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Interface
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Clopen

/-!
# Families of disjoint tori

The members of a finite family of disjoint closed connected sets are the connected components of
its union. The uniqueness of decompositions is shown one isotopy at a time, as a diffeomorphism
carries a minimal decomposition to another.

## Main results

* `NormalSurfaces.TorusFamily.connectedComponentIn_sUnion_tori`: the tori are the components.
* `NormalSurfaces.TorusFamily.minimal_image`: a diffeomorphism keeps minimal decompositions.
* `NormalSurfaces.TorusFamily.carried_trans`: isotopies carrying sets onto each other compose.
-/

open scoped Manifold ContDiff
open Set Manifold3

namespace NormalSurfaces.TorusFamily

section Family

variable {X : Type*} [TopologicalSpace X] {𝒯 𝒯' : Set (Set X)}

/-- A member of a finite family of disjoint closed connected sets is a component of the union. -/
theorem connectedComponentIn_sUnion (hfin : 𝒯.Finite) (hdisj : 𝒯.PairwiseDisjoint id)
    (hcl : ∀ S ∈ 𝒯, IsClosed S) {T : Set X} (hT : T ∈ 𝒯) (hconn : IsPreconnected T) {x : X}
    (hx : x ∈ T) : connectedComponentIn (⋃₀ 𝒯) x = T := by
  refine Subset.antisymm (fun y hy => ?_)
    (hconn.subset_connectedComponentIn hx (subset_sUnion_of_mem hT))
  by_contra hyT
  obtain ⟨S, hS, hyS⟩ := connectedComponentIn_subset _ _ hy
  have hrest : IsClosed (⋃₀ (𝒯 \ {T})) := by
    rw [sUnion_eq_biUnion]
    exact hfin.sdiff.isClosed_biUnion fun S hS => hcl S hS.1
  have hcov : connectedComponentIn (⋃₀ 𝒯) x ⊆ T ∪ ⋃₀ (𝒯 \ {T}) := fun z hz => by
    obtain ⟨R, hR, hzR⟩ := connectedComponentIn_subset _ _ hz
    by_cases e : R = T
    · exact .inl (e ▸ hzR)
    · exact .inr ⟨R, ⟨hR, e⟩, hzR⟩
  obtain ⟨z, -, hzT, R, ⟨hR, hne⟩, hzR⟩ := isPreconnected_closed_iff.1
    isPreconnected_connectedComponentIn T _ (hcl T hT) hrest hcov
    ⟨x, mem_connectedComponentIn (subset_sUnion_of_mem hT hx), hx⟩
    ⟨y, hy, S, ⟨hS, fun e => hyT (e ▸ hyS)⟩, hyS⟩
  exact disjoint_left.1 (hdisj hR hT hne) hzR hzT

end Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {T : Set M} {𝒯 𝒯' : Set (Set M)}

/-- A torus of a decomposition is a component of the union of the tori. -/
theorem connectedComponentIn_sUnion_tori [T2Space M] (h : IsTorusDecomposition I 𝒯) (hT : T ∈ 𝒯)
    {x : M} (hx : x ∈ T) : connectedComponentIn (⋃₀ 𝒯) x = T :=
  connectedComponentIn_sUnion (finite h) (pairwiseDisjoint h)
    (fun _ hS => (isCompact (isIncompressibleTorus_of_mem h hS)).isClosed) hT
    (isConnected (isIncompressibleTorus_of_mem h hT)).isPreconnected hx

/-- A diffeomorphism keeps a decomposition without superfluous tori one without them. -/
theorem minimal_image [IsManifold I ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (φ : M ≃ₘ⟮I, I⟯ N) (h : IsTorusDecomposition I 𝒯)
    (hmin : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition I 𝒮) :
    IsTorusDecomposition I (Set.image φ '' 𝒯) ∧
      ∀ 𝒮 ⊂ Set.image φ '' 𝒯, ¬ IsTorusDecomposition I 𝒮 := by
  refine ⟨isTorusDecomposition_image φ h, fun 𝒮 hs h𝒮 => ?_⟩
  refine hmin (𝒯 ∩ Set.image φ ⁻¹' 𝒮) (ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun e => ?_⟩) ?_
  · exact hs.not_subset (image_subset_iff.2 fun R hR => ((Set.ext_iff.1 e R).2 hR).2)
  · have h' := isTorusDecomposition_image φ.symm h𝒮
    suffices he : Set.image φ.symm '' 𝒮 = 𝒯 ∩ Set.image φ ⁻¹' 𝒮 by rwa [he] at h'
    have hl : ∀ R : Set M, φ.symm '' (φ '' R) = R := fun R => by
      rw [image_image]
      simp
    ext R
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨Q, hQ, rfl⟩ := hs.subset hP
      rw [hl]
      exact ⟨hQ, hP⟩
    · exact fun hR => ⟨φ '' R, hR.2, hl R⟩

variable {A B C : Set M}

/-- An isotopy from the identity whose end carries a set onto another gives a smoothly ambient
isotopic copy of the inclusion with the other set as its range. -/
theorem carried_of_family [IsManifold I ∞ M] [T2Space M] (ψ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl I M ∞) (h1 : ψ 1 '' A = B) :
    ∃ g : A → M, Knot.SmoothAmbientIsotopic I Subtype.val g ∧ range g = B :=
  ⟨_, .of_family ψ hψ h0 rfl, by rw [range_comp, Subtype.range_coe, h1]⟩

/-- If `A` is carried onto `B` and `B` onto `C`, then `A` is carried onto `C`. -/
theorem carried_trans
    (h : ∃ g : A → M, Knot.SmoothAmbientIsotopic I Subtype.val g ∧ range g = B)
    (h' : ∃ g : B → M, Knot.SmoothAmbientIsotopic I Subtype.val g ∧ range g = C) :
    ∃ g : A → M, Knot.SmoothAmbientIsotopic I Subtype.val g ∧ range g = C := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨k, hk, rfl⟩ := h'
  refine ⟨k ∘ rangeFactorization g, hg.trans (hk.comp_right (rangeFactorization g)), ?_⟩
  rw [range_comp, rangeFactorization_surjective.range_eq, image_univ]

/-- If `A` is carried onto `B`, then `B` is carried onto `A`. -/
theorem carried_symm
    (h : ∃ g : A → M, Knot.SmoothAmbientIsotopic I Subtype.val g ∧ range g = B) :
    ∃ g : B → M, Knot.SmoothAmbientIsotopic I Subtype.val g ∧ range g = A := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨e, he⟩ := hg.exists_diffeomorph
  have hv : g ∘ (fun y : range g => rangeSplitting g y) = Subtype.val :=
    funext fun y => apply_rangeSplitting g y
  refine ⟨Subtype.val ∘ fun y : range g => rangeSplitting g y,
    hv ▸ hg.symm.comp_right _, ?_⟩
  have hsurj : Function.Surjective (rangeSplitting g) := fun a =>
    ⟨⟨g a, mem_range_self a⟩, Subtype.ext (e.injective (by
      have h := congrFun he (rangeSplitting g ⟨g a, mem_range_self a⟩)
      rw [Function.comp_apply, apply_rangeSplitting g ⟨g a, mem_range_self a⟩] at h
      exact h.trans (congrFun he a).symm))⟩
  rw [hsurj.range_comp, Subtype.range_coe]

end NormalSurfaces.TorusFamily
