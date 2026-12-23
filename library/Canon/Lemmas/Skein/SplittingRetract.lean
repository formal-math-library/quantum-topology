/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EmbeddingFamily
import Canon.Lemmas.Skein.SplittingPushLift
import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.Lemmas.Surface.EdgeGluingPuncture

/-!
# The splitting homomorphism of a surface with more punctures

Let `pr : S₀ → S` glue two boundary edges of the surface `S₀`, and let `Q` be a finite set of
interior points of `S₀`.  Suppose that `S₀` and `S` can be pushed off `Q` and
off its image: there are smooth families `Ψ₀ t` and `Ψ t` of injective orientation-preserving
self-maps of `S₀` and of `S`, compatible with `pr`, fixed near the boundary and near the seam,
starting at the identity, such that `Ψ₀ 1` misses `Q` and `Ψ 1` misses `pr '' Q`.

Then `pr` restricts to an edge gluing of the complements of `Q` and of `pr '' Q`, and the
stated skein modules of `S` and of `S₀` are retracts of those of the two complements,
compatibly with the splitting homomorphisms: the push `s` followed by the map `ι` that forgets
the punctures is the identity, and the splitting homomorphism of the complements after `s` is
the push `s₀` after the splitting homomorphism of `S`.  So injectivity of the splitting
homomorphism, with any coefficients, passes from the complements to `S`.

## Main statements

* `Skein.IsSplittingHom.exists_retract_of_push`: the restricted gluing and the retraction.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

universe u v

namespace Skein.IsSplittingHom

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

/-- **The retraction given by a push off finitely many points.**  Let `pr : S₀ → S` glue two
boundary edges of the surface `S₀`, let `Q` be a finite set of interior points of `S₀`, and let
`Ψ₀ t`, `Ψ t` be smooth families of injective orientation-preserving self-maps of `S₀` and `S`
with `pr ∘ Ψ₀ t = Ψ t ∘ pr`, fixed over an open set `N` that contains the seam and the boundary
of `S`, with `Ψ 0` the identity, `Ψ₀ 1` missing `Q` and `Ψ 1` missing `pr '' Q`.  Then `pr`
restricts to an edge gluing `prV` from the complement `V₀` of `Q` to the complement `V` of
`pr '' Q`, and for the splitting homomorphisms `θV` of `prV` and `θ` of `pr` there are linear
maps `s`, `s₀` and `ι` of stated skein modules with `ι ∘ s = id` and `θV ∘ s = s₀ ∘ θ`. -/
theorem exists_retract_of_push {R : Type v} [CommRing R] {r : Rˣ}
    (hpr : Surface.IsEdgeGluing o₀ o a b pr) {Q : Set S₀} (hQ : Q.Finite)
    (hQint : Q ⊆ (𝓡∂ 2).interior S₀)
    {Ψ₀ : ℝ → S₀ → S₀} {Ψ : ℝ → S → S} {N : Set S}
    (hΨ₀ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S₀ => Ψ₀ z.1 z.2))
    (hΨ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S => Ψ z.1 z.2))
    (hinj₀ : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (Ψ₀ t) ∧ o₀.Preserves o₀ (Ψ₀ t))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (Ψ t) ∧ o.Preserves o (Ψ t))
    (hN : IsOpen N) (haN : pr '' a ⊆ N) (hbN : (𝓡∂ 2).boundary S ⊆ N)
    (hfix : ∀ t, ∀ x ∈ N, Ψ t x = x) (hfix₀ : ∀ t z, pr z ∈ N → Ψ₀ t z = z)
    (h0 : ∀ x, Ψ 0 x = x) (hQ₀ : ∀ z, Ψ₀ 1 z ∉ Q) (hQ' : ∀ x, Ψ 1 x ∉ pr '' Q)
    (hcomm : ∀ t z, pr (Ψ₀ t z) = Ψ t (pr z))
    {V₀ : Opens S₀} {V : Opens S} {prV : V₀ → V} (hV₀ : (V₀ : Set S₀) = Qᶜ)
    (hV : (V : Set S) = (pr '' Q)ᶜ) (hprV : ∀ x, (prV x : S) = pr x) :
    Surface.IsEdgeGluing (o₀.restrictOpens V₀) (o.restrictOpens V) (Subtype.val ⁻¹' a)
        (Subtype.val ⁻¹' b) prV ∧
      ∀ (θV : StatedSkein (o.restrictOpens V) R r →ₐ[R] StatedSkein (o₀.restrictOpens V₀) R r)
        (θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r),
        IsSplittingHom (Subtype.val ⁻¹' a) (Subtype.val ⁻¹' b) prV θV →
        IsSplittingHom a b pr θ →
        ∃ (s : StatedSkein o R r →ₗ[R] StatedSkein (o.restrictOpens V) R r)
          (s₀ : StatedSkein o₀ R r →ₗ[R] StatedSkein (o₀.restrictOpens V₀) R r)
          (ι : StatedSkein (o.restrictOpens V) R r →ₗ[R] StatedSkein o R r),
          ι ∘ₗ s = LinearMap.id ∧ θV.toLinearMap ∘ₗ s = s₀ ∘ₗ θ.toLinearMap := by
  refine ⟨hpr.restrict_compl_finite hQ hQint hV₀ hV hprV, ?_⟩
  intro θV θ hθV hθ
  -- the pushes are embeddings of marked surfaces
  have hΨt : ∀ t ∈ Icc (0 : ℝ) 1,
      IsMarkedEmbedding o o ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S) (Ψ t) := fun t ht =>
    { contMDiff := hΨ.comp (contMDiff_const.prodMk contMDiff_id)
      injective := (hinj t ht).1
      preserves := (hinj t ht).2
      boundary := fun x hx => by rw [hfix t x (hbN hx)]; exact hx
      mapsTo := fun x hx => by rw [hfix t x (hbN hx)]; exact hx
      component := fun x hx y hy h => by rwa [hfix t x (hbN hx), hfix t y (hbN hy)] at h }
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbN₀ : ∀ z ∈ (𝓡∂ 2).boundary S₀, pr z ∈ N := fun z hz => by
    rcases (hpr.mem_boundary_iff z).1 hz with h | h
    · exact haN h
    · exact hbN h
  have hΨ₀1 : IsMarkedEmbedding o₀ o₀ ((𝓡∂ 2).boundary S₀) ((𝓡∂ 2).boundary S₀) (Ψ₀ 1) :=
    { contMDiff := hΨ₀.comp (contMDiff_const.prodMk contMDiff_id)
      injective := (hinj₀ 1 h1).1
      preserves := (hinj₀ 1 h1).2
      boundary := fun z hz => by rw [hfix₀ 1 z (hbN₀ z hz)]; exact hz
      mapsTo := fun z hz => by rw [hfix₀ 1 z (hbN₀ z hz)]; exact hz
      component := fun x hx y hy h => by
        rwa [hfix₀ 1 x (hbN₀ x hx), hfix₀ 1 y (hbN₀ y hy)] at h }
  have hmem : ∀ x, Ψ 1 x ∈ V := fun x => by
    show Ψ 1 x ∈ (V : Set S)
    rw [hV]
    exact hQ' x
  have hmem₀ : ∀ z, Ψ₀ 1 z ∈ V₀ := fun z => by
    show Ψ₀ 1 z ∈ (V₀ : Set S₀)
    rw [hV₀]
    exact hQ₀ z
  have hj := (hΨt 1 h1).codRestrict_opens hmem
  have hj₀ := hΨ₀1.codRestrict_opens hmem₀
  have hbV : (𝓡∂ 2).boundary S ⊆ V := fun x hx => by
    show x ∈ (V : Set S)
    rw [hV]
    rintro ⟨q, hq, rfl⟩
    exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
      (hpr.isInteriorPoint_apply (hQint hq)) hx
  have hi := isMarkedEmbedding_subtype_val_boundary o hbV
  obtain ⟨s, hs⟩ := StatedSkein.exists_linearMap_mapEmbedding (R := R) (r := r) hj
  obtain ⟨s₀, hs₀⟩ := StatedSkein.exists_linearMap_mapEmbedding (R := R) (r := r) hj₀
  obtain ⟨ι, hι⟩ := StatedSkein.exists_linearMap_mapEmbedding (R := R) (r := r) hi
  refine ⟨s, s₀, ι, ?_, ?_⟩
  · -- pushing and then forgetting the punctures is isotopic to the identity
    refine StatedSkein.linearMap_ext o R r fun T => ?_
    rw [LinearMap.comp_apply, hs, hι, LinearMap.id_apply]
    have h2 : (T.mapEmbedding hj).mapEmbedding hi = T.mapEmbedding (hΨt 1 h1) := by
      refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
      · rw [StatedTangle.mapEmbedding_fst, StatedTangle.mapEmbedding_fst,
          StatedTangle.mapEmbedding_fst, image_image]
        rfl
      · rw [StatedTangle.mapEmbedding_snd, StatedTangle.mapEmbedding_snd,
          StatedTangle.mapEmbedding_snd, image_image]
        rfl
    rw [h2]
    exact (StatedSkein.mk_eq_of_isotopic
      (StatedTangle.isotopicB_mapEmbedding_of_family hΨ hΨt h0 T)).symm
  · -- pushing commutes with splitting
    refine LinearMap.ext fun x => ?_
    exact apply_mapEmbedding_of_push hθ hθV hprV hj₀ hj
      (fun z => Subtype.ext ((hprV _).trans (hcomm 1 z))) hN haN (fun x hx => hfix 1 x hx)
      (fun z hz => hfix₀ 1 z hz) hs hs₀ x

end Skein.IsSplittingHom
