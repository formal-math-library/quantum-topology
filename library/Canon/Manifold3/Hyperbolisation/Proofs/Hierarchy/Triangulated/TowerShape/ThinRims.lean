/-
Rims that do not separate what is near them.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Thin rims

A thin set has dense complement and does not separate small open sets, so neither does a part of
it.  The ends of a segment are thin, a product has as thin rim what lies over a thin rim of a
factor, and in a disjoint union thinness is checked on the parts.

## Main definitions and results

* `Manifold3.Hyperbolisation.IsThin B`.
* `Manifold3.Hyperbolisation.IsThin.exists_nhds_isPreconnected`: for every part of `B`.
* `Manifold3.Hyperbolisation.isThin_Icc`, `Manifold3.Hyperbolisation.IsThin.prod`,
  `Manifold3.Hyperbolisation.IsThin.sigma`.

This file contains an auxiliary definition and lemmas only.
-/

open Set Function Topology Filter

namespace Manifold3.Hyperbolisation

/-- The complement is dense and connected in arbitrarily small open sets about each point. -/
def IsThin {X : Type*} [TopologicalSpace X] (B : Set X) : Prop :=
  Dense Bᶜ ∧ ∀ m, ∀ U ∈ 𝓝 m, ∃ V, IsOpen V ∧ m ∈ V ∧ V ⊆ U ∧ IsPreconnected (V \ B)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A part of a thin set has dense complement. -/
theorem IsThin.dense_compl {B T : Set X} (hB : IsThin B) (hT : T ⊆ B) : Dense Tᶜ :=
  hB.1.mono (compl_subset_compl.2 hT)

/-- A part of a thin set separates nothing small. -/
theorem IsThin.exists_nhds_isPreconnected {B T : Set X} (hB : IsThin B) (hT : T ⊆ B) (m : X) :
    ∀ U ∈ 𝓝 m, ∃ V ∈ 𝓝 m, V ⊆ U ∧ IsPreconnected (V \ T) := fun U hU => by
  obtain ⟨V, hV, hm, hVU, hc⟩ := hB.2 m U hU
  refine ⟨V, hV.mem_nhds hm, hVU, hc.subset_closure (sdiff_subset_sdiff_right hT) ?_⟩
  exact sdiff_subset.trans fun x hx =>
    closure_mono (sdiff_eq V B).ge (hV.inter_closure ⟨hx, hB.1 x⟩)

/-- Nothing is thin in a locally connected space. -/
theorem isThin_empty [LocallyConnectedSpace X] : IsThin (∅ : Set X) := by
  refine ⟨by simp, fun m U hU => ?_⟩
  obtain ⟨V, ⟨hV, hm, hc⟩, hVU⟩ :=
    (LocallyConnectedSpace.open_connected_basis m).mem_iff.1 hU
  exact ⟨V, hV, hm, hVU, by simpa using hc.isPreconnected⟩

/-- The ends of a segment are thin. -/
theorem isThin_Icc : IsThin {t : Icc (-1 : ℝ) 1 | |(t : ℝ)| = 1} := by
  set B := {t : Icc (-1 : ℝ) 1 | |(t : ℝ)| = 1}
  have hsub : ∀ t : Icc (-1 : ℝ) 1, t ∉ B ↔ (t : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t => by
    show ¬ |(t : ℝ)| = 1 ↔ _
    rw [mem_Ioo, ← abs_lt]
    exact ⟨fun h => (abs_le.2 t.2).lt_of_ne h, fun h => h.ne⟩
  have hval : ∀ J : Set ℝ, Subtype.val '' (Subtype.val ⁻¹' J \ B) = J ∩ Ioo (-1 : ℝ) 1 := fun J => by
    ext x
    exact ⟨fun ⟨t, ht, e⟩ => e ▸ ⟨ht.1, (hsub t).1 ht.2⟩,
      fun hx => ⟨⟨x, Ioo_subset_Icc_self hx.2⟩, ⟨hx.1, (hsub _).2 hx.2⟩, rfl⟩⟩
  refine ⟨fun t => closure_subtype.2 ?_, fun m U hU => ?_⟩
  · rw [show (Subtype.val '' Bᶜ : Set ℝ) = univ ∩ Ioo (-1 : ℝ) 1 by
      rw [← hval univ]; simp [compl_eq_univ_sdiff]]
    rw [univ_inter, closure_Ioo (by norm_num)]
    exact t.2
  · obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨Subtype.val ⁻¹' Metric.ball (m : ℝ) ε, Metric.isOpen_ball.preimage
      continuous_subtype_val, Metric.mem_ball_self hε, hεU, ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, hval]
    exact ((convex_ball _ _).inter (convex_Ioo _ _)).isPreconnected

/-- What lies over thin sets in a product is thin. -/
theorem IsThin.prod {B : Set X} {B' : Set Y} (hB : IsThin B) (hB' : IsThin B') :
    IsThin {z : X × Y | z.1 ∈ B ∨ z.2 ∈ B'} := by
  have h : {z : X × Y | z.1 ∈ B ∨ z.2 ∈ B'}ᶜ = Bᶜ ×ˢ B'ᶜ := by ext z; simp
  refine ⟨h ▸ hB.1.prod hB'.1, fun m U hU => ?_⟩
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨V₁, hV₁, hm₁, hs₁, hc₁⟩ := hB.2 m.1 U₁ hU₁
  obtain ⟨V₂, hV₂, hm₂, hs₂, hc₂⟩ := hB'.2 m.2 U₂ hU₂
  refine ⟨V₁ ×ˢ V₂, hV₁.prod hV₂, ⟨hm₁, hm₂⟩, (prod_mono hs₁ hs₂).trans hsub, ?_⟩
  rw [sdiff_eq, h, prod_inter_prod]
  exact hc₁.prod hc₂

/-- In a disjoint union thinness is checked on the parts. -/
theorem IsThin.sigma {ι : Type*} {B : Set X} (hB : IsThin B) :
    IsThin {z : Σ _ : ι, X | z.2 ∈ B} := by
  refine ⟨fun z => ?_, fun ⟨i, x⟩ U hU => ?_⟩
  · obtain ⟨i, x⟩ := z
    exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hy)
      (image_closure_subset_closure_image continuous_sigmaMk ⟨x, hB.1 x, rfl⟩)
  · obtain ⟨V, hV, hx, hVU, hc⟩ :=
      hB.2 x _ (continuous_sigmaMk.continuousAt.preimage_mem_nhds hU)
    refine ⟨Sigma.mk i '' V, isOpenMap_sigmaMk _ hV, mem_image_of_mem _ hx,
      image_subset_iff.2 hVU, ?_⟩
    rw [show (Sigma.mk i '' V) \ {z : Σ _ : ι, X | z.2 ∈ B} = Sigma.mk i '' (V \ B) by
      ext ⟨j, y⟩
      constructor
      · rintro ⟨⟨w, hw, e⟩, hy⟩
        exact ⟨w, ⟨hw, fun hwB => hy (by rw [← e]; exact hwB)⟩, e⟩
      · rintro ⟨w, ⟨hw, hwB⟩, e⟩
        exact ⟨⟨w, hw, e⟩, by rw [← e]; exact hwB⟩]
    exact hc.image _ continuous_sigmaMk.continuousOn

end Manifold3.Hyperbolisation
