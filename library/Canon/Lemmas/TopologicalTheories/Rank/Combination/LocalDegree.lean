/-
The degree of a chain at a point, measured through an embedded piece of an oriented space.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.Duality.OrientationGenerator

/-!
# Local degrees through an embedding

Let an open part `E` of an oriented space `S` be embedded in a space `M`.  Near a point of `E` a
chain of `M` is a multiple of the orientation of `S`; the multiple is the degree.  It is unique,
locally constant, and multiplies under maps that respect the embeddings.

## Main results

* `FarTopology.Rank.HasLocalDegree.exists_of_boundary_mem`,
  `FarTopology.Rank.HasLocalDegree.unique`.
* `FarTopology.Rank.HasLocalDegree.eq_of_isPreconnected`, `FarTopology.Rank.HasLocalDegree.map`.
-/

open CategoryTheory Set Topology
open AlgebraicTopology

noncomputable section

namespace FarTopology.Rank

variable {S M : Type} [TopologicalSpace S] [TopologicalSpace M] {E : Set S}

/-- The inclusion of a subset. -/
abbrev inclusionMap (E : Set S) : C(E, S) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The chain `zM` has the degree `d` at the point `x` of `E`: near `g x` it is the image of a
chain of `E` which near `x` is `d` times `zS` in `S`. -/
def HasLocalDegree (zS : singularChain S 3) (g : C(E, M)) (zM : singularChain M 3) (x : E)
    (d : ℤ) : Prop :=
  ∃ ξ : singularChain E 3, HomologousRel {g x}ᶜ (singularChainPush 3 g ξ) zM ∧
    HomologousRel {(x : S)}ᶜ (singularChainPush 3 (inclusionMap E) ξ) (d • zS)

namespace HasLocalDegree

variable {zS : singularChain S 3} {g : C(E, M)} {zM zM' : singularChain M 3} {x : E} {d d' : ℤ}

/-- The degree depends only on the class near the point. -/
theorem congr (h : HasLocalDegree zS g zM x d) (h' : HomologousRel {g x}ᶜ zM zM') :
    HasLocalDegree zS g zM' x d :=
  let ⟨ξ, h₁, h₂⟩ := h
  ⟨ξ, h₁.trans h', h₂⟩

/-- The degree of a multiple. -/
theorem zsmul (h : HasLocalDegree zS g zM x d) (k : ℤ) :
    HasLocalDegree zS g (k • zM) x (k * d) := by
  obtain ⟨ξ, h₁, h₂⟩ := h
  exact ⟨k • ξ, by rw [map_zsmul]; exact h₁.zsmul k,
    by rw [map_zsmul, ← smul_smul]; exact h₂.zsmul k⟩

/-- The degree is carried along maps that respect the embeddings and multiply the orientation
by `c`. -/
theorem map {S' M' : Type} [TopologicalSpace S'] [TopologicalSpace M'] {E' : Set S'}
    {zS' : singularChain S' 3} {g' : C(E', M')} (h : HasLocalDegree zS g zM x d) (F : C(S, S'))
    (hF : Function.Injective F) (hFE : MapsTo F E E') (H : C(M, M')) (hH : Function.Injective H)
    (hg : ∀ y : E, g' ⟨F y, hFE y.2⟩ = H (g y)) {c : ℤ}
    (hc : HomologousRel {F x}ᶜ (singularChainPush 3 F zS) (c • zS')) :
    HasLocalDegree zS' g' (singularChainPush 3 H zM) ⟨F x, hFE x.2⟩ (d * c) := by
  obtain ⟨ξ, h₁, h₂⟩ := h
  let f : C(E, E') := ⟨fun y => ⟨F y, hFE y.2⟩, by fun_prop⟩
  refine ⟨singularChainPush 3 f ξ, ?_, ?_⟩
  · rw [← singularChainPush_comp, show g'.comp f = H.comp g from ContinuousMap.ext hg,
      singularChainPush_comp, hg]
    have h := h₁.singularChainPush_compl hH
    rwa [image_singleton] at h
  · rw [← singularChainPush_comp, show (inclusionMap E').comp f = F.comp (inclusionMap E) from
      ContinuousMap.ext fun _ => rfl, singularChainPush_comp]
    have h := h₂.singularChainPush_compl hF
    rw [image_singleton, map_zsmul] at h
    rw [← smul_smul]
    exact h.trans (hc.zsmul d)

variable [T2Space S] [T2Space M] {OS : singularChain S 3 → S → Prop}

/-- A chain whose boundary misses the point has a degree there. -/
theorem exists_of_boundary_mem (hO : IsOrientation OS) (hzS : ∀ s, OS zS s)
    (hg : IsOpenEmbedding g) (zM : singularChain M 3) (x : E)
    (hb : singularChainBoundary M 3 zM ∈ singularChainsIn M {g x}ᶜ 2) :
    ∃ d, HasLocalDegree zS g zM x d := by
  obtain ⟨ξ, hξ, hξM⟩ := exists_homologousRel_singularChainPush hg (K := {x})
    (by rw [image_singleton]; exact isClosed_singleton) zM (by rwa [image_singleton])
  rw [image_singleton] at hξM
  have hξS : singularChainBoundary S 3 (singularChainPush 3 (inclusionMap E) ξ) ∈
      singularChainsIn S {(x : S)}ᶜ 2 := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ (T := {(x : S)}ᶜ)
      (fun y (hy : y ∈ ({x}ᶜ : Set E)) hyx => hy (Subtype.ext hyx)) hξ
  obtain ⟨d, hd⟩ := hO.exists_homologousRel_zsmul (by norm_num) (hzS x) _ hξS
  exact ⟨d, ξ, hξM.symm, hd⟩

/-- The degree is unique. -/
theorem unique (hO : IsOrientation OS) (hzS : ∀ s, OS zS s) (hg : IsOpenEmbedding g)
    (h : HasLocalDegree zS g zM x d)
    (h' : HasLocalDegree zS g zM x d') : d = d' := by
  obtain ⟨ξ, h₁, h₂⟩ := h
  obtain ⟨ξ', h₁', h₂'⟩ := h'
  have hd : HomologousRel {g x}ᶜ (singularChainPush 3 g (ξ - ξ')) 0 := by
    have h := h₁.add h₁'.neg
    rwa [add_neg_cancel, ← sub_eq_add_neg, ← map_sub] at h
  have hx : HomologousRel ({x}ᶜ : Set E) (ξ - ξ') 0 := homologousRel_compl_of_singularChainPush hg
    (by rw [image_singleton]; exact isClosed_singleton) (by rwa [image_singleton])
  have hS : HomologousRel {(x : S)}ᶜ ((d - d') • zS) 0 := by
    have h := hx.singularChainPush_compl (f := inclusionMap E) Subtype.val_injective
    rw [image_singleton, map_zero, map_sub] at h
    have h' := h₂.add h₂'.neg
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_smul] at h'
    exact h'.symm.trans h
  exact sub_eq_zero.1 (hO.eq_zero_of_homologousRel_zsmul (by norm_num) (hzS x) hS)

omit [T2Space M] in
/-- A chain of degree zero is zero near the point. -/
theorem homologousRel_zero (hE : IsOpen E) (h : HasLocalDegree zS g zM x 0)
    (hg : Function.Injective g) : HomologousRel {g x}ᶜ zM 0 := by
  obtain ⟨ξ, h₁, h₂⟩ := h
  rw [zero_smul] at h₂
  have hx : HomologousRel ({x}ᶜ : Set E) ξ 0 := homologousRel_compl_of_singularChainPush
    (f := inclusionMap E) hE.isOpenEmbedding_subtypeVal
    (by rw [image_singleton]; exact isClosed_singleton) (by rwa [image_singleton])
  have h := hx.singularChainPush_compl hg
  rw [image_singleton, map_zero] at h
  exact h₁.symm.trans h

/-- The degree is locally constant. -/
theorem eventually (h : HasLocalDegree zS g zM x d) :
    ∀ᶠ y in 𝓝 x, HasLocalDegree zS g zM y d := by
  obtain ⟨ξ, h₁, h₂⟩ := h
  have h₁' := ((isOpen_setOf_homologousRel_compl_singleton _ _).preimage g.continuous).mem_nhds
    (show x ∈ g ⁻¹' _ from h₁)
  have h₂' := ((isOpen_setOf_homologousRel_compl_singleton _ _).preimage
    (inclusionMap E).continuous).mem_nhds (show x ∈ inclusionMap E ⁻¹' _ from h₂)
  filter_upwards [h₁', h₂'] with y hy hy' using ⟨ξ, hy, hy'⟩

/-- On a preconnected set the degree of a cycle is constant. -/
theorem eq_of_isPreconnected (hO : IsOrientation OS) (hzS : ∀ s, OS zS s)
    (hc : IsPreconnected E) (hg : IsOpenEmbedding g)
    (hb : singularChainBoundary M 3 zM = 0) (h : HasLocalDegree zS g zM x d) (y : E) :
    HasLocalDegree zS g zM y d := by
  have : PreconnectedSpace E := isPreconnected_iff_preconnectedSpace.1 hc
  have hopen : ∀ k, IsOpen {y : E | HasLocalDegree zS g zM y k} := fun k =>
    isOpen_iff_mem_nhds.2 fun y hy => hy.eventually
  have hclosed : IsClosed {y : E | HasLocalDegree zS g zM y d} := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨k, hk⟩ := exists_of_boundary_mem hO hzS hg zM y
      (by rw [hb]; exact Submodule.zero_mem _)
    filter_upwards [hk.eventually] with w hw hwd
    exact hy (unique hO hzS hg hw hwd ▸ hk)
  exact Set.eq_univ_iff_forall.1 ((show IsClopen {y : E | HasLocalDegree zS g zM y d}
    from ⟨hclosed, hopen d⟩).eq_univ ⟨x, h⟩) y

end HasLocalDegree

end FarTopology.Rank
