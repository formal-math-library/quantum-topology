/-
Isotopies with compact support carried along open embeddings, and intersection numbers of
compact sets lying in an end of a space.
-/
import Canon.Lemmas.Surface.IntersectionValues
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Isotopies in an open piece, and ends

An isotopy with compact support of an open piece `Y` of a Hausdorff space `X` extends by the
identity to an isotopy with compact support of `X`.  An *end* of `X` is here an open embedding
`j` of a product `Y × ℝ`, `Y` compact, such that the part `j (Y × (-∞, c])` is closed in `X`:
for instance a punctured disc around a puncture of a surface, read in polar coordinates, or the
union of such discs around finitely many punctures.  A compact set lying in the closed part of
an end can be pushed further into the end, off any given compact set of `X`, so its geometric
intersection number with every compact set vanishes.

## Main results

* `Surface.extendThrough`, `Surface.continuous_extendThrough`: a self-map of `Y` carried to `X`
  and extended by the identity; its continuity, jointly with a parameter.
* `Surface.IsotopicWithCompactSupport.image_of_isOpenEmbedding`: isotopic sets of `Y` have
  isotopic images in `X`.
* `Surface.geometricIntersection_eq_zero_of_end`: a compact set in the closed part of an end
  has intersection number zero with every compact set.
* `Surface.geometricIntersection_eq_zero_of_puncturedPlane_end`: the same for an end given as an
  embedded punctured plane.
* `Surface.geometricIntersection_eq_zero_of_subset_ball`: a compact set in a punctured disc
  around a puncture of an open set of the plane.
-/

open Set Topology

namespace Surface

section Extension

variable {X Y : Type*}

/-- The self-map of `X` which is `j ∘ g ∘ j⁻¹` on the image of `j` and the identity elsewhere. -/
noncomputable def extendThrough (j : Y → X) (g : Y → Y) (x : X) : X :=
  open Classical in if h : x ∈ range j then j (g h.choose) else x

/-- On the image of an injective map `j`, the extension of `g` is `g` read through `j`. -/
theorem extendThrough_apply {j : Y → X} (hj : Function.Injective j) (g : Y → Y) (y : Y) :
    extendThrough j g (j y) = j (g y) := by
  have h : j y ∈ range j := mem_range_self y
  rw [extendThrough, dif_pos h, hj h.choose_spec]

/-- Off the image of `j`, the extension is the identity. -/
theorem extendThrough_of_notMem {j : Y → X} (g : Y → Y) {x : X} (hx : x ∉ range j) :
    extendThrough j g x = x :=
  dif_neg hx

/-- The extension of a map which is the identity off `S` is the identity off the image of
`S`. -/
theorem extendThrough_of_notMem_image {j : Y → X} (hj : Function.Injective j) {g : Y → Y}
    {S : Set Y} (hg : ∀ y, y ∉ S → g y = y) {x : X} (hx : x ∉ j '' S) :
    extendThrough j g x = x := by
  by_cases hr : x ∈ range j
  · obtain ⟨y, rfl⟩ := hr
    rw [extendThrough_apply hj, hg y fun hy => hx ⟨y, hy, rfl⟩]
  · exact extendThrough_of_notMem g hr

end Extension

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous family of self-maps of `Y`, all equal to the identity off one compact set,
extends through an open embedding of `Y` in a Hausdorff space to a continuous family of
self-maps of that space. -/
theorem continuous_extendThrough [T2Space X] {T : Type*} [TopologicalSpace T] {j : Y → X}
    (hj : IsOpenEmbedding j) {g : T → Y → Y} (hg : Continuous fun p : T × Y => g p.1 p.2)
    {S : Set Y} (hS : IsCompact S) (hsupp : ∀ t y, y ∉ S → g t y = y) :
    Continuous fun p : T × X => extendThrough j (g p.1) p.2 := by
  have hcl : IsClosed (j '' S) := (hS.image hj.continuous).isClosed
  have hφ : IsOpenEmbedding (Prod.map (id : T → T) j) := IsOpenEmbedding.id.prodMap hj
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hx : x ∈ range j
  · obtain ⟨y, rfl⟩ := hx
    have he : ((fun p : T × X => extendThrough j (g p.1) p.2) ∘ Prod.map (id : T → T) j) =
        fun p : T × Y => j (g p.1 p.2) := by
      funext p
      exact extendThrough_apply hj.injective _ _
    have h1 : ContinuousAt
        ((fun p : T × X => extendThrough j (g p.1) p.2) ∘ Prod.map (id : T → T) j) (t, y) := by
      rw [he]
      exact (hj.continuous.comp hg).continuousAt
    exact hφ.continuousAt_iff.1 h1
  · have hopen : IsOpen {p : T × X | p.2 ∉ j '' S} :=
      hcl.isOpen_compl.preimage continuous_snd
    have hmem : (t, x) ∈ {p : T × X | p.2 ∉ j '' S} :=
      fun h => hx (image_subset_range _ _ h)
    refine continuousAt_snd.congr ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact (extendThrough_of_notMem_image hj.injective (hsupp p.1) hp).symm

/-- Sets which are isotopic with compact support in `Y` have images under an open embedding of
`Y` in a Hausdorff space which are isotopic with compact support there: the isotopy is
extended by the identity. -/
theorem IsotopicWithCompactSupport.image_of_isOpenEmbedding [T2Space X] {j : Y → X}
    (hj : IsOpenEmbedding j) {K K' : Set Y} (h : IsotopicWithCompactSupport K K') :
    IsotopicWithCompactSupport (j '' K) (j '' K') := by
  obtain ⟨h, hc, h0, ⟨S, hS, hsupp⟩, h1⟩ := h
  have hsupp' : ∀ t y, y ∉ S → (h t).symm y = y := fun t y hy => by
    rw [Homeomorph.symm_apply_eq, hsupp t y hy]
  have hstage : ∀ g : Y ≃ₜ Y, (∀ y, y ∉ S → g y = y) → Continuous (extendThrough j g) :=
    fun g hgS => by
      have h1 : Continuous fun p : Unit × X => extendThrough j g p.2 :=
        continuous_extendThrough (T := Unit) hj (g := fun _ => g)
          (g.continuous.comp continuous_snd) hS fun _ => hgS
      have h2 : Continuous fun x : X => ((), x) := continuous_const.prodMk continuous_id
      exact h1.comp h2
  let H : unitInterval → X ≃ₜ X := fun t =>
    { toFun := extendThrough j (h t)
      invFun := extendThrough j (h t).symm
      left_inv := fun x => by
        by_cases hx : x ∈ range j
        · obtain ⟨y, rfl⟩ := hx
          rw [extendThrough_apply hj.injective, extendThrough_apply hj.injective,
            Homeomorph.symm_apply_apply]
        · rw [extendThrough_of_notMem (⇑(h t)) hx, extendThrough_of_notMem (⇑(h t).symm) hx]
      right_inv := fun x => by
        by_cases hx : x ∈ range j
        · obtain ⟨y, rfl⟩ := hx
          rw [extendThrough_apply hj.injective, extendThrough_apply hj.injective,
            Homeomorph.apply_symm_apply]
        · rw [extendThrough_of_notMem (⇑(h t).symm) hx, extendThrough_of_notMem (⇑(h t)) hx]
      continuous_toFun := hstage (h t) (hsupp t)
      continuous_invFun := hstage (h t).symm (hsupp' t) }
  have hH : ∀ t y, H t (j y) = j (h t y) := fun t y => extendThrough_apply hj.injective _ _
  refine ⟨H, continuous_extendThrough hj hc hS hsupp, ?_, ⟨j '' S, hS.image hj.continuous, ?_⟩, ?_⟩
  · ext x
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [hH, h0]
      rfl
    · exact extendThrough_of_notMem _ hx
  · intro t x hx
    exact extendThrough_of_notMem_image hj.injective (hsupp t) hx
  · rw [image_image, ← h1, image_image]
    exact image_congr fun y _ => hH 1 y

/-- **Compact sets in an end.**  Let `j` be an open embedding of a product `Y × ℝ`, `Y` compact,
in a Hausdorff space `X`, such that the image of `Y × (-∞, c]` is closed in `X`.  A compact
set `α` lying in that image has geometric intersection number zero with every compact set `β`
of `X`: a damped translation of the second factor pushes `α` further down the end, beyond the
part of `β` lying there. -/
theorem geometricIntersection_eq_zero_of_end [T2Space X] [CompactSpace Y] {j : Y × ℝ → X}
    (hj : IsOpenEmbedding j) {c : ℝ} (hcl : IsClosed (j '' {p : Y × ℝ | p.2 ≤ c}))
    {α β : Set X} (hα : IsCompact α) (hαj : α ⊆ j '' {p : Y × ℝ | p.2 ≤ c})
    (hβ : IsCompact β) : geometricIntersection α β = 0 := by
  have hαr : α ⊆ range j := hαj.trans (image_subset_range _ _)
  have hAc : IsCompact (j ⁻¹' α) :=
    (hj.toIsEmbedding.toIsInducing.isCompact_preimage_iff hαr).2 hα
  have hBc : IsCompact (j ⁻¹' (β ∩ j '' {p : Y × ℝ | p.2 ≤ c})) :=
    (hj.toIsEmbedding.toIsInducing.isCompact_preimage_iff
      (inter_subset_right.trans (image_subset_range _ _))).2 (hβ.inter_right hcl)
  obtain ⟨a, ha⟩ := (hAc.image continuous_snd).isBounded.exists_norm_le
  obtain ⟨b, hb⟩ := (hBc.image continuous_snd).isBounded.exists_norm_le
  obtain ⟨h, hc, h0, ⟨S, hS, hsupp⟩, h1⟩ := exists_cutoff_translation a (-(|a| + |b| + 1))
  have hiso : IsotopicWithCompactSupport (j ⁻¹' α)
      ((Homeomorph.refl Y).prodCongr (h 1) '' (j ⁻¹' α)) := by
    refine IsotopicWithCompactSupport.of_family (fun t => (Homeomorph.refl Y).prodCongr (h t))
      ?_ ?_ (isCompact_univ.prod hS) ?_ (j ⁻¹' α)
    · have : Continuous fun p : unitInterval × (Y × ℝ) => (p.2.1, h p.1 p.2.2) :=
        (continuous_fst.comp continuous_snd).prodMk
          (hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      exact this
    · ext p <;> simp [h0]
    · intro t p hp
      have hp2 : p.2 ∉ S := fun hpS => hp ⟨mem_univ _, hpS⟩
      ext
      · rfl
      · exact hsupp t p.2 hp2
  have hα' := hiso.image_of_isOpenEmbedding hj
  rw [image_preimage_eq_of_subset hαr] at hα'
  refine geometricIntersection_eq_zero_of_disjoint hα' ?_
  rw [disjoint_left]
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hpβ
  have hpα : j p ∈ α := hp
  have h2 : ‖p.2‖ ≤ a := ha _ (mem_image_of_mem Prod.snd hp)
  have h4 : ((Homeomorph.refl Y).prodCongr (h 1) p).2 = p.2 + -(|a| + |b| + 1) := h1 p.2 h2
  obtain ⟨q, hq, hqp⟩ := hαj hpα
  have hpc : p.2 ≤ c := by
    rw [← hj.injective hqp]
    exact hq
  have h5 := le_abs_self a
  have h6 := abs_nonneg b
  have h6' := abs_nonneg a
  rw [Real.norm_eq_abs] at h2
  have h7 := le_abs_self p.2
  have hmem : (Homeomorph.refl Y).prodCongr (h 1) p ∈ {p : Y × ℝ | p.2 ≤ c} := by
    change ((Homeomorph.refl Y).prodCongr (h 1) p).2 ≤ c
    rw [h4]
    linarith
  have h3 := hb _ (mem_image_of_mem Prod.snd
    (show (Homeomorph.refl Y).prodCongr (h 1) p ∈ j ⁻¹' (β ∩ j '' {p : Y × ℝ | p.2 ≤ c}) from
      ⟨hpβ, mem_image_of_mem j hmem⟩))
  rw [h4, Real.norm_eq_abs] at h3
  have h8 := neg_abs_le (p.2 + -(|a| + |b| + 1))
  have h9 := le_abs_self b
  linarith

/-- **Compact sets near a puncture, in polar coordinates.**  Let `j` be an open embedding of
the punctured plane in a Hausdorff space `X` such that the image of the punctured closed disc
of radius `r` is closed in `X`: the puncture `0` is a puncture of `X`.  A compact set lying in
that image has geometric intersection number zero with every compact set of `X`. -/
theorem geometricIntersection_eq_zero_of_puncturedPlane_end [T2Space X]
    {j : {z : ℂ // z ≠ 0} → X} (hj : IsOpenEmbedding j) {r : ℝ}
    (hcl : IsClosed (j '' {z | ‖(z : ℂ)‖ ≤ r})) {α β : Set X} (hα : IsCompact α)
    (hαj : α ⊆ j '' {z | ‖(z : ℂ)‖ ≤ r}) (hβ : IsCompact β) :
    geometricIntersection α β = 0 := by
  by_cases hr : 0 < r
  swap
  · have h0 : α = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨z, hz, -⟩ := hαj hx
      have h1 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2
      exact hr (h1.trans_le hz)
    rw [h0]
    exact geometricIntersection_empty_left β
  let e : Metric.sphere (0 : ℂ) 1 × ℝ ≃ₜ {z : ℂ // z ≠ 0} :=
    ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd ℂ).symm
  have he : ∀ p : Metric.sphere (0 : ℂ) 1 × ℝ,
      ‖((e p : {z : ℂ // z ≠ 0}) : ℂ)‖ = Real.exp p.2 := by
    intro p
    change ‖(((homeomorphUnitSphereProd ℂ).symm (p.1, Real.expOrderIso p.2) :
      ({0}ᶜ : Set ℂ)) : ℂ)‖ = _
    rw [homeomorphUnitSphereProd_symm_apply_coe]
    simp
  have himg : (j ∘ e) '' {p : Metric.sphere (0 : ℂ) 1 × ℝ | p.2 ≤ Real.log r} =
      j '' {z | ‖(z : ℂ)‖ ≤ r} := by
    rw [image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change ‖((e p : {z : ℂ // z ≠ 0}) : ℂ)‖ ≤ r
      rw [he]
      exact (Real.exp_le_exp.2 hp).trans_eq (Real.exp_log hr)
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have h1 := he (e.symm z)
      rw [e.apply_symm_apply] at h1
      have hz' : ‖(z : ℂ)‖ ≤ r := hz
      rw [h1] at hz'
      exact (Real.le_log_iff_exp_le hr).2 hz'
  rw [← himg] at hcl hαj
  exact geometricIntersection_eq_zero_of_end (hj.comp e.isOpenEmbedding) hcl hα hαj hβ

/-- **Compact sets near a puncture of a planar surface.**  Let `U` be an open set of the plane
and `v` a point outside `U` such that the disc of radius `R` about `v`, without `v`, lies in
`U`: the point `v` is a puncture of `U`.  A compact set of `U` lying in that disc has geometric
intersection number zero with every compact set of `U`: it can be pushed towards `v`. -/
theorem geometricIntersection_eq_zero_of_subset_ball {U : Set ℂ} (hU : IsOpen U) {v : ℂ}
    (hv : v ∉ U) {R : ℝ} (hR : 0 < R) (hball : Metric.ball v R \ {v} ⊆ U) {α β : Set ↥U}
    (hα : IsCompact α) (hαR : ∀ x ∈ α, (x : ℂ) ∈ Metric.ball v R) (hβ : IsCompact β) :
    geometricIntersection α β = 0 := by
  let m : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall v R
  have hsrc : m.source = univ := OpenPartialHomeomorph.univBall_source v R
  have htgt : m.target = Metric.ball v R := OpenPartialHomeomorph.univBall_target v hR
  have hm0 : m 0 = v := OpenPartialHomeomorph.univBall_apply_zero v R
  have hminj : Function.Injective m := fun a b hab =>
    m.injOn (hsrc ▸ mem_univ a) (hsrc ▸ mem_univ b) hab
  have hmem : ∀ z : {z : ℂ // z ≠ 0}, m z ∈ U := fun z => by
    refine hball ⟨?_, fun h => ?_⟩
    · rw [← htgt]
      exact m.map_source (hsrc ▸ mem_univ _)
    · exact z.2 (hminj ((mem_singleton_iff.1 h).trans hm0.symm))
  let j : {z : ℂ // z ≠ 0} → ↥U := fun z => ⟨m z, hmem z⟩
  have hj : IsOpenEmbedding j := by
    have h0 : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
    have h1 : IsOpenEmbedding ((Subtype.val : ↥U → ℂ) ∘ j) :=
      (m.isOpenEmbedding hsrc).comp h0.isOpenEmbedding_subtypeVal
    exact IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal h1
  have hK : IsCompact (m.symm '' (Subtype.val '' α)) :=
    (hα.image continuous_subtype_val).image_of_continuousOn
      ((OpenPartialHomeomorph.continuousOn_univBall_symm v R).mono (by
        rintro _ ⟨x, hx, rfl⟩
        exact hαR x hx))
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  have hcl : IsClosed (j '' {z | ‖(z : ℂ)‖ ≤ r}) := by
    have hset : j '' {z | ‖(z : ℂ)‖ ≤ r} =
        (Subtype.val : ↥U → ℂ) ⁻¹' (m '' Metric.closedBall 0 r) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
      · rintro ⟨z, hz, hzx⟩
        have hz0 : z ≠ 0 := by
          rintro rfl
          rw [hm0] at hzx
          exact hv (hzx ▸ x.2)
        exact ⟨⟨z, hz0⟩, mem_closedBall_zero_iff.1 hz, Subtype.ext hzx⟩
    rw [hset]
    exact ((isCompact_closedBall 0 r).image
      (OpenPartialHomeomorph.continuous_univBall v R)).isClosed.preimage continuous_subtype_val
  have hαj : α ⊆ j '' {z | ‖(z : ℂ)‖ ≤ r} := by
    intro x hx
    have hxt : (x : ℂ) ∈ m.target := htgt ▸ hαR x hx
    have hright : m (m.symm x) = x := m.right_inv hxt
    have hz0 : m.symm x ≠ 0 := by
      intro h
      rw [h, hm0] at hright
      exact hv (hright ▸ x.2)
    exact ⟨⟨m.symm x, hz0⟩, hr _ ⟨x, ⟨x, hx, rfl⟩, rfl⟩, Subtype.ext hright⟩
  exact geometricIntersection_eq_zero_of_puncturedPlane_end hj hcl hα hαj hβ

end Surface
