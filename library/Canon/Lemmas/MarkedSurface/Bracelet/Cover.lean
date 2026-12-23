/-
The covering of an annular neighbourhood of a loop by a strip of the plane.
-/
import Canon.Lemmas.MarkedSurface.Bracelet.Branches
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The covering of an annulus by a strip

Let `c` be a map of `Circle × ℝ` to a space `S` that embeds the closed annulus `Circle × [-1, 1]`
and maps the open annulus `Circle × (-1, 1)` onto an open set.  The strip `|im w| < 1` of the
plane covers the open annulus in `S` by `w ↦ c (exp (2 π i re w), im w)`, and this covering is a
local homeomorphism.  So the local shape of a subset of the annulus can be read in the strip.

* `MarkedSurface.annulusCover c`: the covering map.
* `MarkedSurface.PlanarAt.map_openPartialHomeomorph`: local shapes are carried along partial
  homeomorphisms.
* `MarkedSurface.exists_chart_annulusCover`: near each point of the strip the covering map is a
  partial homeomorphism of the plane to `S`.
* `MarkedSurface.planarAt_annulusCover`: a subset of `S` has at the image of a point `w` of the
  strip the local shape of its preimage at `w`.
-/

open Set Topology
open scoped Real

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The covering of the annulus `c (Circle × (-1, 1))` by the strip:
`w ↦ c (exp (2 π i re w), im w)`. -/
noncomputable def annulusCover (c : Circle × ℝ → S) (w : ℂ) : S :=
  c (Circle.exp (2 * π * w.re), w.im)

/-- Local shapes are carried along partial homeomorphisms: if membership in `K` of the image of
a point of the source of `F` is membership of that point in `K'`, then `K` has at `F x` the local
shape of `K'` at `x`. -/
theorem PlanarAt.map_openPartialHomeomorph {T : Type*} [TopologicalSpace T]
    (F : OpenPartialHomeomorph T S) {K' : Set T} {K : Set S} {x : T} {A : Set ℂ}
    (hx : x ∈ F.source) (hK : ∀ y ∈ F.source, F y ∈ K ↔ y ∈ K') (h : PlanarAt K' x A) :
    PlanarAt K (F x) A := by
  obtain ⟨e, hxe, he0, hKe⟩ := h
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨F.symm.trans e, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨F.map_source hx, ?_⟩
    change F.symm (F x) ∈ e.source
    rwa [F.left_inv hx]
  · change e (F.symm (F x)) = 0
    rwa [F.left_inv hx]
  · rw [image_inter_source_eq_iff]
    intro p hp
    rw [OpenPartialHomeomorph.trans_source] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have h1 : F (F.symm p) = p := F.right_inv hp1
    have h2 := hK (F.symm p) (F.map_target hp1)
    rw [h1] at h2
    rw [h2]
    exact hKe (F.symm p) hp2

/-- A map that restricts to an open embedding of a nonempty open set is, on that set, a partial
homeomorphism. -/
theorem exists_openPartialHomeomorph_of_restrict {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (hf : IsOpenEmbedding (U.domRestrict f)) :
    ∃ Ψ : OpenPartialHomeomorph X Y, Ψ.source = U ∧ ∀ x ∈ U, Ψ x = f x := by
  have hne' : Nonempty U := hne.to_subtype
  let s : TopologicalSpace.Opens X := ⟨U, hU⟩
  have hs : Nonempty s := hne'
  refine ⟨(s.openPartialHomeomorphSubtypeCoe hs).symm.trans (hf.toOpenPartialHomeomorph _),
    ?_, fun x hx => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    simp [s]
  · have h1 : (s.openPartialHomeomorphSubtypeCoe hs).symm x = ⟨x, hx⟩ := by
      have h2 := (s.openPartialHomeomorphSubtypeCoe hs).left_inv (x := ⟨x, hx⟩) (mem_univ _)
      exact h2
    change (hf.toOpenPartialHomeomorph _) ((s.openPartialHomeomorphSubtypeCoe hs).symm x) = f x
    rw [h1]
    rfl

/-- A map of `Circle × ℝ` that embeds the closed annulus `Circle × [-1, 1]` and maps the open
annulus onto an open set restricts to an open embedding of the open annulus. -/
theorem isOpenEmbedding_restrict_annulus {c : Circle × ℝ → S}
    (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) :
    IsOpenEmbedding ((univ ×ˢ Ioo (-1 : ℝ) 1).domRestrict c) := by
  have hsub : (univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1 ⊆ univ ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono le_rfl Ioo_subset_Icc_self
  refine ⟨hc.comp (IsEmbedding.inclusion hsub), ?_⟩
  rw [range_domRestrict]
  exact ho

/-- Near each point of the strip `|im w| < 1` the covering of the annulus is a partial
homeomorphism of the plane to `S`, the source of which lies in the strip. -/
theorem exists_chart_annulusCover {c : Circle × ℝ → S}
    (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) {w₀ : ℂ} (hw₀ : w₀.im ∈ Ioo (-1 : ℝ) 1) :
    ∃ F : OpenPartialHomeomorph ℂ S, w₀ ∈ F.source ∧
      ∀ w ∈ F.source, w.im ∈ Ioo (-1 : ℝ) 1 ∧ F w = annulusCover c w := by
  obtain ⟨Ψ, hΨs, hΨ⟩ := exists_openPartialHomeomorph_of_restrict
    (isOpen_univ.prod isOpen_Ioo) ⟨((1 : Circle), (0 : ℝ)), by simp⟩
    (isOpenEmbedding_restrict_annulus hc ho)
  obtain ⟨e₁, he₁s, he₁⟩ := isLocalHomeomorph_circleExp (2 * π * w₀.re)
  let H : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.trans
    ((Homeomorph.mulLeft₀ (2 * π) Real.two_pi_pos.ne').prodCongr (Homeomorph.refl ℝ))
  have hH : ∀ w : ℂ, H w = (2 * π * w.re, w.im) := fun w => rfl
  let G : OpenPartialHomeomorph ℂ (Circle × ℝ) :=
    H.toOpenPartialHomeomorph.trans (e₁.prod (OpenPartialHomeomorph.refl ℝ))
  have hG : ∀ w : ℂ, G w = (Circle.exp (2 * π * w.re), w.im) := fun w => by
    change (e₁ (H w).1, (H w).2) = _
    rw [hH, he₁]
  have hGs : ∀ w : ℂ, w ∈ G.source ↔ 2 * π * w.re ∈ e₁.source := fun w => by
    simp [G, hH]
  refine ⟨G.trans Ψ, ?_, fun w hw => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(hGs w₀).2 he₁s, ?_⟩
    change G w₀ ∈ Ψ.source
    rw [hΨs, hG]
    exact ⟨mem_univ _, hw₀⟩
  · rw [OpenPartialHomeomorph.trans_source] at hw
    have h1 : G w ∈ Ψ.source := hw.2
    rw [hΨs, hG] at h1
    refine ⟨h1.2, ?_⟩
    change Ψ (G w) = _
    rw [hG, hΨ _ h1]
    rfl

/-- A subset `K` of `S` has at the image of a point `w₀` of the strip the local shape of the set
`K'` at `w₀`, if in the strip the preimage of `K` under the covering of the annulus is `K'`. -/
theorem planarAt_annulusCover {c : Circle × ℝ → S}
    (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) {K : Set S} {K' : Set ℂ}
    (hK : ∀ w : ℂ, w.im ∈ Ioo (-1 : ℝ) 1 → (annulusCover c w ∈ K ↔ w ∈ K')) {w₀ : ℂ}
    (hw₀ : w₀.im ∈ Ioo (-1 : ℝ) 1) {A : Set ℂ} (h : PlanarAt K' w₀ A) :
    PlanarAt K (annulusCover c w₀) A := by
  obtain ⟨F, hF0, hF⟩ := exists_chart_annulusCover hc ho hw₀
  rw [← (hF w₀ hF0).2]
  refine PlanarAt.map_openPartialHomeomorph F hF0 (fun y hy => ?_) h
  rw [(hF y hy).2]
  exact hK y (hF y hy).1

end MarkedSurface
