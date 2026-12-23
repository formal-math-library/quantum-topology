/-
The order of contact of a ribbon with the coupon to which it is attached, under maps of space.
-/
import Canon.Lemmas.RibbonGraph.Det3
import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Ribbons that continue their coupons to the second order

A ribbon attached to a coupon is tangent to it, and need not have more in common with it. It
continues the coupon smoothly when a curve with a nonzero velocity, two times continuously
differentiable, leads from the coupon into the ribbon. An injective smooth map of space that
carries a diagram onto a diagram neither makes nor destroys such curves.

## Main definitions

* `FurtherNotions.SmoothJoints.LeadsInto`: a curve with a nonzero velocity leads from one set into
  another.
* `FurtherNotions.SmoothJoints.HasSmoothJoints`: every ribbon of a figure continues the coupons that it
  meets.

## Main results

* `FurtherNotions.SmoothJoints.injective_fderiv_of_strand_eq_plaque`: a map that carries a diagram onto
  a diagram has an invertible derivative where a ribbon meets a coupon.
* `FurtherNotions.SmoothJoints.hasSmoothJoints_iff_of_figure_eq_map`: such a map keeps smooth joints.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.SmoothJoints

/-- A curve with a nonzero velocity at the point `p`, two times continuously differentiable
there, lies in the set `K` before `p` and in the set `R` after it. -/
def LeadsInto (K R : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ × ℝ, ContDiffAt ℝ 2 γ 0 ∧ γ 0 = p ∧ deriv γ 0 ≠ 0 ∧
    (∀ᶠ t in 𝓝[≤] 0, γ t ∈ K) ∧ ∀ᶠ t in 𝓝[≥] 0, γ t ∈ R

section Image

variable {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K R : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ}

/-- The image of a curve that leads from one set into another. -/
theorem LeadsInto.image (hΘ : ContDiffAt ℝ 2 Θ p) (hi : Function.Injective (fderiv ℝ Θ p))
    (h : LeadsInto K R p) : LeadsInto (Θ '' K) (Θ '' R) (Θ p) := by
  obtain ⟨γ, hγ, rfl, hd, hK, hR⟩ := h
  refine ⟨Θ ∘ γ, hΘ.comp 0 hγ, rfl, ?_,
    hK.mono fun t ht => mem_image_of_mem Θ ht, hR.mono fun t ht => mem_image_of_mem Θ ht⟩
  rw [fderiv_comp_deriv 0 (hΘ.differentiableAt (by simp)) (hγ.differentiableAt (by simp))]
  exact fun h0 => hd (hi (h0.trans (map_zero _).symm))

/-- A continuous map that is injective on a compact set has a continuous inverse on its image. -/
theorem eventually_mem_of_apply_eq (hΘ : Continuous Θ) {S : Set (ℝ × ℝ × ℝ)} (hS : IsCompact S)
    (hinj : InjOn Θ S) (hp : p ∈ S) {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 (Θ p), ∀ x ∈ S, Θ x = y → x ∈ U := by
  have hc : IsCompact (Θ '' (S \ interior U)) := (hS.diff isOpen_interior).image hΘ
  have hn : Θ p ∉ Θ '' (S \ interior U) := by
    rintro ⟨x, hx, e⟩
    exact hx.2 (hinj hx.1 hp e ▸ mem_interior_iff_mem_nhds.2 hU)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with y hy x hx e
  by_contra hxU
  exact hy ⟨x, ⟨hx, fun h => hxU (interior_subset h)⟩, e⟩

/-- A curve that leads from the image of one set into the image of another comes from a curve
that leads from the first set into the second, when the map is injective on the two sets and has
an invertible derivative at the point. -/
theorem LeadsInto.of_image (hΘ : ContDiff ℝ 2 Θ) (hc : IsCompact (K ∪ R))
    (hinj : InjOn Θ (K ∪ R)) (hp : p ∈ K ∪ R) (hi : Function.Injective (fderiv ℝ Θ p))
    (h : LeadsInto (Θ '' K) (Θ '' R) (Θ p)) : LeadsInto K R p := by
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearEquiv.ofBijective (fderiv ℝ Θ p)
    (LinearMap.ker_eq_bot.2 hi)
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hi))
  have he : HasFDerivAt Θ (e : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) p :=
    (hΘ.differentiable (by simp) p).hasFDerivAt
  have hs := hΘ.contDiffAt.hasStrictFDerivAt' he (by simp)
  have hG := hΘ.contDiffAt.to_localInverse he (by simp)
  set G := hΘ.contDiffAt.localInverse he (by simp)
  have hl : ∀ᶠ x in 𝓝 p, G (Θ x) = x := hs.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (Θ p), Θ (G y) = y := hs.eventually_right_inverse
  have hm := eventually_mem_of_apply_eq hΘ.continuous hc hinj hp hl
  obtain ⟨γ, hγ, h0, hd, hK, hR⟩ := h
  rw [← h0] at hG hm hr
  have hγ0 : Tendsto γ (𝓝 0) (𝓝 (γ 0)) := hγ.continuousAt
  have hG0 : G (γ 0) = p := by
    rw [h0]
    exact hl.self_of_nhds
  refine ⟨G ∘ γ, hG.comp 0 hγ, hG0, fun hz => hd ?_, ?_, ?_⟩
  · have e1 : Θ ∘ G ∘ γ =ᶠ[𝓝 0] γ := hγ0.eventually hr
    rw [← e1.deriv_eq, fderiv_comp_deriv 0 (hΘ.differentiable (by simp) _)
      ((hG.comp 0 hγ).differentiableAt (by simp)), hz, map_zero]
  · filter_upwards [hK, nhdsWithin_le_nhds (hγ0.eventually hm)] with t ⟨x, hx, e⟩ ht
    have hx' : G (Θ x) = x := ht x (Or.inl hx) e
    show G (γ t) ∈ K
    rwa [← e, hx']
  · filter_upwards [hR, nhdsWithin_le_nhds (hγ0.eventually hm)] with t ⟨x, hx, e⟩ ht
    have hx' : G (Θ x) = x := ht x (Or.inr hx) e
    show G (γ t) ∈ R
    rwa [← e, hx']

end Image

variable {C : Type u} [Category.{v} C]

/-- The ribbons of a figure continue its coupons: through every point of a ribbon that is a
point of a coupon, a curve with a nonzero velocity leads from the coupons into the ribbons. -/
def HasSmoothJoints (T : Figure C) : Prop :=
  ∀ p ∈ (⋃ w ∈ T.2, range w.1) ∩ (fun z => z.1) '' T.1,
    LeadsInto (⋃ w ∈ T.2, range w.1) ((fun z => z.1) '' T.1) p

theorem image_fst_map (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    (fun z => z.1) '' (T.map Θ).1 = Θ '' ((fun z => z.1) '' T.1) := by
  simp only [Figure.map, image_image]

theorem iUnion_range_map (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    ⋃ w ∈ (T.map Θ).2, range w.1 = Θ '' ⋃ w ∈ T.2, range w.1 := by
  simp only [Figure.map, biUnion_image, range_comp, image_iUnion]

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C} {D E : Diagram A B}
  {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The points of the coupons of the figure of a diagram. -/
theorem iUnion_range_figure (D : Diagram A B) :
    ⋃ w ∈ D.figure.2, range w.1 = ⋃ c, D.plaque c '' unitSquare := by
  simp only [figure, couponFigure, biUnion_range, range_domRestrict]

/-- The points of the ribbons of the figure of a diagram. -/
theorem image_fst_figure_eq (D : Diagram A B) :
    (fun z => z.1) '' D.figure.1 = ⋃ r, D.strand r '' Icc (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ (iUnion_subset ?_)
  · rintro _ ⟨_, ⟨r, s, hs, a, -, b, -, c, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨r, s, hs, rfl⟩
  · rintro r _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- Where a point of a ribbon is a point of a coupon, the ribbon is tangent to the coupon, and its
framing vector is on the front side. -/
theorem tangent_of_strand_eq_plaque (D : Diagram A B) {r : Fin D.graph.ribbons}
    {c : Fin D.graph.coupons} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (h : D.strand r s = D.plaque c q) :
    (∃ a b : ℝ, deriv (D.strand r) s =
        a • fderiv ℝ (D.plaque c) q (1, 0) + b • fderiv ℝ (D.plaque c) q (0, 1)) ∧
      0 < det3 (fderiv ℝ (D.plaque c) q (1, 0)) (fderiv ℝ (D.plaque c) q (0, 1))
        (D.framing r s) := by
  obtain ⟨e, top, hmem, rfl, htop⟩ := D.strand_plaque r c s q hs hq h
  obtain ⟨xs, -, hxs, hleg⟩ := D.legs_attached c top
  obtain ⟨i, hi, hb⟩ := List.getElem_of_mem hmem
  have hi' : i < xs.length := hleg.length_eq ▸ hi
  obtain ⟨h1, ⟨a, b, -, h2⟩, h3⟩ : IsLegAt (D.strand r) (D.framing r) (D.plaque c) e top xs[i] := by
    have := (List.forall₂_iff_get.1 hleg).2 i hi hi'
    simp only [List.get_eq_getElem, hb] at this
    exact this
  have hx := hxs _ (List.getElem_mem hi')
  have hq' : (xs[i], level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
  obtain rfl : q = (xs[i], level top) := (D.plaque_injective c c _ _ hq hq' (h.symm.trans h1)).2
  refine ⟨⟨-outward e * a, -outward e * (b * outward top), ?_⟩, h3⟩
  rw [mul_smul, mul_smul _ (b * outward top), ← smul_add, ← h2, smul_smul]
  cases e <;> simp [outward]

/-- A map of space that carries a diagram onto a diagram keeps the orientation of space at every
point where a ribbon meets a coupon. -/
theorem det3_fderiv_pos_of_strand_eq_plaque (hΘ : Differentiable ℝ Θ)
    (hfig : E.figure = D.figure.map Θ) {r : Fin D.graph.ribbons} {c : Fin D.graph.coupons} {s : ℝ}
    {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : D.strand r s = D.plaque c q) :
    0 < det3 (fderiv ℝ Θ (D.strand r s) (1, 0, 0)) (fderiv ℝ Θ (D.strand r s) (0, 1, 0))
      (fderiv ℝ Θ (D.strand r s) (0, 0, 1)) := by
  have hpos := (tangent_of_strand_eq_plaque D hs hq h).2
  -- the image of the coupon
  obtain ⟨c', hc'⟩ : (Θ ∘ unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈
      E.couponFigure := by
    rw [show E.couponFigure = (D.figure.map Θ).2 from congrArg Prod.snd hfig]
    exact ⟨_, mem_range_self c, rfl⟩
  have hκ : ∀ y ∈ unitSquare, E.plaque c' y = (Θ ∘ D.plaque c) y := fun y hy =>
    congrFun (congrArg Prod.fst hc') ⟨y, hy⟩
  have hκd := (D.plaque_contDiff c).differentiable (by simp)
  have hd : fderiv ℝ (E.plaque c') q = (fderiv ℝ Θ (D.strand r s)).comp (fderiv ℝ (D.plaque c) q) := by
    have hU : UniqueDiffWithinAt ℝ unitSquare q :=
      (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
    have h1 := fderivWithin_congr (𝕜 := ℝ) hκ (hκ q hq)
    rwa [((E.plaque_contDiff c').differentiable (by simp)).differentiableAt.fderivWithin hU,
      (hΘ.comp hκd).differentiableAt.fderivWithin hU,
      fderiv_comp q hΘ.differentiableAt hκd.differentiableAt, ← h] at h1
  -- the image of the point of the ribbon, with its framing vector
  obtain ⟨r', s', hs', a, -, b, hb, g, he⟩ : (Θ (D.strand r s),
      fderiv ℝ Θ (D.strand r s) ((1 * outward (D.graph.dir r)) • deriv (D.strand r) s),
      fderiv ℝ Θ (D.strand r s) ((1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s),
      D.colouring.ribbon r) ∈ E.strandFigure := by
    rw [show E.strandFigure = (D.figure.map Θ).1 from congrArg Prod.fst hfig]
    exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  rw [one_smul, zero_smul, add_zero] at he
  simp only [Prod.mk.injEq] at he
  have hE : E.strand r' s' = E.plaque c' q := by
    rw [← he.1, h, hκ q hq]
    rfl
  obtain ⟨⟨x, y, hv⟩, hpos'⟩ := tangent_of_strand_eq_plaque E hs' hq hE
  -- compare the two determinants
  have key : ∀ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (a b c : ℝ × ℝ × ℝ), det3 (L a) (L b) (L c) =
      det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) * det3 a b c := by
    intro L a b c
    have hL : ∀ u : ℝ × ℝ × ℝ,
        L u = u.1 • L (1, 0, 0) + u.2.1 • L (0, 1, 0) + u.2.2 • L (0, 0, 1) := by
      intro u
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1
      ext <;> simp
    rw [hL a, hL b, hL c]
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h1 : 0 < det3 (fderiv ℝ Θ (D.strand r s) (fderiv ℝ (D.plaque c) q (1, 0)))
      (fderiv ℝ Θ (D.strand r s) (fderiv ℝ (D.plaque c) q (0, 1)))
      (fderiv ℝ Θ (D.strand r s) (D.framing r s)) := by
    rw [hd] at hv hpos'
    rw [he.2.2.1, hv, smul_add, smul_smul, smul_smul, det3_add_right, det3_smul_right]
    simp only [ContinuousLinearMap.comp_apply] at hpos' ⊢
    rw [det3_combination, add_zero]
    exact mul_pos hb hpos'
  rw [key] at h1
  exact pos_of_mul_pos_left h1 hpos.le

/-- A map of space that carries a diagram onto a diagram has an invertible derivative at every
point where a ribbon meets a coupon. -/
theorem injective_fderiv_of_strand_eq_plaque (hΘ : Differentiable ℝ Θ)
    (hfig : E.figure = D.figure.map Θ) {r : Fin D.graph.ribbons} {c : Fin D.graph.coupons} {s : ℝ}
    {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (h : D.strand r s = D.plaque c q) : Function.Injective (fderiv ℝ Θ (D.strand r s)) := by
  have hd := (det3_fderiv_pos_of_strand_eq_plaque hΘ hfig hs hq h).ne'
  set L := fderiv ℝ Θ (D.strand r s)
  refine (LinearMap.injective_iff_surjective
    (f := (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))).2 fun w => ?_
  -- Cramer's rule
  refine ⟨(det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)))⁻¹ •
    (det3 w (L (0, 1, 0)) (L (0, 0, 1)), det3 (L (1, 0, 0)) w (L (0, 0, 1)),
      det3 (L (1, 0, 0)) (L (0, 1, 0)) w), ?_⟩
  have hL : ∀ u : ℝ × ℝ × ℝ,
      L u = u.1 • L (1, 0, 0) + u.2.1 • L (0, 1, 0) + u.2.2 • L (0, 0, 1) := by
    intro u
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  rw [map_smul, ContinuousLinearMap.coe_coe, inv_smul_eq_iff₀ hd, hL]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
  · simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- A map of space that carries a diagram onto a diagram and is injective on the first keeps
smooth joints, and creates none. -/
theorem hasSmoothJoints_iff_of_figure_eq_map (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support)
    (hfig : E.figure = D.figure.map Θ) :
    HasSmoothJoints D.figure ↔ HasSmoothJoints E.figure := by
  have hΘ2 : ContDiff ℝ 2 Θ := contDiff_infty.1 hΘ 2
  have hc : IsCompact ((⋃ w ∈ D.figure.2, range w.1) ∪ (fun z => z.1) '' D.figure.1) := by
    rw [iUnion_range_figure, image_fst_figure_eq]
    exact (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
      (D.plaque_contDiff c).continuous).union
      (isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r).continuous)
  replace hinj : InjOn Θ ((⋃ w ∈ D.figure.2, range w.1) ∪ (fun z => z.1) '' D.figure.1) := by
    rwa [iUnion_range_figure, image_fst_figure_eq, union_comm]
  have hi : ∀ p ∈ (⋃ w ∈ D.figure.2, range w.1) ∩ (fun z => z.1) '' D.figure.1,
      Function.Injective (fderiv ℝ Θ p) := by
    rintro p ⟨hK, hR⟩
    rw [iUnion_range_figure] at hK
    rw [image_fst_figure_eq] at hR
    obtain ⟨c, q, hq, h⟩ := mem_iUnion.1 hK
    obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hR
    exact injective_fderiv_of_strand_eq_plaque (hΘ.differentiable (by simp)) hfig hs hq h.symm
  rw [HasSmoothJoints, HasSmoothJoints, hfig, image_fst_map, iUnion_range_map,
    ← hinj.image_inter subset_union_left subset_union_right]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩
    exact (h p hp).image hΘ2.contDiffAt (hi p hp)
  · exact fun h p hp => (h _ (mem_image_of_mem Θ hp)).of_image hΘ2 hc hinj (Or.inl hp.1) (hi p hp)

end FurtherNotions.SmoothJoints

end
