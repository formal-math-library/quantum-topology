/-
A 3-manifold cut along an annulus.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold3.SeifertFibred.Regime
import Canon.Lemmas.TopManifold.BoundaryNotKlein
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine

/-!
# A 3-manifold cut along an annulus

A band is an open product neighbourhood `c : (S¹ × [0, 1]) × ℝ → X` of an annulus which meets the
boundary in the lines over the two rims.  What is left when the open band `|s| < 1` is taken
away is a 3-manifold, the corners along the rims folded flat; its boundary is the old boundary
there and the two sides `s = ± 1`, and it has no Klein bottle among its boundary components.

## Main results

* `NormalSurfaces.AnnulusCut.IsBand.of_collar`: a collar of a proper annulus is a band.
* `NormalSurfaces.AnnulusCut.IsBand.isTopologicalManifoldWithBoundary_cut`,
  `NormalSurfaces.AnnulusCut.IsBand.mem_boundary_cut_iff`: the manifold and its boundary.
* `NormalSurfaces.AnnulusCut.IsBand.not_isPresentation_inv`: no Klein bottle.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Manifold NNReal

namespace NormalSurfaces.AnnulusCut

variable {X : Type} [TopologicalSpace X] {c : (Circle × I) × ℝ → X}

/-- An open product neighbourhood of an annulus that meets the boundary over the rims alone. -/
structure IsBand (c : (Circle × I) × ℝ → X) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  mem_boundary : ∀ q, c q ∈ Canon.manifoldBoundary 3 X ↔ q.1.2 = 0 ∨ q.1.2 = 1

/-- The space without the open band `|s| < 1`. -/
abbrev cut (c : (Circle × I) × ℝ → X) : Set X := (c '' {q | |q.2| < 1})ᶜ

/-- The side `s` of a band. -/
abbrev side (c : (Circle × I) × ℝ → X) (s : ℝ) : Set X := range fun p => c (p, s)

namespace IsBand

/-- A collar of an annulus meeting the boundary in its rims alone is a band. -/
theorem of_collar (hc : IsOpenEmbedding c)
    (h : ∀ p, c (p, 0) ∈ Canon.manifoldBoundary 3 X ↔ p.2 = 0 ∨ p.2 = 1) : IsBand c := by
  refine ⟨hc, fun ⟨p, s⟩ => ?_⟩
  have : Nonempty ((Circle × I) × ℝ) := ⟨(p, s)⟩
  let T : (Circle × I) × ℝ ≃ₜ (Circle × I) × ℝ :=
    (Homeomorph.refl _).prodCongr (Homeomorph.addRight s)
  have h1 := fun q => Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
    (hc.toOpenPartialHomeomorph c) (x := q) (mem_univ q)
  have h2 := Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
    T.toOpenPartialHomeomorph (x := (p, (0 : ℝ))) (mem_univ _)
  simp only [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h1
  rw [show T.toOpenPartialHomeomorph (p, 0) = (p, s) from Prod.ext rfl (zero_add s)] at h2
  rw [← h p, ← h1, ← h1, h2]

variable (hc : IsBand c)
include hc

/-- A band may be narrowed. -/
theorem scale {r : ℝ} (hr : 0 < r) : IsBand fun q => c (q.1, r * q.2) :=
  ⟨hc.isOpenEmbedding.comp (((Homeomorph.refl _).prodCongr
    (Homeomorph.mulLeft₀ r hr.ne')).isOpenEmbedding), fun q => hc.mem_boundary (q.1, r * q.2)⟩

theorem isCompact_closedBand : IsCompact (c '' {q | |q.2| ≤ 1}) := by
  refine IsCompact.image ?_ hc.isOpenEmbedding.continuous
  rw [show {q : (Circle × I) × ℝ | |q.2| ≤ 1} = univ ×ˢ Icc (-1) 1 by ext; simp [abs_le]]
  exact isCompact_univ.prod isCompact_Icc

theorem isClosed_cut : IsClosed (cut c) :=
  (hc.isOpenEmbedding.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl

theorem mem_cut_iff {q : (Circle × I) × ℝ} : c q ∈ cut c ↔ 1 ≤ |q.2| := by
  simp [cut, hc.isOpenEmbedding.injective.mem_set_image]

theorem side_subset_cut {s : ℝ} (hs : |s| = 1) : side c s ⊆ cut c :=
  range_subset_iff.2 fun _ => hc.mem_cut_iff.2 hs.ge

/-- The half of the band beyond a side, as a part of what is left. -/
theorem exists_sideEmbedding {s : ℝ} (hs : |s| = 1) :
    ∃ k : (Circle × I) × ℝ≥0 → cut c, IsOpenEmbedding k ∧
      ∀ p r, (k (p, r) : X) = c (p, s * (1 + r)) := by
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  let L : ℝ ≃ₜ ℝ := (Homeomorph.addLeft 1).trans (Homeomorph.mulLeft₀ s (by rintro rfl; simp at hs))
  have hL : ∀ r, L r = s * (1 + r) := fun r => rfl
  let j : (Circle × I) × ℝ≥0 → X := fun q => c (q.1, L q.2)
  have hj : IsEmbedding j := hc.isOpenEmbedding.isEmbedding.comp
    (IsEmbedding.id.prodMap (L.isEmbedding.comp IsEmbedding.subtypeVal))
  have hmem : ∀ q, j q ∈ cut c := fun q => hc.mem_cut_iff.2 (by
    rw [hL, abs_mul, hs, one_mul, abs_of_nonneg (add_nonneg zero_le_one q.2.coe_nonneg)]
    exact le_add_of_nonneg_right q.2.coe_nonneg)
  refine ⟨codRestrict j _ hmem, ⟨hj.codRestrict _ hmem, ?_⟩, fun _ _ => rfl⟩
  have : range (codRestrict j _ hmem) = Subtype.val ⁻¹' (c '' {q | 0 < s * q.2}) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(q.1, L q.2), ?_, congrArg Subtype.val hq⟩
      show 0 < s * (s * (1 + (q.2 : ℝ)))
      rw [← mul_assoc, hss, one_mul]
      exact add_pos_of_pos_of_nonneg one_pos q.2.2
    · rintro ⟨⟨p, t⟩, ht : 0 < s * t, rfl⟩
      have h1 : 1 ≤ |t| := hc.mem_cut_iff.1 hy
      have h2 : |t| = s * t := by
        rw [← abs_of_pos ht, abs_mul, hs, one_mul]
      refine ⟨(p, ⟨s * t - 1, by linarith⟩), Subtype.ext ?_⟩
      show c (p, s * (1 + (s * t - 1))) = c (p, t)
      rw [add_sub_cancel, ← mul_assoc, hss, one_mul]
  rw [this]
  exact (hc.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).preimage
    continuous_subtype_val

variable (hM : Canon.IsTopologicalManifoldWithBoundary 3 X)
include hM

/-- A point of what is left is on a side, or outside the closed band. -/
private theorem exists_chart_cut (x : cut c) :
    ∃ e : OpenPartialHomeomorph (cut c) (EuclideanHalfSpace 3), x ∈ e.source ∧
      ((e x).val 0 = 0 ↔
        (x : X) ∈ Canon.manifoldBoundary 3 X ∨ (x : X) ∈ c '' {q | |q.2| = 1}) := by
  have := hM.t2Space
  by_cases hx : (x : X) ∈ c '' {q | |q.2| ≤ 1}
  · obtain ⟨⟨p, t⟩, ht, htx⟩ := hx
    have ht' : |t| = 1 := le_antisymm ht (hc.mem_cut_iff.1 (htx ▸ x.2))
    obtain ⟨k, hk, hkc⟩ := hc.exists_sideEmbedding ht'
    have hkx : k (p, 0) = x := Subtype.ext (by rw [hkc, ← htx]; simp)
    obtain ⟨Θ, hΘ, -⟩ := TopManifold.exists_chart_prod_of_halfSpace_charts
      (((TopManifold.exists_halfSpaceChart_prod' (k := 1) (m := 1)
        (TopManifold.exists_chart_circle p.1)
        (TopManifold.exists_halfSpaceChart_unitInterval p.2))).choose)
      (Exists.choose_spec (TopManifold.exists_halfSpaceChart_prod' (k := 1) (m := 1)
        (TopManifold.exists_chart_circle p.1)
        (TopManifold.exists_halfSpaceChart_unitInterval p.2)))
      Manifold.halfLineHomeomorph.toOpenPartialHomeomorph (x := (0 : ℝ≥0)) (mem_univ _)
    have : Nonempty ((Circle × I) × ℝ≥0) := ⟨(p, 0)⟩
    have hmem : x ∈ ((hk.toOpenPartialHomeomorph k).symm.trans Θ).source := by
      refine ⟨⟨(p, 0), mem_univ _, hkx⟩, ?_⟩
      show (hk.toOpenPartialHomeomorph k).symm x ∈ Θ.source
      rw [← hkx, hk.toOpenPartialHomeomorph_left_inv]
      exact hΘ
    refine ⟨(hk.toOpenPartialHomeomorph k).symm.trans Θ, hmem,
      iff_of_true ?_ (.inr ⟨(p, t), ht', htx⟩)⟩
    have h0 : (Θ (p, 0)).1 0 = 0 := by
      refine (TopManifold.mem_boundary_iff_of_mem_source Θ hΘ).1 ?_
      refine (TopManifold.mem_boundary_prod_iff_of_halfSpace_charts (k := 2) (y := p)
        (x := (0 : ℝ≥0)) (TopManifold.exists_halfSpaceChart_prod' (k := 1) (m := 1)
          (TopManifold.exists_chart_circle p.1)
          (TopManifold.exists_halfSpaceChart_unitInterval p.2))
        ⟨Manifold.halfLineHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩).2 (.inr ?_)
      exact ⟨Manifold.halfLineHomeomorph.toOpenPartialHomeomorph, mem_univ _,
        by
          show (Manifold.halfLineMk ((0 : ℝ≥0) : ℝ)).1 0 = 0
          simp [Manifold.halfLineMk]⟩
    show (Θ ((hk.toOpenPartialHomeomorph k).symm x)).1 0 = 0
    rw [← hkx, hk.toOpenPartialHomeomorph_left_inv]
    exact h0
  · let U : Set (cut c) := Subtype.val ⁻¹' (c '' {q | |q.2| ≤ 1})ᶜ
    have hU : IsOpen U := hc.isCompact_closedBand.isClosed.isOpen_compl.preimage
      continuous_subtype_val
    have hj : IsOpenEmbedding fun u : U => ((u : cut c) : X) := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      have : range (fun u : U => ((u : cut c) : X)) = (c '' {q | |q.2| ≤ 1})ᶜ := by
        ext y
        exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2,
          fun hy => ⟨⟨⟨y, fun ⟨q, hq, h⟩ => hy ⟨q, (show |q.2| < 1 from hq).le, h⟩⟩, hy⟩,
            rfl⟩⟩
      rw [this]
      exact hc.isCompact_closedBand.isClosed.isOpen_compl
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    obtain ⟨e, he⟩ := hM.exists_chart x
    let F := ((hU.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph _).symm.trans
      ((hj.toOpenPartialHomeomorph _).trans e)
    have hFx : F x = e x := by
      show e (((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm x).1 : X) = e x
      rw [show (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm x = ⟨x, hx⟩ from
        hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (x := ⟨x, hx⟩)]
    refine ⟨F, ⟨⟨⟨x, hx⟩, mem_univ _, rfl⟩, mem_univ _, ?_⟩, ?_⟩
    · show (((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm x).1 : X) ∈ e.source
      rw [show (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm x = ⟨x, hx⟩ from
        hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (x := ⟨x, hx⟩)]
      exact he
    · rw [hFx, ← Canon.mem_manifoldBoundary_halfSpace_iff,
        ← Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff e he]
      exact (or_iff_left fun ⟨q, hq, h⟩ => hx ⟨q, (hq : _ = _).le, h⟩).symm

/-- What is left outside an open band is a manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_cut :
    Canon.IsTopologicalManifoldWithBoundary 3 (cut c) := by
  have := hM.t2Space
  have := hM.secondCountable
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨e, he, -⟩ := hc.exists_chart_cut hM x
  exact ⟨e, he⟩

/-- The boundary of what is left: the old boundary and the two sides. -/
theorem mem_boundary_cut_iff {x : cut c} : x ∈ Canon.manifoldBoundary 3 (cut c) ↔
    (x : X) ∈ Canon.manifoldBoundary 3 X ∨ (x : X) ∈ c '' {q | |q.2| = 1} := by
  obtain ⟨e, he, h⟩ := hc.exists_chart_cut hM x
  rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff e he,
    Canon.mem_manifoldBoundary_halfSpace_iff, h]

omit hM in
/-- No open and closed part of the boundary of what is left is a Klein bottle. -/
theorem not_isPresentation_inv [CompactSpace X] (hXo : Manifold3.IsOrientableManifold X)
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 X) {Y : Set (cut c)} (hY : IsClosed Y)
    (hne : Y.Nonempty) (hsub : Y ⊆ Canon.manifoldBoundary 3 (cut c))
    (hopen : IsOpen (Subtype.val ⁻¹' Y : Set (Canon.manifoldBoundary 3 (cut c))))
    (q : Circle × ℝ → Y) : ¬ MappingTorusB.IsPresentation (Homeomorph.inv Circle) q := by
  have hcut := hc.isTopologicalManifoldWithBoundary_cut hM
  have : T2Space X := hM.t2Space
  have : CompactSpace (cut c) := isCompact_iff_compactSpace.1 hc.isClosed_cut.isCompact
  have hbd : TopManifold.boundary 3 (cut c) = Canon.manifoldBoundary 3 (cut c) :=
    TopManifold.boundary_eq_other_of_other hcut
  -- the interior is an open part of the space
  let P : Set X := (c '' {q | |q.2| ≤ 1})ᶜ ∩ Canon.manifoldInterior 3 X
  have hP : IsOpen P :=
    hc.isCompact_closedBand.isClosed.isOpen_compl.inter Canon.isOpen_manifoldInterior
  obtain ⟨hT2, -, cs, hman, ho⟩ := hXo.of_isOpen hP
  have hPb : Canon.manifoldBoundary 3 P = ∅ := eq_empty_of_forall_notMem fun u hu => by
    have : Nonempty P := ⟨u⟩
    exact (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
      (hP.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) (x := u) (mem_univ u)).1 hu u.2.2
  have : BoundarylessManifold (𝓡∂ 3) P := TopManifold.other_manifoldBoundary_eq_empty_iff.1 hPb
  obtain ⟨ρ⟩ : Nonempty (TopManifold.ROrientation ℤ 3 P) := by
    simpa [finrank_euclideanSpace_fin] using
      Manifold.isOrientableB_iff_nonempty_rOrientation.1 ho
  have hint : ∀ x : cut c, x ∉ TopManifold.manifoldBoundary 3 (cut c) ↔ (x : X) ∈ P := fun x => by
    show x ∉ TopManifold.boundary 3 (cut c) ↔ _
    rw [hbd, hc.mem_boundary_cut_iff hM, not_or]
    refine ⟨fun ⟨h1, h2⟩ => ⟨fun ⟨r, hr, h⟩ => h2 ⟨r, ?_, h⟩, not_not.1 h1⟩,
      fun h => ⟨fun h' => h' h.2, fun ⟨r, hr, h'⟩ => h.1 ⟨r, (hr : _ = _).le, h'⟩⟩⟩
    exact le_antisymm hr (hc.mem_cut_iff.1 (h ▸ x.2))
  let hom : P ≃ₜ ↥(TopManifold.manifoldBoundary 3 (cut c))ᶜ :=
    { toFun := fun y => ⟨⟨y, fun ⟨r, hr, h⟩ => y.2.1 ⟨r, (show |r.2| < 1 from hr).le, h⟩⟩,
        (hint _).2 y.2⟩
      invFun := fun x => ⟨x.1.1, (hint _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨μ⟩ := TopManifold.ROrientation.nonempty_of_homeomorph hom ρ
  exact TopManifold.not_isPresentation_inv_boundary (.ofOther hcut) μ hY hne (hbd ▸ hsub)
    (by rw [hbd]; exact hopen) q

end IsBand

end NormalSurfaces.AnnulusCut
