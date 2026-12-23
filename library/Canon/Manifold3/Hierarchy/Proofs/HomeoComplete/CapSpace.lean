/-
The capped space is the manifold with a cone on each boundary component.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Collar
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete.CapStars
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart

/-!
# The points of the capped space

A point of the capped space is a point of the manifold, or lies on a segment from a boundary point
to the apex over it.  Pushing a thin collar in, the capped space without its apexes is
homeomorphic to the interior of the manifold, so it has charts in space.

## Main definitions

* `NormalSurfaces.Haken.Capping.capPoint`: the points of the segments.
* `NormalSurfaces.Haken.Capping.base`: their lower ends.

## Main results

* `NormalSurfaces.Haken.Capping.mem_space_capComplex`.
* `NormalSurfaces.Haken.Capping.nonempty_homeomorph_interior`,
  `NormalSurfaces.Haken.Capping.nonempty_chartedSpace_punctured`.
-/

open Set Geometry Canon Canon.Ends Canon.TriangleSurface

namespace NormalSurfaces.Haken.Capping

noncomputable section

open scoped Classical

variable {N : ℕ} [NeZero N] {F : Set (Finset (Fin N))}

variable (F) in
/-- The point at height `s` between a point and the apex over it. -/
def capPoint (b : Fin N → ℝ) (s : ℝ) : Fin (N + N) → ℝ :=
  (1 - s) • lowMap N b + s • apexMap F b

/-- The lower end of a point under an apex. -/
def base (N : ℕ) (x : Fin (N + N) → ℝ) : Fin N → ℝ := (1 - height N x)⁻¹ • lowPart N x

omit [NeZero N] in
/-- The weights of a point of the space add up to one. -/
theorem sum_eq_one {b : Fin N → ℝ} (hb : b ∈ (spanComplex F).space) : ∑ a, b a = 1 := by
  rw [space_spanComplex, mem_iUnion₂] at hb
  obtain ⟨t, -, ht⟩ := hb
  exact ht.1.2

/-- The height of a point of a segment. -/
theorem height_capPoint {b : Fin N → ℝ} (hb : b ∈ (spanComplex F).space) (s : ℝ) :
    height N (capPoint F b s) = s := by
  have h : height N (apexMap F b) = 1 := by
    simp [apexMap_apply, height_apex, sum_eq_one hb]
  simp [capPoint, height_lowMap, h]

/-- The first half of the coordinates of a point of a segment. -/
theorem lowPart_capPoint (b : Fin N → ℝ) (s : ℝ) :
    lowPart N (capPoint F b s) = (1 - s) • b := by
  simp [capPoint, lowPart_lowMap, apexMap_apply, lowPart_apex]

/-- The lower end of a point of a segment. -/
theorem base_capPoint {b : Fin N → ℝ} (hb : b ∈ (spanComplex F).space) {s : ℝ} (hs : s ≠ 1) :
    base N (capPoint F b s) = b := by
  rw [base, height_capPoint hb, lowPart_capPoint,
    inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm hs))]

/-- At height zero is the point put low. -/
theorem capPoint_zero (b : Fin N → ℝ) : capPoint F b 0 = lowMap N b := by
  simp [capPoint]

/-- Over a boundary triangle all points have the apex of a corner. -/
theorem apexMap_eq {t : Finset (Fin N → ℝ)} (ht : t ∈ sides F) {v : Fin N → ℝ} (hv : v ∈ t)
    {b : Fin N → ℝ} (hb : b ∈ convexHull ℝ (t : Set (Fin N → ℝ))) : apexMap F b = apex F v := by
  have hsub : apexMap F '' (t : Set (Fin N → ℝ)) ⊆ {apex F v} := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq, htq⟩ := exists_tet_of_mem_sides ht
    obtain ⟨a, rfl⟩ := exists_eq_unitVertex ((mem_topFaces _).1 hq).1 (htq hw)
    rw [mem_singleton_iff, apexMap_unitVertex]
    exact apex_eq ht hw hv
  have h : apexMap F b ∈ convexHull ℝ (apexMap F '' (t : Set (Fin N → ℝ))) := by
    rw [show (apexMap F : (Fin N → ℝ) → _) = (apexMap F).toLinearMap from rfl,
      ← LinearMap.image_convexHull]
    exact mem_image_of_mem _ hb
  simpa using convexHull_mono hsub h

/-- The hull of a cone is made of segments up from its triangle. -/
theorem exists_of_mem_cap {t : Finset (Fin N → ℝ)} (ht : t ∈ sides F) {x : Fin (N + N) → ℝ}
    (hx : x ∈ convexHull ℝ (↑(t.image (lowMap N) ∪ t.image (apex F)) : Set (Fin (N + N) → ℝ))) :
    ∃ y ∈ convexHull ℝ (t : Set (Fin N → ℝ)), ∃ r ∈ Icc (0 : ℝ) 1, x = capPoint F y r := by
  obtain ⟨v, hv⟩ := Finset.card_pos.1
    (show 0 < t.card by rw [(mem_boundaryTriangles.1 ht).1]; norm_num)
  have hins : (↑(t.image (lowMap N) ∪ t.image (apex F)) : Set (Fin (N + N) → ℝ)) =
      insert (apex F v) ↑(t.image (lowMap N)) := by
    ext z
    rw [Finset.mem_coe, mem_cap_iff ht hv, mem_insert_iff, Finset.mem_coe, Finset.mem_image,
      or_comm]
  rw [hins, convexHull_insert ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)⟩,
    mem_convexJoin, Finset.coe_image,
    show (lowMap N : (Fin N → ℝ) → _) = (lowMap N).toLinearMap from rfl,
    ← LinearMap.image_convexHull] at hx
  obtain ⟨_, rfl, _, ⟨y, hy, rfl⟩, hxz⟩ := hx
  rw [segment_symm, segment_eq_image] at hxz
  obtain ⟨r, hr, rfl⟩ := hxz
  exact ⟨y, hy, r, hr, by rw [capPoint, apexMap_eq ht hv hy]; rfl⟩

section Manifold

variable (hX : IsPLManifoldSet 3 (spanComplex F).space)
include hX

omit [NeZero N] in
/-- The boundary is the union of the boundary triangles. -/
theorem mem_plBoundary_iff_sides {b : Fin N → ℝ} :
    b ∈ plBoundary 3 (spanComplex F).space ↔
      ∃ t ∈ sides F, b ∈ convexHull ℝ (t : Set (Fin N → ℝ)) := by
  refine ⟨fun hb => ?_, fun ⟨t, ht, hbt⟩ =>
    convexHull_subset_plBoundary finite_faces_spanComplex hX ht hbt⟩
  obtain ⟨s, hs, hbs⟩ := exists_face_mem_openFace _ hb.1
  obtain ⟨t, ht, hst⟩ := exists_boundaryTriangle_superset finite_faces_spanComplex hX hs hbs hb
  exact ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hbs)⟩

omit [NeZero N] in
/-- The boundary is compact. -/
theorem isCompact_plBoundary : IsCompact (plBoundary 3 (spanComplex F).space) := by
  rw [show plBoundary 3 (spanComplex F).space = ⋃ t ∈ (sides F : Set (Finset (Fin N → ℝ))),
      convexHull ℝ (t : Set (Fin N → ℝ)) from Set.ext fun b => by
    simp [mem_plBoundary_iff_sides hX]]
  exact (sides F).finite_toSet.isCompact_biUnion fun t _ =>
    t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- **The points of the capped space.** -/
theorem mem_space_capComplex {x : Fin (N + N) → ℝ} :
    x ∈ (capComplex F).space ↔ ∃ b ∈ (spanComplex F).space, ∃ s ∈ Icc (0 : ℝ) 1,
      (s ≠ 0 → b ∈ plBoundary 3 (spanComplex F).space) ∧ x = capPoint F b s := by
  have hcap : ∀ t ∈ sides F, ∀ v ∈ t, ∀ y ∈ convexHull ℝ (t : Set (Fin N → ℝ)), ∀ s : ℝ,
      capPoint F y s = (1 - s) • lowMap N y + s • apex F v := fun t ht v hv y hy s => by
    rw [capPoint, apexMap_eq ht hv hy]
  have himage : ∀ q : Finset (Fin N → ℝ), convexHull ℝ (↑(q.image (lowMap N)) : Set _) =
      lowMap N '' convexHull ℝ (q : Set (Fin N → ℝ)) := fun q => by
    rw [Finset.coe_image, show (lowMap N : (Fin N → ℝ) → _) = (lowMap N).toLinearMap from rfl,
      LinearMap.image_convexHull]
  constructor
  · intro hx
    obtain ⟨s₀, hs₀, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨-, T, hT, hsT⟩ := mem_faces_capComplex.1 hs₀
    have hxT := convexHull_mono (Finset.coe_subset.2 hsT) hxs
    rcases hT with ⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩
    · rw [himage] at hxT
      obtain ⟨y, hy, rfl⟩ := hxT
      exact ⟨y, (spanComplex F).convexHull_subset_space ((mem_topFaces _).1 hq).1 hy, 0,
        ⟨le_rfl, zero_le_one⟩, fun h => absurd rfl h, (capPoint_zero y).symm⟩
    · obtain ⟨y, hy, r, hr, rfl⟩ := exists_of_mem_cap ht hxT
      have hyb : y ∈ plBoundary 3 (spanComplex F).space :=
        (mem_plBoundary_iff_sides hX).2 ⟨t, ht, hy⟩
      exact ⟨y, hyb.1, r, hr, fun _ => hyb, rfl⟩
  · rintro ⟨b, hb, s, hs, hbd, rfl⟩
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [capPoint_zero]
      obtain ⟨u, hu, hbu⟩ := SimplicialComplex.mem_space_iff.1 hb
      obtain ⟨q, hq, huq⟩ := exists_topFace_superset finite_faces_spanComplex hX hu
      have hT : IsCapTet F (q.image (lowMap N)) := Or.inl ⟨q, hq, rfl⟩
      exact (capComplex F).convexHull_subset_space
        ((mem_topFaces _).1 (mem_topFaces_capComplex.2 hT)).1
        ((himage q).superset (mem_image_of_mem _ (convexHull_mono (Finset.coe_subset.2 huq) hbu)))
    · obtain ⟨t, ht, hbt⟩ := (mem_plBoundary_iff_sides hX).1 (hbd hs0)
      obtain ⟨v, hv⟩ := Finset.card_pos.1
        (show 0 < t.card by rw [(mem_boundaryTriangles.1 ht).1]; norm_num)
      have hT : IsCapTet F (t.image (lowMap N) ∪ t.image (apex F)) := Or.inr ⟨t, ht, rfl⟩
      refine (capComplex F).convexHull_subset_space
        ((mem_topFaces _).1 (mem_topFaces_capComplex.2 hT)).1 ?_
      rw [hcap t ht v hv b hbt]
      exact convex_convexHull ℝ _
        (convexHull_mono (Finset.coe_subset.2 Finset.subset_union_left)
          ((himage t).superset (mem_image_of_mem _ hbt)))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hv))))
        (by linarith [hs.2]) hs.1 (by ring)

/-- The apexes are the points at height one. -/
theorem mem_apexes_iff_height {x : Fin (N + N) → ℝ} (hx : x ∈ (capComplex F).space) :
    x ∈ apexes F ↔ height N x = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, -, v, -, rfl⟩ := mem_apexes.1 h
    exact height_apex v
  · obtain ⟨b, hb, s, -, hbd, rfl⟩ := (mem_space_capComplex hX).1 hx
    obtain rfl : s = 1 := by rwa [height_capPoint hb] at h
    obtain ⟨t, ht, hbt⟩ := (mem_plBoundary_iff_sides hX).1 (hbd one_ne_zero)
    obtain ⟨v, hv⟩ := Finset.card_pos.1
      (show 0 < t.card by rw [(mem_boundaryTriangles.1 ht).1]; norm_num)
    exact mem_apexes.2 ⟨t, ht, v, hv, by simp [capPoint, apexMap_eq ht hv hbt]⟩

/-- A point off the apexes, by its lower end and height. -/
theorem exists_capPoint {x : Fin (N + N) → ℝ}
    (hx : x ∈ (capComplex F).space \ (apexes F : Set (Fin (N + N) → ℝ))) :
    ∃ b ∈ (spanComplex F).space, ∃ s ∈ Ico (0 : ℝ) 1,
      (s ≠ 0 → b ∈ plBoundary 3 (spanComplex F).space) ∧ x = capPoint F b s := by
  obtain ⟨b, hb, s, hs, hbd, rfl⟩ := (mem_space_capComplex hX).1 hx.1
  refine ⟨b, hb, s, ⟨hs.1, hs.2.lt_of_ne fun h => hx.2 ?_⟩, hbd, rfl⟩
  exact Finset.mem_coe.2 ((mem_apexes_iff_height hX hx.1).2 (by rw [height_capPoint hb, h]))

/-- **The capped space without its apexes is the interior of the manifold.** -/
theorem nonempty_homeomorph_interior :
    Nonempty (↥((capComplex F).space \ (apexes F : Set (Fin (N + N) → ℝ))) ≃ₜ
      ↥((spanComplex F).space \ plBoundary 3 (spanComplex F).space)) := by
  set X := (spanComplex F).space
  set P := (capComplex F).space \ (apexes F : Set (Fin (N + N) → ℝ))
  have hK := finite_faces_spanComplex (F := F)
  have hA : IsCompact (plBoundary 3 X) := isCompact_plBoundary hX
  obtain ⟨ε, hε, hpush⟩ := exists_collar_push (n := 2) hK hA (subset_refl _) isOpen_univ
    (subset_univ _)
  let δ : (Fin N → ℝ) → ℝ := fun b => if b ∈ plBoundary 3 X then ε else 0
  have hδ : IsHeight 2 X (plBoundary 3 X) δ :=
    ⟨fun b => by simp only [δ]; split_ifs <;> linarith, fun b hb => if_neg hb,
      (isPiecewiseAffineOn_const ε _).congr fun b hb => if_pos hb⟩
  obtain ⟨g, hg, htop, -⟩ := hpush δ hδ fun b => by simp only [δ]; split_ifs <;> linarith
  set R := raised X δ
  have hR : IsCompact R :=
    hδ.isCompact_raised (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull
      (𝕜 := ℝ)) hA (subset_refl _)
  set gi := Function.invFunOn g R
  have hinv : LeftInvOn gi g R := hg.bijOn.injOn.leftInvOn_invFunOn
  have hgi : ContinuousOn gi X :=
    (continuousOn_of_leftInvOn hR hg.isPiecewiseAffineOn.1 hinv).mono hg.bijOn.surjOn
  -- down to the collar and back
  let down : (Fin (N + N) → ℝ) → (Fin N → ℝ) × ℝ := fun x => (base N x, ε * height N x)
  let up : (Fin N → ℝ) × ℝ → Fin (N + N) → ℝ := fun p => capPoint F p.1 (p.2 / ε)
  have hdownc : ContinuousOn down P := fun x hx => ContinuousAt.continuousWithinAt <| by
    obtain ⟨b, hb, s, hs, -, rfl⟩ := exists_capPoint hX hx
    have : 1 - height N (capPoint F b s) ≠ 0 := by rw [height_capPoint hb]; linarith [hs.2]
    simp only [down, base]
    fun_prop (disch := assumption)
  have hupc : Continuous up := by
    simp only [up, capPoint]
    fun_prop
  have hdown : ∀ x ∈ P, down x ∈ R ∧ (down x).2 < ε ∧ up (down x) = x := by
    intro x hx
    obtain ⟨b, hb, s, hs, hbd, rfl⟩ := exists_capPoint hX hx
    simp only [down, up, height_capPoint hb, base_capPoint hb hs.2.ne]
    refine ⟨⟨hb, mul_nonneg hε.le hs.1, ?_⟩, mul_lt_of_lt_one_right hε hs.2,
      by rw [mul_div_cancel_left₀ _ hε.ne']⟩
    rcases eq_or_ne s 0 with rfl | h0
    · simpa using hδ.nonneg b
    · exact (mul_le_of_le_one_right hε.le hs.2.le).trans_eq (if_pos (hbd h0)).symm
  have hup : ∀ p ∈ R, p.2 < ε → up p ∈ P ∧ down (up p) = p := by
    rintro ⟨b, r⟩ ⟨hb, h0, hr⟩ hlt
    have hsI : r / ε ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg h0 hε.le, (div_lt_one hε).2 hlt⟩
    have hbd : r / ε ≠ 0 → b ∈ plBoundary 3 X := fun h => by
      by_contra hb'
      simp only [δ, if_neg hb'] at hr
      exact h (by rw [le_antisymm hr h0, zero_div])
    have hmem : capPoint F b (r / ε) ∈ (capComplex F).space :=
      (mem_space_capComplex hX).2 ⟨b, hb, _, Ico_subset_Icc_self hsI, hbd, rfl⟩
    refine ⟨⟨hmem, fun h => ?_⟩, ?_⟩
    · have := (mem_apexes_iff_height hX hmem).1 (Finset.mem_coe.1 h)
      rw [height_capPoint hb] at this
      exact hsI.2.ne this
    · simp only [down, up, height_capPoint hb, base_capPoint hb hsI.2.ne,
        mul_div_cancel₀ _ hε.ne']
  have htop' : ∀ p ∈ R, (g p ∈ plBoundary 3 X ↔ p.2 = ε) := by
    rintro ⟨b, r⟩ hp
    constructor
    · intro h
      have hmem : (g (b, r), δ (g (b, r))) ∈ R := ⟨h.1, hδ.nonneg _, le_rfl⟩
      rw [← hg.bijOn.injOn hmem hp (htop _ h)]
      exact if_pos h
    · rintro (rfl : r = ε)
      have hbd : b ∈ plBoundary 3 X := by
        by_contra hb'
        have := hp.2.2
        simp only [δ, if_neg hb'] at this
        linarith
      have hrb : r = δ b := (if_pos hbd).symm
      rw [hrb, htop b hbd]
      exact hbd
  have hlt : ∀ p ∈ R, p.2 ≤ ε := fun p hp => hp.2.2.trans (by
    simp only [δ]; split_ifs <;> linarith)
  have hto : ∀ x ∈ P, g (down x) ∈ X \ plBoundary 3 X := fun x hx =>
    ⟨hg.bijOn.mapsTo (hdown x hx).1, fun h => (hdown x hx).2.1.ne ((htop' _ (hdown x hx).1).1 h)⟩
  have hfrom : ∀ y ∈ X \ plBoundary 3 X, gi y ∈ R ∧ (gi y).2 < ε ∧ g (gi y) = y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hg.bijOn.surjOn hy.1
    rw [hinv hp]
    exact ⟨hp, (hlt p hp).lt_of_ne fun h => hy.2 ((htop' p hp).2 h), rfl⟩
  exact ⟨{
    toFun := fun x => ⟨g (down x.1), hto _ x.2⟩
    invFun := fun y => ⟨up (gi y.1), (hup _ (hfrom _ y.2).1 (hfrom _ y.2).2.1).1⟩
    left_inv := fun x => Subtype.ext (by
      show up (gi (g (down x.1))) = x.1
      rw [hinv (hdown _ x.2).1, (hdown _ x.2).2.2])
    right_inv := fun y => Subtype.ext (by
      show g (down (up (gi y.1))) = y.1
      obtain ⟨h1, h2, h3⟩ := hfrom _ y.2
      rw [(hup _ h1 h2).2, h3])
    continuous_toFun := ((hg.isPiecewiseAffineOn.1.comp_continuous
      (continuousOn_iff_continuous_domRestrict.1 hdownc)
      fun x => (hdown _ x.2).1)).subtype_mk _
    continuous_invFun := (hupc.comp (hgi.comp_continuous continuous_subtype_val
      fun y => y.2.1)).subtype_mk _ }⟩

/-- **The capped space without its apexes has charts in space.** -/
theorem nonempty_chartedSpace_punctured :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3))
      ↥((capComplex F).space \ (apexes F : Set (Fin (N + N) → ℝ)))) := by
  obtain ⟨h⟩ := nonempty_homeomorph_interior hX
  have hS : IsOpen (Subtype.val ⁻¹' ((spanComplex F).space \ plBoundary 3 (spanComplex F).space) :
      Set (spanComplex F).space) := by
    have hA : IsClosed (plBoundary 3 (spanComplex F).space) := (isCompact_plBoundary hX).isClosed
    convert (hA.preimage continuous_subtype_val).isOpen_compl using 1
    ext x
    simp
  obtain ⟨_⟩ := GluingSpines.nonempty_chartedSpace_of_subset (n := 3) sdiff_subset hS fun x hx => by
    rw [← compl_compl (manifoldInterior 3 _), mem_compl_iff]
    exact fun hb => hx.2 ((mem_plBoundary_iff_mem_manifoldBoundary hX x).2 hb)
  exact ⟨{
    atlas := range fun x => h.toOpenPartialHomeomorph.trans (chartAt _ (h x))
    chartAt := fun x => h.toOpenPartialHomeomorph.trans (chartAt _ (h x))
    mem_chart_source := fun x => by simp
    chart_mem_atlas := fun x => mem_range_self x }⟩

end Manifold

end

end NormalSurfaces.Haken.Capping
