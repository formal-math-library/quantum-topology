import Canon.Lemmas.Port.Manifold.Surface.PlanarGlue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A disc glued along two arcs

In a surface with liftable maps a disc that meets a planar region in two arcs glues to it as an
untwisted band over one hole, so the union is planar: a twisted band would give a map to the
projective plane that does not lift to the sphere.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology Real ComplexConjugate RealInnerProductSpace

namespace Port

/-- The point of the sphere with longitude `π s` and latitude `π t / 2`. -/
def sphereBandPoint (s t : ℝ) : TwoSphere :=
  ⟨WithLp.toLp 2 ![Real.cos (π * s) * Real.cos (π * t / 2),
    Real.sin (π * s) * Real.cos (π * t / 2), Real.sin (π * t / 2)], by
    simp only [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_eq_one]
    simp
    linear_combination (Real.cos (π * t / 2)) ^ 2 * Real.sin_sq_add_cos_sq (π * s) +
      Real.sin_sq_add_cos_sq (π * t / 2)⟩

/-- The point of the spherical band depends continuously on its two coordinates. -/
@[fun_prop]
lemma continuous_sphereBandPoint : Continuous fun q : ℝ × ℝ ↦ sphereBandPoint q.1 q.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)) _
  fin_cases j <;> simp <;> fun_prop

/-- At the upper edge the point of the band does not depend on the first coordinate. -/
lemma sphereBandPoint_one_right (s : ℝ) : sphereBandPoint s 1 = sphereBandPoint 0 1 := by
  refine Subtype.ext (PiLp.ext fun j ↦ ?_)
  fin_cases j <;> simp [sphereBandPoint]

/-- At the lower edge the point of the band is the antipode of the upper one. -/
lemma sphereBandPoint_neg_one_right (s : ℝ) : sphereBandPoint s (-1) = -sphereBandPoint 0 1 := by
  refine Subtype.ext (PiLp.ext fun j ↦ ?_)
  fin_cases j <;> simp [sphereBandPoint, neg_div]

/-- The end of the band is the antipode of the start with the second coordinate reversed. -/
lemma sphereBandPoint_one_left (t : ℝ) : sphereBandPoint 1 t = -sphereBandPoint 0 (-t) := by
  refine Subtype.ext (PiLp.ext fun j ↦ ?_)
  fin_cases j <;> simp [sphereBandPoint, neg_div]

/-- The start of the band depends continuously on the second coordinate. -/
lemma continuous_sphereBandPoint_zero : Continuous (sphereBandPoint 0) :=
  continuous_sphereBandPoint.comp (f := fun t : ℝ ↦ ((0 : ℝ), t)) (Continuous.prodMk_right 0)

/-- A lift of a path in the projective plane agrees with a given one up to a constant sign. -/
lemma exists_sign_lift {X : Type*} [TopologicalSpace X] {T : Set X} (hT : IsPreconnected T)
    {G L : X → TwoSphere} (hG : ContinuousOn G T) (hL : ContinuousOn L T)
    (h : ∀ x ∈ T, RealProjectivePlane.mk (G x) = RealProjectivePlane.mk (L x)) :
    (∀ x ∈ T, G x = L x) ∨ ∀ x ∈ T, G x = -L x := by
  have hσ : ContinuousOn (fun x ↦ ⟪(G x : EuclideanSpace ℝ (Fin 3)), (L x : _)⟫) T :=
    (continuous_subtype_val.comp_continuousOn hG).inner
      (continuous_subtype_val.comp_continuousOn hL)
  have hval : ∀ x ∈ T, (G x = L x ∧ ⟪(G x : EuclideanSpace ℝ (Fin 3)), (L x : _)⟫ = 1) ∨
      (G x = -L x ∧ ⟪(G x : EuclideanSpace ℝ (Fin 3)), (L x : _)⟫ = -1) := fun x hx ↦ by
    have h1 : ⟪(L x : EuclideanSpace ℝ (Fin 3)), (L x : _)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    rcases RealProjectivePlane.mk_eq_mk_iff.1 (h x hx) with e | e
    · exact Or.inl ⟨e, by rw [e, h1]⟩
    · exact Or.inr ⟨e, by rw [e, coe_neg_sphere, inner_neg_left, h1]⟩
  by_contra! hne
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hne
  obtain ⟨-, e1⟩ := (hval x hx).resolve_left fun h ↦ hx' h.1
  obtain ⟨-, e2⟩ := (hval y hy).resolve_right fun h ↦ hy' h.1
  obtain ⟨z, hz, hz0⟩ := hT.intermediate_value hx hy hσ
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [e1]; norm_num, by rw [e2]; norm_num⟩)
  rcases hval z hz with e | e <;> linarith [e.2]

/-- The longitude of a point of the disc seen as a band. -/
def discLongitude (z : ℂ) : ℝ := max 0 (min 1 ((z.re / bandHalfWidth + 1) / 2))

/-- The latitude of a point of the disc seen as a band. -/
def discLatitude (z : ℂ) : ℝ := max (-1) (min 1 (z.im / bandHalfWidth))

/-- The longitude of a point of the disc is continuous. -/
@[fun_prop]
lemma continuous_discLongitude : Continuous discLongitude := by unfold discLongitude; fun_prop

/-- The latitude of a point of the disc is continuous. -/
@[fun_prop]
lemma continuous_discLatitude : Continuous discLatitude := by unfold discLatitude; fun_prop

/-- The disc wrapped as a band around the sphere. -/
def bandMap (z : ℂ) : TwoSphere := sphereBandPoint (discLongitude z) (discLatitude z)

/-- The band map is continuous. -/
@[fun_prop]
lemma continuous_bandMap : Continuous bandMap :=
  continuous_sphereBandPoint.comp (f := fun z : ℂ ↦ (discLongitude z, discLatitude z))
    (continuous_discLongitude.prodMk continuous_discLatitude)

/-- Outside the band every point goes to the class of the upper edge. -/
lemma sphereBandPoint_of_bandHalfWidth_le {z : ℂ} (hz : bandHalfWidth ≤ |z.im|) (s : ℝ) :
    RealProjectivePlane.mk (sphereBandPoint s (discLatitude z)) =
      RealProjectivePlane.mk (sphereBandPoint 0 1) := by
  have hc := bandHalfWidth_pos
  rcases le_or_gt 0 z.im with h | h
  · rw [abs_of_nonneg h] at hz
    have : discLatitude z = 1 := by
      rw [discLatitude, min_eq_left ((one_le_div hc).2 hz)]; norm_num
    rw [this, sphereBandPoint_one_right]
  · rw [abs_of_neg h] at hz
    have h2 : z.im / bandHalfWidth ≤ -1 := by rw [div_le_iff₀ hc]; linarith
    have : discLatitude z = -1 := by
      rw [discLatitude, min_eq_right (by linarith), max_eq_left h2]
    rw [this, sphereBandPoint_neg_one_right, RealProjectivePlane.mk_neg]

/-- On the circle inside the band the real part is at least the half width in size. -/
lemma re_sq_of_mem_arc {z : ℂ} (h1 : ‖z‖ = 1) (h2 : |z.im| ≤ bandHalfWidth) :
    bandHalfWidth ≤ |z.re| := by
  have h3 := norm_eq_one_iff_sq.1 h1
  have h4 : z.im ^ 2 ≤ bandHalfWidth ^ 2 := by
    rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [← abs_of_pos bandHalfWidth_pos]
  exact abs_le_abs_of_sq_le (by rw [bandHalfWidth_sq] at h4 ⊢; linarith)
where
  abs_le_abs_of_sq_le {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : |a| ≤ |b| := sq_le_sq.1 h

/-- The longitude is zero on the left arc. -/
lemma discLongitude_of_mem_leftArc {z : ℂ} (hz : z ∈ leftArc) : discLongitude z = 0 := by
  obtain ⟨h1, h2, h3⟩ := mem_leftArc_iff.1 hz
  have := re_sq_of_mem_arc h1 h2
  rw [abs_of_nonpos h3] at this
  have h4 : z.re / bandHalfWidth ≤ -1 := by rw [div_le_iff₀ bandHalfWidth_pos]; linarith
  rw [discLongitude, max_eq_left]
  exact le_trans (min_le_right _ _) (by linarith)

/-- The longitude is one on the right arc. -/
lemma discLongitude_of_mem_rightArc {z : ℂ} (hz : z ∈ rightArc) : discLongitude z = 1 := by
  obtain ⟨h1, h2, h3⟩ := mem_rightArc_iff.1 hz
  have := re_sq_of_mem_arc h1 h2
  rw [abs_of_nonneg h3] at this
  have h4 : 1 ≤ z.re / bandHalfWidth := (one_le_div bandHalfWidth_pos).2 this
  rw [discLongitude, min_eq_left (by linarith)]
  norm_num

/-- An inner point of the left arc is the point of an angle near a half turn. -/
lemma exists_mem_Ioo_of_mem_leftArc {z : ℂ} (hz : z ∈ leftArc) (hlt : |z.im| < bandHalfWidth) :
    ∃ t ∈ Ioo (3 * π / 4) (5 * π / 4), anglePoint t = z := by
  obtain ⟨t, ht, rfl⟩ := hz
  have h4 : Real.sin (π / 4) = bandHalfWidth := Real.sin_pi_div_four
  rw [anglePoint_im] at hlt
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e ↦ ?_, lt_of_le_of_ne ht.2 fun e ↦ ?_⟩, rfl⟩
  · rw [← e, show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, h4,
      abs_of_pos bandHalfWidth_pos] at hlt
    exact hlt.false
  · rw [e, show 5 * π / 4 = π / 4 + π by ring, Real.sin_add_pi, h4, abs_neg,
      abs_of_pos bandHalfWidth_pos] at hlt
    exact hlt.false

/-- An inner point of the right arc is the point of an angle near a full turn. -/
lemma exists_mem_Ioo_of_mem_rightArc {z : ℂ} (hz : z ∈ rightArc) (hlt : |z.im| < bandHalfWidth) :
    ∃ t ∈ Ioo (7 * π / 4) (9 * π / 4), anglePoint t = z := by
  obtain ⟨t, ht, rfl⟩ := hz
  have h4 : Real.sin (π / 4) = bandHalfWidth := Real.sin_pi_div_four
  rw [anglePoint_im] at hlt
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e ↦ ?_, lt_of_le_of_ne ht.2 fun e ↦ ?_⟩, rfl⟩
  · rw [← e, show 7 * π / 4 = -(π / 4) + 2 * π by ring, Real.sin_add_two_pi, Real.sin_neg, h4,
      abs_neg, abs_of_pos bandHalfWidth_pos] at hlt
    exact hlt.false
  · rw [e, show 9 * π / 4 = π / 4 + 2 * π by ring, Real.sin_add_two_pi, h4,
      abs_of_pos bandHalfWidth_pos] at hlt
    exact hlt.false

variable {S : Type*} [TopologicalSpace S] [T2Space S] [Nonempty S] {K : Set S} {f : S → TwoSphere}
  {ι : Type} [Finite ι] {g : ι → ℂ → TwoSphere} {p : ℂ → S}

omit [Nonempty S] in
/-- Extending a continuous real function from a closed subset of a compact set. -/
lemma exists_continuousOn_eq {A : Set S} (hK : IsCompact K) (hA : IsClosed A) (hAK : A ⊆ K)
    {θ₀ : S → ℝ} (hθ : ContinuousOn θ₀ A) :
    ∃ θ : S → ℝ, ContinuousOn θ K ∧ ∀ x ∈ A, θ x = θ₀ x := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set Fr : Set K := Subtype.val ⁻¹' A
  let θ₁ : C(Fr, ℝ) := ⟨fun a ↦ θ₀ a.1.1, hθ.comp_continuous (by fun_prop) fun a ↦ a.2⟩
  obtain ⟨θ₂, hθ₂⟩ := ContinuousMap.exists_restrict_eq (hA.preimage continuous_subtype_val) θ₁
  refine ⟨fun x ↦ if hx : x ∈ K then θ₂ ⟨x, hx⟩ else 0, ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact θ₂.continuous.congr fun x ↦ by simp [x.2]
  · simp only [dif_pos (hAK hx)]
    exact DFunLike.congr_fun hθ₂ ⟨⟨x, hAK hx⟩, hx⟩

open scoped Classical in
/-- A function on one boundary circle, continued by a constant on the others. -/
lemma IsPlanarRegion.continuousOn_ite_circle {X : Type*} [TopologicalSpace X]
    (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S) {i : ι} {θ : S → X} {c : X}
    (hθ : ContinuousOn θ (IsPlanarRegion.circle K f g i)) :
    ContinuousOn (fun x ↦ if x ∈ IsPlanarRegion.circle K f g i then θ x else c) (frontier K) := by
  have hC2 : IsClosed (⋃ k ∈ ({i}ᶜ : Set ι), IsPlanarRegion.circle K f g k) :=
    (toFinite _).isClosed_biUnion fun k _ ↦ (h.isCompact_circle k).isClosed
  have hsplit : frontier K = IsPlanarRegion.circle K f g i ∪
      ⋃ k ∈ ({i}ᶜ : Set ι), IsPlanarRegion.circle K f g k := by
    rw [h.frontier_eq hS]
    ext x
    simp only [mem_iUnion, mem_union, mem_compl_iff, mem_singleton_iff, exists_prop]
    refine ⟨fun ⟨k, hk⟩ ↦ (em (k = i)).elim (fun e ↦ Or.inl ?_) fun e ↦ Or.inr ⟨k, e, hk⟩,
      fun e ↦ e.elim (fun e ↦ ⟨i, e⟩) fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
    rw [← e]
    exact hk
  rw [hsplit]
  refine (hθ.congr fun x hx ↦ if_pos hx).union_of_isClosed
    (continuousOn_const.congr fun x hx ↦ if_neg ?_) (h.isCompact_circle i).isClosed hC2
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
  exact fun hxi ↦ hk (h.eq_of_mem_circle hxk hxi)

/-- The interior points of the two arcs of a band are interior in the union. -/
lemma IsPlanarRegion.band_mem_interior (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S)
    (hp : IsDiscMap p)
    (harc : ∀ z ∈ closedBall (0 : ℂ) 1, p z ∈ K ↔ z ∈ leftArc ∪ rightArc) {z : ℂ}
    (hz : z ∈ leftArc ∪ rightArc) (hlt : |z.im| < bandHalfWidth) :
    p z ∈ interior (K ∪ p '' closedBall 0 1) := by
  have hπ := Real.pi_pos
  have hc := bandHalfWidth_pos
  have hne : ∀ {y : ℂ}, ‖y‖ = 1 → |y.im| ≤ bandHalfWidth → y.re ≠ 0 := fun h1 h2 h0 ↦ by
    have := re_sq_of_mem_arc h1 h2
    rw [h0, abs_zero] at this
    linarith
  rcases hz with hz | hz
  · have hm : MapsTo squashLeft (closedBall 0 1) (closedBall 0 1) := fun y hy ↦
      mem_closedBall_zero_iff.2 (squashLeft_props (mem_closedBall_zero_iff.1 hy)).1
    have hpre : ∀ y ∈ closedBall (0 : ℂ) 1,
        (p ∘ squashLeft) y ∈ K ↔ y ∈ anglePoint '' Icc (3 * π / 4) (5 * π / 4) := fun y hy ↦ by
      obtain ⟨-, h2, h3, h4⟩ := squashLeft_props (mem_closedBall_zero_iff.1 hy)
      rw [comp_apply, harc _ (hm hy)]
      constructor
      · intro hmem
        have hn : ‖squashLeft y‖ = 1 := hmem.elim (fun e ↦ (mem_leftArc_iff.1 e).1)
          fun e ↦ (mem_rightArc_iff.1 e).1
        rw [h4 (h3 hn).1 (h3 hn).2] at hmem
        refine hmem.elim id fun e ↦ ?_
        obtain ⟨e1, e2, e3⟩ := mem_rightArc_iff.1 e
        exact absurd (le_antisymm (h3 hn).2 e3) (hne e1 e2)
      · intro hy'
        obtain ⟨e1, -, e3⟩ := mem_leftArc_iff.1 hy'
        rw [h4 e1 e3]
        exact Or.inl hy'
    obtain ⟨-, hint⟩ := h.glue_arc hS (hp.comp isDiscMap_squashLeft hm) (w := π / 2) (by linarith)
      (by linarith) (by linarith) hpre
    obtain ⟨t, ht, rfl⟩ := exists_mem_Ioo_of_mem_leftArc hz hlt
    have h' := hint t ht
    obtain ⟨e1, -, e3⟩ := mem_leftArc_iff.1 hz
    rw [comp_apply, (squashLeft_props e1.le).2.2.2 e1 e3, image_comp] at h'
    exact interior_mono (union_subset_union_right K (image_mono hm.image_subset)) h'
  · have hm : MapsTo squashRight (closedBall 0 1) (closedBall 0 1) := fun y hy ↦
      mem_closedBall_zero_iff.2 (squashRight_props (mem_closedBall_zero_iff.1 hy)).1
    have hpre : ∀ y ∈ closedBall (0 : ℂ) 1,
        (p ∘ squashRight) y ∈ K ↔ y ∈ anglePoint '' Icc (7 * π / 4) (9 * π / 4) := fun y hy ↦ by
      obtain ⟨-, h2, h3, h4⟩ := squashRight_props (mem_closedBall_zero_iff.1 hy)
      rw [comp_apply, harc _ (hm hy)]
      constructor
      · intro hmem
        have hn : ‖squashRight y‖ = 1 := hmem.elim (fun e ↦ (mem_leftArc_iff.1 e).1)
          fun e ↦ (mem_rightArc_iff.1 e).1
        rw [h4 (h3 hn).1 (h3 hn).2] at hmem
        refine hmem.symm.elim id fun e ↦ ?_
        obtain ⟨e1, e2, e3⟩ := mem_leftArc_iff.1 e
        exact absurd (le_antisymm e3 (h3 hn).2) (hne e1 e2)
      · intro hy'
        obtain ⟨e1, -, e3⟩ := mem_rightArc_iff.1 hy'
        rw [h4 e1 e3]
        exact Or.inr hy'
    obtain ⟨-, hint⟩ := h.glue_arc hS (hp.comp isDiscMap_squashRight hm) (w := π / 2) (by linarith)
      (by linarith) (by linarith) hpre
    obtain ⟨t, ht, rfl⟩ := exists_mem_Ioo_of_mem_rightArc hz hlt
    have h' := hint t ht
    obtain ⟨e1, -, e3⟩ := mem_rightArc_iff.1 hz
    rw [comp_apply, (squashRight_props e1.le).2.2.2 e1 e3, image_comp] at h'
    exact interior_mono (union_subset_union_right K (image_mono hm.image_subset)) h'

/-- A map to the sphere cannot lift both the meridian on a region and a twisted band over it. -/
lemma IsPlanarRegion.false_of_lift (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S)
    (hp : IsDiscMap p) {θ : S → ℝ} {G : S → TwoSphere} (hGc : Continuous G)
    (hθc : ContinuousOn θ K)
    (hGK : ∀ x ∈ K, RealProjectivePlane.mk (G x) = RealProjectivePlane.mk (sphereBandPoint 0 (θ x)))
    (hGP : ∀ z ∈ closedBall (0 : ℂ) 1, RealProjectivePlane.mk (G (p z)) =
      RealProjectivePlane.mk (bandMap z))
    (hendA : p ((-1 : ℝ) : ℂ) ∈ K ∧ θ (p ((-1 : ℝ) : ℂ)) = 0)
    (hendB : p ((1 : ℝ) : ℂ) ∈ K ∧ θ (p ((1 : ℝ) : ℂ)) = 0) : False := by
  have hseg : MapsTo (fun s : ℝ ↦ (s : ℂ)) (Icc (-1) 1) (closedBall 0 1) := fun s hs ↦
    mem_closedBall_zero_iff.2 (by rw [norm_real]; exact abs_le.2 hs)
  have hK' := exists_sign_lift (h.isPreconnected hS) hGc.continuousOn
    (continuous_sphereBandPoint_zero.comp_continuousOn hθc) hGK
  have hP' := exists_sign_lift (T := Icc (-1 : ℝ) 1) isPreconnected_Icc
    (G := fun s : ℝ ↦ G (p (s : ℂ))) (L := fun s : ℝ ↦ bandMap (s : ℂ))
    (hGc.comp_continuousOn (hp.continuousOn.comp continuous_ofReal.continuousOn hseg))
    (continuous_bandMap.comp continuous_ofReal).continuousOn fun s hs ↦ hGP _ (hseg hs)
  obtain ⟨hAK, hθA⟩ := hendA
  obtain ⟨hBK, hθB⟩ := hendB
  have hA : ((-1 : ℝ) : ℂ) ∈ leftArc := mem_leftArc_iff.2 (by simp [bandHalfWidth_pos.le])
  have hB : ((1 : ℝ) : ℂ) ∈ rightArc := mem_rightArc_iff.2 (by simp [bandHalfWidth_pos.le])
  have hlA : bandMap ((-1 : ℝ) : ℂ) = sphereBandPoint 0 0 := by
    simp only [bandMap, discLongitude_of_mem_leftArc hA]
    simp [discLatitude]
  have hlB : bandMap ((1 : ℝ) : ℂ) = -sphereBandPoint 0 0 := by
    simp only [bandMap, discLongitude_of_mem_rightArc hB]
    rw [sphereBandPoint_one_left]
    simp [discLatitude]
  have hne : sphereBandPoint 0 0 ≠ -sphereBandPoint 0 0 := fun e ↦ by
    have := congrArg (fun v : TwoSphere ↦ (v : EuclideanSpace ℝ (Fin 3)) 0) e
    simp [sphereBandPoint] at this
    linarith
  have m1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have m2 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  rcases hK' with hk | hk <;> rcases hP' with hq | hq <;>
    (have a1 := hk _ hAK; have a2 := hk _ hBK; have b1 := hq _ m1; have b2 := hq _ m2
     simp only [comp_apply, hθA, hθB, hlA, hlB, neg_neg] at a1 a2 b1 b2
     rw [a1] at b1
     rw [a2] at b2
     first | exact hne b1 | exact hne b1.symm | exact hne b2 | exact hne b2.symm)

/-- A band glued with a twist contradicts liftability. -/
theorem IsPlanarRegion.not_twisted (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S)
    (hl : HasLiftableMaps S) (hp : IsDiscMap p)
    (harc : ∀ z ∈ closedBall (0 : ℂ) 1, p z ∈ K ↔ z ∈ leftArc ∪ rightArc) {i : ι} {T : ℂ ≃ₜ ℂ}
    (hT : ∀ z, ‖T z‖ = ‖z‖) (hTl : ∀ z ∈ leftArc, g i (T z) = f (p z))
    (hTr : ∀ z ∈ rightArc, g i (T z) = f (p (conj z))) : False := by
  classical
  have hc := bandHalfWidth_pos
  have hcB : ∀ {z : ℂ}, z ∈ leftArc ∪ rightArc → z ∈ closedBall (0 : ℂ) 1 := fun {z} hz ↦
    mem_closedBall_zero_iff.2 (hz.elim (fun e ↦ (mem_leftArc_iff.1 e).1.le)
      fun e ↦ (mem_rightArc_iff.1 e).1.le)
  set Ci := IsPlanarRegion.circle K f g i
  set y : S → ℂ := fun x ↦ T.symm (invFunOn (g i) (closedBall 0 1) (f x))
  have hyc : ContinuousOn y Ci := T.symm.continuous.comp_continuousOn
    ((continuousOn_invFunOn (isCompact_closedBall _ _) (h.isDiscMap i).continuousOn
      (h.isDiscMap i).injOn).comp (h.continuousOn.mono inter_subset_left) fun x hx ↦
        image_mono sphere_subset_closedBall hx.2)
  have hy : ∀ x ∈ Ci, ‖y x‖ = 1 ∧ g i (T (y x)) = f x := fun x hx ↦ by
    obtain ⟨u, hu, hux⟩ := hx.2
    have : invFunOn (g i) (closedBall 0 1) (f x) = u := by
      rw [← hux]
      exact (h.isDiscMap i).injOn.leftInvOn_invFunOn (sphere_subset_closedBall hu)
    simp only [y, this, T.apply_symm_apply]
    exact ⟨by rw [← hT (T.symm u), T.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 hu, hux⟩
  have hyp : ∀ z ∈ leftArc ∪ rightArc, ∀ w ∈ leftArc ∪ rightArc, g i (T w) = f (p z) →
      p z ∈ Ci ∧ y (p z) = w := fun z hz w hw he ↦ by
    have hw1 : ‖w‖ = 1 := hw.elim (fun e ↦ (mem_leftArc_iff.1 e).1)
      fun e ↦ (mem_rightArc_iff.1 e).1
    refine ⟨⟨(harc z (hcB hz)).2 hz, T w, mem_sphere_zero_iff_norm.2 (by rw [hT, hw1]), he⟩, ?_⟩
    simp only [y, ← he, (h.isDiscMap i).injOn.leftInvOn_invFunOn
      (show T w ∈ closedBall (0 : ℂ) 1 from mem_closedBall_zero_iff.2 (by rw [hT, hw1])),
      T.symm_apply_apply]
  set θ₀ : S → ℝ := fun x ↦ if x ∈ Ci then discLatitude (y x) else 1
  obtain ⟨θ, hθc, hθf'⟩ := exists_continuousOn_eq h.isCompact isClosed_frontier
    h.isCompact.isClosed.frontier_subset
    (h.continuousOn_ite_circle hS (i := i) (c := (1 : ℝ))
      (continuous_discLatitude.comp_continuousOn hyc))
  have hθf : ∀ x ∈ frontier K, θ x = θ₀ x := hθf'
  have hfr : ∀ {x : S} {k : ι}, x ∈ IsPlanarRegion.circle K f g k → x ∈ frontier K :=
    fun {x k} hx ↦ (h.frontier_eq hS).symm ▸ mem_iUnion.2 ⟨k, hx⟩
  set P := p '' closedBall (0 : ℂ) 1
  set inv := invFunOn p (closedBall 0 1)
  set mk := RealProjectivePlane.mk
  set base := mk (sphereBandPoint 0 1)
  set F : S → RealProjectivePlane := fun x ↦ if x ∈ K then mk (sphereBandPoint 0 (θ x))
    else if x ∈ P then mk (bandMap (inv x)) else base
  have hFP : ∀ z ∈ closedBall (0 : ℂ) 1, F (p z) = mk (bandMap z) := fun z hz ↦ by
    by_cases hzK : p z ∈ K
    · simp only [F, if_pos hzK, bandMap]
      rcases (harc z hz).1 hzK with e | e
      · obtain ⟨hci, hye⟩ := hyp z (Or.inl e) z (Or.inl e) (hTl z e)
        rw [hθf _ (hfr hci), show θ₀ (p z) = discLatitude (y (p z)) from if_pos hci, hye,
          discLongitude_of_mem_leftArc e]
      · have e' := conj_mem_rightArc e
        obtain ⟨hci, hye⟩ := hyp z (Or.inr e) (conj z) (Or.inr e')
          (by rw [hTr _ e', conj_conj])
        have hneg : discLatitude (conj z) = -discLatitude z := by
          obtain ⟨-, e2, -⟩ := mem_rightArc_iff.1 e
          obtain ⟨l, r⟩ := abs_le.1 e2
          have h1 : z.im / bandHalfWidth ≤ 1 := by rw [div_le_iff₀ hc]; linarith
          have h2 : -1 ≤ z.im / bandHalfWidth := by rw [le_div_iff₀ hc]; linarith
          simp only [discLatitude, conj_im, neg_div]
          rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h1,
            max_eq_right h2]
        rw [hθf _ (hfr hci), show θ₀ (p z) = discLatitude (y (p z)) from if_pos hci, hye, hneg,
          discLongitude_of_mem_rightArc e, sphereBandPoint_one_left]
        exact (RealProjectivePlane.mk_neg _).symm
    · have hzP : p z ∈ P := mem_image_of_mem p hz
      have hiz : inv (p z) = z := hp.injOn.leftInvOn_invFunOn hz
      simp only [F]
      rw [if_neg hzK, if_pos hzP, hiz]
  have hFbase : ∀ x ∈ closure (K ∪ P)ᶜ, F x = base := fun x hx ↦ by
    have hxi : x ∉ interior (K ∪ P) := by rwa [← mem_compl_iff, ← closure_compl]
    by_cases hxK : x ∈ K
    · simp only [F, if_pos hxK]
      obtain ⟨k, hk⟩ : ∃ k, x ∈ IsPlanarRegion.circle K f g k := by
        by_contra! hne
        exact hxi (interior_mono subset_union_left ((h.mem_interior_iff hS hxK).2 hne))
      rw [hθf x (hfr hk)]
      by_cases hki : x ∈ Ci
      · rw [show θ₀ x = discLatitude (y x) from if_pos hki]
        obtain ⟨hy1, hyx⟩ := hy x hki
        refine sphereBandPoint_of_bandHalfWidth_le ?_ 0
        by_contra! hlt
        rcases le_total (y x).re 0 with hre | hre
        · have hmem : y x ∈ leftArc := mem_leftArc_iff.2 ⟨hy1, hlt.le, hre⟩
          have hxe : x = p (y x) := h.injOn hxK ((harc _ (hcB (Or.inl hmem))).2 (Or.inl hmem))
            (by rw [← hTl _ hmem, hyx])
          exact hxi (hxe ▸ h.band_mem_interior hS hp harc (Or.inl hmem) hlt)
        · have hmem : y x ∈ rightArc := mem_rightArc_iff.2 ⟨hy1, hlt.le, hre⟩
          have hmem' := conj_mem_rightArc hmem
          have hxe : x = p (conj (y x)) := h.injOn hxK
            ((harc _ (hcB (Or.inr hmem'))).2 (Or.inr hmem')) (by rw [← hTr _ hmem, hyx])
          exact hxi (hxe ▸ h.band_mem_interior hS hp harc (Or.inr hmem')
            (by rwa [conj_im, abs_neg]))
      · rw [show θ₀ x = 1 from if_neg hki]
    · by_cases hxP : x ∈ P
      · obtain ⟨z, hz, rfl⟩ := hxP
        rw [hFP z hz]
        refine sphereBandPoint_of_bandHalfWidth_le ?_ _
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with h1 | h1
        · exact absurd (interior_maximal ((image_mono ball_subset_closedBall).trans
            subset_union_right) (hp.isOpen_image_ball hS)
            (mem_image_of_mem p (mem_ball_zero_iff.2 h1))) hxi
        · by_contra! hlt
          refine hxK ((harc z hz).2 ?_)
          rcases le_total z.re 0 with hre | hre
          · exact Or.inl (mem_leftArc_iff.2 ⟨h1, hlt.le, hre⟩)
          · exact Or.inr (mem_rightArc_iff.2 ⟨h1, hlt.le, hre⟩)
      · simp [F, hxK, hxP]
  have hinv : ContinuousOn inv P :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hp.continuousOn hp.injOn
  have hline : ContinuousOn (fun x ↦ sphereBandPoint 0 (θ x)) K :=
    continuous_sphereBandPoint_zero.comp_continuousOn hθc
  have hFc : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set S) = (K ∪ P) ∪ closure (K ∪ P)ᶜ from
      (eq_univ_of_forall fun x ↦ (em (x ∈ K ∪ P)).imp_right fun hx ↦ subset_closure hx).symm]
    refine ((((RealProjectivePlane.continuous_mk.comp_continuousOn hline).congr
      fun x hx ↦ if_pos hx).union_of_isClosed ?_ h.isCompact.isClosed
      hp.isCompact_image.isClosed)).union_of_isClosed (continuousOn_const.congr hFbase)
      (h.isCompact.isClosed.union hp.isCompact_image.isClosed) isClosed_closure
    refine ((RealProjectivePlane.continuous_mk.comp continuous_bandMap).comp_continuousOn
      hinv).congr ?_
    rintro _ ⟨z, hz, rfl⟩
    refine (hFP z hz).trans ?_
    simp only [inv, comp_apply, hp.injOn.leftInvOn_invFunOn hz, mk]
  obtain ⟨G, hG⟩ := hl.exists_lift_projective ⟨F, hFc⟩
    ⟨K ∪ P, h.isCompact.union hp.isCompact_image, base, fun x hx ↦ by
      rw [mem_union, not_or] at hx
      exact (if_neg hx.1).trans (if_neg hx.2)⟩
  have hend : ∀ s : ℝ, (s : ℂ) ∈ leftArc ∪ rightArc → p (s : ℂ) ∈ K ∧ θ (p (s : ℂ)) = 0 :=
    fun s hs ↦ by
    refine ⟨(harc _ (hcB hs)).2 hs, ?_⟩
    obtain ⟨hci, hye⟩ := hyp (s : ℂ) hs (s : ℂ) hs (hs.elim (hTl _) fun e ↦ by
      rw [hTr _ e, conj_ofReal])
    rw [hθf _ (hfr hci), show θ₀ (p (s : ℂ)) = discLatitude (y (p (s : ℂ))) from if_pos hci, hye]
    simp [discLatitude]
  have hA : ((-1 : ℝ) : ℂ) ∈ leftArc := mem_leftArc_iff.2 (by simp [bandHalfWidth_pos.le])
  have hB : ((1 : ℝ) : ℂ) ∈ rightArc := mem_rightArc_iff.2 (by simp [bandHalfWidth_pos.le])
  exact h.false_of_lift hS hp G.continuous hθc (fun x hx ↦ by rw [hG x]; exact if_pos hx)
    (fun z hz ↦ by rw [hG]; exact hFP z hz) (hend _ (Or.inl hA)) (hend _ (Or.inr hB))

/-- **Two arcs**: in a surface with liftable maps a disc meeting a planar region in two arcs
glues to give a planar region. -/
theorem IsPlanarRegion.glue_pair (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S)
    (hl : HasLiftableMaps S) (hp : IsDiscMap p) {w a b a' b' : ℝ} (hwa : w < a) (hab : a < b)
    (hba' : b < a') (hab' : a' < b') (hbw : b' < w + 2 * π)
    (harc : ∀ z ∈ closedBall (0 : ℂ) 1,
      p z ∈ K ↔ z ∈ anglePoint '' Icc a b ∪ anglePoint '' Icc a' b') :
    IsPlanar (K ∪ p '' closedBall 0 1) := by
  have hπ := Real.pi_pos
  have haff : ∀ {u v s t : ℝ}, u < v → s < t →
      ∃ F : ℝ → ℝ, (ContinuousOn F (Icc u v) ∧ StrictMonoOn F (Icc u v)) ∧ F u = s ∧ F v = t ∧
        F '' Icc u v = Icc s t := fun {u v s t} huv hst ↦ by
    obtain ⟨F, hF, h0, h1⟩ := exists_strictMono_affine huv hst
    refine ⟨F, hF, h0, h1, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨h0 ▸ hF.2.monotoneOn (left_mem_Icc.2 huv.le) hx hx.1,
        h1 ▸ hF.2.monotoneOn hx (right_mem_Icc.2 huv.le) hx.2⟩
    · have := intermediate_value_Icc huv.le hF.1
      rwa [h0, h1] at this
  obtain ⟨φ, hφ, hφ0, hφ1, hφim⟩ := haff (u := 3 * π / 4) (v := 5 * π / 4) (by linarith) hab
  obtain ⟨χ, hχ, hχ0, hχ1, hχim⟩ := haff (u := 7 * π / 4) (v := 9 * π / 4) (by linarith) hab'
  obtain ⟨R, hR, hRl, hRr⟩ := exists_homeomorph_pair_angle hφ.1 hφ.2 hχ.1 hχ.2 (c := w)
    (by rw [hφ0]; exact hwa) (by rw [hφ1, hχ0]; exact hba') (by rw [hχ1]; exact hbw)
  have hRarcs : R '' (leftArc ∪ rightArc) = anglePoint '' Icc a b ∪ anglePoint '' Icc a' b' := by
    rw [image_union, ← hφim, ← hχim, leftArc, rightArc, image_image, image_image, image_image,
      image_image]
    exact congrArg₂ _ (image_congr hRl) (image_congr hRr)
  set p' := p ∘ R
  have hRm : MapsTo R (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, hR]; exact mem_closedBall_zero_iff.1 hz
  have hp' : IsDiscMap p' := hp.comp ⟨R.continuous.continuousOn, R.injective.injOn⟩ hRm
  have himg : p' '' closedBall 0 1 = p '' closedBall 0 1 := by
    rw [image_comp]
    congr 1
    refine hRm.image_subset.antisymm fun z hz ↦ ⟨R.symm z, ?_, R.apply_symm_apply z⟩
    rw [mem_closedBall_zero_iff, ← hR (R.symm z), R.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hz
  have harc' : ∀ z ∈ closedBall (0 : ℂ) 1, p' z ∈ K ↔ z ∈ leftArc ∪ rightArc := fun z hz ↦ by
    show p (R z) ∈ K ↔ _
    rw [harc _ (hRm hz), ← hRarcs, R.injective.mem_set_image]
  have hn1 : ∀ {z : ℂ}, z ∈ leftArc ∪ rightArc → ‖z‖ = 1 := fun hz ↦
    hz.elim (fun e ↦ (mem_leftArc_iff.1 e).1) fun e ↦ (mem_rightArc_iff.1 e).1
  have hcB : ∀ {z : ℂ}, z ∈ leftArc ∪ rightArc → z ∈ closedBall (0 : ℂ) 1 := fun hz ↦
    mem_closedBall_zero_iff.2 (hn1 hz).le
  have hball : Disjoint (p' '' ball 0 1) K := disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ hzK
    exact (mem_ball_zero_iff.1 hz).ne (hn1 ((harc' z (ball_subset_closedBall hz)).1 hzK))
  have hA0 : anglePoint π ∈ leftArc := mem_image_of_mem _ ⟨by linarith, by linarith⟩
  obtain ⟨i, hi⟩ := h.exists_mem_circle hS hp' hball (hn1 (Or.inl hA0)).le
    ((harc' _ (hcB (Or.inl hA0))).2 (Or.inl hA0))
  have hall : ∀ z ∈ leftArc ∪ rightArc, p' z ∈ IsPlanarRegion.circle K f g i := fun z hz ↦ by
    obtain ⟨j, hj⟩ := h.exists_mem_circle hS hp' hball (hn1 hz).le ((harc' z (hcB hz)).2 hz)
    rwa [h.eq_of_mem_circle_of_disc hS hl hp' hball (hn1 (Or.inl hA0)).le (hn1 hz).le hi hj]
  set α : ℂ → ℂ := fun z ↦ invFunOn (g i) (closedBall 0 1) (f (p' z))
  have hα : ∀ z ∈ leftArc ∪ rightArc, ‖α z‖ = 1 ∧ g i (α z) = f (p' z) := fun z hz ↦ by
    obtain ⟨y, hy, hye⟩ := (hall z hz).2
    simp only [α, ← hye, (h.isDiscMap i).injOn.leftInvOn_invFunOn (sphere_subset_closedBall hy)]
    exact ⟨mem_sphere_zero_iff_norm.1 hy, trivial⟩
  have hαc : ContinuousOn α (leftArc ∪ rightArc) :=
    (continuousOn_invFunOn (isCompact_closedBall _ _) (h.isDiscMap i).continuousOn
      (h.isDiscMap i).injOn).comp ((h.continuousOn.comp (hp'.continuousOn.mono fun z hz ↦ hcB hz))
        fun z hz ↦ (harc' z (hcB hz)).2 hz) fun z hz ↦
          image_mono sphere_subset_closedBall (hall z hz).2
  have hαi : InjOn α (leftArc ∪ rightArc) := fun z hz y hy he ↦ hp'.injOn (hcB hz) (hcB hy)
    (h.injOn ((harc' z (hcB hz)).2 hz) ((harc' y (hcB hy)).2 hy)
      (by rw [← (hα z hz).2, he, (hα y hy).2]))
  obtain ⟨T, hT, hTl, hTr⟩ := exists_homeomorph_extend_pair hαc hαi fun z hz ↦ (hα z hz).1
  rcases hTr with hTr | hTr
  swap
  · exact (h.not_twisted hS hl hp' harc' hT (fun z hz ↦ by rw [hTl hz, (hα z (Or.inl hz)).2])
      fun z hz ↦ by rw [hTr hz]; exact (hα _ (Or.inr (conj_mem_rightArc hz))).2).elim
  have hTe : EqOn T α (leftArc ∪ rightArc) := fun z hz ↦ hz.elim (fun e ↦ hTl e) fun e ↦ hTr e
  obtain ⟨cap, hcap, hcapc, hcapi⟩ := exists_capTop
  set c : Bool → ℂ → ℂ := fun b ↦ if b then T ∘ cap else T ∘ conj ∘ cap
  have hTm : MapsTo T (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, hT]; exact mem_closedBall_zero_iff.1 hz
  have hTd : IsDiscMap T := ⟨T.continuous.continuousOn, T.injective.injOn⟩
  have hcapm : MapsTo cap (closedBall 0 1) (closedBall 0 1) := fun z hz ↦
    (hcapc ▸ mem_image_of_mem cap hz : cap z ∈ closedBall (0 : ℂ) 1 ∩ _).1
  have hconjm : MapsTo (conj : ℂ → ℂ) (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    simpa using hz
  have hconjd : IsDiscMap (conj : ℂ → ℂ) :=
    ⟨continuous_conj.continuousOn, (star_injective).injOn⟩
  have hbm : MapsTo squashBand (closedBall 0 1) (closedBall 0 1) := fun z hz ↦
    mem_closedBall_zero_iff.2 (squashBand_props (mem_closedBall_zero_iff.1 hz)).1
  have harcs_iff : ∀ {z : ℂ}, z ∈ leftArc ∪ rightArc ↔ ‖z‖ = 1 ∧ |z.im| ≤ bandHalfWidth :=
    fun {z} ↦ ⟨fun hz ↦ hz.elim (fun e ↦ ⟨(mem_leftArc_iff.1 e).1, (mem_leftArc_iff.1 e).2.1⟩)
      fun e ↦ ⟨(mem_rightArc_iff.1 e).1, (mem_rightArc_iff.1 e).2.1⟩,
      fun ⟨e1, e2⟩ ↦ (le_total z.re 0).imp (fun e ↦ mem_leftArc_iff.2 ⟨e1, e2, e⟩)
        fun e ↦ mem_rightArc_iff.2 ⟨e1, e2, e⟩⟩
  have hψK : ∀ z ∈ closedBall (0 : ℂ) 1, p' z ∈ K → f (p' z) = g i ((T ∘ squashBand) z) :=
    fun z hz hzK ↦ by
    have hza := (harc' z hz).1 hzK
    rw [comp_apply, (squashBand_props (mem_closedBall_zero_iff.1 hz)).2.2.2
      (harcs_iff.1 hza).1 (harcs_iff.1 hza).2, hTe hza, (hα z hza).2]
  have hψout : ∀ z ∈ closedBall (0 : ℂ) 1, ‖(T ∘ squashBand) z‖ = 1 → p' z ∈ K := fun z hz h1 ↦ by
    rw [comp_apply, hT] at h1
    exact (harc' z hz).2
      (harcs_iff.2 ((squashBand_props (mem_closedBall_zero_iff.1 hz)).2.2.1 h1))
  have hcd : ∀ b, IsDiscMap (c b) := fun b ↦ by
    cases b
    · exact hTd.comp (hconjd.comp hcap hcapm) (hconjm.comp hcapm)
    · exact hTd.comp hcap hcapm
  have hcm : ∀ b, MapsTo (c b) (closedBall 0 1) (closedBall 0 1) := fun b ↦ by
    cases b
    · exact hTm.comp (hconjm.comp hcapm)
    · exact hTm.comp hcapm
  have hup : ∀ z ∈ closedBall (0 : ℂ) 1, bandHalfWidth ≤ (cap z).im := fun z hz ↦
    (hcapc ▸ mem_image_of_mem cap hz : cap z ∈ closedBall (0 : ℂ) 1 ∩ {w | bandHalfWidth ≤ w.im}).2
  have hdisj : Pairwise fun a b ↦
      Disjoint (c a '' closedBall 0 1) (c b '' closedBall 0 1) := by
    have key : Disjoint (c true '' closedBall 0 1) (c false '' closedBall 0 1) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, he⟩
      have := congrArg Complex.im (T.injective he)
      simp only [comp_apply, conj_im] at this
      linarith [hup z hz, hup u hu, bandHalfWidth_pos]
    intro x y hxy
    cases x <;> cases y
    · exact absurd rfl hxy
    · exact key.symm
    · exact key
    · exact absurd rfl hxy
  have hcover : (⋃ b, c b '' ball 0 1) = ball 0 1 \ (T ∘ squashBand) '' closedBall 0 1 := by
    ext q
    obtain ⟨y, rfl⟩ : ∃ y, T y = q := ⟨T.symm q, T.apply_symm_apply q⟩
    have hrhs : T y ∈ ball (0 : ℂ) 1 \ (T ∘ squashBand) '' closedBall 0 1 ↔
        ‖y‖ < 1 ∧ bandHalfWidth < |y.im| := by
      rw [Set.mem_sdiff, mem_ball_zero_iff, hT, image_comp, T.injective.mem_set_image]
      refine and_congr_right fun hy ↦ ⟨fun hn ↦ ?_, ?_⟩
      · by_contra! hle
        obtain ⟨u, hu, hue⟩ := exists_squashBand_eq hy.le hle
        exact hn ⟨u, mem_closedBall_zero_iff.2 hu, hue⟩
      · rintro hlt ⟨u, hu, rfl⟩
        exact hlt.not_ge (squashBand_props (mem_closedBall_zero_iff.1 hu)).2.1
    rw [hrhs, mem_iUnion, Bool.exists_bool]
    simp only [c, ↓reduceIte, Bool.false_eq_true, image_comp, T.injective.mem_set_image, hcapi]
    have hflip : y ∈ (conj : ℂ → ℂ) '' (ball 0 1 ∩ {z | bandHalfWidth < z.im}) ↔
        ‖y‖ < 1 ∧ bandHalfWidth < -y.im := by
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        exact ⟨by simpa using hu1, by simpa using hu2⟩
      · rintro ⟨e1, e2⟩
        exact ⟨conj y, ⟨by simpa using e1, by simpa using e2⟩, conj_conj y⟩
    rw [hflip, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq, lt_abs]
    tauto
  obtain ⟨f', hf', -, -⟩ := h.glue hp' i (hTd.comp isDiscMap_squashBand hbm) (hTm.comp hbm) hψK
    hψout hcd hcm hdisj hcover
  rw [himg] at hf'
  exact ⟨f', _, inferInstance, _, hf'⟩

end Port

end
