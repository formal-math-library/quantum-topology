/-
Coordinates on a curve with a sphere glued at a mark.
-/
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.CoordinateSystem
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Bubble
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Disc
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Pieces

/-!
# Coordinates at the special points of the bubble

On a curve with a disc at a mark the other marks get coordinates with discs off the unit disc;
on the sphere the coordinates are `4 / w` at infinity, `4 w` at `0` and `4 (w - 1)` at `1`.

## Main definitions

* `StableMappingClass.Recon.DiscCurve.bubbleCoord`.

## Main results

* `DiscCurve.exists_markCoord`, `DiscCurve.isCoordinateSystem_bubbleCoord`.
* `DiscCurve.mem_core_inl_iff`.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {g m : ℕ} {i : Fin (m + 1)}

namespace DiscCurve

variable (D : DiscCurve g (m + 1) i)

/-- The other marks have coordinates with unit discs off that of the disc. -/
theorem exists_markCoord : ∃ ζ : Fin (m + 1) → OpenPartialHomeomorph D.curve.carrier ℂ,
    IsCoordinateSystem D.curve.mark ζ ∧ ζ i = D.chart := by
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem D.curve.injective_mark
  set φ := D.chart
  have hK : IsClosed (φ.symm '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono
      ((closedBall_subset_closedBall one_le_two).trans D.closedBall_subset))).isClosed
  have hsmall : ∀ k, ∃ R ∈ Ioc (0 : ℝ) 1, k ≠ i →
      Disjoint ((z k).symm '' closedBall 0 R) (φ.symm '' closedBall 0 1) := fun k => by
    by_cases hk : k = i
    · exact ⟨1, ⟨one_pos, le_rfl⟩, fun h => absurd hk h⟩
    have hmem : D.curve.mark k ∉ φ.symm '' closedBall 0 1 := fun h =>
      D.mark_notMem k hk (image_mono (closedBall_subset_closedBall one_le_two) h)
    have h1 := (z k).tendsto_symm (hz.1 k).2.1 (hK.isOpen_compl.mem_nhds hmem)
    rw [(hz.1 k).2.2.1] at h1
    obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1 h1
    refine ⟨min R 1, ⟨lt_min hR one_pos, min_le_right _ _⟩, fun _ => Set.disjoint_left.2 ?_⟩
    rintro _ ⟨u, hu, rfl⟩ hu'
    exact hsub (closedBall_subset_closedBall (min_le_left _ _) hu) hu'
  choose R hR hdisj using hsmall
  have hR' : ∀ k, ((R k : ℂ))⁻¹ ≠ 0 := fun k =>
    inv_ne_zero (Complex.ofReal_ne_zero.2 (hR k).1.ne')
  let ζ : Fin (m + 1) → OpenPartialHomeomorph D.curve.carrier ℂ := fun k =>
    if k = i then φ else (z k).transHomeomorph (affineHomeomorph 0 (hR' k))
  have hζi : ζ i = φ := if_pos rfl
  have hζ : ∀ k ≠ i, ζ k = (z k).transHomeomorph (affineHomeomorph 0 (hR' k)) := fun k hk =>
    if_neg hk
  have hu : ∀ k, ∀ u ∈ closedBall (0 : ℂ) 1,
      (affineHomeomorph 0 (hR' k)).symm u ∈ closedBall (0 : ℂ) (R k) := fun k u hu => by
    show ((R k : ℂ))⁻¹⁻¹ * (-0 + u) ∈ closedBall (0 : ℂ) (R k)
    rw [inv_inv, neg_zero, zero_add, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hR k).1.le]
    exact mul_le_of_le_one_right (hR k).1.le (mem_closedBall_zero_iff.1 hu)
  have himg : ∀ k ≠ i, (ζ k).symm '' closedBall 0 1 ⊆ (z k).symm '' closedBall 0 (R k) :=
    fun k hk => by
      rw [hζ k hk]
      rintro _ ⟨u, hu', rfl⟩
      exact ⟨_, hu k u hu', rfl⟩
  refine ⟨ζ, ⟨fun k => ?_, fun k l hkl => ?_⟩, hζi⟩
  · rcases eq_or_ne k i with rfl | hk
    · rw [hζi]
      exact ⟨D.chart_mem, D.mark_mem, D.chart_mark,
        (closedBall_subset_closedBall one_le_two).trans D.closedBall_subset⟩
    · rw [hζ k hk]
      refine ⟨transHomeomorph_affine_mem_maximalAtlas (hz.1 k).1 _ _, (hz.1 k).2.1, ?_,
        fun u hu' => (hz.1 k).2.2.2 (closedBall_subset_closedBall (hR k).2 (hu k u hu'))⟩
      show 0 + ((R k : ℂ))⁻¹ * z k (D.curve.mark k) = 0
      rw [(hz.1 k).2.2.1, mul_zero, add_zero]
  · rcases eq_or_ne k i with rfl | hk
    · rw [Function.onFun, hζi]
      exact (hdisj l hkl.symm).symm.mono_right (himg l hkl.symm)
    rcases eq_or_ne l i with rfl | hl
    · rw [Function.onFun, hζi]
      exact (hdisj k hk).mono_left (himg k hk)
    exact (hz.2 hkl).mono ((himg k hk).trans (image_mono (closedBall_subset_closedBall (hR k).2)))
      ((himg l hl).trans (image_mono (closedBall_subset_closedBall (hR l).2)))

end DiscCurve

/-- The coordinate `4 / w` of the sphere at infinity. -/
def farCoord : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  chartInfty.transHomeomorph (affineHomeomorph 0 (R := 4) (by norm_num))

/-- The coordinate `4 (w - c)` of the sphere at `c`. -/
def nearCoord (c : ℂ) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  chartZero.transHomeomorph (affineHomeomorph (-(4 * c)) (R := 4) (by norm_num))

/-- The inverse of the coordinate at a finite point. -/
theorem nearCoord_symm_apply (c v : ℂ) :
    (nearCoord c).symm v = ((c + v / 4 : ℂ) : OnePoint ℂ) := by
  show chartZero.symm ((4 : ℂ)⁻¹ * (-(-(4 * c)) + v)) = _
  rw [chartZero_symm_apply]
  exact congrArg _ (by ring)

/-- The inverse of the coordinate at infinity. -/
theorem farCoord_symm_apply (v : ℂ) :
    farCoord.symm v = sphereInv ((v / 4 : ℂ) : OnePoint ℂ) := by
  show chartInfty.symm ((4 : ℂ)⁻¹ * (-0 + v)) = _
  rw [chartInfty_symm_apply, show (4 : ℂ)⁻¹ * (-0 + v) = v / 4 by ring]

/-- The coordinates of the sphere at infinity and at finite points. -/
theorem sphereCoord_mem :
    (farCoord ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) ∧
      OnePoint.infty ∈ farCoord.source ∧ farCoord OnePoint.infty = 0 ∧
      farCoord.target = univ) ∧
    ∀ c : ℂ, nearCoord c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) ∧
      (c : OnePoint ℂ) ∈ (nearCoord c).source ∧ nearCoord c c = 0 ∧
      (nearCoord c).target = univ := by
  refine ⟨⟨transHomeomorph_affine_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas chartInfty_mem_atlas) _ _, ?_, ?_, ?_⟩, fun c =>
    ⟨transHomeomorph_affine_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas chartZero_mem_atlas) _ _, ?_, ?_, ?_⟩⟩
  · show OnePoint.infty ∈ chartInfty.source
    simp [chartInfty_source]
  · show 0 + (4 : ℂ) * chartInfty OnePoint.infty = 0
    rw [chartInfty_apply, sphereInv_infty, chartZero_coe, mul_zero, add_zero]
  · simp [farCoord, chartInfty_target]
  · show (c : OnePoint ℂ) ∈ chartZero.source
    simp [chartZero_source]
  · show -(4 * c) + (4 : ℂ) * chartZero c = 0
    rw [chartZero_coe, neg_add_cancel]
  · simp [nearCoord, chartZero_target]

/-- The finite points in the unit disc at infinity lie outside the disc of radius `4`. -/
theorem coe_mem_farCoord_image {S : Set ℂ} {w : ℂ} :
    (w : OnePoint ℂ) ∈ farCoord.symm '' S ↔ w ≠ 0 ∧ 4 / w ∈ S := by
  constructor
  · rintro ⟨v, hv, he⟩
    rw [farCoord_symm_apply] at he
    have hv0 : v ≠ 0 := fun h => by simp [h] at he
    rw [sphereInv_coe_of_ne (div_ne_zero hv0 (by norm_num)), OnePoint.coe_eq_coe] at he
    subst he
    exact ⟨inv_ne_zero (div_ne_zero hv0 (by norm_num)), by field_simp; exact hv⟩
  · rintro ⟨hw, hS⟩
    refine ⟨4 / w, hS, ?_⟩
    rw [farCoord_symm_apply, sphereInv_coe_of_ne (by simp [hw]), OnePoint.coe_eq_coe]
    field_simp

/-- Membership in the image of a set under the coordinate at a finite point. -/
theorem coe_mem_nearCoord_image {S : Set ℂ} {c w : ℂ} :
    (w : OnePoint ℂ) ∈ (nearCoord c).symm '' S ↔ 4 * (w - c) ∈ S := by
  constructor
  · rintro ⟨v, hv, he⟩
    rw [nearCoord_symm_apply, OnePoint.coe_eq_coe] at he
    subst he
    rwa [add_sub_cancel_left, mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0)]
  · exact fun h => ⟨_, h, by rw [nearCoord_symm_apply, OnePoint.coe_eq_coe]; ring⟩

namespace DiscCurve

variable (D : DiscCurve g (m + 1) i)

/-- The coordinates at the special points of the curve with a sphere at the mark `i`. -/
def bubbleCoord (ζ : Fin (m + 1) → OpenPartialHomeomorph D.curve.carrier ℂ) :
    (Unit × Bool) ⊕ Fin (m + 2) →
      OpenPartialHomeomorph (D.curve.carrier ⊕ OnePoint ℂ) ℂ :=
  Sum.elim
    (fun p => cond p.2 (farCoord.lift_openEmbedding IsOpenEmbedding.inr)
      (D.chart.lift_openEmbedding IsOpenEmbedding.inl))
    (Fin.snoc (fun k => if k = i then (nearCoord 0).lift_openEmbedding IsOpenEmbedding.inr
        else (ζ k).lift_openEmbedding IsOpenEmbedding.inl)
      ((nearCoord 1).lift_openEmbedding IsOpenEmbedding.inr))

/-- The points of the pair and the marks. -/
def bubblePoint : (Unit × Bool) ⊕ Fin (m + 2) → D.curve.carrier ⊕ OnePoint ℂ :=
  Sum.elim (fun p => cond p.2 (Sum.inr OnePoint.infty) (Sum.inl (D.curve.mark i)))
    (bubbleMark i D.curve.mark)

variable {D} {ζ : Fin (m + 1) → OpenPartialHomeomorph D.curve.carrier ℂ}

/-- The coordinates on the curve. -/
theorem bubbleCoord_mark {k : Fin (m + 1)} (hk : k ≠ i) :
    D.bubbleCoord ζ (.inr k.castSucc) = (ζ k).lift_openEmbedding IsOpenEmbedding.inl := by
  simp [bubbleCoord, hk]

/-- The coordinate at the mark on the sphere. -/
theorem bubbleCoord_self : D.bubbleCoord ζ (.inr i.castSucc) =
    (nearCoord 0).lift_openEmbedding IsOpenEmbedding.inr := by
  simp [bubbleCoord]

/-- The coordinate at the new mark. -/
theorem bubbleCoord_last : D.bubbleCoord ζ (.inr (Fin.last (m + 1))) =
    (nearCoord 1).lift_openEmbedding IsOpenEmbedding.inr := by
  simp [bubbleCoord]

/-- **The coordinates form a system.** -/
theorem isCoordinateSystem_bubbleCoord (hζ : IsCoordinateSystem D.curve.mark ζ)
    (hi : ζ i = D.chart) : IsCoordinateSystem D.bubblePoint (D.bubbleCoord ζ) := by
  have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : D.curve.carrier → _ ⊕ OnePoint ℂ) :=
    (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero
  have hr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inr : OnePoint ℂ → D.curve.carrier ⊕ _) :=
    (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero
  have : Nonempty D.curve.carrier := ⟨D.curve.mark i⟩
  have hL : ∀ {φ : OpenPartialHomeomorph D.curve.carrier ℂ} {x : D.curve.carrier},
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.curve.carrier ∧ x ∈ φ.source ∧ φ x = 0 ∧
        closedBall 0 1 ⊆ φ.target →
      let ψ := φ.lift_openEmbedding (IsOpenEmbedding.inl (Y := OnePoint ℂ))
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (D.curve.carrier ⊕ OnePoint ℂ) ∧
        Sum.inl x ∈ ψ.source ∧ ψ (Sum.inl x) = 0 ∧ closedBall 0 1 ⊆ ψ.target :=
    fun {φ x} ⟨h1, h2, h3, h4⟩ => ⟨lift_openEmbedding_mem_maximalAtlas hl _ h1,
      mem_image_of_mem _ h2, (φ.lift_openEmbedding_apply _).trans h3, h4⟩
  have hR : ∀ {φ : OpenPartialHomeomorph (OnePoint ℂ) ℂ} {y : OnePoint ℂ},
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) ∧ y ∈ φ.source ∧ φ y = 0 ∧
        φ.target = univ →
      let ψ := φ.lift_openEmbedding (IsOpenEmbedding.inr (X := D.curve.carrier))
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (D.curve.carrier ⊕ OnePoint ℂ) ∧
        Sum.inr y ∈ ψ.source ∧ ψ (Sum.inr y) = 0 ∧ closedBall 0 1 ⊆ ψ.target :=
    fun {φ y} ⟨h1, h2, h3, h4⟩ => ⟨lift_openEmbedding_mem_maximalAtlas hr _ h1,
      mem_image_of_mem _ h2, (φ.lift_openEmbedding_apply _).trans h3,
      (subset_univ _).trans h4.ge⟩
  refine ⟨?_, ?_⟩
  · rintro (⟨-, _ | _⟩ | j)
    · exact hL (hi ▸ hζ.1 i)
    · exact hR sphereCoord_mem.1
    · induction j using Fin.lastCases with
      | last =>
        rw [bubbleCoord_last, show D.bubblePoint (.inr (Fin.last (m + 1))) =
          Sum.inr ((1 : ℂ) : OnePoint ℂ) by simp [bubblePoint, bubbleMark]]
        exact hR (sphereCoord_mem.2 1)
      | cast k =>
        rcases eq_or_ne k i with rfl | hk
        · rw [bubbleCoord_self, show D.bubblePoint (.inr k.castSucc) =
            Sum.inr ((0 : ℂ) : OnePoint ℂ) by simp [bubblePoint, bubbleMark]]
          exact hR (sphereCoord_mem.2 0)
        · rw [bubbleCoord_mark hk, show D.bubblePoint (.inr k.castSucc) =
            Sum.inl (D.curve.mark k) by simp [bubblePoint, bubbleMark, hk]]
          exact hL (hζ.1 k)
  -- the discs
  let P : (Unit × Bool) ⊕ Fin (m + 2) → Set (D.curve.carrier ⊕ OnePoint ℂ) :=
    Sum.elim (fun p => cond p.2 (Sum.inr '' (farCoord.symm '' closedBall 0 1))
      (Sum.inl '' (D.chart.symm '' closedBall 0 1)))
    (Fin.snoc (fun k => if k = i then Sum.inr '' ((nearCoord 0).symm '' closedBall 0 1)
        else Sum.inl '' ((ζ k).symm '' closedBall 0 1))
      (Sum.inr '' ((nearCoord 1).symm '' closedBall 0 1)))
  have hP : ∀ s, (D.bubbleCoord ζ s).symm '' closedBall 0 1 = P s := by
    rintro (⟨-, _ | _⟩ | j)
    · exact image_comp Sum.inl _ _
    · exact image_comp Sum.inr _ _
    · induction j using Fin.lastCases with
      | last =>
        simp only [bubbleCoord_last, P, Sum.elim_inr, Fin.snoc_last]
        exact image_comp Sum.inr _ _
      | cast k =>
        simp only [P, Sum.elim_inr, Fin.snoc_castSucc]
        rcases eq_or_ne k i with rfl | hk
        · rw [bubbleCoord_self, if_pos rfl]
          exact image_comp Sum.inr _ _
        · rw [bubbleCoord_mark hk, if_neg hk]
          exact image_comp Sum.inl _ _
  have hlr : ∀ (A : Set D.curve.carrier) (B : Set (OnePoint ℂ)),
      Disjoint (Sum.inl '' A) (Sum.inr '' B) := fun A B => Set.disjoint_left.2 fun _ ⟨a, _, ha⟩
        ⟨b, _, hb⟩ => Sum.inl_ne_inr (ha.trans hb.symm)
  have hfar : ∀ c : ℂ, ‖c‖ ≤ 1 → Disjoint (farCoord.symm '' closedBall (0 : ℂ) 1)
      ((nearCoord c).symm '' closedBall 0 1) := fun c hc => by
    refine Set.disjoint_right.2 ?_
    rintro _ ⟨v, hv, rfl⟩ h
    rw [nearCoord_symm_apply, coe_mem_farCoord_image, mem_closedBall_zero_iff, norm_div,
      div_le_one (norm_pos_iff.2 h.1), Complex.norm_ofNat] at h
    have := norm_add_le c (v / 4)
    rw [norm_div, Complex.norm_ofNat] at this
    linarith [mem_closedBall_zero_iff.1 hv, h.2]
  have h01 : Disjoint ((nearCoord 0).symm '' closedBall (0 : ℂ) 1)
      ((nearCoord 1).symm '' closedBall 0 1) := by
    refine Set.disjoint_right.2 ?_
    rintro _ ⟨v, hv, rfl⟩ h
    rw [nearCoord_symm_apply, coe_mem_nearCoord_image, sub_zero, mem_closedBall_zero_iff,
      norm_mul, Complex.norm_ofNat] at h
    have := norm_sub_norm_le (1 : ℂ) (-(v / 4))
    rw [norm_neg, norm_div, Complex.norm_ofNat, norm_one, sub_neg_eq_add] at this
    linarith [mem_closedBall_zero_iff.1 hv]
  have hζd : ∀ k, k ≠ i → Disjoint (D.chart.symm '' closedBall (0 : ℂ) 1)
      ((ζ k).symm '' closedBall 0 1) := fun k hk => hi ▸ hζ.2 hk.symm
  have hl' := fun {A B : Set D.curve.carrier} (h : Disjoint A B) =>
    (disjoint_image_iff (Sum.inl_injective (β := OnePoint ℂ))).2 h
  have hr' := fun {A B : Set (OnePoint ℂ)} (h : Disjoint A B) =>
    (disjoint_image_iff (Sum.inr_injective (α := D.curve.carrier))).2 h
  intro s t hst
  rw [Function.onFun, hP, hP]
  have key : ∀ k : Fin (m + 1), Disjoint (P (.inl ((), false))) (P (.inr k.castSucc)) ∧
      Disjoint (P (.inl ((), true))) (P (.inr k.castSucc)) ∧
      Disjoint (P (.inr k.castSucc)) (P (.inr (Fin.last (m + 1)))) := fun k => by
    simp only [P, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, Fin.snoc_castSucc,
      Fin.snoc_last]
    split_ifs with hk
    · exact ⟨hlr _ _, hr' (hfar 0 (by simp)), hr' h01⟩
    · exact ⟨hl' (hζd k hk), (hlr _ _).symm, hlr _ _⟩
  have keyl : Disjoint (P (.inl ((), false))) (P (.inr (Fin.last (m + 1)))) ∧
      Disjoint (P (.inl ((), true))) (P (.inr (Fin.last (m + 1)))) ∧
      Disjoint (P (.inl ((), false))) (P (.inl ((), true))) := by
    simp only [P, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, Fin.snoc_last]
    exact ⟨hlr _ _, hr' (hfar 1 (by simp)), hlr _ _⟩
  have keym : ∀ k l : Fin (m + 1), k ≠ l →
      Disjoint (P (.inr k.castSucc)) (P (.inr l.castSucc)) := fun k l hkl => by
    simp only [P, Sum.elim_inr, Fin.snoc_castSucc]
    split_ifs with hk hl hl
    · exact absurd (hk.trans hl.symm) hkl
    · exact (hlr _ _).symm
    · exact hlr _ _
    · exact hl' (hζ.2 hkl)
  rcases s with ⟨⟨⟩, _ | _⟩ | j <;> rcases t with ⟨⟨⟩, _ | _⟩ | j' <;>
    first | exact absurd rfl hst | skip
  · exact keyl.2.2
  · induction j' using Fin.lastCases with
    | last => exact keyl.1
    | cast l => exact (key l).1
  · exact keyl.2.2.symm
  · induction j' using Fin.lastCases with
    | last => exact keyl.2.1
    | cast l => exact (key l).2.1
  · induction j using Fin.lastCases with
    | last => exact keyl.1.symm
    | cast l => exact (key l).1.symm
  · induction j using Fin.lastCases with
    | last => exact keyl.2.1.symm
    | cast l => exact (key l).2.1.symm
  · induction j using Fin.lastCases with
    | last =>
      induction j' using Fin.lastCases with
      | last => exact absurd rfl hst
      | cast l => exact (key l).2.2.symm
    | cast k =>
      induction j' using Fin.lastCases with
      | last => exact (key k).2.2
      | cast l => exact keym k l fun h => hst (by rw [h])

/-- Outside the discs at the pair: on the curve off the disc at the mark, on the sphere finite
and off the disc at infinity. -/
theorem mem_core_inl_iff {p : D.curve.carrier ⊕ OnePoint ℂ} {r : ℝ} (hr : 0 < r) :
    p ∈ core (D.bubbleCoord ζ ∘ Sum.inl) r ↔
      (∃ x, p = Sum.inl x ∧ x ∉ D.point '' ball 0 r) ∨
        ∃ w : ℂ, p = Sum.inr (w : OnePoint ℂ) ∧ ‖w‖ * r ≤ 4 := by
  have hfar : ∀ {w : ℂ}, w ≠ 0 → (4 / w ∈ ball (0 : ℂ) r ↔ 4 < ‖w‖ * r) := fun {w} hw => by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat, div_lt_iff₀ (norm_pos_iff.2 hw),
      mul_comm r]
  constructor
  · intro h
    rcases p with x | y
    · exact Or.inl ⟨x, rfl, fun ⟨u, hu, hx⟩ => h ((), false) ⟨u, hu, congrArg Sum.inl hx⟩⟩
    induction y using OnePoint.rec with
    | infty =>
      refine absurd ⟨0, mem_ball_self hr, ?_⟩ (h ((), true))
      show Sum.inr (farCoord.symm 0) = _
      simp [farCoord_symm_apply]
    | coe w =>
      refine Or.inr ⟨w, rfl, not_lt.1 fun hlt => ?_⟩
      have hw : w ≠ 0 := fun e => by
        rw [e, norm_zero, zero_mul] at hlt
        linarith
      obtain ⟨v, hv, he⟩ := coe_mem_farCoord_image.2 ⟨hw, (hfar hw).2 hlt⟩
      exact h ((), true) ⟨v, hv, congrArg Sum.inr he⟩
  · rintro (⟨x, rfl, hx⟩ | ⟨w, rfl, hw⟩) ⟨⟨⟩, _ | _⟩ ⟨v, hv, he⟩
    · exact hx ⟨v, hv, Sum.inl_injective he⟩
    · exact Sum.inr_ne_inl he
    · exact Sum.inl_ne_inr he
    · obtain ⟨hw0, hS⟩ := coe_mem_farCoord_image.1 ⟨v, hv, Sum.inr_injective he⟩
      exact hw.not_gt ((hfar hw0).1 hS)

end DiscCurve

end StableMappingClass.Recon
