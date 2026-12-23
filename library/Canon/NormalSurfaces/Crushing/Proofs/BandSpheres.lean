/-
Bicollared spheres made of bands and the slabs at their ends.
-/
import Canon.NormalSurfaces.Crushing.Proofs.BandSlabs
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Lemmas.Manifold3.RoundSphere

/-!
# Spheres through bands

A band between two balls and the slabs which its ends span make up the product of the boundary of
a solid cylinder with an interval.  In a three-manifold this gives one bicollared sphere for every
band, and the bicollars are disjoint.

## Main definitions

* `NormalSurfaces.BandSlabs.fullBand`: the band with both slabs, on the cylinder times interval.
* `NormalSurfaces.BandSlabs.bicollar`: the bicollar.

## Main results

* `NormalSurfaces.BandSlabs.isOpenEmbedding_bicollar`,
  `NormalSurfaces.BandSlabs.disjoint_bicollar`.
-/

open Set Metric Function Topology Canon

noncomputable section

namespace NormalSurfaces

/-- A continuous one-to-one map of the sphere times the line into a three-manifold is an open
embedding. -/
theorem isOpenEmbedding_of_injective_sphereLine {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ →
        Z} (hc : Continuous c) (hi : Injective c) :
    IsOpenEmbedding c := by
  classical
  obtain ⟨h, -⟩ := Manifold3.RoundSphere.exists_homeomorph_radial (EuclideanSpace ℝ (Fin 3))
  refine .of_continuous_injective_isOpenMap hc hi fun U hU => ?_
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let f : (EuclideanSpace ℝ (Fin 3)) → Z := fun x => if hx : x = 0 then c (v, 0) else c
      (h.symm ⟨x, hx⟩)
  have hf : ∀ q, f (h q : (EuclideanSpace ℝ (Fin 3))) = c q := fun q => by
    simp only [f, dif_neg (show (h q : (EuclideanSpace ℝ (Fin 3))) ≠ 0 from (h q).2)]
    exact congrArg c (h.symm_apply_apply q)
  have hcont : ContinuousOn f {0}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hc.comp h.symm.continuous).congr fun x => ?_
    simp [f, show (x : (EuclideanSpace ℝ (Fin 3))) ≠ 0 from x.2]
  have hV : IsOpen ((fun q => (h q : (EuclideanSpace ℝ (Fin 3)))) '' U) :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding).isOpenMap _ hU
  have hsub : (fun q => (h q : (EuclideanSpace ℝ (Fin 3)))) '' U ⊆ {0}ᶜ := image_subset_iff.2 fun q
      _ => (h q).2
  have himg : f '' ((fun q => (h q : (EuclideanSpace ℝ (Fin 3)))) '' U) = c '' U := by simp
      [image_image, hf]
  rw [← himg]
  refine isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp) hV (hcont.mono hsub) ?_
  rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hpq
  rw [hf, hf] at hpq
  rw [hi hpq]

/-- The linear identification of space with the product of the plane and the line. -/
def cylinderMap : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 2)) × ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The point of the boundary of the cylinder on the ray of a point. -/
def cylinderPoint (v : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 2)) × ℝ :=
  ‖cylinderMap v‖⁻¹ • cylinderMap v

/-- The point on the cylinder of a nonzero vector has norm one. -/
theorem norm_cylinderPoint {v : (EuclideanSpace ℝ (Fin 3))} (hv : v ≠ 0) : ‖cylinderPoint v‖ = 1 :=
    by
  have : cylinderMap v ≠ 0 := fun h => hv (cylinderMap.map_eq_zero_iff.1 h)
  simp [cylinderPoint, norm_smul, norm_ne_zero_iff.2 this]

/-- The point on the cylinder is continuous off zero. -/
theorem continuousOn_cylinderPoint : ContinuousOn cylinderPoint {0}ᶜ := by
  intro v hv
  have : ‖cylinderMap v‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hv (cylinderMap.map_eq_zero_iff.1 h)
  exact (((cylinderMap.continuous.norm.continuousAt).inv₀ this).smul
    cylinderMap.continuous.continuousAt).continuousWithinAt

/-- The rays through two unit vectors meet the cylinder in different points. -/
theorem injOn_cylinderPoint : InjOn cylinderPoint (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro v hv w hw h
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  rw [cylinderPoint, cylinderPoint, ← map_smul, ← map_smul] at h
  have h' := cylinderMap.injective h
  have hn := congrArg norm h'
  rw [norm_smul, norm_smul, hv1, hw1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    at hn
  rw [hn] at h'
  refine smul_right_injective (EuclideanSpace ℝ (Fin 3)) ?_ h'
  exact inv_ne_zero (norm_ne_zero_iff.2 fun h0 => by
    simp [cylinderMap.map_eq_zero_iff.1 h0] at hw1)

/-- Every point of the cylinder is on such a ray. -/
theorem exists_cylinderPoint_eq {q : (EuclideanSpace ℝ (Fin 2)) × ℝ} (hq : ‖q‖ = 1) :
    ∃ v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), cylinderPoint v = q := by
  set w := cylinderMap.symm q
  have hw : w ≠ 0 := fun h => by
    rw [show q = cylinderMap w from (cylinderMap.apply_symm_apply q).symm, h, map_zero,
      norm_zero] at hq
    exact zero_ne_one hq
  refine ⟨⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (by simp [norm_smul, hw])⟩, ?_⟩
  simp only [cylinderPoint, map_smul, w, cylinderMap.apply_symm_apply, norm_smul, hq, mul_one,
    Real.norm_eq_abs, abs_inv, abs_norm, inv_inv, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]

/-- A point of the cylinder is on one of its ends or on its side. -/
theorem cylinder_cases {q : (EuclideanSpace ℝ (Fin 2)) × ℝ} (hq : ‖q‖ = 1) :
    (∃ b, q.2 = (faceLevel b : ℝ) ∧ ‖q.1‖ ≤ 1) ∨ (‖q.1‖ = 1 ∧ |q.2| < 1) := by
  rw [Prod.norm_def, Real.norm_eq_abs] at hq
  rcases lt_or_eq_of_le (le_of_max_le_right hq.le) with h | h
  · exact .inr ⟨(max_eq_iff.1 hq).elim (·.1) fun h' => absurd h'.1 h.ne, h⟩
  · refine .inl ?_
    rcases abs_choice q.2 with h' | h' <;> rw [h'] at h
    · exact ⟨true, by simp [faceLevel, h], le_of_max_le_left hq.le⟩
    · exact ⟨false, by simp only [faceLevel, Bool.false_eq_true, if_false]; linarith,
        le_of_max_le_left hq.le⟩

/-- The level zero goes to zero. -/
theorem orderIsoIooNegOneOne_zero : (orderIsoIooNegOneOne ℝ (0 : ℝ) : ℝ) = 0 := by
  simp [orderIsoIooNegOneOne, codRestrict]

/-- The domain of a band with its slabs: the boundary of the cylinder times the interval. -/
abbrev fullDomain : Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ) :=
  sphere (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

namespace BandSlabs

variable {Z : Type} [TopologicalSpace Z] {J L : Type} {D : BandedBalls Z J L} {κ : Type}
  (S : BandSlabs D κ)

/-- The band on the side of the cylinder, the slabs on its ends. -/
def fullBand (l : L) (x : ((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ) : Z :=
  if h : |x.1.2| = 1 ∧ ‖x.1.1‖ ≤ 1 ∧ x.2 ∈ Icc (-1 : ℝ) 1 then
    S.slab (l, decide (0 < x.1.2)) (⟨x.1.1, mem_closedBall_zero_iff.2 h.2.1⟩, ⟨x.2, h.2.2⟩)
  else D.band l (x.1.1, x.1.2, x.2)

/-- At the ends it is the slabs. -/
theorem fullBand_end (l : L) (b : Bool) (w : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc
    (-1 : ℝ) 1)) :
    S.fullBand l (((w.1 : (EuclideanSpace ℝ (Fin 2))), (faceLevel b : ℝ)), (w.2 : ℝ)) = S.slab
        (l, b) w := by
  rw [fullBand, dif_pos ⟨abs_faceLevel b, mem_closedBall_zero_iff.1 w.1.2, w.2.2⟩]
  cases b <;> norm_num [faceLevel]

/-- On the side it is the band. -/
theorem fullBand_side (l : L) {x : ((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ} (hx : ‖x.1.1‖ = 1) :
    S.fullBand l x = D.band l (x.1.1, x.1.2, x.2) := by
  obtain ⟨⟨z, u⟩, t⟩ := x
  by_cases h : |u| = 1 ∧ ‖z‖ ≤ 1 ∧ t ∈ Icc (-1 : ℝ) 1
  · obtain ⟨b, rfl⟩ : ∃ b, u = (faceLevel b : ℝ) :=
      ((abs_eq zero_le_one).1 h.1).elim (fun h' => ⟨true, h'⟩) fun h' => ⟨false, h'⟩
    exact (S.fullBand_end l b (⟨z, mem_closedBall_zero_iff.2 h.2.1⟩, ⟨t, h.2.2⟩)).trans
      (S.slab_rim (l, b) (⟨z, mem_closedBall_zero_iff.2 h.2.1⟩, ⟨t, h.2.2⟩) hx)
  · exact dif_neg h

/-- The middle of the side of the cylinder is in the band. -/
theorem side_mem_stripDomain {x : ((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ} (hx : ‖x.1.1‖ = 1)
    (hu : |x.1.2| ≤ 1)
    (ht : x.2 ∈ Icc (-1 : ℝ) 1) : ((x.1.1, x.1.2, x.2) : (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ) ∈
        stripDomain :=
  ⟨mem_sphere_zero_iff_norm.2 hx, abs_le.1 hu, by constructor <;> linarith [ht.1, ht.2]⟩

/-- The band with its slabs is continuous. -/
theorem continuousOn_fullBand (l : L) : ContinuousOn (S.fullBand l) fullDomain := by
  let A : Bool → Set (((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ) := fun b =>
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {(faceLevel b : ℝ)}) ×ˢ Icc (-1 : ℝ) 1
  let B : Set (((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ) :=
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1
  have hA : ∀ b, ContinuousOn (S.fullBand l) (A b) := fun b => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((S.isEmbedding_slab (l, b)).continuous.comp
      (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
        fun x => x.2.1.1).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun x => x.2.2))).congr ?_
    rintro ⟨⟨⟨z, u⟩, t⟩, ⟨hz, hu⟩, ht⟩
    obtain rfl : u = (faceLevel b : ℝ) := hu
    exact (S.fullBand_end l b (⟨z, hz⟩, ⟨t, ht⟩)).symm
  have hB : ContinuousOn (S.fullBand l) B :=
    ((D.continuousOn_band l).comp (show Continuous fun x : ((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      (x.1.1, x.1.2, x.2) by fun_prop).continuousOn fun x hx =>
        side_mem_stripDomain (mem_sphere_zero_iff_norm.1 hx.1.1) (abs_le.2 hx.1.2) hx.2).congr
      fun x hx => S.fullBand_side l (mem_sphere_zero_iff_norm.1 hx.1.1)
  have hAc : ∀ b, IsClosed (A b) := fun b =>
    (isClosed_closedBall.prod isClosed_singleton).prod isClosed_Icc
  have hBc : IsClosed B := (isClosed_sphere.prod isClosed_Icc).prod isClosed_Icc
  refine (((hA true).union_of_isClosed (hA false) (hAc _) (hAc _)).union_of_isClosed hB
    ((hAc _).union (hAc _)) hBc).mono ?_
  rintro ⟨q, t⟩ ⟨hq, ht⟩
  rcases cylinder_cases (mem_sphere_zero_iff_norm.1 hq) with ⟨b, hb, hz⟩ | ⟨hz, hu⟩
  · cases b
    exacts [.inl (.inr ⟨⟨mem_closedBall_zero_iff.2 hz, hb⟩, ht⟩),
      .inl (.inl ⟨⟨mem_closedBall_zero_iff.2 hz, hb⟩, ht⟩)]
  · exact .inr ⟨⟨mem_sphere_zero_iff_norm.2 hz, abs_le.1 hu.le⟩, ht⟩

/-- A band meets the balls only at its ends. -/
theorem band_mem_balls_iff (l : L) {q : (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ} (hq : q ∈ stripDomain) :
    D.band l q ∈ D.balls ↔ |q.2.1| = 1 := by
  rw [← D.band_mem_sphere_iff l q hq]
  constructor
  · intro h
    obtain ⟨j, y, hy, hyq⟩ := mem_iUnion.1 h
    refine ⟨j, y, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hy)
      (not_lt.1 fun h' => D.band_notMem_ball l q hq j ⟨y, mem_ball_zero_iff.2 h', hyq⟩)), hyq⟩
  · rintro ⟨j, hj⟩
    exact mem_iUnion.2 ⟨j, image_mono sphere_subset_closedBall hj⟩

/-- A band with its slabs meets the balls in the slabs. -/
theorem fullBand_mem_balls_iff (l : L) {x : ((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ}
    (hx : x ∈ fullDomain) :
    S.fullBand l x ∈ D.balls ↔ |x.1.2| = 1 := by
  obtain ⟨⟨z, u⟩, t⟩ := x
  rcases cylinder_cases (mem_sphere_zero_iff_norm.1 hx.1) with ⟨b, hb, hz⟩ | ⟨hz, hu⟩
  · obtain rfl : u = (faceLevel b : ℝ) := hb
    exact iff_of_true (by
      have := S.fullBand_end l b (⟨z, mem_closedBall_zero_iff.2 hz⟩, ⟨t, hx.2⟩)
      rw [this]
      exact S.slab_mem_balls _ _) (abs_faceLevel b)
  · rw [S.fullBand_side l hz, band_mem_balls_iff l (side_mem_stripDomain hz hu.le hx.2)]

/-- Equal values come from the same band and the same point. -/
theorem fullBand_inj {l m : L} {x y : ((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ} (hx : x ∈ fullDomain)
    (hy : y ∈ fullDomain)
    (h : S.fullBand l x = S.fullBand m y) : l = m ∧ x = y := by
  have hiff : |x.1.2| = 1 ↔ |y.1.2| = 1 := by
    rw [← S.fullBand_mem_balls_iff l hx, ← S.fullBand_mem_balls_iff m hy, h]
  obtain ⟨⟨z, u⟩, t⟩ := x
  obtain ⟨⟨z', u'⟩, t'⟩ := y
  rcases cylinder_cases (mem_sphere_zero_iff_norm.1 hx.1) with ⟨b, hb, hz⟩ | ⟨hz, hu⟩ <;>
    rcases cylinder_cases (mem_sphere_zero_iff_norm.1 hy.1) with ⟨b', hb', hz'⟩ | ⟨hz', hu'⟩
  · obtain rfl : u = (faceLevel b : ℝ) := hb
    obtain rfl : u' = (faceLevel b' : ℝ) := hb'
    have e := S.fullBand_end l b (⟨z, mem_closedBall_zero_iff.2 hz⟩, ⟨t, hx.2⟩)
    have e' := S.fullBand_end m b' (⟨z', mem_closedBall_zero_iff.2 hz'⟩, ⟨t', hy.2⟩)
    rw [e, e'] at h
    have hp : (l, b) = (m, b') := by_contra fun hne =>
      disjoint_left.1 (S.disjoint_slab _ _ hne) (mem_range_self _) ⟨_, h.symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hp
    have := (S.isEmbedding_slab _).injective h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    exact ⟨rfl, by rw [this.1, this.2]⟩
  · exact absurd (hiff.1 (by rw [hb]; exact abs_faceLevel b)) hu'.ne
  · exact absurd (hiff.2 (by rw [hb']; exact abs_faceLevel b')) hu.ne
  · rw [S.fullBand_side l hz, S.fullBand_side m hz'] at h
    have hq := side_mem_stripDomain (x := ((z, u), t)) hz hu.le hx.2
    have hq' := side_mem_stripDomain (x := ((z', u'), t')) hz' hu'.le hy.2
    obtain rfl : l = m := by_contra fun hne =>
      disjoint_left.1 (D.disjoint_band l m hne) ⟨_, hq, rfl⟩ ⟨_, hq', h.symm⟩
    have := D.injOn_band l hq hq' h
    simp only [Prod.mk.injEq] at this
    exact ⟨rfl, by rw [this.1, this.2.1, this.2.2]⟩

/-- The bicollar of the sphere through a band. -/
def bicollar (l : L) (p : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) : Z :=
  S.fullBand l (cylinderPoint p.1, (orderIsoIooNegOneOne ℝ p.2 : ℝ))

/-- A bicollar reads the band inside its domain. -/
theorem bicollar_mem_fullDomain (p : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) :
    (cylinderPoint p.1, (orderIsoIooNegOneOne ℝ p.2 : ℝ)) ∈ fullDomain :=
  ⟨mem_sphere_zero_iff_norm.2 (norm_cylinderPoint (ne_zero_of_mem_unit_sphere p.1)),
    Ioo_subset_Icc_self (orderIsoIooNegOneOne ℝ p.2).2⟩

/-- A bicollar is continuous. -/
theorem continuous_bicollar (l : L) : Continuous (S.bicollar l) :=
  (S.continuousOn_fullBand l).comp_continuous
    ((continuousOn_cylinderPoint.comp_continuous (continuous_subtype_val.comp continuous_fst)
      fun p => ne_zero_of_mem_unit_sphere p.1).prodMk (continuous_subtype_val.comp
        ((orderIsoIooNegOneOne ℝ).toHomeomorph.continuous.comp continuous_snd)))
    fun p => bicollar_mem_fullDomain p

/-- Equal values of bicollars come from one band and one point. -/
theorem bicollar_inj {l m : L} {p q : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ}
    (h : S.bicollar l p = S.bicollar m q) :
    l = m ∧ p = q := by
  obtain ⟨hl, h'⟩ := S.fullBand_inj (bicollar_mem_fullDomain p) (bicollar_mem_fullDomain q) h
  simp only [Prod.mk.injEq] at h'
  exact ⟨hl, Prod.ext (Subtype.ext (injOn_cylinderPoint p.1.2 q.1.2 h'.1))
    ((orderIsoIooNegOneOne ℝ).injective (Subtype.ext h'.2))⟩

/-- **The bicollars are open embeddings.** -/
theorem isOpenEmbedding_bicollar [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] (l : L) :
    IsOpenEmbedding (S.bicollar l) :=
  isOpenEmbedding_of_injective_sphereLine (S.continuous_bicollar l) fun _ _ h =>
    (S.bicollar_inj h).2

/-- **The bicollars are disjoint.** -/
theorem disjoint_bicollar (l m : L) (h : l ≠ m) :
    Disjoint (range (S.bicollar l)) (range (S.bicollar m)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact h (S.bicollar_inj hq).1.symm

/-- The bicollar covers the open band with the open slabs. -/
theorem range_bicollar (l : L) : range (S.bicollar l) =
    S.fullBand l '' (sphere (0 : (EuclideanSpace ℝ (Fin 2)) × ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
  refine Subset.antisymm (range_subset_iff.2 fun p => mem_image_of_mem _
    ⟨(bicollar_mem_fullDomain p).1, (orderIsoIooNegOneOne ℝ p.2).2⟩) ?_
  rintro _ ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
  obtain ⟨v, rfl⟩ := exists_cylinderPoint_eq (mem_sphere_zero_iff_norm.1 hq)
  exact ⟨(v, (orderIsoIooNegOneOne ℝ).symm ⟨t, ht⟩), by simp [bicollar]⟩

end BandSlabs

end NormalSurfaces
