/-
The surgery along the spheres through bands as a filling.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Filling
import Canon.NormalSurfaces.BallJoins.Proofs.Blocks
import Canon.NormalSurfaces.BallJoins.Proofs.Fold
import Canon.NormalSurfaces.Crushing.Proofs.BandSpheres
import Canon.NormalSurfaces.Crushing.Proofs.SurgeryExists

/-!
# The filling after surgery

Balls and bands between them are given in a three-manifold, with the spheres through the bands.
After the surgery along these spheres the core is untouched, every end of a bicollar has become a
handle, and the parts of the balls beside the slabs are the regions.

## Main definitions

* `NormalSurfaces.BandSlabs.filling`: the filling.

## Main results

* `NormalSurfaces.BandSlabs.isBallPair_filling_region`: its regions are balls on their rims.
* `NormalSurfaces.BandSlabs.filling_horizontal`: its horizontal part is the core on the spheres.
-/

open Set Metric Function Topology Canon

noncomputable section

namespace NormalSurfaces

/-- The point on the cylinder does not change along a ray. -/
theorem cylinderPoint_smul {r : ℝ} (hr : 0 < r) (v : (EuclideanSpace ℝ (Fin 3))) :
    cylinderPoint (r • v) = cylinderPoint v := by
  simp [cylinderPoint, map_smul, norm_smul, abs_of_pos hr, smul_smul, hr.ne', mul_comm]

/-- Points of one length on one ray through the cylinder are equal. -/
theorem eq_of_cylinderPoint_eq {x y : (EuclideanSpace ℝ (Fin 3))} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : cylinderPoint x = cylinderPoint y) (hn : ‖x‖ = ‖y‖) : x = y := by
  have hx' := norm_pos_iff.2 hx
  have key : ‖x‖⁻¹ • x = ‖x‖⁻¹ • y := injOn_cylinderPoint
    (mem_sphere_zero_iff_norm.2 (by simp [norm_smul, hx]))
    (mem_sphere_zero_iff_norm.2 (by simp [norm_smul, hn, hy]))
    (by rw [cylinderPoint_smul (inv_pos.2 hx'), cylinderPoint_smul (inv_pos.2 hx'), h])
  exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) (inv_ne_zero hx'.ne') key

/-- The coordinates of a point of the cylinder are at most one. -/
theorem norm_fst_le_one {q : (EuclideanSpace ℝ (Fin 2)) × ℝ} (hq : ‖q‖ = 1) : ‖q.1‖ ≤ 1 :=
  (norm_fst_le q).trans hq.le

/-- The height of a unit point is at most one. -/
theorem abs_snd_le_one {q : (EuclideanSpace ℝ (Fin 2)) × ℝ} (hq : ‖q‖ = 1) : |q.2| ≤ 1 :=
  (Real.norm_eq_abs q.2).symm.trans_le ((norm_snd_le q).trans hq.le)

/-- A point on the side is on the cylinder. -/
theorem norm_side {z : (EuclideanSpace ℝ (Fin 2))} {u : ℝ} (hz : ‖z‖ = 1) (hu : |u| ≤ 1) :
    ‖((z, u) : (EuclideanSpace ℝ (Fin 2)) × ℝ)‖ = 1 := by
  rw [Prod.norm_def, hz, Real.norm_eq_abs]
  exact max_eq_left hu

/-- A point on an end is on the cylinder. -/
theorem norm_end {z : (EuclideanSpace ℝ (Fin 2))} (b : Bool) (hz : ‖z‖ ≤ 1) :
    ‖((z, (faceLevel b : ℝ)) : (EuclideanSpace ℝ (Fin 2)) × ℝ)‖ = 1 := by
  rw [Prod.norm_def, Real.norm_eq_abs, abs_faceLevel]
  exact max_eq_right hz

/-- The first coordinate in the domain of a band with slabs is on the cylinder. -/
theorem norm_of_mem_fullDomain {x : ((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ} (hx : x ∈ fullDomain) :
    ‖x.1‖ = 1 :=
  (mem_sphere_zero_iff_norm (E := (EuclideanSpace ℝ (Fin 2)) × ℝ)).1 hx.1

namespace BandedBalls

variable {Z : Type} [TopologicalSpace Z] {J L : Type} (D : BandedBalls Z J L)

/-- The open balls. -/
def openBalls : Set Z :=
  ⋃ j, D.cap j '' ball 0 1

/-- A point of the balls is in the open balls or on the spheres. -/
theorem mem_openBalls_or_spheres {x : Z} (hx : x ∈ D.balls) :
    x ∈ D.openBalls ∨ x ∈ D.spheres := by
  obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hx
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hy) with h | h
  · exact .inl (mem_iUnion.2 ⟨j, y, mem_ball_zero_iff.2 h, rfl⟩)
  · exact .inr (mem_iUnion.2 ⟨j, y, mem_sphere_zero_iff_norm.2 h, rfl⟩)

/-- The spheres are off the open balls. -/
theorem notMem_openBalls {x : Z} (hx : x ∈ D.spheres) : x ∉ D.openBalls := by
  intro h
  obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨i, y', hy', he⟩ := mem_iUnion.1 h
  obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (D.disjoint_cap i j hij)
    ⟨y', ball_subset_closedBall hy', he⟩ ⟨y, sphere_subset_closedBall hy, rfl⟩
  rw [(D.isOpenEmbedding_cap i).injective he, mem_ball_zero_iff,
    mem_sphere_zero_iff_norm.1 hy] at hy'
  exact lt_irrefl _ hy'

/-- The open balls lie in the balls. -/
theorem openBalls_subset_balls : D.openBalls ⊆ D.balls :=
  iUnion_mono fun _ => image_mono ball_subset_closedBall

/-- The spheres lie in the balls. -/
theorem spheres_subset_balls : D.spheres ⊆ D.balls :=
  iUnion_mono fun _ => image_mono sphere_subset_closedBall

/-- A strip after a surgery. -/
def strip {V : Type} [TopologicalSpace V] (s : FamilySurgery L Z V) (p : L × Bool) : Set V :=
  s.map '' (D.band p.1 '' (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {(faceLevel p.2 : ℝ)}))

end BandedBalls

namespace BandSlabs

variable {Z : Type} [TopologicalSpace Z] {J L : Type} {D : BandedBalls Z J L} {κ : Type}
  (S : BandSlabs D κ) {V : Type} [TopologicalSpace V]

/-- Where a band with its slabs meets the core. -/
theorem fullBand_mem_core_iff (l : L) {x : ((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ}
    (hx : x ∈ fullDomain) :
    S.fullBand l x ∈ D.core ↔ ‖x.1.1‖ = 1 ∧ |x.2| = 1 := by
  obtain ⟨⟨z, u⟩, t⟩ := x
  show S.fullBand l ((z, u), t) ∈ D.core ↔ ‖z‖ = 1 ∧ |t| = 1
  by_cases hz : ‖z‖ = 1
  · have hu : |u| ≤ 1 := abs_snd_le_one (q := (z, u)) (norm_of_mem_fullDomain (x := ((z, u), t)) hx)
    rw [S.fullBand_side l (x := ((z, u), t)) hz]
    have hq := side_mem_stripDomain (x := ((z, u), t)) hz hu hx.2
    constructor
    · rintro ⟨-, h⟩
      refine ⟨hz, le_antisymm (abs_le.2 hx.2) (not_lt.1 fun ht => h ?_)⟩
      have hmem : ((z, u, t) : (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ) ∈
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
        ⟨mem_sphere_zero_iff_norm.2 hz, abs_le.1 hu, abs_lt.1 ht⟩
      exact mem_iUnion.2 ⟨l, mem_image_of_mem (D.band l) hmem⟩
    · rintro ⟨-, ht⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact D.band_notMem_ball l _ hq j hj
      · obtain ⟨m, q, ⟨h1, h2, h3⟩, he⟩ := mem_iUnion.1 h
        have hq' : q ∈ stripDomain := ⟨h1, h2, by constructor <;> linarith [h3.1, h3.2]⟩
        obtain rfl : m = l := by_contra fun hne =>
          disjoint_left.1 (D.disjoint_band m l hne) ⟨q, hq', rfl⟩ ⟨_, hq, he.symm⟩
        rw [D.injOn_band m hq' hq he] at h3
        exact (abs_lt.2 h3).ne ht
  · refine iff_of_false (fun h => h.1 ?_) fun h => hz h.1
    rcases cylinder_cases (norm_of_mem_fullDomain hx) with ⟨b, hb, hz'⟩ | ⟨hz', -⟩
    · obtain rfl : u = (faceLevel b : ℝ) := hb
      let w : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) :=
          (⟨z, mem_closedBall_zero_iff.2 hz'⟩, ⟨t, hx.2⟩)
      have e : S.fullBand l ((z, (faceLevel b : ℝ)), t) = S.slab (l, b) w :=
        S.fullBand_end l b w
      rw [e]
      exact (D.mem_openBalls_or_spheres (S.slab_mem_balls (l, b) w)).resolve_right
        fun h' => hz ((S.slab_mem_spheres_iff (l, b) w).1 h')
    · exact absurd hz' hz

/-- A band with its slabs meets the regions in the faces of the slabs. -/
theorem fullBand_mem_region (l : L) {x : ((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ} (hx : x ∈ fullDomain)
    {k : κ}
    (h : S.fullBand l x ∈ S.region k) : |x.1.2| = 1 ∧ |x.2| = 1 := by
  obtain ⟨⟨z, u⟩, t⟩ := x
  obtain ⟨hB, hn⟩ := S.iUnion_region.subset (mem_iUnion.2 ⟨k, h⟩)
  have hu : |u| = 1 := (S.fullBand_mem_balls_iff l hx).1 hB
  have ht1 : |t| ≤ 1 := abs_le.2 hx.2
  show |u| = 1 ∧ |t| = 1
  refine ⟨hu, ht1.eq_or_lt.resolve_right fun ht => hn ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, u = (faceLevel b : ℝ) :=
    ((abs_eq zero_le_one).1 hu).elim (fun h' => ⟨true, h'⟩) fun h' => ⟨false, h'⟩
  have hz : ‖z‖ ≤ 1 := norm_fst_le_one (q := (z, u)) (norm_of_mem_fullDomain (x := ((z, u), t)) hx)
  subst hb
  let w : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) :=
      (⟨z, mem_closedBall_zero_iff.2 hz⟩, ⟨t, hx.2⟩)
  have e : S.fullBand l ((z, (faceLevel b : ℝ)), t) = S.slab (l, b) w :=
    S.fullBand_end l b w
  have hw : w ∈ {w : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) | |(w.2 : ℝ)| <
      1} := ht
  rw [e]
  exact mem_iUnion.2 ⟨(l, b), mem_image_of_mem (S.slab (l, b)) hw⟩

/-- A point of the cylinder with a face level is in the full domain. -/
theorem face_mem_fullDomain {q : (EuclideanSpace ℝ (Fin 2)) × ℝ} (hq : ‖q‖ = 1) (b : Bool) :
    (q, (faceLevel b : ℝ)) ∈ fullDomain :=
  ⟨mem_sphere_zero_iff_norm.2 hq, (faceLevel b).2⟩

variable (s : FamilySurgery L Z V) (hs : s.c = S.bicollar)

include hs in
/-- A band with its slabs meets the middle spheres in the level zero. -/
theorem fullBand_mem_middles_iff (l : L) {x : ((EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ}
    (hx : x ∈ fullDomain) :
    S.fullBand l x ∈ s.middles ↔ x.2 = 0 := by
  simp only [FamilySurgery.middles, hs, mem_iUnion, mem_range, bicollar]
  constructor
  · rintro ⟨m, v, h⟩
    obtain ⟨-, rfl⟩ := S.fullBand_inj (bicollar_mem_fullDomain (v, 0)) hx h
    exact orderIsoIooNegOneOne_zero
  · intro h
    obtain ⟨v, hv⟩ := exists_cylinderPoint_eq (norm_of_mem_fullDomain hx)
    exact ⟨l, v, by rw [hv, orderIsoIooNegOneOne_zero, ← h]⟩

include hs in
/-- The middle spheres are points of bands with slabs. -/
theorem exists_fullBand_eq {x : Z} (hx : x ∈ s.middles) :
    ∃ l, ∃ q : (EuclideanSpace ℝ (Fin 2)) × ℝ, ‖q‖ = 1 ∧ S.fullBand l (q, 0) = x := by
  obtain ⟨l, v, rfl⟩ := mem_iUnion.1 hx
  refine ⟨l, cylinderPoint v, norm_cylinderPoint (ne_zero_of_mem_unit_sphere v), ?_⟩
  simp [hs, bicollar, orderIsoIooNegOneOne_zero]

/-- A unit point at level zero is in the full domain. -/
theorem zero_mem_fullDomain {q : (EuclideanSpace ℝ (Fin 2)) × ℝ} (hq : ‖q‖ = 1) : (q, (0 : ℝ)) ∈
    fullDomain :=
  ⟨mem_sphere_zero_iff_norm.2 hq, by norm_num⟩

include hs in
/-- The core is off the middle spheres. -/
theorem core_subset : D.core ⊆ s.middlesᶜ := fun x hx hm => by
  obtain ⟨l, q, hq, rfl⟩ := S.exists_fullBand_eq s hs hm
  simpa using ((S.fullBand_mem_core_iff l (zero_mem_fullDomain hq)).1 hx).2

include hs in
/-- The regions are off the middle spheres. -/
theorem region_subset (k : κ) : S.region k ⊆ s.middlesᶜ := fun x hx hm => by
  obtain ⟨l, q, hq, rfl⟩ := S.exists_fullBand_eq s hs hm
  simpa using (S.fullBand_mem_region l (zero_mem_fullDomain hq) hx).2

include hs in
/-- The faces are off the middle spheres. -/
theorem fullBand_face_notMem (l : L) (b : Bool) {q : (EuclideanSpace ℝ (Fin 2)) × ℝ} (hq : ‖q‖ = 1)
    :
    S.fullBand l (q, (faceLevel b : ℝ)) ∉ s.middles := fun h => by
  have := (S.fullBand_mem_middles_iff s hs l (face_mem_fullDomain hq b)).1 h
  have h1 := abs_faceLevel b
  rw [show (faceLevel b : ℝ) = 0 from this] at h1
  simp at h1

/-- The chart of a handle: the centre of the cap, and around it half of the bicollar. -/
def handleMap (p : L × Bool) (x : (EuclideanSpace ℝ (Fin 3))) : V :=
  if x = 0 then s.cap p.1 p.2 0
  else s.map (S.fullBand p.1 (cylinderPoint x, (faceLevel p.2 : ℝ) * ‖x‖))

/-- The chart of a handle reads the band inside its domain. -/
theorem handle_mem_fullDomain (b : Bool) {x : (EuclideanSpace ℝ (Fin 3))} (hx : x ≠ 0)
    (hx1 : ‖x‖ ≤ 1) :
    (cylinderPoint x, (faceLevel b : ℝ) * ‖x‖) ∈ fullDomain :=
  ⟨mem_sphere_zero_iff_norm.2 (norm_cylinderPoint hx), abs_le.1 (by
    rwa [abs_mul, abs_faceLevel, one_mul, abs_norm])⟩

include hs in
/-- Off the centre the chart of a handle misses the middle spheres. -/
theorem handle_notMem_middles (p : L × Bool) {x : (EuclideanSpace ℝ (Fin 3))} (hx : x ≠ 0)
    (hx1 : ‖x‖ ≤ 1) :
    S.fullBand p.1 (cylinderPoint x, (faceLevel p.2 : ℝ) * ‖x‖) ∉ s.middles := fun h => by
  have := congrArg abs ((S.fullBand_mem_middles_iff s hs p.1
    (handle_mem_fullDomain p.2 hx hx1)).1 h)
  rw [abs_mul, abs_faceLevel, one_mul, abs_norm, abs_zero, norm_eq_zero] at this
  exact hx this

include hs in
/-- Near the centre the chart of a handle is close to the centre. -/
theorem continuousAt_handleMap_zero (p : L × Bool) : ContinuousAt (S.handleMap s p) 0 := by
  obtain ⟨l, b⟩ := p
  rw [ContinuousAt, show S.handleMap s (l, b) 0 = s.cap l b 0 from if_pos rfl,
    _root_.tendsto_nhds]
  intro N hN h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((hN.preimage (s.isOpenEmbedding_cap l b).continuous).mem_nhds h0)
  set ρ := orderIsoIooNegOneOne ℝ
  have h0' : (ρ 0 : ℝ) = 0 := orderIsoIooNegOneOne_zero
  have hpos : (0 : ℝ) < ρ δ := h0' ▸ (ρ.strictMono hδ : (ρ 0 : ℝ) < ρ δ)
  have hneg : (ρ (-δ) : ℝ) < 0 := h0' ▸ (ρ.strictMono (neg_lt_zero.2 hδ) : (ρ (-δ) : ℝ) < ρ 0)
  refine Metric.mem_nhds_iff.2 ⟨min (ρ δ : ℝ) (-(ρ (-δ) : ℝ)), lt_min hpos (neg_pos.2 hneg),
    fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := lt_min_iff.1 (mem_ball_zero_iff.1 hx)
  show S.handleMap s (l, b) x ∈ N
  by_cases hx0 : x = 0
  · rw [handleMap, if_pos hx0]
    exact h0
  rw [handleMap, if_neg hx0]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  let v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2
      (by simp [norm_smul, hx0])⟩
  have hv : cylinderPoint v = cylinderPoint x := cylinderPoint_smul (inv_pos.2 hn) x
  have hlt : ‖x‖ < 1 := hx1.trans (ρ δ).2.2
  have hmem : (faceLevel b : ℝ) * ‖x‖ ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (by
    rwa [abs_mul, abs_faceLevel, one_mul, abs_norm])
  set t := ρ.symm ⟨_, hmem⟩
  have hc : s.c l (v, t) = S.fullBand l (cylinderPoint x, (faceLevel b : ℝ) * ‖x‖) := by
    simp [hs, bicollar, hv, t, ρ]
  have hval : (ρ t : ℝ) = (faceLevel b : ℝ) * ‖x‖ := by simp [t]
  cases b
  · simp only [faceLevel, Bool.false_eq_true, if_false] at hval hc
    have ht : t < 0 := ρ.lt_iff_lt.1 (show (ρ t : ℝ) < ρ 0 by rw [h0', hval]; linarith)
    have ht' : -δ < t := ρ.lt_iff_lt.1 (show (ρ (-δ) : ℝ) < ρ t by rw [hval]; linarith)
    simp only [faceLevel, Bool.false_eq_true, if_false]
    rw [← hc, s.map_neg l v t ht]
    refine hball (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos (neg_pos.2 ht)]
    linarith
  · simp only [faceLevel, if_true] at hval hc
    have ht : 0 < t := ρ.lt_iff_lt.1 (show (ρ 0 : ℝ) < ρ t by rw [h0', hval]; linarith)
    have ht' : t < δ := ρ.lt_iff_lt.1 (show (ρ t : ℝ) < ρ δ by rw [hval]; linarith)
    simp only [faceLevel, if_true]
    rw [← hc, s.map_pos l v t ht]
    refine hball (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    exact ht'

include hs in
/-- The chart of a handle is continuous on the closed ball. -/
theorem continuousOn_handleMap (p : L × Bool) :
    ContinuousOn (S.handleMap s p) (closedBall 0 1) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    exact (S.continuousAt_handleMap_zero s hs p).continuousWithinAt
  · have hP : ContinuousOn (fun y => s.map (S.fullBand p.1
        (cylinderPoint y, (faceLevel p.2 : ℝ) * ‖y‖))) (closedBall 0 1 \ {0}) := by
      refine s.continuousOn_map.comp ((S.continuousOn_fullBand p.1).comp
        ((continuousOn_cylinderPoint.mono fun y hy => hy.2).prodMk
          (continuous_norm.const_mul _).continuousOn) fun y hy => ?_) fun y hy => ?_
      · exact handle_mem_fullDomain p.2 hy.2 (mem_closedBall_zero_iff.1 hy.1)
      · exact S.handle_notMem_middles s hs p hy.2 (mem_closedBall_zero_iff.1 hy.1)
    have hG : ContinuousOn (S.handleMap s p) (closedBall 0 1 \ {0}) :=
      hP.congr fun y hy => if_neg hy.2
    exact (hG x ⟨hx, hx0⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hx0))

include hs in
/-- A handle chart is one-to-one, and different ones have no value in common. -/
theorem handleMap_inj {p q : L × Bool} {x y : (EuclideanSpace ℝ (Fin 3))} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1)
    (h : S.handleMap s p x = S.handleMap s q y) : p = q ∧ x = y := by
  unfold handleMap at h
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · rw [if_pos hx0, if_pos hy0] at h
    exact ⟨s.injective_centre h, by rw [hx0, hy0]⟩
  · rw [if_pos hx0, if_neg hy0] at h
    exact (s.map_notMem_centres (S.handle_notMem_middles s hs q hy0 hy) ⟨p, h⟩).elim
  · rw [if_neg hx0, if_pos hy0] at h
    exact (s.map_notMem_centres (S.handle_notMem_middles s hs p hx0 hx) ⟨q, h.symm⟩).elim
  · rw [if_neg hx0, if_neg hy0] at h
    obtain ⟨hl, he⟩ := S.fullBand_inj (handle_mem_fullDomain p.2 hx0 hx)
      (handle_mem_fullDomain q.2 hy0 hy) (s.injOn_map (S.handle_notMem_middles s hs p hx0 hx)
        (S.handle_notMem_middles s hs q hy0 hy) h)
    simp only [Prod.mk.injEq] at he
    have hn : ‖x‖ = ‖y‖ := by
      simpa [abs_mul, abs_faceLevel] using congrArg abs he.2
    rw [← hn] at he
    refine ⟨Prod.ext hl (faceLevel_injective (Subtype.ext ?_)),
      eq_of_cylinderPoint_eq hx0 hy0 he.1 hn⟩
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hx0) he.2

/-- A handle. -/
def handle (p : L × Bool) : Set V :=
  S.handleMap s p '' closedBall 0 1

/-- An end disc. -/
def endDisc (p : L × Bool) (e : Bool) : Set V :=
  range fun z => s.map (S.slab (p.1, e) (z, faceLevel p.2))

/-- The sphere of a handle. -/
theorem handleMap_image_sphere (p : L × Bool) :
    S.handleMap s p '' sphere 0 1 = D.strip s p ∪ S.endDisc s p false ∪ S.endDisc s p true := by
  have hval : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S.handleMap s p x =
      s.map (S.fullBand p.1 (cylinderPoint x, (faceLevel p.2 : ℝ))) := fun x hx => by
    rw [handleMap, if_neg (ne_zero_of_mem_unit_sphere ⟨x, hx⟩), mem_sphere_zero_iff_norm.1 hx,
      mul_one]
  have hq : ∀ q : (EuclideanSpace ℝ (Fin 2)) × ℝ, ‖q‖ = 1 →
      s.map (S.fullBand p.1 (q, (faceLevel p.2 : ℝ))) ∈ S.handleMap s p '' sphere 0 1 := by
    intro q hq
    obtain ⟨v, rfl⟩ := exists_cylinderPoint_eq hq
    exact ⟨v, v.2, hval v v.2⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [hval x hx]
    have hn := norm_cylinderPoint (ne_zero_of_mem_unit_sphere ⟨x, hx⟩)
    rcases cylinder_cases hn with ⟨e, he, hz⟩ | ⟨hz, hu⟩
    · have h2 : cylinderPoint x = ((cylinderPoint x).1, (faceLevel e : ℝ)) :=
        Prod.ext (Eq.refl (cylinderPoint x).1) he
      let z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
          ⟨(cylinderPoint x).1, mem_closedBall_zero_iff.2 hz⟩
      have hend : s.map (S.fullBand p.1 (cylinderPoint x, (faceLevel p.2 : ℝ))) ∈
          S.endDisc s p e := ⟨z, by
        rw [h2]
        exact (congrArg s.map (S.fullBand_end p.1 e (z, faceLevel p.2))).symm⟩
      cases e
      exacts [.inl (.inr hend), .inr hend]
    · rw [S.fullBand_side p.1 (x := (cylinderPoint x, (faceLevel p.2 : ℝ))) hz]
      exact .inl (.inl (mem_image_of_mem _ (mem_image_of_mem _
        ⟨mem_sphere_zero_iff_norm.2 hz, abs_le.1 hu.le, rfl⟩)))
  · refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨_, ⟨⟨z, u, t⟩, ⟨hz, hu, ht⟩, rfl⟩, rfl⟩
      obtain rfl : t = (faceLevel p.2 : ℝ) := ht
      rw [← S.fullBand_side p.1 (x := ((z, u), (faceLevel p.2 : ℝ)))
        (mem_sphere_zero_iff_norm.1 hz)]
      refine hq _ ?_
      exact norm_side (mem_sphere_zero_iff_norm.1 hz) (abs_le.2 hu)
    all_goals
      rintro _ ⟨z, rfl⟩
      dsimp only
      rw [← S.fullBand_end]
      refine hq _ ?_
      exact norm_end _ (mem_closedBall_zero_iff.1 z.2)

/-- The sphere of a handle lies on it. -/
theorem sphere_subset_handle (p : L × Bool) :
    D.strip s p ∪ S.endDisc s p false ∪ S.endDisc s p true ⊆ S.handle s p :=
  S.handleMap_image_sphere s p ▸ image_mono sphere_subset_closedBall

include hs in
/-- A handle is a ball. -/
theorem isBallPair_handle [T2Space V] (p : L × Bool) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (S.handle s p)
      (D.strip s p ∪ S.endDisc s p false ∪ S.endDisc s p true) := by
  have h : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3))
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (sphere 0 1) :=
    ⟨Homeomorph.refl _, fun x => mem_sphere_zero_iff_norm⟩
  have h' := isBallPair_image_of_injOn h (S.continuousOn_handleMap s hs p) fun x hx y hy hxy =>
    (S.handleMap_inj s hs (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hy) hxy).2
  rwa [inter_eq_self_of_subset_right sphere_subset_closedBall, S.handleMap_image_sphere] at h'

include hs in
/-- A handle meets the image of the core in its strip. -/
theorem handle_inter_core (p : L × Bool) :
    S.handle s p ∩ s.map '' D.core = D.strip s p := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨⟨x, hx, rfl⟩, w, hw, he⟩
    have hx1 := mem_closedBall_zero_iff.1 hx
    by_cases hx0 : x = 0
    · rw [handleMap, if_pos hx0] at he
      exact (s.map_notMem_centres (S.core_subset s hs hw) ⟨p, he.symm⟩).elim
    · rw [handleMap, if_neg hx0] at he ⊢
      have hnm := S.handle_notMem_middles s hs p hx0 hx1
      obtain rfl := s.injOn_map (S.core_subset s hs hw) hnm he
      obtain ⟨hz, ht⟩ := (S.fullBand_mem_core_iff p.1 (handle_mem_fullDomain p.2 hx0 hx1)).1 hw
      simp only [abs_mul, abs_faceLevel, one_mul, abs_norm] at ht
      have hu : |(cylinderPoint x).2| ≤ 1 := abs_snd_le_one (norm_cylinderPoint hx0)
      rw [ht, mul_one, S.fullBand_side p.1 (x := (cylinderPoint x, (faceLevel p.2 : ℝ))) hz]
      exact mem_image_of_mem _ (mem_image_of_mem _
        ⟨mem_sphere_zero_iff_norm.2 hz, abs_le.1 hu, rfl⟩)
  · refine ⟨S.sphere_subset_handle s p (.inl (.inl hy)), ?_⟩
    obtain ⟨_, ⟨⟨z, u, t⟩, ⟨hz, hu, ht⟩, rfl⟩, rfl⟩ := hy
    obtain rfl : t = (faceLevel p.2 : ℝ) := ht
    refine mem_image_of_mem _ ?_
    have hd : ((z, u), (faceLevel p.2 : ℝ)) ∈ fullDomain :=
      face_mem_fullDomain (by
        exact norm_side (mem_sphere_zero_iff_norm.1 hz) (abs_le.2 hu)) p.2
    rw [← S.fullBand_side p.1 (x := ((z, u), (faceLevel p.2 : ℝ)))
      (mem_sphere_zero_iff_norm.1 hz)]
    exact (S.fullBand_mem_core_iff p.1 hd).2 ⟨mem_sphere_zero_iff_norm.1 hz, abs_faceLevel _⟩

include hs in
/-- The slab faces are off the middle spheres. -/
theorem slab_face_notMem (l : L) (e b : Bool) (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    S.slab (l, e) (z, faceLevel b) ∉ s.middles := by
  rw [← S.fullBand_end]
  refine S.fullBand_face_notMem s hs l b ?_
  exact norm_end _ (mem_closedBall_zero_iff.1 z.2)

include hs in
/-- An end disc is a disc with its circle on the strip. -/
theorem isBallPair_endDisc [T2Space V] (p : L × Bool) (e : Bool) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (S.endDisc s p e) (D.strip s p) := by
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → V := fun z => s.map
      (S.slab (p.1, e) (z, faceLevel p.2))
  have hφi : Injective φ := fun z z' h => congrArg Prod.fst ((S.isEmbedding_slab _).injective
    (s.injOn_map (S.slab_face_notMem s hs _ _ _ z) (S.slab_face_notMem s hs _ _ _ z') h))
  have hφc : Continuous φ := s.continuousOn_map.comp_continuous
    ((S.isEmbedding_slab _).continuous.comp (continuous_id.prodMk continuous_const))
    fun z => S.slab_face_notMem s hs _ _ _ z
  refine isBallPair_congr_rim (isBallPair_of_isEmbedding
    (hφc.isClosedEmbedding hφi).isEmbedding (A := S.endDisc s p e) rfl rfl)
    (Set.ext fun x => and_congr_right fun hx => ?_)
  symm
  revert x
  rintro _ ⟨z, rfl⟩
  refine Iff.trans ?_ hφi.mem_set_image.symm
  show φ z ∈ D.strip s p ↔ ‖(z : (EuclideanSpace ℝ (Fin 2)))‖ = 1
  constructor
  · intro h
    rw [← S.handle_inter_core s hs] at h
    obtain ⟨-, w, hw, he⟩ := h
    obtain rfl := s.injOn_map (S.core_subset s hs hw) (S.slab_face_notMem s hs _ _ _ z) he
    refine (S.slab_mem_spheres_iff (p.1, e) (z, faceLevel p.2)).1 ?_
    exact (D.mem_openBalls_or_spheres (S.slab_mem_balls _ _)).resolve_left hw.1
  · intro h
    show s.map (S.slab (p.1, e) (z, faceLevel p.2)) ∈ D.strip s p
    rw [S.slab_rim (p.1, e) (z, faceLevel p.2) h]
    exact mem_image_of_mem _ (mem_image_of_mem _
      ⟨mem_sphere_zero_iff_norm.2 h, (faceLevel e).2, rfl⟩)

/-- The slab faces lie in the regions. -/
theorem slab_face_mem_regions (l : L) (e b : Bool) (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    :
    S.slab (l, e) (z, faceLevel b) ∈ ⋃ k, S.region k := by
  rw [S.iUnion_region]
  refine ⟨S.slab_mem_balls _ _, fun h => ?_⟩
  obtain ⟨q, w, hw, he⟩ := mem_iUnion.1 h
  obtain rfl : q = (l, e) := by_contra fun hne =>
    disjoint_left.1 (S.disjoint_slab q (l, e) hne) ⟨w, he⟩ (mem_range_self _)
  obtain rfl := (S.isEmbedding_slab _).injective he
  have : |(faceLevel b : ℝ)| < 1 := hw
  rw [abs_faceLevel] at this
  exact lt_irrefl _ this

/-- The core on the spheres lies in the regions. -/
theorem core_inter_spheres_subset : D.core ∩ D.spheres ⊆ ⋃ k, S.region k := by
  rw [S.iUnion_region]
  rintro x ⟨hc, hx⟩
  refine ⟨D.spheres_subset_balls hx, fun h => ?_⟩
  obtain ⟨⟨l, e⟩, ⟨z, t⟩, hw, rfl⟩ := mem_iUnion.1 h
  have hz := (S.slab_mem_spheres_iff (l, e) (z, t)).1 hx
  rw [S.slab_rim (l, e) (z, t) hz] at hc
  have hmem : (((z : (EuclideanSpace ℝ (Fin 2))), (faceLevel e : ℝ), (t : ℝ)) :
      (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
    ⟨mem_sphere_zero_iff_norm.2 hz, (faceLevel e).2, abs_lt.1 hw⟩
  exact hc.2 (mem_iUnion.2 ⟨l, mem_image_of_mem (D.band l) hmem⟩)

/-- The core meets the balls on the spheres. -/
theorem core_inter_balls {x : Z} (hc : x ∈ D.core) (hx : x ∈ D.balls) : x ∈ D.spheres :=
  (D.mem_openBalls_or_spheres hx).resolve_left hc.1

/-- The slab faces, those of all slabs together. -/
def faces : Set Z :=
  ⋃ (p) (b : Bool), (fun z => S.slab p (z, faceLevel b)) '' univ

include hs in
/-- A region meets the body in its part on the spheres and the slab faces. -/
theorem region_inter_body (k : κ) :
    s.map '' S.region k ∩ (s.map '' D.core ∪ ⋃ p, S.handle s p) =
      s.map '' (S.region k ∩ (D.spheres ∪ S.faces)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx, rfl⟩, h | h⟩
    · obtain ⟨w, hw, he⟩ := h
      obtain rfl := s.injOn_map (S.core_subset s hs hw) (S.region_subset s hs k hx) he
      exact mem_image_of_mem _ ⟨hx, .inl (core_inter_balls hw
        (S.iUnion_region.subset (mem_iUnion.2 ⟨k, hx⟩)).1)⟩
    · obtain ⟨p, y, hy, he⟩ := mem_iUnion.1 h
      have hy1 := mem_closedBall_zero_iff.1 hy
      by_cases hy0 : y = 0
      · rw [handleMap, if_pos hy0] at he
        exact (s.map_notMem_centres (S.region_subset s hs k hx) ⟨p, he⟩).elim
      · rw [handleMap, if_neg hy0] at he
        obtain rfl := s.injOn_map (S.handle_notMem_middles s hs p hy0 hy1)
          (S.region_subset s hs k hx) he
        refine mem_image_of_mem _ ⟨hx, .inr ?_⟩
        have hd := handle_mem_fullDomain p.2 hy0 hy1
        obtain ⟨hu, ht⟩ := S.fullBand_mem_region p.1 hd hx
        simp only [abs_mul, abs_faceLevel, one_mul, abs_norm] at ht
        obtain ⟨e, he'⟩ : ∃ e, (cylinderPoint y).2 = (faceLevel e : ℝ) :=
          ((abs_eq zero_le_one).1 hu).elim (fun h' => ⟨true, h'⟩) fun h' => ⟨false, h'⟩
        have hz : (cylinderPoint y).1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
          mem_closedBall_zero_iff.2 (norm_fst_le_one (norm_cylinderPoint hy0))
        refine mem_iUnion₂.2 ⟨(p.1, e), p.2, ⟨_, hz⟩, trivial, ?_⟩
        dsimp only
        rw [← S.fullBand_end, ← he', ht, mul_one]
  · rintro _ ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    rcases h with h | h
    · refine .inl (mem_image_of_mem _ ⟨D.notMem_openBalls h, fun hm => ?_⟩)
      obtain ⟨l, ⟨z, u, t⟩, ⟨hz, hu, ht⟩, rfl⟩ := mem_iUnion.1 hm
      have hd : ((z, u), t) ∈ fullDomain := by
        refine ⟨mem_sphere_zero_iff_norm.2 ?_, Ioo_subset_Icc_self ht⟩
        exact norm_side (mem_sphere_zero_iff_norm.1 hz) (abs_le.2 hu)
      rw [← S.fullBand_side l (x := ((z, u), t)) (mem_sphere_zero_iff_norm.1 hz)] at hx
      exact (abs_lt.2 ht).ne (S.fullBand_mem_region l hd hx).2
    · obtain ⟨q, b, z, -, rfl⟩ := mem_iUnion₂.1 h
      refine .inr (mem_iUnion.2 ⟨(q.1, b), S.sphere_subset_handle s (q.1, b) ?_⟩)
      obtain ⟨l, _ | _⟩ := q
      exacts [.inl (.inr ⟨z, rfl⟩), .inr ⟨z, rfl⟩]

include hs in
/-- Each region is a ball with its part on the body as sphere. -/
theorem isBallPair_region [T2Space V] (k : κ) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (s.map '' S.region k)
      (s.map '' S.region k ∩ (s.map '' D.core ∪ ⋃ p, S.handle s p)) := by
  rw [S.region_inter_body s hs]
  exact isBallPair_image_of_injOn (S.region_ball k)
    (s.continuousOn_map.mono (S.region_subset s hs k)) (s.injOn_map.mono (S.region_subset s hs k))

include hs in
/-- A handle meets a region only in end discs. -/
theorem handle_inter_region (p : L × Bool) (k : κ) :
    S.handle s p ∩ s.map '' S.region k ⊆ S.endDisc s p false ∪ S.endDisc s p true := by
  rintro _ ⟨⟨x, hx, rfl⟩, w, hw, he⟩
  have hx1 := mem_closedBall_zero_iff.1 hx
  by_cases hx0 : x = 0
  · rw [handleMap, if_pos hx0] at he
    exact (s.map_notMem_centres (S.region_subset s hs k hw) ⟨p, he.symm⟩).elim
  · rw [handleMap, if_neg hx0] at he ⊢
    obtain rfl := s.injOn_map (S.region_subset s hs k hw)
      (S.handle_notMem_middles s hs p hx0 hx1) he
    obtain ⟨hu, ht⟩ := S.fullBand_mem_region p.1 (handle_mem_fullDomain p.2 hx0 hx1) hw
    simp only [abs_mul, abs_faceLevel, one_mul, abs_norm] at ht
    obtain ⟨e, he'⟩ : ∃ e, (cylinderPoint x).2 = (faceLevel e : ℝ) :=
      ((abs_eq zero_le_one).1 hu).elim (fun h' => ⟨true, h'⟩) fun h' => ⟨false, h'⟩
    have hz : (cylinderPoint x).1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      mem_closedBall_zero_iff.2 (norm_fst_le_one (norm_cylinderPoint hx0))
    have hmem : s.map (S.fullBand p.1 (cylinderPoint x, (faceLevel p.2 : ℝ) * ‖x‖)) ∈
        S.endDisc s p e := ⟨⟨_, hz⟩, by
      dsimp only
      rw [← S.fullBand_end, ← he', ht, mul_one]⟩
    cases e
    exacts [.inl hmem, .inr hmem]

include hs in
/-- The core is closed. -/
theorem isClosed_core : IsClosed D.core := by
  have heq : D.core = (D.openBalls ∪ ⋃ l, range (S.bicollar l))ᶜ := by
    ext x
    constructor
    · rintro ⟨hO, hb⟩ (h | h)
      · exact hO h
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      rw [range_bicollar] at hl
      obtain ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩ := hl
      exact (abs_lt.2 ht).ne
        ((S.fullBand_mem_core_iff l ⟨hq, Ioo_subset_Icc_self ht⟩).1 ⟨hO, hb⟩).2
    · intro h
      refine ⟨fun h' => h (.inl h'), fun hm => h (.inr ?_)⟩
      obtain ⟨l, ⟨z, u, t⟩, ⟨hz, hu, ht⟩, rfl⟩ := mem_iUnion.1 hm
      refine mem_iUnion.2 ⟨l, ?_⟩
      rw [range_bicollar, ← S.fullBand_side l (x := ((z, u), t)) (mem_sphere_zero_iff_norm.1 hz)]
      refine mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2 ?_, ht⟩
      exact norm_side (mem_sphere_zero_iff_norm.1 hz) (abs_le.2 hu)
  rw [heq]
  refine ((isOpen_iUnion fun j => (D.isOpenEmbedding_cap j).isOpenMap _ isOpen_ball).union
    (isOpen_iUnion fun l => ?_)).isClosed_compl
  rw [← hs]
  exact (s.isOpenEmbedding_c l).isOpen_range

include hs in
/-- Core, handles and regions cover. -/
theorem cover : (s.map '' D.core ∪ ⋃ p, S.handle s p) ∪ ⋃ k, s.map '' S.region k = univ := by
  refine eq_univ_of_forall fun y => ?_
  by_cases hy : y ∈ s.centres
  · obtain ⟨p, rfl⟩ := hy
    exact .inl (.inr (mem_iUnion.2 ⟨p, 0, mem_closedBall_self zero_le_one, if_pos rfl⟩))
  obtain ⟨x, hx, rfl⟩ := s.image_map.superset hy
  -- a point of an open bicollar
  have hband : ∀ l (z : (EuclideanSpace ℝ (Fin 2)) × ℝ) (t : ℝ), ‖z‖ = 1 → |t| < 1 → S.fullBand l
      (z, t) = x →
      s.map x ∈ ⋃ p, S.handle s p := by
    intro l z t hz ht he
    subst he
    have hd : (z, t) ∈ fullDomain :=
      ⟨(mem_sphere_zero_iff_norm (E := (EuclideanSpace ℝ (Fin 2)) × ℝ)).2 hz, abs_le.1 ht.le⟩
    have ht0 : t ≠ 0 := fun h => hx ((S.fullBand_mem_middles_iff s hs l hd).2 h)
    obtain ⟨v, rfl⟩ := exists_cylinderPoint_eq hz
    obtain ⟨b, hb⟩ : ∃ b, t = (faceLevel b : ℝ) * |t| := by
      rcases lt_or_gt_of_ne ht0 with h | h
      · exact ⟨false, by simp [faceLevel, abs_of_neg h]⟩
      · exact ⟨true, by simp [faceLevel, abs_of_pos h]⟩
    refine mem_iUnion.2 ⟨(l, b), |t| • (v : (EuclideanSpace ℝ (Fin 3))), ?_, ?_⟩
    · simpa [mem_closedBall_zero_iff, norm_smul] using ht.le
    · rw [handleMap, if_neg (smul_ne_zero (abs_ne_zero.2 ht0) (ne_zero_of_mem_unit_sphere v)),
        cylinderPoint_smul (abs_pos.2 ht0), norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_eq_abs, abs_abs, ← hb]
  by_cases hO : x ∈ D.openBalls
  · by_cases hR : x ∈ ⋃ k, S.region k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hR
      exact .inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ hk⟩)
    · rw [S.iUnion_region] at hR
      have hm : x ∈ ⋃ p, S.slab p '' {w | |(w.2 : ℝ)| < 1} :=
        not_not.1 fun h => hR ⟨D.openBalls_subset_balls hO, h⟩
      obtain ⟨⟨l, e⟩, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hm
      refine .inl (.inr (hband l ((z : (EuclideanSpace ℝ (Fin 2))), (faceLevel e : ℝ)) t ?_ ht
          (S.fullBand_end l e (z, t))))
      exact norm_end _ (mem_closedBall_zero_iff.1 z.2)
  · by_cases hc : x ∈ D.core
    · exact .inl (.inl (mem_image_of_mem _ hc))
    · obtain ⟨l, ⟨z, u, t⟩, ⟨hz, hu, ht⟩, rfl⟩ :=
        mem_iUnion.1 (not_not.1 fun h => hc ⟨hO, h⟩)
      refine .inl (.inr (hband l (z, u) t ?_ (abs_lt.2 ht)
        (S.fullBand_side l (x := ((z, u), t)) (mem_sphere_zero_iff_norm.1 hz))))
      exact norm_side (mem_sphere_zero_iff_norm.1 hz) (abs_le.2 hu)

variable [CompactSpace Z] [T2Space V]

/-- **The filling after the surgery.** -/
def filling : Filling V (L × Bool) κ where
  core := s.map '' D.core
  strip := D.strip s
  handle := S.handle s
  endDisc := S.endDisc s
  region k := s.map '' S.region k
  isCompact_core := (S.isClosed_core s hs).isCompact.image_of_continuousOn
    (s.continuousOn_map.mono (S.core_subset s hs))
  handle_ball := S.isBallPair_handle s hs
  handle_inter_core := S.handle_inter_core s hs
  disjoint_handle p q hpq := disjoint_left.2 (by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    exact hpq (S.handleMap_inj s hs (mem_closedBall_zero_iff.1 hy)
      (mem_closedBall_zero_iff.1 hx) h).1.symm)
  endDisc_subset p e y hy := S.sphere_subset_handle s p (by
    cases e
    exacts [.inl (.inr hy), .inr hy])
  endDisc_disc := S.isBallPair_endDisc s hs
  disjoint_endDisc p := disjoint_left.2 (by
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    have h' := s.injOn_map (S.slab_face_notMem s hs _ _ _ z') (S.slab_face_notMem s hs _ _ _ z) h
    exact disjoint_left.1 (S.disjoint_slab (p.1, true) (p.1, false) (by simp))
      (mem_range_self _) ⟨_, h'.symm⟩)
  handle_inter_region := S.handle_inter_region s hs
  endDisc_subset_region p e := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (S.slab_face_mem_regions p.1 e p.2 z)
    exact mem_iUnion.2 ⟨k, mem_image_of_mem _ hk⟩
  isClosed_region k := (S.isBallPair_region s hs k).isClosed
  disjoint_region k k' h := disjoint_left.2 (by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    obtain rfl := s.injOn_map (S.region_subset s hs k' hy) (S.region_subset s hs k hx) he
    exact disjoint_left.1 (S.disjoint_region k k' h) hx hy)
  isConnected_rim k := by
    have h := isConnected_rim (Module.lt_rank_of_lt_finrank (by simp))
      (S.isBallPair_region s hs k)
    rwa [← inter_assoc, inter_self] at h
  cover := S.cover s hs

/-- The regions of the filling are balls on their rims. -/
theorem isBallPair_filling_region (k : κ) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) ((S.filling s hs).region k)
        ((S.filling s hs).rim k) :=
  S.isBallPair_region s hs k

/-- The horizontal part of the filling is the core on the spheres. -/
theorem filling_horizontal :
    (S.filling s hs).horizontal = s.map '' (D.core ∩ D.spheres) := by
  show s.map '' D.core ∩ ⋃ k, s.map '' S.region k = _
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    obtain ⟨k, w, hw, he⟩ := mem_iUnion.1 h
    obtain rfl := s.injOn_map (S.region_subset s hs k hw) (S.core_subset s hs hx) he
    exact mem_image_of_mem _ ⟨hx, core_inter_balls hx
      (S.iUnion_region.subset (mem_iUnion.2 ⟨k, hw⟩)).1⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (S.core_inter_spheres_subset hx)
    exact ⟨mem_image_of_mem _ hx.1, mem_iUnion.2 ⟨k, mem_image_of_mem _ hk⟩⟩

end BandSlabs

end NormalSurfaces
