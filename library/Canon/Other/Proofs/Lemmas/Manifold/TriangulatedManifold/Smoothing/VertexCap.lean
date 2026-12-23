import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Linearize
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.VertexLink

/-!
# Radial charts at the vertices of a triangulated three-manifold

The points of the realisation with positive weight at a vertex form its open star. It is a chart
on the open unit ball in which the vertex is the centre and the sum of the other weights is the
radius.

It only needs the link of the vertex to be a sphere, as a continuous bijection from the compact
link onto the sphere has a continuous inverse.

## Main definitions

* `Canon.PLSmoothing.vertexStar`: the open star of a vertex.

## Main results

* `Canon.Triangulation.exists_starChart`
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

namespace PLSmoothing

variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V} {v : V}

/-- The open star of `v`: the points with positive weight there. -/
def vertexStar (K : AbstractSimplicialComplex V) (v : V) : Set (geometricRealization K) :=
  {x | 0 < (x : V → ℝ) v}

omit [DecidableEq V] in
theorem isOpen_vertexStar : IsOpen (vertexStar K v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

/-- A vertex is a point of the realisation. -/
theorem single_mem (K : AbstractSimplicialComplex V) (v : V) :
    Pi.single v 1 ∈ geometricRealization K :=
  mem_geometricRealization (K.singleton_mem v)
    (fun u ↦ by rcases eq_or_ne u v with rfl | h <;> simp [*]) (by simp)
    fun u hu ↦ Pi.single_eq_of_ne (by simpa using hu) _

/-- The end on the link of the segment from `v` through `x`. -/
def linkPoint (v : V) (x : V → ℝ) (u : V) : ℝ := if u = v then 0 else x u / (1 - x v)

/-- A point whose weight at `v` is strictly between zero and one is over a point of the link. -/
theorem linkPoint_mem {x : V → ℝ} (hx : x ∈ geometricRealization K) (h0 : 0 < x v)
    (h1 : x v < 1) : linkPoint v x ∈ vertexLink K v := by
  have hsupp : positiveSupport (linkPoint v x) = (positiveSupport x).erase v := by
    ext u
    rw [mem_positiveSupport, Finset.mem_erase, mem_positiveSupport, linkPoint]
    split_ifs with h
    · simp [h]
    · simp [h, sub_pos.2 h1]
  have hins : insert v ((positiveSupport x).erase v) = positiveSupport x :=
    Finset.insert_erase (mem_positiveSupport.2 h0)
  refine ⟨mem_geometricRealization (positiveSupport_mem_faces hx) (fun u ↦ ?_) ?_ fun u hu ↦ ?_,
    if_pos rfl, by rw [hsupp, hins]; exact positiveSupport_mem_faces hx⟩
  · rw [linkPoint]
    split_ifs
    exacts [le_rfl, div_nonneg (nonneg_of_mem hx u) (sub_pos.2 h1).le]
  · simp only [linkPoint, Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.sum_div]
    rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ v), sum_eq_one_of_mem hx,
      div_self (sub_pos.2 h1).ne']
  · rw [linkPoint, eq_zero_of_notMem_positiveSupport hx hu]
    simp

/-- The points between the link and `v` lie in the realisation. -/
theorem segment_mem {y : V → ℝ} (hy : y ∈ vertexLink K v) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    r • y + Pi.single v (1 - r) ∈ geometricRealization K := by
  refine mem_geometricRealization hy.2.2 (fun u ↦ ?_) ?_ fun u hu ↦ ?_
  · refine add_nonneg (mul_nonneg h0 (nonneg_of_mem hy.1 u)) ?_
    rcases eq_or_ne u v with rfl | h <;> simp [*]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_one_of_mem hy.1]
  · rw [Finset.mem_insert, not_or] at hu
    simp [eq_zero_of_notMem_positiveSupport hy.1 hu.2, hu.1]

theorem linkPoint_segment {y : V → ℝ} (hy : y ∈ vertexLink K v) {r : ℝ} (hr : r ≠ 0) :
    linkPoint v (r • y + Pi.single v (1 - r)) = y := by
  ext u
  rcases eq_or_ne u v with rfl | h
  · simp [linkPoint, hy.2.1]
  · simp [linkPoint, h, hy.2.1, hr]

end PLSmoothing

namespace Triangulation

open PLSmoothing

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- Where the link of a vertex is carried continuously and bijectively onto the unit sphere, the
open star is a chart on the open unit ball, with the weight away from the vertex as radius. -/
theorem exists_starChart {v : Fin T.numVertices}
    {θ : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hθ : ContinuousOn θ (vertexLink T.complex v))
    (hbij : BijOn θ (vertexLink T.complex v) (sphere 0 1)) :
    ∃ φ : OpenPartialHomeomorph (geometricRealization T.complex) (EuclideanSpace ℝ (Fin 3)),
      φ.source = vertexStar T.complex v ∧ φ.target = ball 0 1 ∧
        ∀ x, φ x = (1 - (x : _ → ℝ) v) • θ (linkPoint v x) := by
  classical
  set X := geometricRealization T.complex
  let f : X → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ (1 - (x : _ → ℝ) v) • θ (linkPoint v x)
  have hc : Continuous fun y : X ↦ (1 - (y : _ → ℝ) v) :=
    continuous_const.sub ((continuous_apply v).comp continuous_subtype_val)
  have hle : ∀ x : X, (x : _ → ℝ) v ≤ 1 := fun x ↦ (sum_eq_one_of_mem x.2) ▸
    Finset.single_le_sum (fun u _ ↦ nonneg_of_mem x.2 u) (Finset.mem_univ v)
  have hpos : ∀ x ∈ vertexStar T.complex v, 0 < (x : _ → ℝ) v := fun x hx ↦ hx
  have hnorm : ∀ x ∈ vertexStar T.complex v, ‖f x‖ = (1 - (x : _ → ℝ) v) := by
    intro x hx
    rcases (hle x).eq_or_lt with h | h
    · simp [f, h]
    · rw [norm_smul, mem_sphere_zero_iff_norm.1 (hbij.mapsTo (linkPoint_mem x.2 (hpos x hx) h)),
        mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hone : ∀ x : X, (x : _ → ℝ) v = 1 → (x : _ → ℝ) = Pi.single v 1 := by
    intro x h
    ext u
    rcases eq_or_ne u v with rfl | hu
    · simp [h]
    · rw [Pi.single_eq_of_ne hu]
      have := Finset.add_le_sum (fun u _ ↦ nonneg_of_mem x.2 u) (Finset.mem_univ v)
        (Finset.mem_univ u) hu.symm
      rw [sum_eq_one_of_mem x.2, h] at this
      exact le_antisymm (by linarith) (nonneg_of_mem x.2 u)
  have hcont : ContinuousOn f (vertexStar T.complex v) := by
    intro x hx
    rcases (hle x).eq_or_lt with h | h
    · have h0 : f x = 0 := by simp [f, h]
      refine ContinuousWithinAt.mono ?_ (subset_refl _)
      rw [ContinuousWithinAt, h0]
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun y hy ↦ (hnorm y hy).le) ?_
      have h2 : (1 - (x : _ → ℝ) v) = 0 := by rw [h]; ring
      exact h2 ▸ (hc.continuousWithinAt (s := vertexStar T.complex v) (x := x)).tendsto
    · set U := vertexStar T.complex v ∩ {y : X | (y : _ → ℝ) v < 1}
      have hU : IsOpen U := isOpen_vertexStar.inter
        (isOpen_lt ((continuous_apply v).comp continuous_subtype_val) continuous_const)
      have hl : ContinuousOn (fun y : X ↦ linkPoint v (y : _ → ℝ)) U := by
        refine continuousOn_pi.2 fun u ↦ ?_
        simp only [linkPoint]
        split_ifs
        · exact continuousOn_const
        · exact ((continuous_apply u).comp continuous_subtype_val).continuousOn.div
            (continuous_const.sub ((continuous_apply v).comp continuous_subtype_val)).continuousOn
            fun y hy ↦ (sub_pos.2 hy.2).ne'
      have hfU : ContinuousOn f U := hc.continuousOn.smul
        (hθ.comp hl fun y hy ↦ linkPoint_mem y.2 (hpos y hy.1) hy.2)
      exact (hfU.continuousAt (hU.mem_nhds ⟨hx, h⟩)).continuousWithinAt
  have hinj : InjOn f (vertexStar T.complex v) := by
    intro x hx y hy hxy
    have hv : (x : _ → ℝ) v = (y : _ → ℝ) v := by
      have := congrArg norm hxy
      rw [hnorm x hx, hnorm y hy] at this
      linarith
    rcases (hle x).eq_or_lt with h | h
    · exact Subtype.ext ((hone x h).trans (hone y (hv ▸ h)).symm)
    have hl : linkPoint v (x : _ → ℝ) = linkPoint v (y : _ → ℝ) := by
      refine hbij.injOn (linkPoint_mem x.2 (hpos x hx) h)
        (linkPoint_mem y.2 (hpos y hy) (hv ▸ h)) (smul_right_injective _
          (by linarith : ((1 - (x : _ → ℝ) v)) ≠ 0) ?_)
      simpa [f, ← hv] using hxy
    refine Subtype.ext (funext fun u ↦ ?_)
    rcases eq_or_ne u v with rfl | hu
    · exact hv
    · have := congrFun hl u
      rw [linkPoint, linkPoint, if_neg hu, if_neg hu, ← hv,
        div_left_inj' (sub_pos.2 h).ne'] at this
      exact this
  have himage : f '' vertexStar T.complex v = ball 0 1 := by
    refine Subset.antisymm ?_ fun z hz ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff, hnorm x hx]
      linarith [hpos x hx]
    rw [mem_ball_zero_iff] at hz
    rcases eq_or_ne z 0 with rfl | hz0
    · refine ⟨⟨Pi.single v 1, single_mem _ v⟩, ?_, ?_⟩
      · show 0 < (Pi.single v 1 : _ → ℝ) v
        simp
      · simp [f]
    obtain ⟨y, hy, hθy⟩ := hbij.surjOn
      (show ‖z‖⁻¹ • z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)])
    have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    refine ⟨⟨‖z‖ • y + Pi.single v (1 - ‖z‖),
      segment_mem hy (by positivity) (by linarith)⟩, ?_, ?_⟩
    · show 0 < (‖z‖ • y + Pi.single v (1 - ‖z‖) : _ → ℝ) v
      simp [hy.2.1]
      linarith
    · simp only [f]
      rw [linkPoint_segment hy hr, hθy, smul_smul]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hy.2.1, mul_zero,
        zero_add, sub_sub_cancel]
      rw [mul_inv_cancel₀ hr, one_smul]
  have : Nonempty X := ⟨⟨Pi.single v 1, single_mem _ v⟩⟩
  have hBij : BijOn f (vertexStar T.complex v) (ball 0 1) :=
    ⟨fun x hx ↦ himage.subset (mem_image_of_mem f hx), hinj, himage.symm.subset⟩
  -- on a compact part of the star the inverse is continuous
  have hg : ContinuousOn (Function.invFunOn f (vertexStar T.complex v)) (ball 0 1) := by
    intro z hz
    obtain ⟨r, hzr, hr1⟩ := exists_between (mem_ball_zero_iff.1 hz)
    set C : Set X := {x | 1 - r ≤ (x : _ → ℝ) v}
    have hCs : C ⊆ vertexStar T.complex v := fun x (hx : 1 - r ≤ (x : _ → ℝ) v) ↦
      show 0 < (x : _ → ℝ) v by linarith
    have : CompactSpace X :=
      isCompact_iff_compactSpace.1 (Stellar.isCompact_geometricRealization _)
    have hC : IsCompact C := (isClosed_le continuous_const
      ((continuous_apply v).comp continuous_subtype_val)).isCompact
    refine ((continuousOn_iff_isClosed.2 fun D hD ↦ ⟨f '' (C ∩ D),
      ((hC.inter_right hD).image_of_continuousOn
        (hcont.mono (inter_subset_left.trans hCs))).isClosed, ?_⟩).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzr))
        ball_subset_closedBall)).continuousWithinAt
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_closedBall_zero_iff]
    refine and_congr_left fun hw ↦ ?_
    have hwb : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := mem_ball_zero_iff.2 (hw.trans_lt hr1)
    have hx : Function.invFunOn f (vertexStar T.complex v) w ∈ vertexStar T.complex v :=
      hBij.surjOn.mapsTo_invFunOn hwb
    have hfx := hBij.surjOn.rightInvOn_invFunOn hwb
    constructor
    · intro hD'
      refine ⟨_, ⟨?_, hD'⟩, hfx⟩
      show 1 - r ≤ _
      have := hnorm _ hx
      rw [hfx] at this
      linarith
    · rintro ⟨x, ⟨hxC, hxD⟩, rfl⟩
      rwa [hBij.invOn_invFunOn.1 (hCs hxC)]
  exact ⟨⟨⟨hBij.toPartialEquiv f, hcont, hg⟩, isOpen_vertexStar, isOpen_ball⟩, rfl, rfl,
    fun x ↦ rfl⟩

end Triangulation

end Canon

end
