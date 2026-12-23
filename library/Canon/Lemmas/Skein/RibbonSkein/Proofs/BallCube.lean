/-
Oriented cubes that contain the parts of ribbon graphs in a ball.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.MoveOff
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.RibbonGraph.BallCube
import Canon.Lemmas.Skein.CubeChart
import Canon.Lemmas.Skein.RibbonSkein.Proofs.LowerTop

/-!
# Ribbon graphs in a ball in an oriented cube

Let the coupons of finitely many ribbon graphs miss the sphere that bounds a ball of an oriented
3-manifold.  The graphs miss a point of the sphere, as their ribbons are curves.  So there is an
oriented coordinate cube that contains the parts of the graphs in the ball; the graphs leave the
cube through its top, and no coupon meets the slab at its top that lies outside the ball.

## Main results

* `RibbonSkein.exists_cube_of_ball`: the cube.
-/

open CategoryTheory MonoidalCategory Set Function Metric MeasureTheory RibbonGraphB
open LatticeConjectures.Removal
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonSkein

/-- Countably many curves of space miss a point of the unit sphere. -/
theorem exists_norm_eq_one_forall_ne {κ : Type*} [Countable κ]
    {a : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {O : κ → Set ℝ} (hO : ∀ j, IsOpen (O j))
    (ha : ∀ j, DifferentiableOn ℝ (a j) (O j)) :
    ∃ s, ‖s‖ = 1 ∧ ∀ j, ∀ z ∈ O j, a j z ≠ s := by
  have hnull : ∀ j, volume ((fun q : ℝ × ℝ × ℝ => q.1 • Knot.coords3 (a j q.2.1)) ''
      {q | q.2.1 ∈ O j}) = 0 := fun j => by
    have hd : ∀ q : ℝ × ℝ × ℝ, q.2.1 ∈ O j → HasFDerivAt
        (fun q : ℝ × ℝ × ℝ => q.1 • Knot.coords3 (a j q.2.1)) _ q := fun q hq =>
      hasFDerivAt_fst.smul (Knot.coords3.hasFDerivAt.comp q
        (((ha j).differentiableAt ((hO j).mem_nhds hq)).hasFDerivAt.comp q
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt))
    refine volume_critical_values (fun q hq => (hd q hq).differentiableAt) fun q hq hinj => ?_
    rw [(hd q hq).fderiv] at hinj
    have h01 : ((0, 0, 1) : (ℝ × ℝ × ℝ)) = 0 := hinj (by simp)
    simp [Prod.ext_iff] at h01
  have hae : ∀ᵐ c : ℝ × ℝ × ℝ, ∀ j, ∀ t : ℝ, ∀ z ∈ O j, t • Knot.coords3 (a j z) ≠ c :=
    ae_all_iff.2 fun j => measure_mono_null (fun c hc => by
      simp only [ne_eq, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hc
      obtain ⟨t, z, hz, e⟩ := hc
      exact ⟨(t, z, 0), hz, e⟩) (hnull j)
  obtain ⟨c, hc, hd⟩ := exists_near_of_ae hae (1, 0, 0) one_pos
  have hc0 : Skein.ofCoords3 c ≠ 0 := fun h => by
    rw [← Skein.coords3_ofCoords3 c, h, map_zero] at hd
    simp at hd
  refine ⟨‖Skein.ofCoords3 c‖⁻¹ • Skein.ofCoords3 c, norm_smul_inv_norm hc0, fun j z hz e =>
    hc j ‖Skein.ofCoords3 c‖ z hz ?_⟩
  rw [e, map_smul, Skein.coords3_ofCoords3, smul_inv_smul₀ (norm_ne_zero_iff.2 hc0)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The points of the coupons of a drawn ribbon graph. -/
theorem iUnion_range_coupons (P : InManifold.Drawing C o) :
    ⋃ w ∈ P.graph.coupons, range w.1 = P.chart '' ⋃ c, P.diagram.plaque c '' unitSquare := by
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨w, ⟨_, ⟨c, rfl⟩, -, hw⟩, hx⟩
    rw [hw.range_eq] at hx
    obtain ⟨q, rfl⟩ := hx
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩)
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(P.chart ∘ unitSquare.domRestrict (P.diagram.plaque c), _),
      ⟨_, ⟨c, rfl⟩, rfl, .refl _⟩, ⟨⟨q, hq⟩, rfl⟩⟩

/-- Ribbon graphs whose coupons miss the boundary sphere of a ball miss a point of the sphere. -/
theorem exists_norm_eq_one_notMem_support [T2Space M] {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hinj : InjOn ψ (closedBall 0 1)) {n : ℕ} (T : Fin n → InManifold C o)
    (hsq : ∀ i, ∀ w ∈ (T i).coupons, Disjoint (range w.1) (ψ '' sphere 0 1)) :
    ∃ s, ‖s‖ = 1 ∧ ∀ i, ψ s ∉ (T i).support := by
  have : Nonempty M := ⟨ψ 0⟩
  choose P hP using fun i => (T i).exists_graph_eq
  obtain rfl : (fun i => (P i).graph) = T := funext hP
  have hc : Continuous ψ := hψ.contMDiff.continuous
  -- the inverse of `ψ` on a neighbourhood of the closed ball
  obtain ⟨N, hN, hbN, hNi⟩ := hinj.exists_isOpen_superset (isCompact_closedBall 0 1)
    (fun x _ => hc.continuousAt) fun x _ => by
      obtain ⟨Φ, hx, hΦ⟩ := hψ x
      exact ⟨Φ.source, Φ.open_source.mem_nhds hx, Φ.injOn.congr hΦ.symm⟩
  let γ : (Σ i, Fin (P i).diagram.graph.ribbons) → ℝ → M :=
    fun j => (P j.1).chart ∘ (P j.1).diagram.strand j.2
  let O : (Σ i, Fin (P i).diagram.graph.ribbons) → Set ℝ :=
    fun j => (P j.1).diagram.strand j.2 ⁻¹' (P j.1).nhd
  have hO : ∀ j, IsOpen (O j) := fun j =>
    (P j.1).isOpen_nhd.preimage ((P j.1).diagram.strand_contDiff j.2).continuous
  have hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ j) (O j) := fun j =>
    (P j.1).contMDiffOn_chart.comp ((P j.1).diagram.strand_contDiff j.2).contMDiff.contMDiffOn
      Subset.rfl
  obtain ⟨s, hs, hne⟩ := exists_norm_eq_one_forall_ne (a := fun j => invFunOn ψ N ∘ γ j)
    (O := fun j => O j ∩ γ j ⁻¹' (ψ '' N))
    (fun j => (hγ j).continuousOn.isOpen_inter_preimage (hO j) (hψ.isOpenMap _ hN)) fun j t ht => by
      obtain ⟨ht, y, hy, hyt⟩ := ht
      have h := (Manifold.isLocalDiffeomorphAt_invFunOn hN hNi hy (hψ y)).contMDiffAt
      rw [hyt] at h
      exact ((contMDiffAt_iff_contDiffAt.1 (h.comp t ((hγ j).contMDiffAt
        ((hO j).mem_nhds ht)))).differentiableAt (by simp)).differentiableWithinAt
  have hsN : s ∈ N := hbN (by simp [hs])
  refine ⟨s, hs, fun i h => ?_⟩
  rw [InManifold.Drawing.support_graph] at h
  obtain ⟨_, h | h, e⟩ := h
  · obtain ⟨r, t, ht, rfl⟩ := mem_iUnion.1 h
    refine hne ⟨i, r⟩ t ⟨(P i).support_subset_nhd (.inl h), s, hsN, e.symm⟩ ?_
    rw [Function.comp_apply, ← hNi.leftInvOn_invFunOn hsN]
    exact congrArg _ e
  · have hx : ψ s ∈ ⋃ w ∈ (P i).graph.coupons, range w.1 :=
      iUnion_range_coupons (P i) ▸ e ▸ mem_image_of_mem _ h
    obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
    exact disjoint_left.1 (hsq i w hw) hx (mem_image_of_mem ψ (by simp [hs]))

/-- **Ribbon graphs in a ball are in an oriented cube.** Let the coupons of finitely many ribbon
graphs miss the boundary sphere of a ball.  There is an oriented cube that contains the parts of
the graphs in the ball and meets them only near its axis and above its bottom.  The part of the
cube in the ball is the one below a height `a < 1`, and no coupon has a point of the cube of height
at least `a`. -/
theorem exists_cube_of_ball [T2Space M] {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hinj : InjOn ψ (closedBall 0 1)) {n : ℕ} (T : Fin n → InManifold C o)
    (hsq : ∀ i, ∀ w ∈ (T i).figure.2, Disjoint (range w.1) (ψ '' sphere 0 1)) :
    ∃ β a, IsOrientedCube o β ∧ 0 < a ∧ a < 1 ∧
      (∀ x ∈ Icc 0 1, β x ∈ ψ '' ball 0 1 ↔ x.2.2 < a) ∧
      (∀ i, (T i).support ∩ ψ '' ball 0 1 ⊆ β '' Icc 0 1) ∧
      (∀ i, ∀ x ∈ Icc 0 1, β x ∈ (T i).support →
        |x.1 - 1 / 2| < 1 / 8 ∧ |x.2.1 - 1 / 2| < 1 / 8 ∧ 0 < x.2.2) ∧
      ∀ i, ∀ w ∈ (T i).figure.2, ∀ q, ∀ x ∈ Icc 0 1, a ≤ x.2.2 → w.1 q ≠ β x := by
  obtain ⟨s, hs, hsT⟩ := exists_norm_eq_one_notMem_support hψ hinj T hsq
  have hc : Continuous ψ := hψ.contMDiff.continuous
  have : Nonempty M := ⟨ψ 0⟩
  obtain ⟨β, hβ, hb, hK, hKb⟩ := exists_orientedCube_of_ball (o := o) hψ hinj
    (isClosed_iUnion_of_finite fun i => (T i).isCompact_support.isClosed) hs
    (by simpa using hsT) (by norm_num : (0 : ℝ) < 1 / 8)
  have hβc : Continuous β := hβ.1.continuous
  -- the coupons miss the middle height of the cube
  have hQ : IsCompact (⋃ i, ⋃ w ∈ (T i).coupons, range w.1) := isCompact_iUnion fun i => by
    obtain ⟨P, hP⟩ := (T i).exists_graph_eq
    rw [← hP, iUnion_range_coupons]
    exact (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
      (P.diagram.plaque_contDiff c).continuous).image_of_continuousOn
        (P.continuousOn_chart.mono (subset_union_right.trans P.support_subset_nhd))
  have hh : IsClosed ((fun x : ℝ × ℝ × ℝ => x.2.2) ''
      (Icc 0 1 ∩ β ⁻¹' ⋃ i, ⋃ w ∈ (T i).coupons, range w.1)) :=
    ((isCompact_Icc.inter_right (hQ.isClosed.preimage hβc)).image (by fun_prop)).isClosed
  have hhalf : (1 / 2 : ℝ) ∉ (fun x : ℝ × ℝ × ℝ => x.2.2) ''
      (Icc 0 1 ∩ β ⁻¹' ⋃ i, ⋃ w ∈ (T i).coupons, range w.1) := by
    rintro ⟨x, ⟨hx, hxQ⟩, hx2⟩
    obtain ⟨i, w, hw, hxw⟩ : ∃ i, ∃ w ∈ (T i).coupons, β x ∈ range w.1 := by simpa using hxQ
    have hxb : β x ∉ ψ '' closedBall 0 1 := by
      rintro ⟨y, hy, e⟩
      rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h | h
      · exact ((hb x hx).1 ⟨y, mem_ball_zero_iff.2 h, e⟩).ne hx2
      · exact disjoint_left.1 (hsq i w hw) hxw ⟨y, mem_sphere_zero_iff_norm.2 h, e⟩
    have hp : Continuous fun t : ℝ => β (x.1, x.2.1, t) := by fun_prop
    obtain ⟨t, ht1, ht2⟩ := (((hp.tendsto' (1 / 2) (β x) (by rw [← hx2])).mono_left
      nhdsWithin_le_nhds).eventually (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
        1).image hc).isClosed.isOpen_compl.mem_nhds hxb) |>.and
      (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine ht1 (image_mono ball_subset_closedBall ((hb (x.1, x.2.1, t) ?_).2 ht2.2))
    exact ⟨⟨hx.1.1, hx.1.2.1, ht2.1.le⟩, hx.2.1, hx.2.2.1,
      show t ≤ 1 by linarith [ht2.2]⟩
  obtain ⟨ε, hε, hεh⟩ := Metric.mem_nhds_iff.1 (hh.isOpen_compl.mem_nhds hhalf)
  -- the top of the cube is lowered
  obtain ⟨b, hb2, hb1, hbε⟩ : ∃ b : ℝ, 1 / 2 < b ∧ b < 1 ∧ b < 1 / 2 + ε :=
    ⟨1 / 2 + min (ε / 2) (1 / 4), by simp [hε], by linarith [min_le_right (ε / 2) (1 / 4 : ℝ)],
      by linarith [min_le_left (ε / 2) (1 / 4 : ℝ)]⟩
  have hb0 : 0 < b := by linarith
  have hm := mapsTo_lowerTop hb0 hb1.le
  refine ⟨β ∘ lowerTop b, 1 / 2 / b, hβ.comp_isPositiveMap (isPositiveMap_lowerTop hb0) hm,
    by positivity, (div_lt_one hb0).2 hb2, fun x hx => ?_, fun i y hy => ?_, fun i x hx h => ?_,
    fun i w hw q x hx hxa e => ?_⟩
  · rw [lt_div_iff₀' hb0]
    exact hb _ (hm hx)
  · obtain ⟨x, hx, rfl⟩ := hKb ⟨mem_iUnion.2 ⟨i, hy.1⟩, image_mono ball_subset_closedBall hy.2⟩
    have hx := interior_subset (openCube_subset_interior_cube hx)
    refine ⟨(x.1, x.2.1, x.2.2 / b), ⟨⟨hx.1.1, hx.1.2.1, div_nonneg hx.1.2.2 hb0.le⟩, hx.2.1,
      hx.2.2.1, (div_le_one hb0).2 (((hb x hx).1 hy.2).trans hb2).le⟩, ?_⟩
    simp [lowerTop, heightMap, mul_div_cancel₀, hb0.ne']
  · obtain ⟨h1, h2, h3⟩ := hK _ (hm hx) (mem_iUnion.2 ⟨i, h⟩)
    exact ⟨h1, h2, pos_of_mul_pos_right h3 hb0.le⟩
  · have h1 : 1 / 2 ≤ b * x.2.2 := (div_le_iff₀' hb0).1 hxa
    have h2 : b * x.2.2 ≤ b := mul_le_of_le_one_right hb0.le hx.2.2.2
    refine hεh (a := b * x.2.2) ?_ ⟨lowerTop b x, ⟨hm hx, ?_⟩, rfl⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    · exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨w, hw, q, e⟩⟩

end RibbonSkein
