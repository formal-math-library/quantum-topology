import Canon.Other.Proofs.Lemmas.Analysis.StarShrink
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Charts
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.YGraphClasper
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.Placement
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Map
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# Squeezing the charts of a graph clasper

The regions of nodes, disk-leaves and edges are compact and star-shaped about the origin, and that
of a leaf is a box less a cylinder round the axis left out. So the domain of every chart squeezes
positively into any neighbourhood of its region, the region being fixed.

## Main results

* `Canon.Clasper.Constituent.exists_squeeze`, `Canon.Clasper.exists_squeeze_edge`
-/

noncomputable section

open Set Topology Module Filter
open scoped Manifold ContDiff

namespace Canon.Clasper

open UnknotTube (V)

/-- A smooth map, injective on an open set, whose derivatives there have positive determinant is a
positive embedding of that set. -/
theorem isPositiveEmbeddingOn_of_det_pos {U : Set V} {g : V → V} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hinj : InjOn g U)
    (hd : ∀ p ∈ U, ∃ L : V →L[ℝ] V, HasFDerivAt g L p ∧ 0 < LinearMap.det L.toLinearMap) :
    IsPositiveEmbeddingOn (standardOrientation 3) U g := by
  have hl : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g p := fun p hp =>
    isLocalDiffeomorphAt_of_injOn hU hg.contMDiffOn hinj (fun q hq => by
      obtain ⟨L, hL, hdet⟩ := hd q hq
      rw [mfderiv_eq_fderiv, hL.fderiv]
      exact (LinearMap.equivOfDetNeZero _ hdet.ne').bijective) hp
  refine ⟨.of_continuous_injective_isOpenMap (hg.continuousOn.domRestrict)
    (fun p q h => Subtype.ext (hinj p.2 q.2 h)) ?_, hg.contMDiffOn,
    finrank_euclideanSpace_fin, fun p hp => ?_⟩
  · intro S hS
    obtain ⟨S', hS', rfl⟩ := isOpen_induced_iff.1 hS
    rw [show U.domRestrict g '' (Subtype.val ⁻¹' S') = g '' (U ∩ S') by
      ext x; simp [domRestrict]; grind]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    have := (map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 3) (J := 𝓡 3) hU hg.contMDiffOn hinj hq.1
      (by
        obtain ⟨L, hL, hdet⟩ := hd q hq.1
        rw [mfderiv_eq_fderiv, hL.fderiv]
        exact (LinearMap.equivOfDetNeZero _ hdet.ne').bijective)).1
    exact this ▸ image_mem_map ((hU.inter hS').mem_nhds hq)
  · obtain ⟨L, hL, hdet⟩ := hd p hp
    exact isPositiveFrame_differential_single (preservesOrientationAt_affine hL hdet)

/-- The box round the hairpin is convex. -/
theorem convex_slab : Convex ℝ slab := by
  intro p hp q hq a b ha hb hab
  obtain ⟨h0, h1, h2⟩ := hp
  obtain ⟨g0, g1, g2⟩ := hq
  exact ⟨convex_Icc (-3 : ℝ) 6 h0 g0 ha hb hab, convex_Icc (-2 : ℝ) 2 h1 g1 ha hb hab,
    convex_Icc (-2 : ℝ) 2 h2 g2 ha hb hab⟩

/-- The origin lies in the box. -/
theorem zero_mem_slab : (0 : V) ∈ slab := by simp [slab]

/-- A union of linear images of the box is star-shaped about the origin. -/
theorem starConvex_iUnion_image {ι : Type*} (L : ι → V →L[ℝ] V) :
    StarConvex ℝ 0 (⋃ i, L i '' slab) :=
  starConvex_iUnion fun i => by
    simpa using (convex_slab.starConvex zero_mem_slab).linear_image (L i).toLinearMap

/-- The box is compact. -/
theorem isCompact_slab : IsCompact slab := by
  have : slab = (fun p : V => fun i => p i) ⁻¹'
      (Icc ![(-3 : ℝ), -2, -2] ![6, 2, 2]) := by
    ext p; simp [slab, Pi.le_def, Fin.forall_fin_succ]; tauto
  rw [this]
  exact (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).isCompact_preimage.2 isCompact_Icc

/-- The region of an edge is compact, star-shaped about the origin and contains it. -/
theorem edgeRegion_props :
    IsCompact edgeRegion ∧ StarConvex ℝ 0 edgeRegion ∧ (0 : V) ∈ edgeRegion := by
  choose L hL _ using exists_edgeTurn_linear
  have e : edgeRegion = ⋃ b, L b '' slab := by simp [edgeRegion, hL]
  rw [e]
  exact ⟨isCompact_iUnion fun b => isCompact_slab.image (L b).continuous,
    starConvex_iUnion_image L, mem_iUnion.2 ⟨false, 0, zero_mem_slab, map_zero _⟩⟩

/-- The region of a node or disk-leaf is compact, star-shaped about the origin and contains it. -/
theorem Constituent.region_props {k : Constituent} (hk : k ≠ .leaf) :
    IsCompact k.region ∧ StarConvex ℝ 0 k.region ∧ (0 : V) ∈ k.region := by
  cases k with
  | leaf => exact absurd rfl hk
  | diskLeaf => exact ⟨isCompact_slab, convex_slab.starConvex zero_mem_slab, zero_mem_slab⟩
  | node =>
    choose L hL _ using exists_nodeTurn_linear
    have e : Constituent.node.region = ⋃ j, L j '' slab := by simp [Constituent.region, hL]
    rw [e]
    exact ⟨isCompact_iUnion fun b => isCompact_slab.image (L b).continuous,
      starConvex_iUnion_image L, mem_iUnion.2 ⟨0, 0, zero_mem_slab, map_zero _⟩⟩

section leaf

open ClaspModel (clamp clamp_props contDiff_clamp exists_hasDerivAt_clamp injective_clamp
  pushBack pushBack_props contDiff_pushBack)

/-- The squeeze of the coordinates into the box enlarged by `δ`. -/
def boxSqueeze (δ : ℝ) (p : V) : V :=
  !₂[clamp (9 / 2) (9 / 2 + δ) (p 0 - 3 / 2) + 3 / 2, clamp 2 (2 + δ) (p 1), clamp 2 (2 + δ) (p 2)]

/-- The squared distance from the axis after pushing it above `1 / 4 - δ`. -/
def radiusPush (δ u : ℝ) : ℝ := u + δ * pushBack ((1 / 4 - u) / δ)

/-- The push away from the axis. -/
def axisPush (δ : ℝ) (p : V) : V :=
  !₂[√(radiusPush δ (p 0 ^ 2 + p 1 ^ 2) / (p 0 ^ 2 + p 1 ^ 2)) * p 0,
    √(radiusPush δ (p 0 ^ 2 + p 1 ^ 2) / (p 0 ^ 2 + p 1 ^ 2)) * p 1, p 2]

variable {δ : ℝ} (hδ : 0 < δ)
include hδ

theorem radiusPush_props (u : ℝ) :
    (1 / 4 ≤ u → radiusPush δ u = u) ∧ u ≤ radiusPush δ u ∧ 1 / 4 - δ < radiusPush δ u := by
  have h0 : 0 ≤ pushBack ((1 / 4 - u) / δ) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
      (ClaspModel.pushBack_den_pos _).le
  refine ⟨fun h => ?_, le_add_of_nonneg_right (mul_nonneg hδ.le h0), ?_⟩
  · rw [radiusPush, ((pushBack_props ((1 / 4 - u) / δ)).1
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)).1]
    ring
  · have h := mul_lt_mul_of_pos_left (pushBack_props ((1 / 4 - u) / δ)).2.2 hδ
    rw [mul_sub, mul_div_cancel₀ _ hδ.ne', mul_one] at h
    unfold radiusPush
    linarith

theorem exists_hasDerivAt_radiusPush (u : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (radiusPush δ) d u := by
  refine ⟨1 - deriv pushBack ((1 / 4 - u) / δ), sub_pos.2 (pushBack_props _).2.1, ?_⟩
  refine ((hasDerivAt_id u).add ((((contDiff_pushBack.differentiable (by simp)) _).hasDerivAt.comp u
    (((hasDerivAt_id u).const_sub (1 / 4)).div_const δ)).const_mul δ)).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

theorem strictMono_radiusPush : StrictMono (radiusPush δ) :=
  strictMono_of_deriv_pos fun u => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_radiusPush hδ u
    rwa [h.deriv]

/-- The squeeze into the enlarged box is a positive embedding that keeps the axis. -/
theorem boxSqueeze_props :
    (∀ {U : Set V}, IsOpen U → IsPositiveEmbeddingOn (standardOrientation 3) U (boxSqueeze δ)) ∧
      (∀ p, (p ∈ slab → boxSqueeze δ p = p) ∧
        (boxSqueeze δ p 0 ∈ Icc (-3 - δ) (6 + δ) ∧ boxSqueeze δ p 1 ∈ Icc (-2 - δ) (2 + δ) ∧
          boxSqueeze δ p 2 ∈ Icc (-2 - δ) (2 + δ))) ∧
      MapsTo (boxSqueeze δ) Constituent.leaf.domain Constituent.leaf.domain := by
  have hb : (0 : ℝ) ≤ 9 / 2 := by norm_num
  have hB : (9 / 2 : ℝ) < 9 / 2 + δ := by linarith
  have hb' : (0 : ℝ) ≤ 2 := by norm_num
  have hB' : (2 : ℝ) < 2 + δ := by linarith
  refine ⟨fun {U} hU => isPositiveEmbeddingOn_of_det_pos hU ?_ ?_
    (fun p _ => ?_), fun p => ⟨fun hp => ?_, ?_⟩, fun p hp => ?_⟩
  · refine ContDiff.contDiffOn ((contDiff_euclidean).2 fun i => ?_)
    fin_cases i <;> simp only [boxSqueeze] <;>
      first
        | exact ((contDiff_clamp).comp ((UnknotTube.contDiff_coord 0).sub contDiff_const)).add
            contDiff_const
        | exact contDiff_clamp.comp (UnknotTube.contDiff_coord _)
  · intro p _ q _ h
    have h0 := congrArg (fun r : V => r 0) h
    have h1 := congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    simp [boxSqueeze] at h0 h1 h2
    have e0 := injective_clamp hb hB h0
    ext i
    fin_cases i
    · show p 0 = q 0
      linarith
    · exact injective_clamp hb' hB' h1
    · exact injective_clamp hb' hB' h2
  · obtain ⟨a, ha, ha'⟩ := exists_hasDerivAt_clamp hb hB (p 0 - 3 / 2)
    obtain ⟨b, hbp, hb''⟩ := exists_hasDerivAt_clamp hb' hB' (p 1)
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_clamp hb' hB' (p 2)
    let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
      { toFun := fun v => !₂[a * v 0, b * v 1, c * v 2]
        map_add' := fun v w => by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
    refine ⟨L, ?_, ?_⟩
    · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      intro i
      rw [hasFDerivWithinAt_univ]
      fin_cases i
      · refine ((ha'.comp_hasFDerivAt p ((UnknotTube.coord 0).hasFDerivAt.sub_const _)).add_const
          _).congr_fderiv ?_
        ext v; simp [L]
      · refine (hb''.comp_hasFDerivAt p (UnknotTube.coord 1).hasFDerivAt).congr_fderiv ?_
        ext v; simp [L]
      · refine (hc'.comp_hasFDerivAt p (UnknotTube.coord 2).hasFDerivAt).congr_fderiv ?_
        ext v; simp [L]
    · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [L, LinearMap.toMatrix_apply]
      exact mul_pos (mul_pos ha hbp) hc
  · obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := hp
    ext i
    fin_cases i <;> simp [boxSqueeze]
    · rw [(clamp_props hb hB _).1 (abs_le.2 ⟨by linarith, by linarith⟩)]; ring
    · exact (clamp_props hb' hB' _).1 (abs_le.2 ⟨by linarith, by linarith⟩)
    · exact (clamp_props hb' hB' _).1 (abs_le.2 ⟨by linarith, by linarith⟩)
  · have h0 := abs_lt.1 (clamp_props hb hB (p 0 - 3 / 2)).2
    have h1 := abs_lt.1 (clamp_props hb' hB' (p 1)).2
    have h2 := abs_lt.1 (clamp_props hb' hB' (p 2)).2
    refine ⟨?_, ?_, ?_⟩ <;> simp [boxSqueeze, mem_Icc] <;> constructor <;> linarith
  · have z : clamp (9 / 2) (9 / 2 + δ) (-3 / 2) = -3 / 2 :=
      (clamp_props hb hB _).1 (by norm_num [abs_le])
    have z' : clamp 2 (2 + δ) 0 = 0 := (clamp_props hb' hB' _).1 (by norm_num)
    refine Or.imp (fun h e => h ?_) (fun h e => h ?_) hp
    · have := injective_clamp hb hB ((show clamp (9 / 2) (9 / 2 + δ) (p 0 - 3 / 2) = -3 / 2 by
        simp [boxSqueeze] at e; linarith).trans z.symm)
      linarith
    · exact injective_clamp hb' hB' ((show clamp 2 (2 + δ) (p 1) = 0 by
        simpa [boxSqueeze] using e).trans z'.symm)

/-- The push away from the axis is a positive embedding of the complement of the axis. -/
theorem axisPush_props :
    IsPositiveEmbeddingOn (standardOrientation 3) Constituent.leaf.domain (axisPush δ) ∧
      (∀ p, 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2 → axisPush δ p = p) ∧
      ∀ p ∈ Constituent.leaf.domain,
        axisPush δ p 0 ^ 2 + axisPush δ p 1 ^ 2 = radiusPush δ (p 0 ^ 2 + p 1 ^ 2) := by
  have hu : ∀ p ∈ Constituent.leaf.domain, 0 < p 0 ^ 2 + p 1 ^ 2 := fun p hp => by
    rcases hp with h | h <;> positivity
  have hh : ∀ u, 0 < u → 0 < radiusPush δ u / u := fun u h =>
    div_pos (h.trans_le (radiusPush_props hδ u).2.1) h
  have hsq : ∀ p ∈ Constituent.leaf.domain,
      axisPush δ p 0 ^ 2 + axisPush δ p 1 ^ 2 = radiusPush δ (p 0 ^ 2 + p 1 ^ 2) := fun p hp => by
    have h := hu p hp
    simp only [axisPush, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hh _ h).le, ← mul_add, div_mul_cancel₀ _ h.ne']
  refine ⟨isPositiveEmbeddingOn_of_det_pos (Constituent.isOpen_chartDomain _) ?_ ?_
    (fun p hp => ?_), fun p hp => ?_, hsq⟩
  · have hs : ContDiffOn ℝ ∞ (fun p : V =>
        √(radiusPush δ (p 0 ^ 2 + p 1 ^ 2) / (p 0 ^ 2 + p 1 ^ 2))) Constituent.leaf.domain := by
      intro p hp
      have c : ContDiff ℝ ∞ fun p : V => p 0 ^ 2 + p 1 ^ 2 :=
        ((UnknotTube.contDiff_coord 0).pow 2).add ((UnknotTube.contDiff_coord 1).pow 2)
      have r : ContDiff ℝ ∞ (radiusPush δ) := contDiff_id.add (contDiff_const.mul
        (contDiff_pushBack.comp ((contDiff_const.sub contDiff_id).div_const δ)))
      exact (((r.comp c).contDiffAt.div c.contDiffAt (hu p hp).ne').sqrt
        (hh _ (hu p hp)).ne').contDiffWithinAt
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    · exact (hs.mul (UnknotTube.contDiff_coord 0).contDiffOn).congr fun _ _ => by simp [axisPush]
    · exact (hs.mul (UnknotTube.contDiff_coord 1).contDiffOn).congr fun _ _ => by simp [axisPush]
    · exact (UnknotTube.contDiff_coord 2).contDiffOn.congr fun _ _ => by simp [axisPush]
  · intro p hp q hq h
    have hr := (strictMono_radiusPush hδ).injective ((hsq p hp).symm.trans (h ▸ hsq q hq))
    have h0 := congrArg (fun r : V => r 0) h
    have h1 := congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    simp only [axisPush, hr, PiLp.toLp_apply] at h0 h1 h2
    have hne := (Real.sqrt_pos.2 (hh _ (hu q hq))).ne'
    ext i
    fin_cases i
    · simpa using mul_left_cancel₀ hne (by simpa using h0)
    · simpa using mul_left_cancel₀ hne (by simpa using h1)
    · simpa using h2
  · set u := p 0 ^ 2 + p 1 ^ 2 with hudef
    have h := hu p hp
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_radiusPush hδ u
    set l := √(radiusPush δ u / u) with hl
    have hlpos : 0 < l := Real.sqrt_pos.2 (hh _ h)
    set l' := (d * u - radiusPush δ u * 1) / u ^ 2 / (2 * l) with hl'
    have hls : HasDerivAt (fun u => √(radiusPush δ u / u)) l' u :=
      (hd'.div (hasDerivAt_id u) h.ne').sqrt (hh _ h).ne'
    let D : V →L[ℝ] ℝ := (2 * p 0) • UnknotTube.coord 0 + (2 * p 1) • UnknotTube.coord 1
    have hD : HasFDerivAt (fun p : V => p 0 ^ 2 + p 1 ^ 2) D p :=
      (((UnknotTube.coord 0).hasFDerivAt.pow 2).add
        ((UnknotTube.coord 1).hasFDerivAt.pow 2)).congr_fderiv (by ext v; simp [D])
    let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
      { toFun := fun v => !₂[l * v 0 + l' * D v * p 0, l * v 1 + l' * D v * p 1, v 2]
        map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
    refine ⟨L, ?_, ?_⟩
    · have hs := hls.comp_hasFDerivAt p hD
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      intro i
      rw [hasFDerivWithinAt_univ]
      fin_cases i
      · exact (hs.mul (UnknotTube.coord 0).hasFDerivAt).congr_fderiv
          (by ext v; simp [L]; ring)
      · exact (hs.mul (UnknotTube.coord 1).hasFDerivAt).congr_fderiv
          (by ext v; simp [L]; ring)
      · exact (UnknotTube.coord 2).hasFDerivAt.congr_fderiv (by ext v; simp [L])
    · have key : LinearMap.det L.toLinearMap = l ^ 2 + 2 * l * l' * u := by
        rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
          Matrix.det_fin_three, hudef]
        simp [L, D, LinearMap.toMatrix_apply]
        ring
      have hl2 : l ^ 2 = radiusPush δ u / u := Real.sq_sqrt (hh _ h).le
      have : 2 * l * l' * u = d - radiusPush δ u / u := by
        have hu0 : u ≠ 0 := h.ne'
        rw [hl']; field_simp
      rw [key, hl2, this]
      linarith
  · have hr := (radiusPush_props hδ _).1 hp
    have h : (0 : ℝ) < p 0 ^ 2 + p 1 ^ 2 := by linarith
    ext i
    fin_cases i <;> simp [axisPush, hr, div_self h.ne']

omit hδ in
/-- The region of a leaf enlarged by `δ`. -/
def leafBox (δ : ℝ) : Set V :=
  {p | p 0 ∈ Icc (-3 - δ) (6 + δ) ∧ p 1 ∈ Icc (-2 - δ) (2 + δ) ∧ p 2 ∈ Icc (-2 - δ) (2 + δ) ∧
    1 / 4 - δ ≤ p 0 ^ 2 + p 1 ^ 2}

omit hδ in
/-- An enlargement by a compressed amount is compact. -/
theorem isCompact_leafBox (hδ : δ ≤ 1) : IsCompact (leafBox δ) := by
  have hclosed : IsClosed (leafBox δ) :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)).inter
        ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2)).inter
          (isClosed_le continuous_const
            (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)))))
  refine (isCompact_closedBall (0 : V) 20).of_isClosed_subset hclosed fun p hp => ?_
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, -⟩ := hp
  have h0 : p 0 ^ 2 ≤ 49 := by
    have := sq_le_sq.2 (show |p 0| ≤ |(7 : ℝ)| by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 7)]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  have h1 : p 1 ^ 2 ≤ 49 := by
    have := sq_le_sq.2 (show |p 1| ≤ |(7 : ℝ)| by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 7)]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  have h2 : p 2 ^ 2 ≤ 49 := by
    have := sq_le_sq.2 (show |p 2| ≤ |(7 : ℝ)| by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 7)]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  simp [Fin.sum_univ_three]
  linarith

omit hδ in
/-- Small enlargements of the region of a leaf lie in any given neighbourhood. -/
theorem exists_leafBox_subset {W : Set V} (hW : IsOpen W)
    (hsub : Constituent.leaf.region ⊆ W) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 8 ∧ leafBox e ⊆ W := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 8)
  have hε : ∀ n, 0 < ε n ∧ ε n ≤ 1 / 8 := fun n =>
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by simp)⟩
  have hanti : Antitone fun n => leafBox (ε n) := fun m n hmn p hp => by
    have : ε n ≤ ε m := one_div_le_one_div_of_le (by positivity) (by simpa using hmn)
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, d⟩ := hp
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      by linarith⟩
  have hlim : ∀ {x y : ℝ}, (∀ n, x ≤ y + ε n) → x ≤ y := fun {x y} h =>
    le_of_forall_pos_le_add fun r hr => by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      have : ε n ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by simp)
      linarith [h n]
  have hinter : ⋂ n, leafBox (ε n) ⊆ W := fun p hp => hsub (by
    have h := fun n => mem_iInter.1 hp n
    exact ⟨⟨⟨hlim fun n => by linarith [(h n).1.1], hlim fun n => (h n).1.2⟩,
      ⟨hlim fun n => by linarith [(h n).2.1.1], hlim fun n => (h n).2.1.2⟩,
      hlim fun n => by linarith [(h n).2.2.1.1], hlim fun n => (h n).2.2.1.2⟩,
      hlim fun n => by linarith [(h n).2.2.2]⟩)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (directed_of_isDirected_le hanti)
    (fun n => isCompact_leafBox ((hε n).2.trans (by norm_num)))
    (fun n => (isCompact_leafBox ((hε n).2.trans (by norm_num))).isClosed)
    fun p hp => hW.mem_nhds (hinter hp)
  exact ⟨ε n, (hε n).1, (hε n).2, hn⟩

/-- The two squeezes together take the complement of the axis into the enlarged region. -/
theorem axisPush_boxSqueeze_mem (hδ' : δ ≤ 1 / 8) {p : V} (hp : p ∈ Constituent.leaf.domain) :
    axisPush δ (boxSqueeze δ p) ∈ leafBox δ := by
  obtain ⟨-, hBp, hBm⟩ := boxSqueeze_props hδ
  obtain ⟨-, hAfix, hAsq⟩ := axisPush_props hδ
  obtain ⟨-, ⟨a, a'⟩, ⟨b, b'⟩, c⟩ := hBp p
  set q := boxSqueeze δ p
  have hsq := hAsq q (hBm hp)
  obtain ⟨-, -, hgt⟩ := radiusPush_props hδ (q 0 ^ 2 + q 1 ^ 2)
  have h2 : axisPush δ q 2 = q 2 := by simp [axisPush]
  by_cases hr : 1 / 4 ≤ q 0 ^ 2 + q 1 ^ 2
  · rw [hAfix q hr]
    exact ⟨⟨a, a'⟩, ⟨b, b'⟩, c, by linarith⟩
  have hle : radiusPush δ (q 0 ^ 2 + q 1 ^ 2) ≤ 1 / 4 :=
    ((strictMono_radiusPush hδ).monotone (le_of_not_ge hr)).trans_eq
      ((radiusPush_props hδ _).1 le_rfl)
  have h0 : |axisPush δ q 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).1
    (by linarith [sq_nonneg (axisPush δ q 1)])
  have h1 : |axisPush δ q 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1
    (by linarith [sq_nonneg (axisPush δ q 0)])
  rw [abs_le] at h0 h1
  refine ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    by rw [h2]; exact c, by rw [hsq]; exact hgt.le⟩

omit hδ in
/-- The complement of the axis squeezes positively into every neighbourhood of the region of a
leaf. -/
theorem exists_squeeze_leaf {W : Set V} (hW : IsOpen W) (hsub : Constituent.leaf.region ⊆ W) :
    ∃ φ : V → V, IsPositiveEmbeddingOn (standardOrientation 3) Constituent.leaf.domain φ ∧
      (∀ p ∈ Constituent.leaf.domain, φ p ∈ W) ∧ ∀ p ∈ Constituent.leaf.region, φ p = p := by
  obtain ⟨e, he, he', hn⟩ := exists_leafBox_subset hW hsub
  obtain ⟨hB, hBp, hBm⟩ := boxSqueeze_props he
  obtain ⟨hA, hAfix, -⟩ := axisPush_props he
  have ho : IsOpen Constituent.leaf.domain := Constituent.isOpen_chartDomain _
  exact ⟨axisPush e ∘ boxSqueeze e, (hB ho).comp_on ho ho hBm hA,
    fun p hp => hn (axisPush_boxSqueeze_mem he he' hp),
    fun p hp => by rw [Function.comp_apply, (hBp p).1 hp.1, hAfix p hp.2]⟩

end leaf

/-- The domain of a constituent's chart squeezes positively into every neighbourhood of its
region. -/
theorem Constituent.exists_squeeze (k : Constituent) {W : Set V} (hW : IsOpen W)
    (hsub : k.region ⊆ W) :
    ∃ φ : V → V, IsPositiveEmbeddingOn (standardOrientation 3) k.domain φ ∧
      (∀ p ∈ k.domain, φ p ∈ W) ∧ ∀ p ∈ k.region, φ p = p := by
  by_cases hk : k = .leaf
  · subst hk
    exact exists_squeeze_leaf hW hsub
  · obtain ⟨hc, hs, h0⟩ := k.region_props hk
    obtain ⟨φ, hφ, hi, hm, hfix, hd⟩ := exists_starShrink hc hs h0 hW hsub
    exact ⟨φ, isPositiveEmbeddingOn_of_det_pos k.isOpen_chartDomain hφ.contDiffOn hi.injOn
      (fun p _ => hd p), fun p _ => hm p, hfix⟩

/-- Space squeezes positively into every neighbourhood of the region of an edge. -/
theorem exists_squeeze_edge {W : Set V} (hW : IsOpen W) (hsub : edgeRegion ⊆ W) :
    ∃ φ : V → V, IsPositiveEmbeddingOn (standardOrientation 3) univ φ ∧
      (∀ p, φ p ∈ W) ∧ ∀ p ∈ edgeRegion, φ p = p := by
  obtain ⟨hc, hs, h0⟩ := edgeRegion_props
  obtain ⟨φ, hφ, hi, hm, hfix, hd⟩ := exists_starShrink hc hs h0 hW hsub
  exact ⟨φ, isPositiveEmbeddingOn_of_det_pos isOpen_univ hφ.contDiffOn hi.injOn
    (fun p _ => hd p), hm, hfix⟩

end Canon.Clasper
