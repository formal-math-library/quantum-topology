/-
The order of the corners at a marked point, in a chart of the surface.
-/
import Canon.Lemmas.Analysis.HalfPolar
import Canon.Lemmas.Manifold.Orientation.OpensAgree
import Canon.Lemmas.Skein.EdgeClass.Coord
import Canon.Lemmas.Surface.CornerChain
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangles
import Canon.Lemmas.Surface.IdealRealization.SideVertex
import Canon.Lemmas.Surface.IdealTriangulationBoundary

/-!
# Corners at a marked point follow each other counterclockwise

Let `ψ` be an oriented half-disc chart at a marked point at which some corners of a smooth,
positively oriented triangulation end.  A corner that follows another in the sense of
`Surface.CornerGlued` lies above every graph over the radii inside that other corner: the angle
increases along a chain of glued corners.

## Main results

* `Surface.IdealTriangulation.exists_lastCorner`: a chain of corners at a boundary vertex can be
  continued to a corner with a boundary side;
* `Surface.IdealTriangulation.exists_coord_pos_of_lastCorner`: that side leaves the marked point
  in the positive direction of the boundary line;
* `Surface.IdealTriangulation.exists_slope_gt_of_forall_ne`: the corners that follow lie above a
  graph which they do not meet;
* `Surface.IdealTriangulation.exists_slope_gt_of_transGen`: the corner that follows lies above.
-/

open Set Filter Topology Relation Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface.IdealTriangulation

open Skein Skein.HalfPlaneBand

variable {F E : Type*}

/-- A chain of corners at a boundary vertex can be continued to a last corner, whose side towards
the vertex is a boundary edge. -/
theorem exists_lastCorner {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)
    {c : F × Fin 3} (hc : T.IsBoundaryVertex (T.vertex c.1 c.2)) :
    ∃ L, ReflTransGen (fun p q => CornerGlued T.side q p) c L ∧
      T.IsBoundaryEdge (T.side L.1 (L.2 + 2)) := by
  classical
  have := T.finite_faces
  set r : F × Fin 3 → F × Fin 3 → Prop := fun p q => CornerGlued T.side q p
  obtain ⟨L, hcL, hmin⟩ := exists_min_image {e | ReflTransGen r c e}
    (fun e => {x | TransGen r e x}.ncard) (toFinite _) ⟨c, ReflTransGen.refl⟩
  refine ⟨L, hcL, (L.1, L.2 + 2), rfl, fun q hq => ?_⟩
  by_contra hne
  have hr : r L q := ⟨fun h => hne h, hq⟩
  have hcyc : ¬TransGen r q q := by
    refine not_transGen_cornerGlued_self T (p := q) ?_
    have e : T.vertex q.1 q.2 = T.vertex c.1 c.2 := by
      rcases reflTransGen_iff_eq_or_transGen.1 (hcL.tail hr) with rfl | h
      · rfl
      · by_cases hqc : c = q
        · rw [hqc]
        · exact ((T.vertex_eq_iff_transGen hqc).2 (Or.inl h)).symm
    rwa [e]
  have hlt : {x | TransGen r q x}.ncard < {x | TransGen r L x}.ncard :=
    Set.ncard_lt_ncard ⟨fun x hx => TransGen.head hr hx,
      fun h => hcyc (h (TransGen.single hr))⟩ (toFinite _)
  exact absurd (hmin q (hcL.tail hr)) (not_le.2 hlt)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S} {T : IdealTriangulation U F E}
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) U}
  {ψ : EuclideanHalfSpace 2 → S} {z : S → EuclideanSpace ℝ (Fin 2)} {p : S}

/-- An orientation which agrees with that of the surface on a face does so on every face that a
chain of corners reaches from it. -/
theorem preservesAt_of_reflTransGen {c e : F × Fin 3}
    (hc : ∀ q ∈ T.faceSet c.1, o'.PreservesAt o Subtype.val q)
    (h : ReflTransGen (fun p q => CornerGlued T.side q p) c e) :
    ∀ q ∈ T.faceSet e.1, o'.PreservesAt o Subtype.val q := by
  induction h with
  | refl => exact hc
  | @tail a b _ hab ih =>
    have : PreconnectedSpace idealTriangle :=
      Subtype.preconnectedSpace convex_idealTriangle.isPreconnected
    have hpre : IsPreconnected (T.faceSet b.1) := isPreconnected_range (T.continuous_faceMap b.1)
    rcases Manifold.Orientation.preservesAt_or_preservesAt_neg_of_isPreconnected o' o hpre
      with h | h
    · exact h
    · have hx := isSidePoint_faceMap_sideAt T b.1 b.2 (t := 1 / 2) (by norm_num) (by norm_num)
      obtain ⟨y, -, -, hys⟩ := hx.opposite (f' := a.1) (l := a.2 + 2) hab.1 hab.2
      have h1 := (Manifold.Orientation.preservesAt_subtype_val_iff o' o _).1 (ih _ ⟨y, hys⟩)
      have h2 := (Manifold.Orientation.preservesAt_neg_subtype_val_iff o' o _).1
        (h (T.faceMap b.1 ⟨_, _⟩)
          ⟨⟨sideAt b.2 (1 / 2), sideAt_mem b.2 (by norm_num) (by norm_num)⟩, rfl⟩)
      exact absurd (h1.symm.trans h2) (Module.Ray.ne_neg_self _)

section Plane

/-- The plane point on the side `j` at the parameter `t`. -/
private def sidePlane (j : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  triangleToPlane (sideAt j t)

/-- The direction along the side `j`. -/
private def sideDir (j : Fin 3) : EuclideanSpace ℝ (Fin 2) := sidePlane j 1 - sidePlane j 0

/-- The direction into the triangle from the side `j`. -/
private def inDir (j : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  triangleToPlane (sideAt (j + 1) 1) - sidePlane j 0

private lemma sidePlane_eq (j : Fin 3) (t : ℝ) :
    sidePlane j t = sidePlane j 0 + t • sideDir j := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [sidePlane, sideDir, sideAt, triangleToPlane] <;> ring

private lemma planeToTriangle_add_inDir (j : Fin 3) (t s : ℝ) :
    planeToTriangle (sidePlane j t + s • inDir j) =
      fun i => if i = j + 2 then s else if i = j + 1 then t else 1 - t - s := by
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [sidePlane, inDir, sideAt, triangleToPlane, planeToTriangle] <;> ring

private lemma det_sideDir_inDir (j : Fin 3) :
    sideDir j 0 * inDir j 1 - inDir j 0 * sideDir j 1 = 1 := by
  fin_cases j <;> simp [sideDir, inDir, sidePlane, sideAt, triangleToPlane]

private lemma mem_planeTriangle {j : Fin 3} {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hts : t + s < 1) :
    sidePlane j t + s • inDir j ∈ planeToTriangle ⁻¹' idealTriangle := by
  show planeToTriangle _ ∈ idealTriangle
  rw [planeToTriangle_add_inDir, mem_idealTriangle_iff]
  fin_cases j <;> simp [Fin.forall_fin_succ] <;>
    (repeat' constructor) <;> linarith

private lemma det_map (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 2)) :
    L u 0 * L w 1 - L w 0 * L u 1 =
      (L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
        L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1) *
          (u 0 * w 1 - w 0 * u 1) := by
  have e : ∀ v : EuclideanSpace ℝ (Fin 2), v =
      v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun v => by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [e u, e w]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end Plane

variable (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 = p)
  (hW : IsOpen (ψ '' {x | ∀ k, |x.val k| < 2}))
  (hz : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ z (ψ '' {x | ∀ k, |x.val k| < 2}))
  (hzψ : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) → z (ψ x) = x.val)
  (hzW : ∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 0 ≤ z y 0 ∧ ψ (pt (z y 0) (z y 1)) = y ∧
    (y ∈ (𝓡∂ 2).boundary S ↔ z y 0 = 0))

include h0 hzψ in
/-- The marked point has the coordinates zero. -/
theorem coord_center : p ∈ ψ '' {x | ∀ k, |x.val k| < 2} ∧ z p = 0 := by
  have h : ∀ k, |(0 : EuclideanHalfSpace 2).val k| < 2 := fun k => by
    show |(0 : ℝ)| < 2
    norm_num
  exact ⟨⟨0, h, h0⟩, h0 ▸ hzψ 0 h⟩

include hψ h0 hW hz hzψ hzW in
/-- **The last boundary side leaves the marked point upwards.** -/
theorem exists_coord_pos_of_lastCorner {L : F × Fin 3}
    (hL : T.IsBoundaryEdge (T.side L.1 (L.2 + 2))) (hp : p ∉ U)
    (hlim : Tendsto (fun x : idealTriangle => (T.faceMap L.1 x : S))
      (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) L.2) (𝓝 1)) (𝓝 p))
    (hs : T.IsSmooth (𝓡∂ 2) o') (hpos : ∀ q ∈ T.faceSet L.1, o'.PreservesAt o Subtype.val q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : idealTriangle, 1 - ε < (x : Fin 3 → ℝ) L.2 ∧ (x : Fin 3 → ℝ) (L.2 + 1) = 0 ∧
      z (T.faceMap L.1 x : S) 0 = 0 ∧ 0 < z (T.faceMap L.1 x : S) 1 := by
  set W := ψ '' {x | ∀ k, |x.val k| < 2}
  set D := planeToTriangle ⁻¹' idealTriangle with hD
  obtain ⟨f, m⟩ := L
  set j := m + 2 with hj
  have hjm : j + 1 = m := (by decide : ∀ i : Fin 3, i + 2 + 1 = i) m
  obtain ⟨_, hg⟩ := hs
  obtain ⟨g, hge, hgs, hgb⟩ := hg f
  obtain ⟨hpW, hzp⟩ := coord_center (p := p) h0 hzψ
  obtain ⟨η, hη, hηW⟩ : ∃ η > 0, ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) m →
      (T.faceMap f x : S) ∈ W :=
    ((hasBasis_comap_apply_idealTriangle m).tendsto_left_iff.1 hlim) W (hW.mem_nhds hpW)
  set t₀ : ℝ := max (1 / 2) (max (1 - η) (1 - ε)) with ht₀
  have ht₀1 : t₀ < 1 := max_lt (by norm_num) (max_lt (by linarith) (by linarith))
  have ht₀η : 1 - η ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have ht₀ε : 1 - ε ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hmem : ∀ t ∈ Ioo t₀ 1, sidePlane j t ∈ D := fun t ht => by
    have h := mem_planeTriangle (j := j) (t := t) (s := 0)
      ((show (0 : ℝ) < 1 / 2 by norm_num).trans ((le_max_left _ _).trans_lt ht.1)) le_rfl
      (by linarith [ht.2])
    rwa [zero_smul, add_zero] at h
  have hpq : ∀ t, planeToTriangle (sidePlane j t) = sideAt j t := fun t => by
    have := planeToTriangle_add_inDir j t 0
    rw [zero_smul, add_zero] at this
    rw [this]
    funext i
    simp only [sideAt]
    split_ifs <;> ring
  set Y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => z (g (sidePlane j t) : S) with hY
  have hside : ∀ t ∈ Ioo t₀ 1, (g (sidePlane j t) : S) ∈ W ∧ Y t 0 = 0 := by
    intro t ht
    set x : idealTriangle := ⟨planeToTriangle (sidePlane j t), hmem t ht⟩ with hx
    rw [hge _ (hmem t ht)]
    have hxm : (x : Fin 3 → ℝ) m = t := by
      show planeToTriangle (sidePlane j t) m = t
      rw [hpq, ← hjm, sideAt_add_one]
    have hxW := hηW x (by
      rw [hxm]
      linarith [ht.1])
    refine ⟨hxW, ?_⟩
    rw [hY]
    simp only
    rw [hge _ (hmem t ht)]
    refine (hzW _ hxW).2.2.1 ((T.forall_coe_mem_boundary_iff _).2 hL _ ?_)
    refine T.faceMap_mem_edgeSet ?_
    show planeToTriangle (sidePlane j t) (j + 2) = 0
    rw [hpq, sideAt_add_two]
  -- the coordinate along the side decreases
  have hdec : ∀ t ∈ Ioo t₀ 1, ∃ a < 0, HasDerivAt (fun t => Y t 1) a t := by
    intro t ht
    set q := sidePlane j t with hq
    have hqD : q ∈ D := hmem t ht
    have hu : UniqueDiffWithinAt ℝ D q := uniqueDiffOn_planeTriangle q hqD
    have hgS : ContMDiffWithinAt (𝓡 2) (𝓡∂ 2) ∞ (fun y => (g y : S)) D q :=
      contMDiff_subtype_val.contMDiffAt.comp_contMDiffWithinAt q (hgs q hqD)
    have hnhd : ∀ᶠ y in 𝓝[D] q, (g y : S) ∈ W :=
      hgS.continuousWithinAt (hW.mem_nhds (hside t ht).1)
    set Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => z (g y : S) with hZ
    have hzat : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ z (g q : S) :=
      hz.contMDiffAt (hW.mem_nhds (hside t ht).1)
    have hZs : ContDiffWithinAt ℝ ∞ Z D q :=
      contMDiffWithinAt_iff_contDiffWithinAt.1 (hzat.comp_contMDiffWithinAt q hgS)
    set h : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2 :=
      fun y => (𝓡∂ 2).symm (Z y) with hh
    have hval : ∀ᶠ y in 𝓝[D] q, (h y).val = Z y ∧ (g y : S) = ψ (h y) := by
      filter_upwards [hnhd] with y hy
      obtain ⟨h1, h2, -⟩ := hzW _ hy
      have e : h y = pt (Z y 0) (Z y 1) := by
        show (𝓡∂ 2).symm (Z y) = (𝓡∂ 2).symm !₂[Z y 0, Z y 1]
        congr 1
        ext i
        fin_cases i <;> rfl
      refine ⟨?_, by rw [e]; exact h2.symm⟩
      rw [e, pt_val, max_eq_left h1]
      ext i
      fin_cases i <;> rfl
    obtain ⟨hvq, hψq⟩ := hval.self_of_nhdsWithin hqD
    have hhs : ContMDiffWithinAt (𝓡 2) (𝓡∂ 2) ∞ h D q := by
      rw [contMDiffWithinAt_halfSpace_iff]
      exact hZs.congr_of_eventuallyEq (hval.mono fun y hy => hy.1) hvq
    have hb := hgb q hqD
    obtain ⟨b, hb1, hb2⟩ := hb
    have hd : mfderivWithin (𝓡 2) (𝓡∂ 2) (fun y => (g y : S)) D q =
        mfderivWithin (𝓡 2) (𝓡∂ 2) g D q := by
      have h := mfderiv_comp_mfderivWithin q
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp) (x := g q))
        ((hgs q hqD).mdifferentiableWithinAt (by simp))
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
      rw [Manifold.mfderiv_opens_subtype_val] at h
      exact h
    have ho : o'.toFun (g q) = o.toFun (g q : S) :=
      (Manifold.Orientation.preservesAt_subtype_val_iff o' o _).1
        (hpos _ (by rw [hge _ hqD]; exact ⟨_, rfl⟩))
    have hdet := hψ.fderivWithin_coord_det_pos (g := fun y => (g y : S)) (h := h) hu
      (hhs.mdifferentiableWithinAt (by simp)) (hval.mono fun y hy => hy.2) hψq
      ⟨b, fun i => (hb1 i).trans (by rw [hd]; rfl), hb2.trans ho⟩
    set L := fderivWithin ℝ (fun y => (h y).val) D q with hL
    have hLZ : L = fderivWithin ℝ Z D q :=
      (Filter.EventuallyEq.fderivWithin_eq (hval.mono fun y hy => hy.1) hvq)
    have hLd : HasFDerivWithinAt Z L D q :=
      hLZ ▸ (hZs.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hdu : HasDerivAt Y (L (sideDir j)) t := by
      have hl : HasDerivWithinAt (sidePlane j) (sideDir j) (Ioo t₀ 1) t := by
        rw [show sidePlane j = fun t => sidePlane j 0 + t • sideDir j from funext (sidePlane_eq j)]
        simpa using
          (((hasDerivAt_id t).smul_const (sideDir j)).const_add (sidePlane j 0)).hasDerivWithinAt
      exact (hLd.comp_hasDerivWithinAt t hl fun s hs => hmem s hs).hasDerivAt
        (Ioo_mem_nhds ht.1 ht.2)
    have hu0 : L (sideDir j) 0 = 0 := by
      have h1 := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp_hasDerivAt t hdu
      exact h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => (hside s hs).2))
    have hw0 : 0 ≤ L (inDir j) 0 := by
      have hmaps : MapsTo (fun s : ℝ => q + s • inDir j) (Ico 0 (1 - t)) D := fun s hs =>
        mem_planeTriangle ((show (0 : ℝ) < 1 / 2 by norm_num).trans
          ((le_max_left _ _).trans_lt ht.1)) hs.1 (by linarith [hs.2])
      have hl : HasDerivWithinAt (fun s : ℝ => q + s • inDir j) (inDir j) (Ico 0 (1 - t)) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (inDir j)).const_add q).hasDerivWithinAt
      have hc := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
        (HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0 hLd hl hmaps (by simp))
      have hne : NeBot (𝓝[Ico 0 (1 - t) \ {0}] (0 : ℝ)) := by
        rw [Ico_sdiff_left, nhdsWithin_Ioo_eq_nhdsGT (by linarith [ht.2])]
        infer_instance
      refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hc) ?_
      have hev : ∀ᶠ s in 𝓝[Ico 0 (1 - t) \ {0}] (0 : ℝ), (g (q + s • inDir j) : S) ∈ W := by
        have h1 : Tendsto (fun s : ℝ => q + s • inDir j) (𝓝[Ico 0 (1 - t) \ {0}] 0) (𝓝[D] q) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((show Continuous fun s : ℝ => q + s • inDir j by fun_prop).tendsto' 0 q (by simp)
              |>.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun s hs => hmaps hs.1)
        exact h1.eventually hnhd
      filter_upwards [hev, self_mem_nhdsWithin] with s hsW hs
      have e0 : Z (q + (0 : ℝ) • inDir j) 0 = 0 := by
        rw [zero_smul, add_zero]; exact (hside t ht).2
      simp only [slope_def_field, Function.comp_apply, sub_zero]
      refine div_nonneg ?_ hs.1.1
      change 0 ≤ Z (q + s • inDir j) 0 - Z (q + (0 : ℝ) • inDir j) 0
      rw [e0, sub_zero]
      exact (hzW _ hsW).1
    refine ⟨L (sideDir j) 1, ?_, (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasDerivAt
      t hdu⟩
    have hpos' := det_map L (sideDir j) (inDir j)
    rw [det_sideDir_inDir, mul_one, hu0, zero_mul, zero_sub] at hpos'
    rw [← hpos'] at hdet
    nlinarith
  obtain ⟨t₁, h₁⟩ := exists_between ht₀1
  obtain ⟨t₂, h₂⟩ := exists_between h₁.2
  have hI : ∀ t ∈ Icc t₁ t₂, t ∈ Ioo t₀ 1 := fun t ht =>
    ⟨h₁.1.trans_le ht.1, ht.2.trans_lt h₂.2⟩
  have hanti : StrictAntiOn (fun t => Y t 1) (Ioo t₀ 1) := by
    choose! a ha ha' using hdec
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo _ _)
      (fun t ht => (ha' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (ha' t (interior_subset ht)).hasDerivWithinAt) fun t ht =>
        ha t (interior_subset ht)
  have hlimY : Tendsto (fun t => Y t 1) (𝓝[<] 1) (𝓝 0) := by
    have hz' : ContinuousAt z p := hz.continuousOn.continuousAt (hW.mem_nhds hpW)
    have h1 : Tendsto (fun t => Y t) (𝓝[<] 1) (𝓝 0) := by
      let x : ℝ → idealTriangle := fun t =>
        if h : t ∈ Ioo t₀ 1 then ⟨planeToTriangle (sidePlane j t), hmem t h⟩
        else ⟨planeToTriangle (sidePlane j t₁), hmem t₁ h₁⟩
      have hx : Tendsto x (𝓝[<] 1) (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) m) (𝓝 1)) :=
        tendsto_comap_iff.2 <| (tendsto_id.mono_left nhdsWithin_le_nhds).congr' <| by
          filter_upwards [Ioo_mem_nhdsLT ht₀1] with t ht
          simp only [Function.comp_apply, x, dif_pos ht, id]
          rw [hpq, ← hjm, sideAt_add_one]
      refine (hzp ▸ (hz'.tendsto.comp (hlim.comp hx))).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀1] with t ht
      simp only [Function.comp_apply, x, dif_pos ht, hY]
      rw [hge _ (hmem t ht)]
    exact ((PiLp.continuous_apply 2 _ 1).tendsto (0 : EuclideanSpace ℝ (Fin 2))).comp h1
  refine ⟨⟨planeToTriangle (sidePlane j t₁), hmem t₁ h₁⟩, ?_, ?_, ?_, ?_⟩
  · show 1 - ε < planeToTriangle (sidePlane j t₁) m
    rw [hpq, ← hjm, sideAt_add_one]
    linarith [h₁.1]
  · show planeToTriangle (sidePlane j t₁) (m + 1) = 0
    rw [hpq, ← hjm, add_assoc]
    exact sideAt_add_two j t₁
  · rw [← hge _ (hmem t₁ h₁)]
    exact (hside t₁ h₁).2
  · rw [← hge _ (hmem t₁ h₁)]
    refine lt_of_le_of_lt (le_of_tendsto hlimY ?_)
      (hanti h₁ ⟨h₁.1.trans h₂.1, h₂.2⟩ h₂.1)
    filter_upwards [Ioo_mem_nhdsLT h₂.2] with t ht
    exact (hanti ⟨h₁.1.trans h₂.1, h₂.2⟩ ⟨(h₁.1.trans h₂.1).trans ht.1, ht.2⟩ ht.1).le

include hψ h0 hW hz hzψ hzW in
/-- **The corners that follow lie above a graph which they do not meet.**  Let `G` be a graph over
the radii which meets none of the corners that a chain of glued corners reaches from the corner `c`.
Then near the marked point these corners lie at larger slopes than the graph. -/
theorem exists_slope_gt_of_forall_ne (hp : p ∉ U) {c : F × Fin 3}
    (hc : T.IsBoundaryVertex (T.vertex c.1 c.2))
    (hlim : ∀ e : F × Fin 3, T.vertex e.1 e.2 = T.vertex c.1 c.2 →
      Tendsto (fun x : idealTriangle => (T.faceMap e.1 x : S))
        (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) e.2) (𝓝 1)) (𝓝 p))
    (hs : T.IsSmooth (𝓡∂ 2) o') (hpos : ∀ q ∈ T.faceSet c.1, o'.PreservesAt o Subtype.val q)
    {G : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hG : ContinuousOn G (Ioc 0 ρ)) (hG1 : ∀ r ∈ Ioc 0 ρ, G r ≤ 1)
    (hmiss : ∀ e, TransGen (fun p q => CornerGlued T.side q p) c e → ∀ x : idealTriangle,
      1 / 2 < (x : Fin 3 → ℝ) e.2 → (T.faceMap e.1 x : S) ∈ ψ '' {x | ∀ k, |x.val k| < 2} →
        ∀ r ∈ Ioc 0 ρ, z (T.faceMap e.1 x : S) ≠ HalfPolar.point r (G r)) :
    ∃ η > 0, ∀ d, TransGen (fun p q => CornerGlued T.side q p) c d → ∀ x : idealTriangle,
      1 - η < (x : Fin 3 → ℝ) d.2 → (T.faceMap d.1 x : S) ∈ ψ '' {x | ∀ k, |x.val k| < 2} ∧
        ‖z (T.faceMap d.1 x : S)‖ ∈ Ioc 0 ρ ∧
        G ‖z (T.faceMap d.1 x : S)‖ < HalfPolar.slope (z (T.faceMap d.1 x : S)) := by
  classical
  have := T.finite_faces
  set W := ψ '' {x | ∀ k, |x.val k| < 2}
  set r := fun p q : F × Fin 3 => CornerGlued T.side q p
  obtain ⟨hpW, hzp⟩ := coord_center (p := p) h0 hzψ
  have hnear : W ∩ {y | ‖z y‖ < ρ} ∈ 𝓝 p :=
    inter_mem (hW.mem_nhds hpW) ((hz.continuousOn.continuousAt (hW.mem_nhds hpW)).norm
      (Iio_mem_nhds (by show ‖z p‖ < ρ; rw [hzp, norm_zero]; exact hρ)))
  have hvert : ∀ e, TransGen r c e → T.vertex e.1 e.2 = T.vertex c.1 c.2 ∧ e ≠ c := by
    intro e he
    have hne : e ≠ c := fun h => T.not_transGen_cornerGlued_self hc (h ▸ he)
    exact ⟨((T.vertex_eq_iff_transGen hne.symm).2 (Or.inl he)).symm, hne⟩
  obtain ⟨η, hη, hη2, hηW⟩ : ∃ η > 0, η < 1 / 2 ∧ ∀ e : F × Fin 3, TransGen r c e →
      ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) e.2 →
        (T.faceMap e.1 x : S) ∈ W ∩ {y | ‖z y‖ < ρ} := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e : F × Fin 3, TransGen r c e →
        ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) e.2 →
          (T.faceMap e.1 x : S) ∈ W ∩ {y | ‖z y‖ < ρ} := by
      refine eventually_all.2 fun e => eventually_imp_distrib_left.2 fun he => ?_
      obtain ⟨ε, hε, hsub⟩ := ((hasBasis_comap_apply_idealTriangle e.2).tendsto_left_iff.1
        (hlim e (hvert e he).1)) _ hnear
      filter_upwards [Ioo_mem_nhdsGT hε] with η hη x hx
      exact hsub (show 1 - ε < (x : Fin 3 → ℝ) e.2 by linarith [hη.2])
    obtain ⟨η, h, hη⟩ :=
      (this.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨η, hη.1, hη.2, h⟩
  have hw : ∀ e, TransGen r c e → ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) e.2 →
      ‖z (T.faceMap e.1 x : S)‖ ∈ Ioc 0 ρ ∧ z (T.faceMap e.1 x : S) ∈ HalfPolar.domain := by
    intro e he x hx
    obtain ⟨hxW, hxr⟩ := hηW e he x hx
    have hne : z (T.faceMap e.1 x : S) ≠ 0 := fun h => hp <| by
      have e1 := (hzW _ hxW).2.1
      rw [h] at e1
      have e2 := (hzW _ hpW).2.1
      rw [hzp] at e2
      rw [← e2, e1]
      exact (T.faceMap e.1 x).2
    exact ⟨⟨norm_pos_iff.2 hne, le_of_lt hxr⟩, HalfPolar.mem_domain (hzW _ hxW).1 hne⟩
  set Φ : F → idealTriangle → ℝ := fun f x =>
    HalfPolar.slope (z (T.faceMap f x : S)) - G ‖z (T.faceMap f x : S)‖
  have hne : ∀ e, TransGen r c e → ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) e.2 →
      Φ e.1 x ≠ 0 := by
    intro e he x hx h
    obtain ⟨hr, hdom⟩ := hw e he x hx
    refine hmiss e he x (by linarith) (hηW e he x hx).1 _ hr ?_
    rw [← sub_eq_zero.1 h, HalfPolar.point_norm_slope hdom]
  have hsign : ∀ e, TransGen r c e → ∀ x₀ : idealTriangle, 1 - η < (x₀ : Fin 3 → ℝ) e.2 →
      0 < Φ e.1 x₀ → ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) e.2 → 0 < Φ e.1 x := by
    intro e he x₀ hx₀ hpos₀ x hx
    by_contra hle
    set K := {x : idealTriangle | 1 - η < (x : Fin 3 → ℝ) e.2}
    have hwc : ContinuousOn (fun x : idealTriangle => z (T.faceMap e.1 x : S)) K :=
      hz.continuousOn.comp
        (continuous_subtype_val.comp (T.continuous_faceMap e.1)).continuousOn
        fun y hy => (hηW e he y hy).1
    have hΦ : ContinuousOn (Φ e.1) K :=
      (HalfPolar.contDiffOn_slope.continuousOn.comp hwc fun y hy => (hw e he y hy).2).sub
        (hG.comp hwc.norm fun y hy => (hw e he y hy).1)
    obtain ⟨y, hy, h0'⟩ := (FaceIsotopy.isPreconnected_setOf_lt_coord η e.2).intermediate_value
      (show x ∈ K from hx) (show x₀ ∈ K from hx₀) hΦ ⟨le_of_not_gt hle, hpos₀.le⟩
    exact hne e he y hy h0'
  refine ⟨η, hη, fun d hcd x hx => ⟨(hηW d hcd x hx).1, (hw d hcd x hx).1, ?_⟩⟩
  obtain ⟨L, hdL, hLb⟩ := T.exists_lastCorner (c := d) (by rw [(hvert d hcd).1]; exact hc)
  have hcL : TransGen r c L := hcd.trans_left hdL
  have htop : ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) L.2 → 0 < Φ L.1 x := by
    obtain ⟨x, hx, -, hx0, hx1⟩ := exists_coord_pos_of_lastCorner hψ h0 hW hz hzψ hzW hLb hp
      (hlim L (hvert L hcL).1) hs (preservesAt_of_reflTransGen hpos hcL.to_reflTransGen) hη
    refine hsign L hcL x hx (lt_of_le_of_ne ?_ (hne L hcL x hx).symm)
    have hn : ‖z (T.faceMap L.1 x : S)‖ = z (T.faceMap L.1 x : S) 1 := by
      have h := HalfPolar.norm_sq (z (T.faceMap L.1 x : S))
      rw [hx0] at h
      exact (sq_eq_sq₀ (norm_nonneg _) hx1.le).1 (by linarith)
    have hsl : HalfPolar.slope (z (T.faceMap L.1 x : S)) = 1 := by
      rw [HalfPolar.slope, hn, hx0, zero_add, div_self hx1.ne']
    show 0 ≤ HalfPolar.slope _ - G _
    linarith [hG1 _ (hw L hcL x hx).1]
  have key : ∀ e, ReflTransGen r e L → TransGen r c e →
      ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) e.2 → 0 < Φ e.1 x := by
    intro e he
    induction he using ReflTransGen.head_induction_on with
    | refl => exact fun _ => htop
    | @head e e' hee' _ ih =>
      intro hce
      set s : ℝ := min (η / 2) (1 / 4)
      have hs : 0 < s ∧ s < η ∧ s < 1 := ⟨lt_min (by linarith) (by norm_num),
        (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by norm_num)⟩
      let y' : idealTriangle := ⟨sideAt e'.2 s, sideAt_mem _ hs.1 hs.2.2⟩
      obtain ⟨y, -, hy1, hys⟩ := (isSidePoint_faceMap_sideAt T e'.1 e'.2 hs.1 hs.2.2).opposite
        (f' := e.1) (l := e.2 + 2) hee'.1 hee'.2
      have e2 : e.2 + 2 + 1 = e.2 := by
        rw [add_assoc]
        exact add_zero _
      rw [e2] at hy1
      have hy : 1 - η < (y : Fin 3 → ℝ) e.2 := by rw [hy1]; linarith [hs.2.1]
      refine hsign e hce y hy ?_
      have := ih (hce.tail hee') y' (by
        show 1 - η < sideAt e'.2 s e'.2
        rw [sideAt_self]
        linarith [hs.2.1])
      simpa only [Φ, hys] using this
  exact sub_pos.1 (key d hdL hcd x hx)

include hψ h0 hW hz hzψ hzW in
/-- **A corner that follows another lies above it.**  If a chain of glued corners leads from the
corner `c` to the corner `d`, then near the marked point the corner `d` lies at larger slopes
than a graph over the radii inside the corner `c`. -/
theorem exists_slope_gt_of_transGen (hp : p ∉ U) {c d : F × Fin 3}
    (hc : T.IsBoundaryVertex (T.vertex c.1 c.2))
    (hlim : ∀ e : F × Fin 3, T.vertex e.1 e.2 = T.vertex c.1 c.2 →
      Tendsto (fun x : idealTriangle => (T.faceMap e.1 x : S))
        (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) e.2) (𝓝 1)) (𝓝 p))
    (hs : T.IsSmooth (𝓡∂ 2) o') (hpos : ∀ q ∈ T.faceSet c.1, o'.PreservesAt o Subtype.val q)
    (hcd : TransGen (fun p q => CornerGlued T.side q p) c d) {G : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ContinuousOn G (Ioc 0 ρ))
    (hgraph : ∀ r ∈ Ioc 0 ρ, ∃ x : idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧
      1 / 2 < (x : Fin 3 → ℝ) c.2 ∧ (T.faceMap c.1 x : S) ∈ ψ '' {x | ∀ k, |x.val k| < 2} ∧
      z (T.faceMap c.1 x : S) = HalfPolar.point r (G r)) :
    ∃ η > 0, ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) d.2 →
      (T.faceMap d.1 x : S) ∈ ψ '' {x | ∀ k, |x.val k| < 2} ∧
      ‖z (T.faceMap d.1 x : S)‖ ∈ Ioc 0 ρ ∧
      G ‖z (T.faceMap d.1 x : S)‖ < HalfPolar.slope (z (T.faceMap d.1 x : S)) := by
  refine (exists_slope_gt_of_forall_ne hψ h0 hW hz hzψ hzW hp hc hlim hs hpos hρ hG
    (fun r hr => ?_) fun e he x hx hxW r hr hxr => ?_).imp fun η h => ⟨h.1, h.2 d hcd⟩
  · obtain ⟨y, -, -, hyW, hye⟩ := hgraph r hr
    have h := HalfPolar.abs_slope_le (hzW _ hyW).1
    rw [hye, HalfPolar.slope_point hr.1] at h
    exact (abs_le.1 h).2
  · obtain ⟨y, hy, hyc, hyW, hye⟩ := hgraph r hr
    have hface : T.faceMap c.1 y = T.faceMap e.1 x := Subtype.ext <| by
      rw [← (hzW _ hyW).2.1, ← (hzW _ hxW).2.1, hye, hxr]
    obtain ⟨hf, rfl⟩ := T.eq_of_faceMap_eq_of_pos hy hface
    have hec : e ≠ c := fun h => T.not_transGen_cornerGlued_self hc (h ▸ he)
    refine hec (Prod.ext hf.symm ?_)
    by_contra hk
    have hsum := idealTriangle_sum_three y.2
    have := hy 0; have := hy 1; have := hy 2
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨c₁, c₂⟩ := c
    simp only at hx hyc hk
    fin_cases e₂ <;> fin_cases c₂ <;> simp at hk hx hyc <;> linarith

end Surface.IdealTriangulation
