import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridPeriod
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# The walls and their edges in the line times the torus

Let the line times the torus without the holes carry a smooth structure in which an open
embedding of space after a periodic immersion of the side plane is a local diffeomorphism. The
cells are read in it through the projection, the level of a periodic system of walls descends to a
smooth function, and the collars of the edges descend to collars of its zero set, disjoint for
edges of different classes.

## Main definitions

* `Canon.Smoothing.holeQuot`, `Canon.Smoothing.cellMap`: the projection, and a cell read through
  it;
* `Canon.Smoothing.collarEquiv`: space as the collar coordinates;
* `Canon.Smoothing.edgeRep`: the representatives of the classes of indices;
* `Canon.Smoothing.gridCollar`: the collar of an edge.

## Main results

* `Canon.Smoothing.exists_gridTorusLevel`
* `Canon.Smoothing.isLocalDiffeomorphAt_gridCollar`, `Canon.Smoothing.injOn_gridCollar`,
  `Canon.Smoothing.pairwise_disjoint_gridCollar`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space as the height and the side coordinates. -/
def joinEquiv : (ℝ × E2) ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.equivOfInverse Cone.join
    ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).prod Cone.planeProj)
    (fun q => Prod.ext (by simp [Cone.join_apply]) (Cone.planeProj_join q.1 q.2))
    fun x => Cone.join_planeProj x

/-- Space as a complex direction and a level. -/
def collarEquiv : (ℂ × ℝ) ≃L[ℝ] E3 :=
  ((ContinuousLinearEquiv.prodComm ℝ ℂ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr planeOfComplex.toContinuousLinearEquiv)).trans
      joinEquiv

open Classical in
/-- The projection of space without the holes, extended by a constant. -/
def holeQuot (x : E3) : holeFreeTorus :=
  if h : x ∈ holeFree then ⟨sideQuot x, sideQuot_mem_holeFreeTorus.2 h⟩
  else ⟨sideQuot (cellVec gridCentre 0), sideQuot_mem_holeFreeTorus.2 fun k hk => by
    rw [cellVec, Cone.planeProj_join]
    have hne : (0 : Fin 2 → ℤ) ≠ k := fun e => by simp [← e] at hk
    linarith [gridCentre_pairwise hne]⟩

theorem coe_holeQuot {x : E3} (hx : x ∈ holeFree) : (holeQuot x : SideTorus) = sideQuot x := by
  rw [holeQuot, dif_pos hx]

theorem holeQuot_eq_iff {x y : E3} (hx : x ∈ holeFree) (hy : y ∈ holeFree) :
    holeQuot x = holeQuot y ↔ sideQuot x = sideQuot y := by
  rw [← coe_holeQuot hx, ← coe_holeQuot hy, Subtype.coe_inj]

theorem exists_holeQuot_eq (p : holeFreeTorus) : ∃ x ∈ holeFree, holeQuot x = p := by
  obtain ⟨x, hx, hxp⟩ := p.2
  exact ⟨x, hx, Subtype.ext ((coe_holeQuot hx).trans hxp)⟩

theorem holeQuot_add_sideVec (x : E3) (m : Fin 2 → ℤ) : holeQuot (x + sideVec m) = holeQuot x := by
  by_cases hx : x ∈ holeFree
  · rw [holeQuot_eq_iff (add_sideVec_mem_holeFree_iff.2 hx) hx, sideQuot_add_sideVec]
  · rw [holeQuot, holeQuot, dif_neg hx, dif_neg fun h => hx (add_sideVec_mem_holeFree_iff.1 h)]

theorem continuousOn_holeQuot : ContinuousOn holeQuot holeFree :=
  continuousOn_iff_continuous_domRestrict.2 (Topology.IsInducing.subtypeVal.continuous_iff.2
    ((continuous_sideQuot.comp continuous_subtype_val).congr fun x => (coe_holeQuot x.2).symm))

theorem isOpen_image_holeQuot {s : Set E3} (hs : IsOpen s) (hsub : s ⊆ holeFree) :
    IsOpen (holeQuot '' s) := by
  have : holeQuot '' s = Subtype.val ⁻¹' (sideQuot '' s) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (coe_holeQuot (hsub hx)).symm⟩
    · rintro ⟨x, hx, hxp⟩
      exact ⟨x, hx, Subtype.ext ((coe_holeQuot (hsub hx)).trans hxp)⟩
  rw [this]
  exact (isOpenMap_sideQuot _ hs).preimage continuous_subtype_val

/-- What holds near a point of space holds near its projection for the projected points. -/
theorem eventually_holeQuot {x : E3} (hx : x ∈ holeFree) {P : E3 → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ p in 𝓝 (holeQuot x), ∃ y ∈ holeFree, P y ∧ holeQuot y = p := by
  obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1 h
  filter_upwards [(isOpen_image_holeQuot (hso.inter isOpen_holeFree) inter_subset_right).mem_nhds
    ⟨x, ⟨hxs, hx⟩, rfl⟩] with p ⟨y, ⟨hys, hy⟩, hyp⟩
  exact ⟨y, hy, hs y hys, hyp⟩

/-- The shell of a cell lies off the holes. -/
theorem add_cellVec_mem_holeFree {x : E3} (hx : x ∈ shellCylinder) (k : Fin 2 → ℤ) :
    x + cellVec gridCentre k ∈ holeFree := gridOutside_subset_holeFree fun l => by
  rcases eq_or_ne k l with rfl | hne
  · rw [add_sub_cancel_right]; exact hx.1
  · by_contra h
    refine hne (eq_of_near gridCentre_pairwise ?_ ((not_lt.1 h).trans_lt (by norm_num)))
    rw [add_sub_cancel_right]
    linarith [hx.2]

/-- A cell read through the projection. -/
def cellMap (k : Fin 2 → ℤ) (x : E3) : holeFreeTorus :=
  holeQuot (x + cellVec gridCentre k)

theorem cellMap_add_two_mul (k m : Fin 2 → ℤ) : cellMap (k + 2 * m) = cellMap k :=
  funext fun x => by rw [cellMap, cellMap, cellVec_add_two_mul, ← add_assoc, holeQuot_add_sideVec]

theorem isOpenEmbedding_cellMap (k : Fin 2 → ℤ) :
    IsOpenEmbedding (shellCylinder.domRestrict (cellMap k)) := by
  refine .of_continuous_injective_isOpenMap ?_ (injOn_iff_injective.1 ?_) fun s hs => ?_
  · exact continuousOn_iff_continuous_domRestrict.1 (continuousOn_holeQuot.comp
      (continuous_id.add continuous_const).continuousOn fun x hx => add_cellVec_mem_holeFree hx k)
  · intro x hx y hy h
    refine add_right_cancel (injOn_sideQuot (s := (· + cellVec gridCentre k) '' shellCylinder) ?_
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ((holeQuot_eq_iff (add_cellVec_mem_holeFree hx k)
        (add_cellVec_mem_holeFree hy k)).1 h))
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ i
    rw [map_add, map_add, PiLp.add_apply, PiLp.add_apply, add_sub_add_right_eq_sub]
    have hu' : ‖Cone.planeProj u‖ < 2 := cylinderRadius_eq u ▸ hu.2
    have hv' : ‖Cone.planeProj v‖ < 2 := cylinderRadius_eq v ▸ hv.2
    linarith [abs_sub (Cone.planeProj v i) (Cone.planeProj u i),
      abs_apply_le_norm (Cone.planeProj u) i, abs_apply_le_norm (Cone.planeProj v) i]
  · obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
    have : shellCylinder.domRestrict (cellMap k) '' (Subtype.val ⁻¹' t) =
        holeQuot '' ((· + cellVec gridCentre k) '' (t ∩ shellCylinder)) := by
      rw [← image_comp]
      ext p
      exact ⟨fun ⟨y, hy, h⟩ => ⟨y, ⟨hy, y.2⟩, h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy.2⟩, hy.1, h⟩⟩
    rw [this]
    refine isOpen_image_holeQuot
      ((Homeomorph.addRight (cellVec gridCentre k)).isOpenMap _ (ht.inter isOpen_shellCylinder)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact add_cellVec_mem_holeFree hy.2 k

/-- The representatives of the classes of indices modulo two. -/
def edgeRep (a : Fin 2 → Fin 2) : Fin 2 → ℤ := fun i => ((a i : ℕ) : ℤ)

theorem exists_edgeRep (k : Fin 2 → ℤ) : ∃ a m, k = edgeRep a + 2 * m := by
  refine ⟨fun i => ⟨(k i % 2).toNat, by omega⟩, fun i => k i / 2, funext fun i => ?_⟩
  simp only [edgeRep, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
  omega

theorem eq_of_edgeRep_eq {a a' : Fin 2 → Fin 2} {m : Fin 2 → ℤ}
    (h : edgeRep a' = edgeRep a + 2 * m) : a' = a ∧ m = 0 := by
  have key : ∀ i, a' i = a i ∧ m i = 0 := fun i => by
    have := congrFun h i
    simp only [edgeRep, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply] at this
    have := (a' i).isLt
    have := (a i).isLt
    exact ⟨Fin.ext (by omega), by omega⟩
  exact ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩

/-- The translation of space by a vector, as a diffeomorphism. -/
private def translate (v : E3) : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 where
  toFun x := x + v
  invFun x := x - v
  left_inv x := add_sub_cancel_right x v
  right_inv x := sub_add_cancel x v
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

variable [ChartedSpace E3 holeFreeTorus] {h : E3 → E3} {F : E2 → E2} {q : holeFreeTorus → E3}

/-- At the ends the projection is a local diffeomorphism, as the open embedding is one there. -/
theorem mem_regularSet_holeQuot (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (hh : handleEnd 1 ⊆ regularSet h)
    (hF : ∀ y, (∀ k : Fin 2 → ℤ, Odd (k 0 + k 1) → 1 < ‖y - gridCentre k‖) →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ F y)
    (hqx : ∀ x ∈ holeFree, q (holeQuot x) = h (Cone.join (x 0, F (Cone.planeProj x))))
    {x : E3} (hx : x ∈ holeFree) (ht : 1 ≤ |x 0|) : x ∈ regularSet holeQuot := by
  have hprod : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ × E2) ∞
      (Prod.map id F) (x 0, Cone.planeProj x) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph (x 0)).prodMap (hF _ hx)
  have hend : Cone.join (x 0, F (Cone.planeProj x)) ∈ regularSet h :=
    hh ⟨0, by norm_num, by simpa [Cone.join_apply] using ht⟩
  have hΦ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun y : E3 => h (Cone.join (y 0, F (Cone.planeProj y)))) x :=
    ((((joinEquiv.symm.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓘(ℝ, ℝ × E2))
      (g := Prod.map id F) (hg := hprod)).comp (K := 𝓡 3)
      (g := joinEquiv.toDiffeomorph) (hg := joinEquiv.toDiffeomorph.isLocalDiffeomorph _)).comp
      (K := 𝓡 3) (g := h) (hg := hend) :)
  refine (hq _).of_comp (continuousOn_holeQuot.continuousAt (isOpen_holeFree.mem_nhds hx))
    (hΦ.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_holeFree.mem_nhds hx] with y hy using hqx y hy

/-- A cell is regular at the ends of its shell. -/
theorem mem_regularSet_cellMap
    (hreg : ∀ x ∈ holeFree, 1 ≤ |x 0| → x ∈ regularSet holeQuot) (k : Fin 2 → ℤ) {x : E3}
    (hx : x ∈ shellCylinder) (ht : 1 ≤ |x 0|) : x ∈ regularSet (cellMap k) :=
  ((translate (cellVec gridCentre k)).isLocalDiffeomorph x).comp (g := holeQuot)
    (hg := hreg _ (add_cellVec_mem_holeFree hx k)
      (show 1 ≤ |(x + cellVec gridCentre k) 0| by simpa))

variable {W : ∀ k, CellWall (cellMap k)}

/-- The level of a periodic system of walls descends to a smooth function. -/
theorem exists_gridTorusLevel [IsManifold (𝓡 3) ∞ holeFreeTorus] (hW : IsPeriodicWalls W)
    (hreg : ∀ x ∈ holeFree, 1 ≤ |x 0| → x ∈ regularSet holeQuot) :
    ∃ H : holeFreeTorus → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧
      ∀ x ∈ holeFree, H (holeQuot x) = gridLevel gridCentre W x := by
  have hc := gridCentre_pairwise
  choose lift hlift hlq using exists_holeQuot_eq
  have hper : ∀ x ∈ holeFree, ∃ m, lift (holeQuot x) = x + sideVec m := fun x hx =>
    sideQuot_eq_iff.1 ((holeQuot_eq_iff hx (hlift _)).1 (hlq _).symm)
  set T : holeFreeTorus → ℝ := fun p => gridTerm gridCentre W (lift p)
  set E : holeFreeTorus → ℝ := fun p => endTerm (lift p)
  have hT : ∀ x ∈ holeFree, T (holeQuot x) = gridTerm gridCentre W x := fun x hx => by
    obtain ⟨m, hm⟩ := hper x hx
    simp only [T, hm, hW.gridTerm_add_sideVec]
  have hE : ∀ x ∈ holeFree, E (holeQuot x) = endTerm x := fun x hx => by
    obtain ⟨m, hm⟩ := hper x hx
    simp only [E, hm, endTerm_add_sideVec]
  refine ⟨fun p => 1 - T p - E p, fun p => ?_, fun x hx => by
    simp only [gridLevel, hT x hx, hE x hx]⟩
  obtain ⟨x, hx, rfl⟩ := exists_holeQuot_eq p
  -- the terms of the walls
  have hTs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ T (holeQuot x) := by
    by_cases hshell : ∃ i, x - cellVec gridCentre i ∈ shellCylinder
    · obtain ⟨i, hi⟩ := hshell
      have hxi : cellMap i (x - cellVec gridCentre i) = holeQuot x := by
        rw [cellMap, sub_add_cancel]
      have hinj : InjOn (cellMap i) shellCylinder :=
        injOn_iff_injective.2 (isOpenEmbedding_cellMap i).injective
      refine (hxi ▸ (W i).smooth_term _ hi).congr_of_eventuallyEq ?_
      have hopen : IsOpen (cellMap i '' shellCylinder) := by
        rw [← range_domRestrict]
        exact (isOpenEmbedding_cellMap i).isOpen_range
      filter_upwards [hopen.mem_nhds ⟨_, hi, hxi⟩] with p hp
      obtain ⟨y, hy, rfl⟩ := hp
      rw [comp_apply, hinj.leftInvOn_invFunOn hy, cellMap, hT _ (add_cellVec_mem_holeFree hy i),
        gridTerm_of_near hc W (i := i) (by rw [add_sub_cancel_right]; linarith [hy.2]),
        add_sub_cancel_right]
    · obtain ⟨v, hv⟩ : ∃ v, gridTerm gridCentre W =ᶠ[𝓝 x] fun _ => v := by
        have hcont : ∀ i, Continuous fun y : E3 => cylinderRadius (y - cellVec gridCentre i) :=
          fun i => continuous_cylinderRadius.comp (continuous_id.sub continuous_const)
        by_cases hin : ∃ i, cylinderRadius (x - cellVec gridCentre i) ≤ 1
        · obtain ⟨i, hi⟩ := hin
          have hm := (W i).margin_pos
          refine ⟨2, ?_⟩
          filter_upwards [(hcont i).continuousAt.eventually_lt continuousAt_const
            (show cylinderRadius (x - cellVec gridCentre i) < min (1 + (W i).margin) (5 / 2) from
              lt_min (by linarith) (by linarith))] with y hy
          rw [gridTerm_of_near hc W (lt_min_iff.1 hy).2,
            (W i).term_inner _ (lt_min_iff.1 hy).1.le]
        · push Not at hin hshell
          have hfar : ∀ i, 2 ≤ cylinderRadius (x - cellVec gridCentre i) := fun i =>
            not_lt.1 fun hlt => hshell i ⟨hin i, hlt⟩
          refine ⟨0, ?_⟩
          rcases cellwise_eventuallyEq (d := (0 : E3 → ℝ))
            (f := fun i y => (W i).term (y - cellVec gridCentre i)) hc
            (fun i y hy => (W i).term_outer _ (by linarith [(W i).margin_pos])) x with
            ⟨i, -, he⟩ | ⟨-, he⟩
          · filter_upwards [he, continuousAt_const.eventually_lt (hcont i).continuousAt
              (show 2 - (W i).margin < cylinderRadius (x - cellVec gridCentre i) by
                linarith [hfar i, (W i).margin_pos])] with y hy hy'
            exact hy.trans ((W i).term_outer _ hy'.le)
          · exact he
      refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_holeQuot hx hv] with p ⟨y, hy, hyv, hyp⟩
      rw [← hyp, hT y hy, hyv]
  -- the term of the ends
  have hEs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ E (holeQuot x) := by
    rcases lt_or_ge |x 0| 3 with ht | ht
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_holeQuot hx
        ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs.continuousAt.eventually_lt
          continuousAt_const ht)] with p ⟨y, hy, hyt, hyp⟩
      change |y 0| < 3 at hyt
      rw [← hyp, hE y hy, endTerm, ramp_of_nonpos (by linarith)]
    · refine (hreg x hx (by linarith)).contMDiffAt_comp_iff_o.1
        (contDiff_endTerm.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_holeFree.mem_nhds hx] with y hy using hE y hy
  exact ((contDiff_const.sub contDiff_fst).sub contDiff_snd :
    ContDiff ℝ ∞ fun w : ℝ × ℝ => 1 - w.1 - w.2).contMDiff.contMDiffAt.comp _ (hTs.prodMk_space hEs)

/-- The chart of the walls followed by the projection is a local diffeomorphism. -/
theorem mem_regularSet_holeQuot_gridChart
    (hreg : ∀ x ∈ holeFree, 1 ≤ |x 0| → x ∈ regularSet holeQuot) {x : E3}
    (hx : x ∈ gridDomain gridCentre W) (ho : x ∈ gridOutside) :
    x ∈ regularSet (holeQuot ∘ gridChart gridCentre W) := by
  rcases hx with ht | ⟨i, hi⟩
  · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (hreg x (gridOutside_subset_holeFree ho) (by linarith)) (by
        filter_upwards [gridChart_eventuallyEq_end gridCentre_pairwise W ht] with y hy
        rw [comp_apply, hy, id])
  · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (((translate (cellVec gridCentre i)).symm.isLocalDiffeomorph x).comp
        (g := cellMap i ∘ (W i).chart) (hg := (W i).regular_chart hi)) ?_
    have hopen : IsOpen ((fun y : E3 => y - cellVec gridCentre i) ⁻¹' wallBand (W i).width) :=
      (isOpen_wallBand _).preimage (continuous_id.sub continuous_const)
    filter_upwards [hopen.mem_nhds hi] with y hy
    rw [comp_apply, gridChart_band gridCentre_pairwise W hy]
    rfl

variable (W) in
/-- The collar of an edge in the line times the torus. -/
def gridCollar (k : Fin 2 → ℤ) (j : Fin 2) (p : ℂ × ℝ) : holeFreeTorus :=
  holeQuot (gridChart gridCentre W
    (edgePlace k j (collarPoint (W k).width (W (k + Pi.single j 1)).width p)))

theorem width_le_half (k : Fin 2 → ℤ) : (W k).width ≤ 1 / 2 :=
  (W k).width_le.trans (by norm_num)

theorem isLocalDiffeomorphAt_gridCollar
    (hreg : ∀ x ∈ holeFree, 1 ≤ |x 0| → x ∈ regularSet holeQuot) (k : Fin 2 → ℤ) (j : Fin 2)
    {p : ℂ × ℝ} (hp : p ∈ collarDomain) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (gridCollar W k j) p := by
  set a := (W k).width
  set b := (W (k + Pi.single j 1)).width
  have hspec := collarPoint_spec (a := a) (b := b) (W k).width_pos (width_le_half k)
    (W _).width_pos (width_le_half _) hp
  have hband := edgePlace_mem_of_mem_edgeBand W k j hspec.1
  exact (((collarEquiv.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (g := edgeCollar a b)
    (hg := isLocalDiffeomorphAt_edgeCollar (W k).width_pos (width_le_half k) (W _).width_pos
      (width_le_half _) (mem_edgeTarget_of_collarDomain hp))).comp (K := 𝓡 3)
    (g := edgePlaceDiffeomorph k j)
    (hg := (edgePlaceDiffeomorph k j).isLocalDiffeomorph _)).comp (K := 𝓡 3)
    (g := holeQuot ∘ gridChart gridCentre W)
    (hg := mem_regularSet_holeQuot_gridChart hreg hband.1 hband.2)

theorem gridChart_edgePlace_collarPoint_mem (k : Fin 2 → ℤ) (j : Fin 2) {p : ℂ × ℝ}
    (hp : p ∈ collarDomain) : gridChart gridCentre W
      (edgePlace k j (collarPoint (W k).width (W (k + Pi.single j 1)).width p)) ∈ holeFree :=
  gridOutside_subset_holeFree (gridChart_edgePlace_mem W k j
    (collarPoint_spec (W k).width_pos (width_le_half k) (W _).width_pos (width_le_half _) hp).1)

/-- The level is the height in the collar. -/
theorem gridLevel_gridCollar (k : Fin 2 → ℤ) (j : Fin 2) {p : ℂ × ℝ} (hp : p ∈ collarDomain) :
    gridLevel gridCentre W (gridChart gridCentre W
      (edgePlace k j (collarPoint (W k).width (W (k + Pi.single j 1)).width p))) = p.2 := by
  obtain ⟨hband, hlev, -⟩ :=
    collarPoint_spec (W k).width_pos (width_le_half k) (W _).width_pos (width_le_half _) hp
  rw [gridLevel_gridChart gridCentre_pairwise W (edgePlace_mem_of_mem_edgeBand W k j hband).1,
    roundLevel_edgePlace W k j hband.1.1 hband.1.2.1 hband.1.2.2.1, hlev]

/-- Collars of edges meet only at the same coordinates, for edges of the same class. -/
theorem eq_of_gridCollar_eq (hW : IsPeriodicWalls W) {k k' : Fin 2 → ℤ} {j j' : Fin 2}
    {p p' : ℂ × ℝ} (hp : p ∈ collarDomain) (hp' : p' ∈ collarDomain)
    (h : gridCollar W k j p = gridCollar W k' j' p') :
    j' = j ∧ p' = p ∧ ∃ m, k' = k + 2 * m := by
  have hs : ∀ k j, ∀ p ∈ collarDomain, _ := fun k j p hp =>
    collarPoint_spec (a := (W k).width) (b := (W (k + Pi.single j 1)).width) (p := p)
      (W k).width_pos (width_le_half k) (W _).width_pos (width_le_half _) hp
  obtain ⟨m, rfl, rfl, hx, -⟩ := hW.exists_eq_of_sideQuot_gridChart_edgePlace_eq
    (hs k j p hp).1 (hs k' j' p' hp').1
    ((holeQuot_eq_iff (gridChart_edgePlace_collarPoint_mem k j hp)
      (gridChart_edgePlace_collarPoint_mem k' j' hp')).1 h)
  rw [hW.width_single, (hW k m).1] at hx
  exact ⟨rfl, injOn_collarPoint (W k).width_pos (width_le_half k) (W _).width_pos (width_le_half _)
    hp' hp hx, m, rfl⟩

theorem injOn_gridCollar (hW : IsPeriodicWalls W) (k : Fin 2 → ℤ) (j : Fin 2) :
    InjOn (gridCollar W k j) collarDomain := fun _ hp _ hp' h =>
  (eq_of_gridCollar_eq hW hp hp' h).2.1.symm

theorem pairwise_disjoint_gridCollar (hW : IsPeriodicWalls W) :
    Pairwise (Disjoint on fun c : (Fin 2 → Fin 2) × Fin 2 =>
      gridCollar W (edgeRep c.1) c.2 '' collarDomain) := by
  rintro ⟨a, j⟩ ⟨a', j'⟩ hne
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
  obtain ⟨hj, -, m, hm⟩ := eq_of_gridCollar_eq hW hp hp' h.symm
  exact hne (Prod.ext (eq_of_edgeRep_eq hm).1.symm hj.symm)

end Canon.Smoothing

end
