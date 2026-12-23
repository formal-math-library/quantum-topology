/-
Flat discs beyond the balls continued to topological models of whole Whitney discs.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Thickening

/-!
# Flat discs continued through the balls

A flat disc in the exterior which over the circle is the tube beyond the ball, squeezed in the
fibres, is the beyond part of a topological model of the whole Whitney disc: on the ball and near
the frontier the model is the old one.  The pieces are one to one since the disc lies in the
exterior and, being compact, off a neighbourhood of the frontiers, so invariance of domain makes
the model an open embedding.

## Main results

* `SimplyConnectedFour.exists_openEmbeddings_of_flatDiscs`: the models of the whole discs.
-/

open Set Function Filter Topology Metric Canon HandleCalculus.Wall
open OpenPartialHomeomorph (univUnitBall)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The plane as the complex numbers. -/
private abbrev toComplex : R2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The nearest point of the closed disc. -/
private def clamp (x : R2) : closedBall (0 : R2) 1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have h : 0 < max 1 ‖x‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

/-- The nearest point depends continuously. -/
private theorem continuous_clamp : Continuous clamp :=
  (((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_max_of_lt_left one_pos).ne').smul continuous_id).subtype_mk _

/-- A point of the disc is its nearest point. -/
private theorem coe_clamp {x : R2} (h : ‖x‖ ≤ 1) : (clamp x : R2) = x := by
  simp [clamp, max_eq_left h]

/-- The normal coordinate in the tube of radius `r` squeezed by `c`, before the last
parametrisation. -/
private def squeezedFibre (r c : ℝ) (y : ℂ) : R2 :=
  c⁻¹ • univUnitBall.symm (toComplex.symm (r⁻¹ • y))

/-- The coordinates beyond the ball of size `δ` in which a tube of radius `r`, squeezed by `c`,
is standard. -/
private def tubeCoordinates (δ r c : ℝ) (z : ℂ × ℂ) : closedBall (0 : R2) 1 × R2 :=
  (clamp (toComplex.symm ((beyondRadius δ z.2)⁻¹ • discCoordinate z.1)),
    univUnitBall.symm (squeezedFibre r c z.2))

variable {δ r c : ℝ} {z : ℂ × ℂ}

/-- The second coordinate lies in the ball of the standard parametrisation. -/
private theorem mem_ball_of_norm_lt (hr : 0 < r) {y : ℂ} (hy : ‖y‖ < r) :
    toComplex.symm (r⁻¹ • y) ∈ ball (0 : R2) 1 := by
  rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_smul, norm_inv,
    Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
  exact hy

/-- The squeezed coordinate is continuous. -/
private theorem continuousAt_squeezedFibre (hr : 0 < r) {y : ℂ} (hy : ‖y‖ < r) :
    ContinuousAt (squeezedFibre r c) y :=
  (ContinuousAt.comp (g := (univUnitBall (E := R2)).symm)
    (f := fun y : ℂ => toComplex.symm (r⁻¹ • y))
    (univUnitBall.continuousAt_symm (mem_ball_of_norm_lt hr hy))
    (toComplex.symm.continuous.comp (continuous_const_smul r⁻¹)).continuousAt).const_smul c⁻¹

/-- The coordinates are continuous over the open disc. -/
private theorem continuousAt_tubeCoordinates (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r)
    (hz : z.1 ∈ whitneyInterior) (hy : ‖z.2‖ < δ / 2) (hyr : ‖z.2‖ < r)
    (hv : ‖squeezedFibre r c z.2‖ < 1) :
    ContinuousAt (tubeCoordinates δ r c) z := by
  have hsymm : ContinuousAt (univUnitBall (E := R2)).symm (squeezedFibre r c z.2) :=
    univUnitBall.continuousAt_symm (mem_ball_zero_iff.2 hv)
  have hw : ContinuousAt
      (fun w : ℂ × ℂ => (beyondRadius δ w.2)⁻¹ • discCoordinate w.1) z :=
    ((((contDiffAt_beyondRadius hδ hδ1 hy).continuousAt.comp (f := Prod.snd) (x := z)
      continuousAt_snd).inv₀ (beyondRadius_pos hδ hδ1 _).ne').smul
        ((contDiffAt_discCoordinate hz).continuousAt.comp (f := Prod.fst) (x := z)
          continuousAt_fst))
  exact ((continuous_clamp.comp toComplex.symm.continuous).continuousAt.comp hw).prodMk
    (ContinuousAt.comp (g := (univUnitBall (E := R2)).symm) hsymm
      ((continuousAt_squeezedFibre hr hyr).comp (f := Prod.snd) continuousAt_snd))

/-- Beyond the ball the coordinates are inverse to the squeezed tube. -/
private theorem beyondTube_tubeCoordinates (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r) (hc : 0 < c)
    (hz : z.1 ∈ whitneyInterior) (hyr : ‖z.2‖ < r) (hv : ‖squeezedFibre r c z.2‖ < 1)
    (hh : upperHeight δ z.2 ≤ discHeight z.1) :
    beyondTube δ r ((tubeCoordinates δ r c z).1,
        c • univUnitBall (tubeCoordinates δ r c z).2) = z ∧
      (discHeight z.1 = upperHeight δ z.2 → ‖((tubeCoordinates δ r c z).1 : R2)‖ = 1) := by
  set p : ℂ × ℂ := ((beyondRadius δ z.2)⁻¹ • discCoordinate z.1, z.2)
  have hp : beyondWedge δ p = z := beyondWedge_surjective hδ hδ1 hz
  have hiff := upperHeight_le_discHeight_iff hδ hδ1 p
  rw [hp] at hiff
  have hnorm : ‖toComplex.symm p.1‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hiff.1.1 hh
  have h1 : ((tubeCoordinates δ r c z).1 : R2) = toComplex.symm p.1 := coe_clamp hnorm
  have h2 : univUnitBall (tubeCoordinates δ r c z).2 = squeezedFibre r c z.2 :=
    univUnitBall.right_inv (mem_ball_zero_iff.2 hv)
  have h3 : r • univUnitBall (c • squeezedFibre r c z.2) = toComplex.symm z.2 := by
    rw [squeezedFibre, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      univUnitBall.right_inv (mem_ball_of_norm_lt hr hyr), map_smul, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul]
  rw [h1, h2, beyondTube, h3, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
  exact ⟨hp, hiff.2.1⟩

variable {X : ClosedFour} {S : Set X.carrier} {κ : Type} [Finite κ]
  {F G : κ → SphereModel → X.carrier} {Φ : κ → ℂ × ℂ → X.carrier} {U N : κ → Set (ℂ × ℂ)}

/-- **Flat discs continued through the balls.** Flat discs in the exterior which over the circles
are squeezed tubes beyond the balls give open embeddings of neighbourhoods of the whole Whitney
discs, with disjoint images in `O`, the old models at the corners, which read `A` and `B` as the
sheets as soon as the old models do. -/
theorem exists_openEmbeddings_of_flatDiscs
    (hΦ : ∀ k, IsFullModel S (F k) (G k) (Φ k) (U k) (N k))
    (hdisj : Pairwise (Disjoint on fun k => Φ k '' U k)) (hsize : IsSmallSize Φ U N δ r)
    {e : κ → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → X.carrier}
    (he : ∀ k, Continuous (e k))
    (hinj : ∀ k, Injective (e k)) (hmem : ∀ k p, e k p ∈ exterior S Φ δ)
    (hedisj : Pairwise (Disjoint on fun k => range (e k))) {c : κ → ℝ} (hc : ∀ k, 0 < c k)
    (hrim : ∀ k, ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2),
      ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 →
      e k p = Φ k (beyondTube δ r (p.1, c k • univUnitBall p.2)))
    {O A B : Set X.carrier} (hSO : S ⊆ O) (hA : Disjoint S A) (hB : Disjoint S B)
    (hcores : ∀ k, ∀ z ∈ U k, (Φ k z ∈ A ↔ z ∈ sheet) ∧ (Φ k z ∈ B ↔ z ∈ sheet') ∧ Φ k z ∈ O) :
    ∃ (q : κ → ℂ × ℂ → X.carrier) (V : κ → Set (ℂ × ℂ)), (∀ k, IsOpen (V k)) ∧
      (∀ k, whitneyDisc ×ˢ ({0} : Set ℂ) ⊆ V k) ∧
      (∀ k, IsOpenEmbedding ((V k).domRestrict (q k))) ∧
      Pairwise (Disjoint on fun k => q k '' V k) ∧
      (∀ k, ∀ z ∈ V k, (q k z ∈ A ↔ z ∈ sheet)) ∧ (∀ k, ∀ z ∈ V k, (q k z ∈ B ↔ z ∈ sheet')) ∧
      (∀ k, MapsTo (q k) (V k) O) ∧
      ∀ k, EqOn (q k) (Φ k) {((-1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))} := by
  classical
  have hδ := hsize.pos
  have hδ1 := hsize.lt_one
  have hcap := hsize.closedWedge_subset
  have hr := hsize.tube_pos
  -- the compact part of the discs
  let P : Set (closedBall (0 : R2) 1 × R2) :=
    univ ×ˢ ((univUnitBall (E := R2)).symm '' closedBall 0 (1 / 2))
  have hP : IsCompact P := isCompact_univ.prod ((isCompact_closedBall _ _).image_of_continuousOn
    ((univUnitBall (E := R2)).continuousOn_symm.mono (closedBall_subset_ball (by norm_num))))
  let T : Set X.carrier := ⋃ k, e k '' P
  have hT : IsClosed T := (isCompact_iUnion fun k => hP.image (he k)).isClosed
  have hTS : T ⊆ S := by
    rintro _ hx
    obtain ⟨k, p, -, rfl⟩ := mem_iUnion.1 hx
    exact (hmem k p).1
  -- the three parts
  let D : Set ℂ := {x ∈ whitneyDisc | δ / 2 ≤ discHeight x}
  have hD : IsClosed D :=
    continuousOn_discHeight.preimage_isClosed_of_isClosed
      DiscEmbedding.isCompact_whitneyDisc.isClosed isClosed_Ici
  let Z : κ → Set (ℂ × ℂ) := fun k => (U k ∩ Φ k ⁻¹' Tᶜ) ∩ (Prod.fst ⁻¹' D)ᶜ
  have hZ : ∀ k, IsOpen (Z k) := fun k =>
    ((continuousOn_models hΦ k).isOpen_inter_preimage (hΦ k).isOpen_nhd hT.isOpen_compl).inter
      (hD.preimage continuous_fst).isOpen_compl
  have hsmall : ∀ k, ∃ ε > 0, ∀ y : ℂ, ‖y‖ < ε → ‖squeezedFibre r (c k) y‖ ≤ 1 / 2 := fun k => by
    have h : ∀ᶠ y in 𝓝 (0 : ℂ), ‖squeezedFibre r (c k) y‖ < 1 / 2 :=
      (continuousAt_squeezedFibre hr (by simpa using hr)).norm.eventually_lt_const
        (by simp [squeezedFibre])
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨ε, hε, fun y hy => (hsub (by simpa using hy)).le⟩
  choose ε hε hεv using hsmall
  let rad : κ → ℝ := fun k => min (min (δ / 2) r) (ε k)
  have hrad : ∀ k, 0 < rad k := fun k => lt_min (lt_min (half_pos hδ) hr) (hε k)
  let L : κ → Set (ℂ × ℂ) := fun k =>
    {z | z.1 ∈ whitneyInterior ∧ ‖z.2‖ < rad k ∧ lowerHeight δ z.2 < discHeight z.1}
  have hL : ∀ k, IsOpen (L k) := fun k => isOpen_iff_mem_nhds.2 fun z ⟨hz, hy, hlow⟩ => by
    have hh : ContinuousAt (fun w : ℂ × ℂ => discHeight w.1) z :=
      (contDiffAt_discHeight hz).continuousAt.comp (f := Prod.fst) continuousAt_fst
    have hl : Continuous fun w : ℂ × ℂ => lowerHeight δ w.2 := by
      simp only [lowerHeight]
      fun_prop
    filter_upwards [(isOpen_whitneyInterior.preimage continuous_fst).mem_nhds hz,
      continuous_snd.norm.continuousAt.eventually_lt_const hy,
      hl.continuousAt.eventually_lt hh hlow] with w h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let H : Set (ℂ × ℂ) := {z | z.1 ∈ whitneyInterior ∧ upperHeight δ z.2 ≤ discHeight z.1}
  let q : κ → ℂ × ℂ → X.carrier := fun k z =>
    if z ∈ H then e k (tubeCoordinates δ r (c k) z) else Φ k z
  let V : κ → Set (ℂ × ℂ) := fun k => L k ∪ Z k
  have hV : ∀ k, IsOpen (V k) := fun k => (hL k).union (hZ k)
  have hy : ∀ {k} {z : ℂ × ℂ}, z ∈ L k →
      ‖z.2‖ < δ / 2 ∧ ‖z.2‖ < r ∧ ‖squeezedFibre r (c k) z.2‖ ≤ 1 / 2 := fun {k z} hz =>
    ⟨hz.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      hz.2.1.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      hεv k _ (hz.2.1.trans_le (min_le_right _ _))⟩
  have hlt : ∀ {k} {z : ℂ × ℂ}, z ∈ L k → ‖squeezedFibre r (c k) z.2‖ < 1 := fun {k z} hz =>
    (hy hz).2.2.trans_lt one_half_lt_one
  have hBD : ∀ {z : ℂ × ℂ}, z ∈ H → z.1 ∈ D := fun {z} hz =>
    ⟨whitneyInterior_subset hz.1, (upperHeight_mem hδ.le _).1.trans hz.2⟩
  have hVB : ∀ {k} {z : ℂ × ℂ}, z ∈ V k → z ∈ H → z ∈ L k := fun {k z} hz hB =>
    hz.resolve_right fun h => h.2 (hBD hB)
  -- below the height the old model is one to one
  have hwedge : ∀ {k} {z : ℂ × ℂ}, z ∈ L k → z ∉ H → z ∈ wedge δ := fun {k z} hz hB => by
    refine ⟨hz.1, sub_neg.1 ?_⟩
    rw [sq_add_sub_eq (hy hz).1]
    exact mul_neg_of_neg_of_pos (sub_neg.2 (not_le.1 fun h => hB ⟨hz.1, h⟩)) (sub_pos.2 hz.2.2)
  have hsphere : ∀ {k} {z : ℂ × ℂ}, z ∈ L k → discHeight z.1 = upperHeight δ z.2 →
      z ∈ closedWedge δ := fun {k z} hz h => by
    refine ⟨whitneyInterior_subset hz.1, sub_nonpos.1 ?_⟩
    rw [sq_add_sub_eq (hy hz).1, h, sub_self, zero_mul]
  have hold : ∀ {k} {z : ℂ × ℂ}, z ∈ V k → z ∉ H → z ∈ U k ∧
      (z ∈ wedge δ ∨ Φ k z ∉ T) := fun {k z} hz hB => by
    rcases hz with hz | hz
    · exact ⟨hcap k (wedge_subset_closedWedge δ (hwedge hz hB)), Or.inl (hwedge hz hB)⟩
    · exact ⟨hz.1.1, Or.inr hz.1.2⟩
  -- beyond it the disc
  have hnew : ∀ {k} {z : ℂ × ℂ}, z ∈ L k → e k (tubeCoordinates δ r (c k) z) ∈ T := fun {k z} hz =>
    mem_iUnion.2 ⟨k, _, ⟨mem_univ _, _, mem_closedBall_zero_iff.2 (hy hz).2.2, rfl⟩, rfl⟩
  have hagree : ∀ {k} {z : ℂ × ℂ}, z ∈ L k → discHeight z.1 = upperHeight δ z.2 →
      e k (tubeCoordinates δ r (c k) z) = Φ k z := fun {k z} hz h => by
    obtain ⟨h1, h2⟩ := beyondTube_tubeCoordinates hδ hδ1 hr (hc k) hz.1 (hy hz).2.1 (hlt hz) h.ge
    rw [hrim k _ (h2 h), h1]
  have hcross : ∀ {j k} {a b : ℂ × ℂ}, a ∈ V j → a ∈ H → b ∈ V k → b ∉ H → q j a ≠ q k b :=
    fun {j k a b} ha haB hb hbB he' => by
      rw [show q j a = e j (tubeCoordinates δ r (c j) a) from if_pos haB,
        show q k b = Φ k b from if_neg hbB] at he'
      rcases (hold hb hbB).2 with h | h
      · exact (hmem j (tubeCoordinates δ r (c j) a)).2
          (mem_iUnion.2 ⟨k, b, h, he'.symm⟩)
      · exact h (he' ▸ hnew (hVB ha haB))
  have hqinj : ∀ k, InjOn (q k) (V k) := fun k a ha b hb hab => by
    by_cases haB : a ∈ H <;> by_cases hbB : b ∈ H
    · rw [show q k a = e k (tubeCoordinates δ r (c k) a) from if_pos haB,
        show q k b = e k (tubeCoordinates δ r (c k) b) from if_pos hbB] at hab
      have ha' := (beyondTube_tubeCoordinates hδ hδ1 hr (hc k) (hVB ha haB).1
        (hy (hVB ha haB)).2.1 (hlt (hVB ha haB)) haB.2).1
      rw [hinj k hab] at ha'
      exact ha'.symm.trans (beyondTube_tubeCoordinates hδ hδ1 hr (hc k) (hVB hb hbB).1
        (hy (hVB hb hbB)).2.1 (hlt (hVB hb hbB)) hbB.2).1
    · exact absurd hab (hcross ha haB hb hbB)
    · exact absurd hab.symm (hcross hb hbB ha haB)
    · exact (hΦ k).injOn (hold ha haB).1 (hold hb hbB).1
        (by rwa [show q k a = Φ k a from if_neg haB, show q k b = Φ k b from if_neg hbB] at hab)
  have hqc : ∀ k, ContinuousOn (q k) (V k) := fun k z hz => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hzB : z ∈ H
    swap
    · have hev : ∀ᶠ w in 𝓝 z, w ∉ H := by
        rcases hz with hz | hz
        · filter_upwards [(isOpen_wedge δ).mem_nhds (hwedge hz hzB), (hL k).mem_nhds hz]
            with w hw hwL hwB
          have h0 := sub_neg.2 hw.2
          rw [sq_add_sub_eq (hy hwL).1] at h0
          exact h0.not_ge (mul_nonneg (sub_nonneg.2 hwB.2) (sub_pos.2 hwL.2.2).le)
        · filter_upwards [(hZ k).mem_nhds hz] with w hw hwB
          exact hw.2 (hBD hwB)
      exact (((continuousOn_models hΦ k).continuousAt
        ((hΦ k).isOpen_nhd.mem_nhds (hold hz hzB).1))).congr
          (hev.mono fun w hw => (if_neg hw).symm)
    have hzL := hVB hz hzB
    have hG : ContinuousAt (fun w => e k (tubeCoordinates δ r (c k) w)) z :=
      (he k).continuousAt.comp
        (continuousAt_tubeCoordinates hδ hδ1 hr hzL.1 (hy hzL).1 (hy hzL).2.1 (hlt hzL))
    rcases eq_or_lt_of_le hzB.2 with h | h
    · rw [ContinuousAt, show q k z = e k (tubeCoordinates δ r (c k) z) from if_pos hzB]
      refine Tendsto.if ?_ ?_
      · exact hG.tendsto.mono_left inf_le_left
      · rw [hagree hzL h.symm]
        exact ((continuousOn_models hΦ k).continuousAt ((hΦ k).isOpen_nhd.mem_nhds
          (hcap k (hsphere hzL h.symm)))).tendsto.mono_left inf_le_left
    · refine hG.congr ?_
      have hh : ContinuousAt (fun w : ℂ × ℂ => discHeight w.1) z :=
        (contDiffAt_discHeight hzL.1).continuousAt.comp (f := Prod.fst) continuousAt_fst
      have hu : Continuous fun w : ℂ × ℂ => upperHeight δ w.2 := by
        simp only [upperHeight]
        fun_prop
      filter_upwards [(hL k).mem_nhds hzL, hu.continuousAt.eventually_lt hh h] with w hwL hw
      exact (if_pos ⟨hwL.1, hw.le⟩).symm
  have hopen : ∀ k, IsOpenEmbedding ((V k).domRestrict (q k)) := fun k => by
    have hc := continuousOn_iff_continuous_domRestrict.1 (hqc k)
    have hi := injOn_iff_injective.1 (hqinj k)
    refine .of_continuous_injective_isOpenMap hc hi
      (Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ × ℂ) (F := EuclideanSpace ℝ (Fin 4))
        (H := EuclideanHalfSpace 4) (by simp [Complex.finrank_real_complex]) (ι := Subtype.val)
        continuous_subtype_val
        Subtype.val_injective (fun p => ?_) (fun x => ⟨chartAt (EuclideanHalfSpace 4) x,
          mem_chart_source _ x⟩) hc hi)
    have : Nonempty ↥(V k) := ⟨p⟩
    exact ⟨IsOpenEmbedding.toOpenPartialHomeomorph _ (hV k).isOpenEmbedding_subtypeVal, by simp⟩
  have hform : ∀ k, ∀ z ∈ V k, (q k z ∈ A ↔ z ∈ sheet) ∧ (q k z ∈ B ↔ z ∈ sheet') ∧ q k z ∈ O :=
    fun k z hz => by
      by_cases hzH : z ∈ H
      · rw [show q k z = _ from if_pos hzH]
        have hs := (hmem k (tubeCoordinates δ r (c k) z)).1
        have hn := notMem_sheets_of_fst_mem hzH.1
        exact ⟨iff_of_false (disjoint_left.1 hA hs) fun h => hn (Or.inl h),
          iff_of_false (disjoint_left.1 hB hs) fun h => hn (Or.inr h), hSO hs⟩
      · rw [show q k z = _ from if_neg hzH]
        exact hcores k z (hold hz hzH).1
  refine ⟨q, V, hV, fun k => ?_, hopen, fun j k hjk => ?_, fun k z hz => (hform k z hz).1,
    fun k z hz => (hform k z hz).2.1, fun k z hz => (hform k z hz).2.2, fun k z hz => ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    rcases mem_edge_or_mem_interior hx with h | h
    · refine Or.inr ⟨⟨(hΦ k).edge_subset ⟨h, rfl⟩, fun hc =>
        ((hΦ k).mem_iff _ ((hΦ k).subset ((hΦ k).edge_subset ⟨h, rfl⟩))).1 (hTS hc)
          (edge_subset_sheets ⟨h, rfl⟩)⟩, fun hc : x ∈ D => ?_⟩
      have h0 : discHeight x = 0 :=
        discHeight_of_notMem fun hi => h.2.elim hi.1.ne' hi.2.ne
      linarith [hc.2, h0]
    · exact Or.inl ⟨h, by simpa using hrad k,
        by simpa [lowerHeight_zero hδ.le] using discHeight_pos_iff.2 h⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    by_cases haB : a ∈ H <;> by_cases hbB : b ∈ H
    · exact disjoint_left.1 (hedisj hjk) ⟨_, rfl⟩
        ⟨tubeCoordinates δ r (c k) b, by rwa [show q k b = _ from if_pos hbB,
          show q j a = _ from if_pos haB] at hab⟩
    · exact hcross ha haB hb hbB hab.symm
    · exact hcross hb hbB ha haB hab
    · exact disjoint_left.1 (hdisj hjk) ⟨a, (hold ha haB).1, rfl⟩
        ⟨b, (hold hb hbB).1, by rwa [show q k b = _ from if_neg hbB,
          show q j a = _ from if_neg haB] at hab⟩
  · refine if_neg fun hzH => notMem_sheets_of_fst_mem hzH.1 (Or.inl ?_)
    have hcorner : z ∈ sheet ∩ sheet' := by rwa [DiscEmbedding.sheet_inter_sheet']
    exact hcorner.1

end SimplyConnectedFour
