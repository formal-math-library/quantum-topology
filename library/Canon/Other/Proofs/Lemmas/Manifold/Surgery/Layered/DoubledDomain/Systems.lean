import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Criteria
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelCollar
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.RimCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Segments
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Sheets
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LayeredSetting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Maximal

/-!
# Settings on doubles of discs with holes

On the double of a disc with holes the rims of the holes bound the flat holes, above, and the
doubled segments from the holes to the outer circle bound discs below. Each meets its partner
once, and off the rims the surface is planar, so they are dual maximal cut systems.

## Main definitions

* `HoledDisc.high k`, `HoledDisc.low k`: the curves;
* `HoledDisc.highVertex`, `HoledDisc.lowVertex`;
* `HoledDisc.layeredSetting`: the double with a collar as a setting.

## Main results

* `exists_layeredSetting`: there is a setting of every genus.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

namespace HoledDisc

variable {g : ℕ} (D : HoledDisc g)

/-- The bounded zero set is compact. -/
instance : CompactSpace D.Surface := RegularFunction.compactSpace_zeroSet D.isBounded_zeroSet

/-- The surface is connected. -/
instance : ConnectedSpace D.Surface := D.connectedSpace_surface

/-- The flat disc filling the hole. -/
def holeDisc (k : Fin g) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (D.centre k + D.holeRadius k • w) 0

/-- Its left inverse. -/
def holeDiscInv (k : Fin g) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (D.holeRadius k)⁻¹ • (planar x - D.centre k)

/-- The flat disc is smooth. -/
theorem contDiff_holeDisc (k : Fin g) : ContDiff ℝ ∞ (D.holeDisc k) :=
  contDiff_spacePoint.comp ((contDiff_const.add (contDiff_id.const_smul _)).prodMk contDiff_const)

/-- The left inverse is smooth. -/
theorem contDiff_holeDiscInv (k : Fin g) : ContDiff ℝ ∞ (D.holeDiscInv k) :=
  (planar.contDiff.sub contDiff_const).const_smul _

/-- The left inverse inverts. -/
theorem leftInverse_holeDiscInv (k : Fin g) : LeftInverse (D.holeDiscInv k) (D.holeDisc k) :=
  fun w => by simp [holeDiscInv, holeDisc, (D.holeRadius_pos k).ne']

/-- A point of the flat disc is in the hole. -/
theorem norm_planar_holeDisc (k : Fin g) (w : ℂ) :
    ‖planar (D.holeDisc k w) - D.centre k‖ = D.holeRadius k * ‖w‖ := by
  rw [holeDisc, planar_spacePoint, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (D.holeRadius_pos k)]

/-- The rim is on the surface. -/
theorem height_holeDisc (k : Fin g) (w : ℂ) (hw : ‖w‖ = 1) :
    D.regularFunction.toFun (D.holeDisc k w) = 0 := by
  classical
  show D.height _ = 0
  have h := D.norm_planar_holeDisc k w
  rw [holeDisc, planar_spacePoint, hw, mul_one] at h
  rw [holeDisc, height_spacePoint, potential,
    Finset.prod_eq_zero (Finset.mem_univ (some k)) (by
      show ‖_‖ ^ 2 - _ = (0 : ℝ)
      rw [h, sub_self])]
  simp

/-- The function is positive inside the flat disc. -/
theorem height_holeDisc_pos (k : Fin g) (w : ℂ) (hw : ‖w‖ < 1) :
    0 < D.regularFunction.toFun (D.holeDisc k w) := by
  show 0 < D.height _
  have hn : ¬ 0 ≤ D.potential (planar (D.holeDisc k w)) := fun h => by
    have := (D.potential_nonneg_iff.1 h).2 k
    rw [D.norm_planar_holeDisc] at this
    nlinarith [D.holeRadius_pos k]
  rw [holeDisc, planar_spacePoint] at hn
  rw [holeDisc, height_spacePoint]
  linarith [not_le.1 hn]

/-- The rim of a hole on the surface. -/
def high (k : Fin g) : SimpleClosedCurve (𝓡 2) D.Surface :=
  D.regularFunction.rimCurve (D.holeDisc k) (D.holeDiscInv k) (D.contDiff_holeDisc k)
    (D.contDiff_holeDiscInv k) (D.leftInverse_holeDiscInv k) (D.height_holeDisc k)

/-- The rim of the disc over a segment is on the surface. -/
theorem height_segmentDisc_rim (k : Fin g) (w : ℂ) (hw : ‖w‖ = 1) :
    D.regularFunction.toFun (D.segmentDisc k w) = 0 := by
  show D.height _ = 0
  rw [D.height_segmentDisc k hw.le, hw]
  ring

/-- The doubled segment on the surface. -/
def low (k : Fin g) : SimpleClosedCurve (𝓡 2) D.Surface :=
  D.regularFunction.rimCurve (D.segmentDisc k) (D.segmentDiscInv k) (D.contDiff_segmentDisc k)
    (D.contDiff_segmentDiscInv k) (D.leftInverse_segmentDiscInv k) (D.height_segmentDisc_rim k)

/-- The rim of a hole is where the surface is over that circle. -/
theorem mem_range_high_iff {k : Fin g} {x : D.Surface} : x ∈ (D.high k).range ↔
    ‖planar (RegularFunction.incl x) - D.centre k‖ = D.holeRadius k := by
  rw [high, RegularFunction.mem_range_rimCurve]
  constructor
  · rintro ⟨w, hw, hx⟩
    rw [← hx, D.norm_planar_holeDisc, hw, mul_one]
  · intro h
    classical
    have hz : RegularFunction.incl x 2 = 0 := by
      have hΦ : D.potential (planar (RegularFunction.incl x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (some k)) (by simp [factor, h])
      have h0 := D.potential_planar (RegularFunction.toFun_incl x)
      rw [hΦ] at h0
      simpa using h0.symm
    refine ⟨D.holeDiscInv k (RegularFunction.incl x), ?_, ?_⟩
    · rw [holeDiscInv, norm_smul, h, norm_inv, Real.norm_eq_abs, abs_of_pos (D.holeRadius_pos k),
        inv_mul_cancel₀ (D.holeRadius_pos k).ne']
    · rw [holeDisc, holeDiscInv, smul_inv_smul₀ (D.holeRadius_pos k).ne', add_sub_cancel, ← hz,
        spacePoint_planar]

/-- A point of a doubled segment is over the segment. -/
theorem planar_of_mem_range_low {k : Fin g} {x : D.Surface} (h : x ∈ (D.low k).range) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ D.segmentDisc k w = RegularFunction.incl x ∧
      planar (RegularFunction.incl x) =
        D.segmentPoint k (D.segmentMid k + D.segmentHalf k * w.re) := by
  obtain ⟨w, hw, hx⟩ := RegularFunction.mem_range_rimCurve.1 h
  exact ⟨w, hw, hx, by rw [← hx, segmentDisc, planar_spacePoint]⟩

/-- The rims are apart. -/
theorem pairwise_disjoint_high : Pairwise fun i j => Disjoint (D.high i).range (D.high j).range :=
  fun i j hij => disjoint_left.2 fun x hi hj => by
    rw [D.mem_range_high_iff] at hi hj
    have h := norm_sub_le_norm_sub_add_norm_sub (D.centre i) (planar (RegularFunction.incl x))
      (D.centre j)
    rw [norm_sub_rev (D.centre i) (planar (RegularFunction.incl x)), hi, hj] at h
    linarith [D.holeRadius_add_lt_norm hij]

/-- The doubled segments are apart. -/
theorem pairwise_disjoint_low : Pairwise fun i j => Disjoint (D.low i).range (D.low j).range :=
  fun i j hij => disjoint_left.2 fun x hi hj => by
    obtain ⟨v, -, -, hv⟩ := D.planar_of_mem_range_low hi
    obtain ⟨w, -, -, hw⟩ := D.planar_of_mem_range_low hj
    have h1 := D.im_segmentPoint i (D.segmentMid i + D.segmentHalf i * v.re)
    have h2 := D.im_segmentPoint j (D.segmentMid j + D.segmentHalf j * w.re)
    rw [← hv] at h1
    rw [← hw] at h2
    have h3 : ((D.centre i - D.centre j) * conj D.dir).im = 0 := by
      rw [show D.centre i - D.centre j = (planar (RegularFunction.incl x) - D.centre j) -
        (planar (RegularFunction.incl x) - D.centre i) by ring, sub_mul, Complex.sub_im, h1, h2,
        sub_zero]
    have := D.spread i j hij
    rw [h3, abs_zero] at this
    linarith [D.holeRadius_pos i, D.holeRadius_pos j]

/-- A doubled segment misses the rims of the other holes. -/
theorem disjoint_low_high {i j : Fin g} (h : i ≠ j) :
    Disjoint (D.low i).range (D.high j).range := disjoint_left.2 fun x hi hj => by
  obtain ⟨w, -, -, hw⟩ := D.planar_of_mem_range_low hi
  rw [D.mem_range_high_iff, hw] at hj
  exact (D.holeRadius_lt_norm_segmentPoint_sub h _).ne' hj

/-- A point of a doubled segment on the rim of its hole is the near end of the segment. -/
theorem eq_neg_one_of_segmentDisc_mem {k : Fin g} {w : ℂ} (hw : ‖w‖ = 1)
    (h : ‖planar (D.segmentDisc k w) - D.centre k‖ = D.holeRadius k) : w = -1 := by
  rw [segmentDisc, planar_spacePoint, segmentPoint, add_sub_cancel_left, norm_mul, D.norm_dir,
    mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  have hm := (D.segmentMid_add_mem k hw.le).1
  rw [abs_of_pos ((D.holeRadius_pos k).trans_le hm)] at h
  have hre : w.re = -1 := by
    refine mul_left_cancel₀ (D.segmentHalf_pos k).ne' ?_
    simp only [segmentMid, segmentHalf] at h ⊢
    linarith
  have hsq := Complex.sq_norm w
  rw [hw, Complex.normSq_apply, hre] at hsq
  exact Complex.ext (by simpa using hre) (by
    have : w.im * w.im = 0 := by linarith
    simpa using mul_self_eq_zero.1 this)

/-- A rim runs horizontally. -/
theorem deriv_incl_high_two (k : Fin g) (t : ℝ) :
    deriv (fun r => RegularFunction.incl (D.high k r)) t 2 = 0 := by
  set F : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => D.holeDisc k (RegularFunction.unitLoop r)
  have hF : DifferentiableAt ℝ F t :=
    ((D.contDiff_holeDisc k).comp RegularFunction.contDiff_unitLoop).differentiable (by simp) t
  have e : (fun r => F r 2) = fun _ => (0 : ℝ) := funext fun r => spacePoint_two _ _
  have h : HasDerivAt (fun r => F r 2) (deriv F t 2) t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).comp_hasDerivAt t hF.hasDerivAt
  rw [e] at h
  exact h.unique (hasDerivAt_const t (0 : ℝ))

/-- A doubled segment crosses the height zero at speed not zero at the near end. -/
theorem deriv_incl_low_two_ne_zero (k : Fin g) {s : ℝ}
    (hw : RegularFunction.unitLoop s = -1) :
    deriv (fun r => RegularFunction.incl (D.low k r)) s 2 ≠ 0 := by
  set F : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => D.segmentDisc k (RegularFunction.unitLoop r)
  have hF : DifferentiableAt ℝ F s :=
    ((D.contDiff_segmentDisc k).comp RegularFunction.contDiff_unitLoop).differentiable (by simp) s
  have hsin : HasDerivAt (fun r => (RegularFunction.unitLoop r).im) (-(2 * Real.pi)) s := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (RegularFunction.hasDerivAt_unitLoop s)
    simpa [comp_def, hw] using this
  set φ : ℝ → ℝ := fun r =>
    D.segmentScale k (D.segmentMid k + D.segmentHalf k * (RegularFunction.unitLoop r).re)
  have hφd : DifferentiableAt ℝ φ s := ((D.contDiff_segmentScale k).comp (contDiff_const.add
    (contDiff_const.mul (Complex.reCLM.contDiff.comp RegularFunction.contDiff_unitLoop)))
    ).differentiable (by simp) s
  have e : (fun r => F r 2) = fun r => (RegularFunction.unitLoop r).im * φ r :=
    funext fun r => spacePoint_two _ _
  have h0 : HasDerivAt (fun r => F r 2) (deriv F s 2) s :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).comp_hasDerivAt s hF.hasDerivAt
  rw [e] at h0
  have h : deriv F s 2 =
      -(2 * Real.pi) * φ s + (RegularFunction.unitLoop s).im * deriv φ s :=
    h0.unique (hsin.mul hφd.hasDerivAt)
  change deriv F s 2 ≠ 0
  rw [h, show (RegularFunction.unitLoop s).im = 0 by rw [hw]; simp, zero_mul, add_zero]
  exact mul_ne_zero (neg_ne_zero.2 Real.two_pi_pos.ne') (D.segmentScale_pos k _).ne'

/-- The doubled segment and the rim of its hole cross once. -/
theorem meetsOnce_low_high (k : Fin g) : (D.low k).MeetsOnce (D.high k) := by
  constructor
  · intro s t hst
    refine RegularFunction.span_velocity_eq_top hst ?_
    have hw : RegularFunction.unitLoop s = -1 := by
      refine D.eq_neg_one_of_segmentDisc_mem (k := k) (RegularFunction.norm_unitLoop s) ?_
      have hm : (D.low k).toFun s ∈ (D.high k).range := ⟨t, hst.symm⟩
      rw [D.mem_range_high_iff] at hm
      simpa only [low, RegularFunction.incl_rimCurve] using hm
    have hu2 := D.deriv_incl_low_two_ne_zero k hw
    have hv2 := D.deriv_incl_high_two k t
    have hv0 := RegularFunction.deriv_incl_ne_zero (D.high k) t
    rw [linearIndependent_fin2]
    refine ⟨hv0, fun a ha => hu2 ?_⟩
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) ha
    simpa [hv2] using this.symm
  · rw [ncard_eq_one]
    refine ⟨⟨D.segmentDisc k (-1), D.height_segmentDisc_rim k _ (by simp)⟩, ?_⟩
    ext x
    constructor
    · rintro ⟨hl, hh⟩
      obtain ⟨w, hw, hx, -⟩ := D.planar_of_mem_range_low hl
      rw [D.mem_range_high_iff, ← hx] at hh
      obtain rfl := D.eq_neg_one_of_segmentDisc_mem hw hh
      exact RegularFunction.isEmbedding_incl.injective hx.symm
    · rintro rfl
      refine ⟨RegularFunction.mem_range_rimCurve.2 ⟨-1, by simp, rfl⟩,
        D.mem_range_high_iff.2 ?_⟩
      change ‖planar (D.segmentDisc k (-1)) - _‖ = _
      have e : D.segmentMid k + D.segmentHalf k * (-1 : ℂ).re = D.holeRadius k := by
        simp only [segmentMid, segmentHalf, Complex.neg_re, Complex.one_re]
        ring
      rw [segmentDisc, planar_spacePoint, e, segmentPoint, add_sub_cancel_left, norm_mul,
        D.norm_dir, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D.holeRadius_pos k)]

/-- The rims cut the surface to a connected one. -/
theorem isCutSystem_high (o : ManifoldOrientation (𝓡 2) D.Surface) : IsCutSystem D.high :=
  isCutSystem_of_meetsOnce o D.pairwise_disjoint_high
    (fun k => ⟨(D.meetsOnce_low_high k).1.symm, by rw [inter_comm]; exact (D.meetsOnce_low_high k).2⟩)
    fun _ _ h => (D.disjoint_low_high h.symm).symm

/-- The doubled segments cut the surface to a connected one. -/
theorem isCutSystem_low (o : ManifoldOrientation (𝓡 2) D.Surface) : IsCutSystem D.low :=
  isCutSystem_of_meetsOnce o D.pairwise_disjoint_low D.meetsOnce_low_high
    fun _ _ h => D.disjoint_low_high h

/-- The surface off the rims is the part over the open domain off the holes. -/
theorem compl_iUnion_high : (⋃ k, (D.high k).range)ᶜ = D.offRims := by
  ext x
  simp only [mem_compl_iff, mem_iUnion, not_exists, D.mem_range_high_iff, offRims, mem_ofPred_eq]
  refine forall_congr' fun k => ⟨fun h => lt_of_le_of_ne ?_ (Ne.symm h), fun h => h.ne'⟩
  refine (D.potential_nonneg_iff.1 ?_).2 k
  rw [D.potential_planar (RegularFunction.toFun_incl x)]
  positivity

/-- No further curve fits beside the rims. -/
theorem not_isPreconnected_high (o : ManifoldOrientation (𝓡 2) D.Surface)
    (γ : SimpleClosedCurve (𝓡 2) D.Surface) (hγ : ∀ k, Disjoint (D.high k).range γ.range) :
    ¬ IsPreconnected ((⋃ k, (D.high k).range)ᶜ \ γ.range) := by
  intro hpre
  have hsub : γ.range ⊆ (⋃ k, (D.high k).range)ᶜ := fun x hx hx' => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
    exact disjoint_left.1 (hγ k) hk hx
  have hne : ((⋃ k, (D.high k).range)ᶜ \ γ.range).Nonempty := by
    rw [nonempty_iff_ne_empty, ne_eq, sdiff_eq_empty]
    intro h
    have hint : interior γ.range = ∅ :=
      interior_eq_empty_of_subset_curves (I := 𝓡 2) (ι := Unit) (γ := fun _ => γ.toFun)
        (s := fun _ => univ) (by simp)
        (fun _ t _ => (γ.contMDiff_toFun t).of_le (by simp))
        (by simp [SimpleClosedCurve.range, image_univ, iUnion_const])
    obtain ⟨z, hz⟩ := (D.isCutSystem_high o).2.nonempty
    exact (eq_empty_iff_forall_notMem.1 hint z) (interior_maximal h
      (isClosed_iUnion_of_finite fun k => (D.high k).isCompact_range.isClosed).isOpen_compl hz)
  rw [D.compl_iUnion_high] at hpre hsub hne
  obtain ⟨f, hf, hfi, hfr⟩ := γ.exists_circleMap
  have hmem : ∀ z, f z ∈ D.offRims := fun z => hsub (hfr ▸ mem_range_self z)
  refine not_isConnected_compl_range_of_planar_holes D.isEmbedding_toSphere
    D.compl_range_toSphere (fun q => D.isPreconnected_capDisc q.1 q.2)
    (fun q => D.capDisc_inter_closure_nonempty q.1 q.2)
    (f := fun z => (⟨f z, hmem z⟩ : D.offRims)) (hf.subtype_mk _)
    (fun z z' h => hfi (congrArg Subtype.val h)) ?_
  have himg : Subtype.val '' (range fun z => (⟨f z, hmem z⟩ : D.offRims))ᶜ =
      D.offRims \ γ.range := by
    ext w
    constructor
    · rintro ⟨⟨w, hw⟩, hne', rfl⟩
      exact ⟨hw, fun h => hne' (by rw [← hfr] at h; obtain ⟨z, rfl⟩ := h; exact ⟨z, rfl⟩)⟩
    · rintro ⟨hw, hne'⟩
      exact ⟨⟨w, hw⟩, fun ⟨z, hz⟩ => hne' (hfr ▸ ⟨z, congrArg Subtype.val hz⟩), rfl⟩
  rw [← himg] at hne hpre
  exact ⟨image_nonempty.1 hne, Topology.IsInducing.subtypeVal.isPreconnected_image.1 hpre⟩

/-- The rims as a maximal cut system. -/
def highVertex (o : ManifoldOrientation (𝓡 2) D.Surface) : CutVertex g D.Surface :=
  ⟨D.high, D.isCutSystem_high o, D.not_isPreconnected_high o⟩

/-- The doubled segments as a maximal cut system. -/
def lowVertex (o : ManifoldOrientation (𝓡 2) D.Surface) : CutVertex g D.Surface :=
  CutVertex.ofCutSystem o (D.highVertex o) (D.isCutSystem_low o)

/-- The setting of the double with an oriented collar along which the function changes sign. -/
def layeredSetting (C : D.regularFunction.LevelCollar) (o : ManifoldOrientation (𝓡 2) D.Surface)
    (ho : IsOrientationPreserving (o.prod ManifoldOrientation.real) (standardOrientation 3)
      C.toFun) : LayeredSetting g where
  surface := { carrier := D.Surface, orientation := o }
  connectedSpace := D.connectedSpace_surface
  collar := C.layerCollar
  preservesOrientation := ho
  lowSide := D.regularFunction.lowSide
  isSideCollar := C.isSideCollar
  low := D.lowVertex o
  high := D.highVertex o
  meetsOnce := D.meetsOnce_low_high
  disjoint _ _ h := D.disjoint_low_high h
  boundDisjointDiscsIn_low := by
    refine ⟨fun k => {x | ((planar x - D.centre k) * conj D.dir).im = 0},
      fun i j hij => disjoint_left.2 fun x (hi : _ = (0 : ℝ)) (hj : _ = (0 : ℝ)) => ?_,
      fun k => ?_⟩
    · have := D.spread i j hij
      rw [show D.centre i - D.centre j = (planar x - D.centre j) - (planar x - D.centre i) by ring,
        sub_mul, Complex.sub_im, hi, hj, sub_zero, abs_zero] at this
      linarith [D.holeRadius_pos i, D.holeRadius_pos j]
    · have himg : (fun p => C.layerCollar.toFun (p, 0)) '' (D.low k).range =
          RegularFunction.incl '' (D.low k).range := C.image_zero _
      refine ⟨?_, ?_⟩
      · show (fun p => C.layerCollar.toFun (p, 0)) '' (D.low k).range ⊆ _
        rw [himg]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨w, -, -, hw⟩ := D.planar_of_mem_range_low hx
        show ((planar _ - _) * _).im = 0
        rw [hw]
        exact D.im_segmentPoint k _
      · show BoundsSmoothDiscIn _ ((fun p => C.layerCollar.toFun (p, 0)) '' (D.low k).range)
        rw [himg]
        refine RegularFunction.boundsDiscIn_rimCurve fun w hw => ⟨?_, ?_⟩
        · show D.height _ < 0
          rw [D.height_segmentDisc k hw.le]
          have hq := D.segmentRest_pos k (D.segmentMid_add_mem k hw.le)
          have := D.segmentHalf_pos k
          have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
          nlinarith [mul_pos (pow_pos ‹0 < D.segmentHalf k› 2) hq]
        · show ((planar _ - _) * _).im = 0
          rw [segmentDisc, planar_spacePoint]
          exact D.im_segmentPoint k _
  boundDisjointDiscsIn_high := by
    refine ⟨fun k => {x | ‖planar x - D.centre k‖ ≤ D.holeRadius k},
      fun i j hij => disjoint_left.2 fun x (hi : ‖planar x - D.centre i‖ ≤ D.holeRadius i)
        (hj : ‖planar x - D.centre j‖ ≤ D.holeRadius j) => ?_, fun k => ?_⟩
    · have h := norm_sub_le_norm_sub_add_norm_sub (D.centre i) (planar x) (D.centre j)
      rw [norm_sub_rev (D.centre i) (planar x)] at h
      linarith [D.holeRadius_add_lt_norm hij]
    · have himg : (fun p => C.layerCollar.toFun (p, 0)) '' (D.high k).range =
          RegularFunction.incl '' (D.high k).range := C.image_zero _
      refine ⟨?_, ?_⟩
      · show (fun p => C.layerCollar.toFun (p, 0)) '' (D.high k).range ⊆ _
        rw [himg]
        rintro _ ⟨x, hx, rfl⟩
        exact (D.mem_range_high_iff.1 hx).le
      · show BoundsSmoothDiscIn _ ((fun p => C.layerCollar.toFun (p, 0)) '' (D.high k).range)
        rw [himg]
        refine RegularFunction.boundsDiscIn_rimCurve fun w hw =>
          ⟨D.regularFunction.setOf_pos_subset (D.height_holeDisc_pos k w hw), ?_⟩
        show ‖_‖ ≤ _
        rw [D.norm_planar_holeDisc]
        exact mul_le_of_le_one_right (D.holeRadius_pos k).le hw.le

end HoledDisc

/-- There is a setting of layered links of every genus. -/
theorem exists_layeredSetting (g : ℕ) : Nonempty (LayeredSetting g) := by
  let D : HoledDisc g :=
    { radius := 3 * g + 1
      centre := fun k => ((3 * (k : ℕ) : ℕ) : ℂ)
      holeRadius := fun _ => 1 / 2
      dir := Complex.I
      radius_pos := by positivity
      norm_dir := Complex.norm_I
      holeRadius_pos := fun _ => one_half_pos
      norm_centre_add_lt := fun k => by
        rw [Complex.norm_natCast]
        have : ((3 * (k : ℕ) : ℕ) : ℝ) ≤ 3 * g := by exact_mod_cast (by omega)
        linarith
      spread := fun k l h => by
        have h1 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (l : ℕ)| := by
          rcases lt_or_gt_of_ne (fun e : (k : ℕ) = l => h (Fin.ext e)) with h' | h'
          · have : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h'
            exact le_abs.2 (.inr (by linarith))
          · have : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h'
            exact le_abs.2 (.inl (by linarith))
        simp [← mul_sub]
        linarith }
  obtain ⟨C⟩ := D.regularFunction.nonempty_levelCollar D.isBounded_zeroSet
  obtain ⟨o, ho⟩ := C.exists_orientation
  exact ⟨D.layeredSetting C o ho⟩

end Canon
