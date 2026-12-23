/-
The open piece of a collar as a manifold with cylindrical ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.EndPiece
import Canon.Lemmas.SeibergWitten.Cylinder.EndEstimate
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat.Identification

/-!
# The ends of the piece

On a compact manifold with a collar, the piece without the middle torus, with the frame whose
length towards that torus is infinite, has a cylindrical end on each side: the exhaustion is the
arclength of the ends, cut off outside the collar.  For every bound on the exhaustion the
identifications with long necks are defined there once the neck is long enough.  An open and
closed part of a manifold with a cylindrical end, such as one side of the torus, has one as well.

## Main definitions

* `SeibergWitten.Cylinder.endExhaustion`: the exhaustion.

## Main results

* `SeibergWitten.Cylinder.IsCollar.isCylindricalEnd_endExhaustion`: the ends.
* `SeibergWitten.Cylinder.IsCylindricalEnd.opens`: open and closed parts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace SeibergWitten.Cylinder

/-- Zero up to `0`, the shift `s - 1` from `1` on, and negative or zero in between. -/
private def endRamp (s : ℝ) : ℝ := (s - 1) * Real.smoothTransition s

private theorem contDiff_endRamp : ContDiff ℝ ∞ endRamp :=
  (contDiff_id.sub contDiff_const).mul Real.smoothTransition.contDiff

private theorem endRamp_of_nonpos {s : ℝ} (hs : s ≤ 0) : endRamp s = 0 := by
  rw [endRamp, Real.smoothTransition.zero_of_nonpos hs, mul_zero]

private theorem endRamp_of_one_le {s : ℝ} (hs : 1 ≤ s) : endRamp s = s - 1 := by
  rw [endRamp, Real.smoothTransition.one_of_one_le hs, mul_one]

private theorem one_lt_of_endRamp_pos {s : ℝ} (hs : 0 < endRamp s) : 1 < s := by
  by_contra h
  exact absurd hs (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (Real.smoothTransition.nonneg _)))

/-- The arclength of the ends grows towards `0`. -/
theorem endCoord_le_endCoord {s t : ℝ} (hs : 0 < |s|) (h : |s| ≤ |t|) :
    endCoord t ≤ endCoord s := by
  have h1 := Real.log_le_log hs h
  rw [Real.log_abs, Real.log_abs] at h1
  simp only [endCoord]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

/-- The exhaustion of the piece: on the collar the arclength of the ends from a fixed point on,
zero near the ends of the collar and outside. -/
def endExhaustion (U : Set M) (τ : M → ℝ) : M → ℝ :=
  U.indicator fun y => endRamp (endCoord (τ y) - endCoord (1 / 4))

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
/-- Outside the middle half of the collar the exhaustion vanishes. -/
theorem endExhaustion_eq_zero {x : M} (hx : x ∈ U → 1 / 4 ≤ |τ x|) :
    endExhaustion U τ x = 0 := by
  by_cases h : x ∈ U
  · rw [endExhaustion, indicator_of_mem h]
    refine endRamp_of_nonpos (sub_nonpos.2 (endCoord_le_endCoord (by norm_num) ?_))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact hx h
  · exact indicator_of_notMem h _

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
/-- Far in, the exhaustion is the arclength. -/
theorem endExhaustion_eq {x : M} (hx : x ∈ U) (h : endCoord (1 / 4) + 1 ≤ endCoord (τ x)) :
    endExhaustion U τ x = endCoord (τ x) - endCoord (1 / 4) - 1 := by
  rw [endExhaustion, indicator_of_mem hx, endRamp_of_one_le (by linarith)]

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
/-- Where the exhaustion is positive one is in the middle half of the collar, and it is the
arclength. -/
theorem endExhaustion_pos {x : M} (hx : 0 < endExhaustion U τ x) :
    x ∈ U ∧ |τ x| < 1 / 4 ∧ endCoord (1 / 4) + 1 < endCoord (τ x) := by
  have hU : x ∈ U := by
    by_contra h
    rw [endExhaustion, indicator_of_notMem h] at hx
    exact lt_irrefl _ hx
  refine ⟨hU, ?_, ?_⟩
  · by_contra h
    rw [endExhaustion_eq_zero fun _ => not_lt.1 h] at hx
    exact lt_irrefl _ hx
  · rw [endExhaustion, indicator_of_mem hU] at hx
    linarith [one_lt_of_endRamp_pos hx]

namespace IsCollar

variable (hU : IsCollar he u U τ)
include hU

/-- The exhaustion is smooth on the piece. -/
theorem contMDiff_endExhaustion :
    ContMDiff I 𝓘(ℝ) ∞ fun x : endPiece hU => endExhaustion U τ (x : M) := fun x => by
  suffices h : ContMDiffAt I 𝓘(ℝ) ∞ (endExhaustion U τ) (x : M) from
    h.comp x (contMDiff_subtype_val x)
  by_cases hx : (x : M) ∈ U
  · have h0 := hU.mem_endPiece.1 x.2 hx
    have hd : ContDiffAt ℝ ∞ (fun t => endRamp (endCoord t - endCoord (1 / 4))) (τ x) :=
      contDiff_endRamp.contDiffAt.comp _
        (((Real.contDiffAt_log.2 h0).neg.sub (contDiffAt_abs h0)).sub contDiffAt_const)
    refine (hd.contMDiffAt.comp (x : M)
      (hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [hU.isOpen.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hU.isClosed_inter_preimage (r := 1 / 4) (by norm_num)).isOpen_compl.mem_nhds
      fun h => hx h.1] with y hy
    refine endExhaustion_eq_zero fun hyU => ?_
    by_contra h
    exact hy ⟨hyU, abs_le.1 (not_le.1 h).le⟩

/-- A bound on the exhaustion keeps one away from the middle torus. -/
theorem exists_le_abs_of_endExhaustion_le (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ endPiece hU, endExhaustion U τ x ≤ R → x ∈ U → δ ≤ |τ x| := by
  refine ⟨min (1 / 4) (Real.exp (-(|R| + endCoord (1 / 4) + 3))), by positivity,
    fun x hxP hxR hxU => ?_⟩
  by_contra h
  obtain ⟨h4, hlt⟩ := lt_min_iff.1 (not_le.1 h)
  have h0 := hU.mem_endPiece.1 hxP hxU
  have h1 := Real.log_lt_log (abs_pos.2 h0) hlt
  rw [Real.log_exp, Real.log_abs] at h1
  have h2 : |R| + endCoord (1 / 4) + 2 ≤ endCoord (τ x) := by
    simp only [endCoord] at h1 ⊢
    linarith
  rw [endExhaustion_eq hxU (by linarith [abs_nonneg R])] at hxR
  linarith [le_abs_self R]

/-- **The bounded parts are compact.** -/
theorem isCompact_endExhaustion_le [CompactSpace M] (R : ℝ) :
    IsCompact {x : endPiece hU | endExhaustion U τ (x : M) ≤ R} := by
  obtain ⟨δ, hδ, hle⟩ := hU.exists_le_abs_of_endExhaustion_le R
  have hO : IsOpen (U ∩ τ ⁻¹' Ioo (-δ) δ) :=
    hU.contMDiffOn.continuousOn.isOpen_inter_preimage hU.isOpen isOpen_Ioo
  have hsub : (U ∩ τ ⁻¹' Ioo (-δ) δ)ᶜ ⊆ (endPiece hU : Set M) := fun x hx =>
    hU.mem_endPiece.2 fun hxU h0 => hx ⟨hxU, by rw [mem_preimage, h0]; exact ⟨by linarith, hδ⟩⟩
  have hK : IsCompact ((Subtype.val : endPiece hU → M) ⁻¹' (U ∩ τ ⁻¹' Ioo (-δ) δ)ᶜ) :=
    Subtype.isCompact_iff.2 (by
      rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype]
      exact (inter_eq_left.2 hsub).symm ▸ hO.isClosed_compl.isCompact)
  refine hK.of_isClosed_subset (isClosed_le hU.contMDiff_endExhaustion.continuous continuous_const)
    fun x hx hxO => ?_
  exact absurd (abs_lt.2 hxO.2) (not_lt.2 (hle (x : M) x.2 hx hxO.1))

/-- Along the ends the exhaustion moves at unit speed with the last field alone. -/
theorem abs_frameDeriv_endExhaustion [FiniteDimensional ℝ E] {x : endPiece hU}
    (hx : 0 < endExhaustion U τ (x : M)) (i : Fin 3) :
    |frameDeriv (endFrame hU) i (fun y => endExhaustion U τ (y : M)) x| =
      if i = 2 then 1 else 0 := by
  obtain ⟨hxU, h4, hlt⟩ := endExhaustion_pos hx
  have h0 := hU.mem_endPiece.1 x.2 hxU
  have hev : (fun y : endPiece hU => endExhaustion U τ (y : M)) =ᶠ[𝓝 x]
      fun y => endCoord (τ (y : M)) + (-endCoord (1 / 4) - 1) := by
    have hτ : ContinuousAt (fun y : endPiece hU => τ (y : M)) x :=
      (hU.contMDiffOn.continuousOn.continuousAt (hU.isOpen.mem_nhds hxU)).comp
        continuous_subtype_val.continuousAt
    have hc : ContinuousAt (fun y : endPiece hU => endCoord (τ (y : M))) x :=
      (hasDerivAt_endCoord h0).continuousAt.comp (f := fun y : endPiece hU => τ (y : M)) hτ
    filter_upwards [(hU.isOpen.preimage continuous_subtype_val).mem_nhds hxU,
      hc.eventually_const_lt hlt] with y hy hy2
    rw [endExhaustion_eq (show (y : M) ∈ U from hy) hy2.le]
    ring
  have hd : frameDeriv (endFrame hU) i (fun y => endExhaustion U τ (y : M)) x =
      frameDeriv (endFrame hU) i (fun y => endCoord (τ (y : M))) x := by
    have hm : MDifferentiableAt I 𝓘(ℝ) (fun y : endPiece hU => endCoord (τ (y : M))) x :=
      (hasDerivAt_endCoord h0).differentiableAt.mdifferentiableAt.comp x
        (((hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hxU)).comp x
          (contMDiff_subtype_val x)).mdifferentiableAt (by simp))
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (endFrame hU i x))
      hev.mfderiv_eq).trans ?_
    refine (frameDeriv_fun_add (endFrame hU) i hm mdifferentiableAt_const).trans ?_
    rw [frameDeriv_fun_const, add_zero]
  rw [hd, hU.frameDeriv_endFrame_endCoord x hxU h4.le i]
  rcases h0.lt_or_gt with h | h <;> by_cases hi : i = 2 <;> simp [hi, sign_neg, sign_pos, h]

/-- **The piece has cylindrical ends.** -/
theorem isCylindricalEnd_endExhaustion [FiniteDimensional ℝ E] [CompactSpace M] :
    IsCylindricalEnd hU.isLocalFrameOn_endFrame (fun y => (u (y : M) : E))
      (fun x : endPiece hU => endExhaustion U τ (x : M)) where
  contMDiff := hU.contMDiff_endExhaustion
  isCompact_le := hU.isCompact_endExhaustion_le
  isRotatedFlatRegion :=
    have h := hU.isRotatedFlatRegion_endFrame
    have hsub : {x : endPiece hU | 0 < endExhaustion U τ (x : M)} ⊆
        (Subtype.val : endPiece hU → M) ⁻¹' U := fun _ hx => (endExhaustion_pos hx).1
    { isOpen := isOpen_lt continuous_const hU.contMDiff_endExhaustion.continuous
      contMDiffOn_direction := h.contMDiffOn_direction.mono hsub
      direction_two := fun x hx => h.direction_two x (hsub hx)
      sum_direction_sq := fun x hx => h.sum_direction_sq x (hsub hx)
      frameDeriv_direction := fun x hx => h.frameDeriv_direction x (hsub hx)
      mlieBracket_flatField := fun x hx => h.mlieBracket_flatField x (hsub hx) }
  exists_bound_structureFunction := by
    have hK : IsCompact (U ∩ τ ⁻¹' Icc (-(1 / 4)) (1 / 4)) :=
      (hU.isClosed_inter_preimage (by norm_num)).isCompact
    have hsf : Continuous fun x => ∑ i, ∑ j, ∑ k, |structureFunction he i j k x| :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ => (contMDiff_structureFunction he i j k).continuous.abs
    obtain ⟨N, hN⟩ := (hK.image hsf).bddAbove
    refine ⟨N, fun x hx i j k => ?_⟩
    obtain ⟨hxU, h4, -⟩ := endExhaustion_pos hx
    rw [hU.structureFunction_endFrame]
    refine le_trans ?_ (hN (mem_image_of_mem _ ⟨hxU, abs_le.1 h4.le⟩))
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k => |structureFunction he i j k (x : M)|)
      (fun k _ => by positivity) (Finset.mem_univ k)
  abs_frameDeriv_eq _ hx i := hU.abs_frameDeriv_endExhaustion hx i

/-- The field of the collar restricted to the piece. -/
theorem contMDiff_endField [FiniteDimensional ℝ E]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    ContMDiff I I.tangent ∞
        (fun x : endPiece hU => (⟨x, (u (x : M) : E)⟩ : TangentBundle I (endPiece hU))) ∧
      ∀ x : endPiece hU, (u (x : M) : E) ≠ 0 :=
  ⟨contMDiff_opens_vectorField hu.1, fun x => hu.2 (x : M)⟩

end IsCollar

/-- A frame restricted to an open part is a frame. -/
theorem isLocalFrameOn_part [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ)
    (S : Opens M) :
    IsLocalFrameOn (V := fun x : S => TangentSpace I x) I E ∞
      (fun i (x : S) => (e i (x : M) : E)) univ := by
  simpa using isLocalFrameOn_opens (S := S) he (a := fun _ _ => (1 : ℝ))
    (fun _ => contMDiff_const) fun _ _ => one_ne_zero

/-- **An open and closed part of a manifold with a cylindrical end has one.** -/
theorem IsCylindricalEnd.opens [FiniteDimensional ℝ E] (h : IsCylindricalEnd he u τ) {S : Opens M}
    (hS : IsClosed (S : Set M)) :
    IsCylindricalEnd (isLocalFrameOn_part he S) (fun x => (u (x : M) : E))
      (fun x : S => τ (x : M)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hid : ∀ x : S, ∃ j : OpenPartialHomeomorph S M, ⇑j = Subtype.val ∧ x ∈ j.source ∧
      IsFrameIdentification (fun i (y : S) => (e i (y : M) : E)) e j := fun x => by
    have : Nonempty S := ⟨x⟩
    obtain ⟨j, hj0, hsrc, -, hj⟩ := exists_identification_opens (S := S) S.isOpen Subset.rfl
      (e := e) (e' := fun i (y : S) => (e i (y : M) : E)) fun _ _ _ => rfl
    exact ⟨j, hj0, by rw [hsrc]; exact x.2, hj⟩
  exact
  { contMDiff := h.contMDiff.comp contMDiff_subtype_val
    isCompact_le := fun R => Subtype.isCompact_iff.2 (by
      have himg : Subtype.val '' {x : S | τ (x : M) ≤ R} = (S : Set M) ∩ {x | τ x ≤ R} := by
        ext y
        exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
      rw [himg]
      exact (h.isCompact_le R).inter_left hS)
    isRotatedFlatRegion := h.isRotatedFlatRegion.of_identification
      (isOpen_lt continuous_const (h.contMDiff.continuous.comp continuous_subtype_val))
      fun x hx => by
        obtain ⟨j, hj0, hxj, hj⟩ := hid x
        refine ⟨j, hj, hxj, by rw [hj0]; exact hx, fun y hy => ?_⟩
        exact direction_eq_of_identification (he := he) (he' := isLocalFrameOn_part he S) hj
          (u := u) (u' := fun y : S => (u (y : M) : E)) hy (by
            rw [hj0, mfderiv_opens_subtype_val]
            rfl)
    exists_bound_structureFunction := by
      obtain ⟨N, hN⟩ := h.exists_bound_structureFunction
      refine ⟨N, fun x hx i k l => ?_⟩
      obtain ⟨j, hj0, hxj, hj⟩ := hid x
      rw [hj.structureFunction_eq (he := he) hxj, hj0]
      exact hN _ hx i k l
    abs_frameDeriv_eq := fun x hx i => by
      obtain ⟨j, hj0, hxj, hj⟩ := hid x
      have hd := hj.frameDeriv_comp hxj i (f := τ) (h.contMDiff.mdifferentiableAt (by simp))
      rw [hj0] at hd
      rw [show (fun y : S => τ (y : M)) = τ ∘ Subtype.val from rfl, hd]
      exact h.abs_frameDeriv_eq _ hx i }

end SeibergWitten.Cylinder
