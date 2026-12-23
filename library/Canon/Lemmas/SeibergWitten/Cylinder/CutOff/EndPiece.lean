/-
The piece with cylindrical ends of a manifold with a collar, and the neck cut-offs.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat.Identification
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.EndProfile
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.Manifold.FrameIdentification.SharedCutoff

/-!
# The piece with cylindrical ends

Let `τ` be the coordinate across a collar `U`.  Removing the middle torus `τ = 0` and dividing
the last field by the profile of the end gives a manifold with cylindrical ends whose structure
functions and direction are those of the given frame.  It is identified, by the inclusion, with
the manifold with the neck of the capped profile of parameter `n` off the strip `|τ| ≤ 1 / n`.
For long necks a partition with squares of sum one splits the manifold into this piece and the
flat collar, with derivatives at most a constant times the inverse of the length of the passage.

## Main definitions

* `SeibergWitten.Cylinder.endPiece`: the manifold with the middle torus removed.
* `SeibergWitten.Cylinder.endFrame`: its frame.

## Main results

* `SeibergWitten.Cylinder.IsCollar.exists_endIdentification`: the identifications.
* `SeibergWitten.Cylinder.IsCollar.isRotatedFlatRegion_endFrame`: the ends are flat up to
  rotation.
* `SeibergWitten.Cylinder.IsCollar.frameDeriv_endFrame_endCoord`: the arclength of the ends.
* `SeibergWitten.Cylinder.IsCollar.exists_neckCutoffs`: the partition.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace SeibergWitten.Cylinder

theorem isNeckProfile_cappedProfile (n : ℝ) : IsNeckProfile (cappedProfile n) where
  contDiff := contDiff_cappedProfile n
  one_le := one_le_cappedProfile n
  eq_one _ ht := cappedProfile_of_half_le n ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

/-- The part of a closed interval in `[-1/2, 1/2]` of the coordinate is closed. -/
theorem IsCollar.isClosed_inter_preimage (hU : IsCollar he u U τ) {r : ℝ} (hr : r ≤ 1 / 2) :
    IsClosed (U ∩ τ ⁻¹' Icc (-r) r) := by
  have h := (hU.contMDiffOn.continuousOn.mono inter_subset_left).preimage_isClosed_of_isClosed
    hU.isClosed_core (isClosed_Icc (a := -r) (b := r))
  convert h using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Icc]
  constructor
  · exact fun h => ⟨⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩, h.2⟩
  · exact fun h => ⟨h.1.1, h.2⟩

/-- The manifold with the middle torus removed. -/
def endPiece (hU : IsCollar he u U τ) : Opens M :=
  ⟨(U ∩ τ ⁻¹' Icc (-0) 0)ᶜ, (hU.isClosed_inter_preimage (by norm_num)).isOpen_compl⟩

/-- The frame with cylindrical ends. -/
def endFrame (hU : IsCollar he u U τ) (i : Fin 3) (x : endPiece hU) : TangentSpace I x :=
  (stretchFactor U τ endProfile i (x : M) • e i (x : M) : E)

namespace IsCollar

variable (hU : IsCollar he u U τ)
include hU

/-- A point off the middle torus. -/
theorem mem_endPiece {x : M} : x ∈ endPiece hU ↔ (x ∈ U → τ x ≠ 0) := by
  show x ∈ (U ∩ τ ⁻¹' Icc (-0) 0)ᶜ ↔ _
  simp

/-- **The frame of the ends agrees with that of a neck** off a thin strip. -/
theorem endFrame_eq {n : ℝ} (hn : 0 < n) (x : endPiece hU)
    (hx : (x : M) ∈ (U ∩ τ ⁻¹' Icc (-(1 / n)) (1 / n))ᶜ) (i : Fin 3) :
    (endFrame hU i x : E) = stretchFrame U τ (cappedProfile n) e i (x : M) := by
  have h : neckScale U τ endProfile (x : M) = neckScale U τ (cappedProfile n) (x : M) := by
    by_cases h : (x : M) ∈ U
    · rw [neckScale_of_mem h, neckScale_of_mem h, cappedProfile_eq hn]
      by_contra hc
      exact hx ⟨h, abs_le.1 (not_le.1 hc).le⟩
    · simp [neckScale, indicator_of_notMem h]
  simp only [endFrame, stretchFrame, stretchFactor, h]
  rfl

/-- Every point of the piece is off one of the strips. -/
theorem exists_notMem_strip (x : endPiece hU) :
    ∃ n : ℝ, 2 ≤ n ∧ (x : M) ∈ (U ∩ τ ⁻¹' Icc (-(1 / n)) (1 / n))ᶜ := by
  by_cases h : (x : M) ∈ U
  · have h0 := abs_pos.2 (hU.mem_endPiece.1 x.2 h)
    refine ⟨max 2 (2 / |τ x|), le_max_left _ _, fun hx => ?_⟩
    have h1 : |τ x| ≤ 1 / max 2 (2 / |τ x|) := abs_le.2 hx.2
    have h2 : 1 / max 2 (2 / |τ x|) ≤ |τ x| / 2 := by
      rw [← one_div_div 2 |τ x|]
      exact one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
    linarith
  · exact ⟨2, le_rfl, fun hx => h hx.1⟩

/-- **The frame with cylindrical ends is a frame.** -/
theorem isLocalFrameOn_endFrame [FiniteDimensional ℝ E] :
    IsLocalFrameOn (V := fun x : endPiece hU => TangentSpace I x) I E ∞ (endFrame hU) univ := by
  refine isLocalFrameOn_opens he (a := fun i x => stretchFactor U τ endProfile i (x : M))
    (fun i x => ?_) fun i x => ?_
  · obtain ⟨n, hn, hx⟩ := hU.exists_notMem_strip x
    refine ((hU.contMDiff_stretchFactor (isNeckProfile_cappedProfile n) i (x : M)).comp x
      (contMDiff_subtype_val x)).congr_of_eventuallyEq ?_
    have hV : IsOpen (U ∩ τ ⁻¹' Icc (-(1 / n)) (1 / n))ᶜ :=
      (hU.isClosed_inter_preimage (one_div_le_one_div_of_le two_pos hn)).isOpen_compl
    filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds hx] with y hy
    have h : neckScale U τ endProfile (y : M) = neckScale U τ (cappedProfile n) (y : M) := by
      by_cases h : (y : M) ∈ U
      · rw [neckScale_of_mem h, neckScale_of_mem h, cappedProfile_eq (by linarith)]
        by_contra hc
        exact hy ⟨h, abs_le.1 (not_le.1 hc).le⟩
      · simp [neckScale, indicator_of_notMem h]
    simp [stretchFactor, h]
  · unfold stretchFactor
    split_ifs
    · refine inv_ne_zero (ne_of_gt ?_)
      exact add_pos_of_pos_of_nonneg one_pos
        (indicator_nonneg (fun _ _ => sub_nonneg.2 (one_le_endProfile _)) _)
    · exact one_ne_zero

/-- **The inclusions identify the piece with the necks** off the strips. -/
theorem exists_endIdentification [Nonempty (endPiece hU)] {n : ℝ} (hn : 2 ≤ n) :
    ∃ j : OpenPartialHomeomorph (endPiece hU) M, ⇑j = Subtype.val ∧
      j.source = Subtype.val ⁻¹' (U ∩ τ ⁻¹' Icc (-(1 / n)) (1 / n))ᶜ ∧
      j.target = (U ∩ τ ⁻¹' Icc (-(1 / n)) (1 / n))ᶜ ∧
      IsFrameIdentification (endFrame hU) (stretchFrame U τ (cappedProfile n) e) j := by
  refine exists_identification_opens
    (hU.isClosed_inter_preimage (one_div_le_one_div_of_le two_pos hn)).isOpen_compl
    (fun x hx h => hx ⟨h.1, ?_⟩) fun x hx i => hU.endFrame_eq (by linarith) x hx i
  have h0 : (0 : ℝ) ≤ 1 / n := by positivity
  have := h.2
  simp only [mem_preimage, mem_Icc, neg_zero] at this ⊢
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The direction on the piece. -/
theorem direction_endFrame [FiniteDimensional ℝ E] (x : endPiece hU) :
    direction hU.isLocalFrameOn_endFrame (fun y => (u (y : M) : E)) x = direction he u (x : M) := by
  obtain ⟨n, hn, hx⟩ := hU.exists_notMem_strip x
  have : Nonempty (endPiece hU) := ⟨x⟩
  obtain ⟨j, hj0, hsrc, -, hj⟩ := hU.exists_endIdentification hn
  have hρ := isNeckProfile_cappedProfile n
  refine (direction_eq_of_identification (he := hU.isLocalFrameOn_stretchFrame hρ) hj (u := u)
    (u' := fun y : endPiece hU => (u (y : M) : E)) (by rw [hsrc]; exact hx) ?_).trans ?_
  · rw [hj0, mfderiv_opens_subtype_val]
    rfl
  · rw [hU.direction_stretchFrame hρ, hj0]

/-- The structure functions on the piece. -/
theorem structureFunction_endFrame [FiniteDimensional ℝ E] (i k l : Fin 3) (x : endPiece hU) :
    structureFunction hU.isLocalFrameOn_endFrame i k l x = structureFunction he i k l (x : M) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨n, hn, hx⟩ := hU.exists_notMem_strip x
  have : Nonempty (endPiece hU) := ⟨x⟩
  obtain ⟨j, hj0, hsrc, -, hj⟩ := hU.exists_endIdentification hn
  have hρ := isNeckProfile_cappedProfile n
  rw [hj.structureFunction_eq (he := hU.isLocalFrameOn_stretchFrame hρ) (by rw [hsrc]; exact hx),
    hU.structureFunction_stretchFrame hρ, hj0]

/-- **The ends are flat up to rotation.** -/
theorem isRotatedFlatRegion_endFrame [FiniteDimensional ℝ E] :
    IsRotatedFlatRegion hU.isLocalFrameOn_endFrame (fun y => (u (y : M) : E))
      ((Subtype.val : endPiece hU → M) ⁻¹' U) := by
  have hW : IsOpen ((Subtype.val : endPiece hU → M) ⁻¹' U) :=
    hU.isOpen.preimage continuous_subtype_val
  suffices h : ∀ x ∈ (Subtype.val : endPiece hU → M) ⁻¹' U, ∃ V, IsOpen V ∧ x ∈ V ∧
      IsRotatedFlatRegion hU.isLocalFrameOn_endFrame (fun y => (u (y : M) : E)) V by
    choose V hVo hxV hV using h
    exact
    { isOpen := hW
      contMDiffOn_direction := fun x hx => ((hV x hx).contMDiffOn_direction.contMDiffAt
        ((hVo x hx).mem_nhds (hxV x hx))).contMDiffWithinAt
      direction_two := fun x hx => (hV x hx).direction_two x (hxV x hx)
      sum_direction_sq := fun x hx => (hV x hx).sum_direction_sq x (hxV x hx)
      frameDeriv_direction := fun x hx => (hV x hx).frameDeriv_direction x (hxV x hx)
      mlieBracket_flatField := fun x hx => (hV x hx).mlieBracket_flatField x (hxV x hx) }
  intro x hx
  obtain ⟨n, hn, hxn⟩ := hU.exists_notMem_strip x
  have : Nonempty (endPiece hU) := ⟨x⟩
  obtain ⟨j, hj0, hsrc, -, hj⟩ := hU.exists_endIdentification hn
  have hρ := isNeckProfile_cappedProfile n
  refine ⟨j.source ∩ Subtype.val ⁻¹' U, j.open_source.inter hW, ⟨by rw [hsrc]; exact hxn, hx⟩,
    (hU.isRotatedFlatRegion_stretchFrame hρ).of_identification (j.open_source.inter hW)
      fun y hy => ⟨j, hj, hy.1, by rw [hj0]; exact hy.2, fun z _ => ?_⟩⟩
  rw [hU.direction_endFrame, hU.direction_stretchFrame hρ, hj0]

/-- Derivatives along a stretched frame of functions of the coordinate. -/
theorem frameDeriv_stretchFrame_comp {ρ : ℝ → ℝ} {x : M} (hx : x ∈ U) {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ (τ x)) (i : Fin 3) :
    frameDeriv (stretchFrame U τ ρ e) i (fun y => φ (τ y)) x =
      (ρ (τ x))⁻¹ * deriv φ (τ x) * (Pi.single 2 1 : Fin 3 → ℝ) i := by
  have hτ : MDifferentiableAt I 𝓘(ℝ) τ x :=
    (hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have h : frameDeriv e i (fun y => φ (τ y)) x =
      deriv φ (τ x) * (Pi.single 2 1 : Fin 3 → ℝ) i := by
    rw [← hU.frameDeriv_eq x hx i]
    unfold frameDeriv
    show mfderiv I 𝓘(ℝ) (φ ∘ τ) x (e i x) = _
    rw [mfderiv_comp x hφ.mdifferentiableAt hτ, mfderiv_eq_fderiv, hφ.hasDerivAt.hasFDerivAt.fderiv]
    exact (ContinuousLinearMap.toSpanSingleton_apply (R₁ := ℝ) _ _).trans (mul_comm (G := ℝ) _ _)
  rw [frameDeriv_stretchFrame, h, smul_eq_mul]
  by_cases hi : i = 2
  · simp [stretchFactor, hi, neckScale_of_mem hx]
  · simp [hi]

/-- **The arclength of the ends.** -/
theorem frameDeriv_endFrame_endCoord [FiniteDimensional ℝ E] (x : endPiece hU) (hx : (x : M) ∈ U)
    (h4 : |τ x| ≤ 1 / 4) (i : Fin 3) :
    frameDeriv (endFrame hU) i (fun y => endCoord (τ (y : M))) x =
      -(SignType.sign (τ x) : ℝ) * (Pi.single 2 1 : Fin 3 → ℝ) i := by
  obtain ⟨n, hn, hxn⟩ := hU.exists_notMem_strip x
  have : Nonempty (endPiece hU) := ⟨x⟩
  obtain ⟨j, hj0, hsrc, -, hj⟩ := hU.exists_endIdentification hn
  have h0 := hU.mem_endPiece.1 x.2 hx
  have hd := hasDerivAt_endCoord h0
  have hτ : MDifferentiableAt I 𝓘(ℝ) τ (x : M) :=
    (hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I 𝓘(ℝ) (endCoord ∘ τ) (j x) := by
    rw [hj0]
    exact hd.differentiableAt.mdifferentiableAt.comp (x : M) hτ
  have h := hj.frameDeriv_comp (f := endCoord ∘ τ) (by rw [hsrc]; exact hxn) i hf
  rw [hj0] at h
  refine h.trans ?_
  rw [show endCoord ∘ τ = fun y => endCoord (τ y) from rfl,
    hU.frameDeriv_stretchFrame_comp hx hd.differentiableAt i, hd.deriv,
    cappedProfile_eq (by linarith) ?_, endProfile_of_le_quarter h4]
  · field_simp
  · by_contra hc
    exact hxn ⟨hx, abs_le.1 (not_le.1 hc).le⟩

/-- A function of the coordinate which is constant near the ends of the collar, extended by that
constant. -/
theorem exists_extension {φ : ℝ → ℝ} {c : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : ∀ t, 1 / 4 ≤ |t| → φ t = c) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ (∀ x ∈ U, χ x = φ (τ x)) ∧ (∀ x ∉ U, χ x = c) ∧
      ∀ x, (x ∈ U → 1 / 4 ≤ |τ x|) → χ x = c := by
  classical
  refine ⟨fun x => if x ∈ U then φ (τ x) else c, fun x => ?_, fun x hx => if_pos hx,
    fun x hx => if_neg hx, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · refine (hφ.contMDiff.contMDiffAt.comp x
        (hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx))).congr_of_eventuallyEq ?_
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      exact if_pos hy
    · refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
      filter_upwards [hU.isClosed_core.isOpen_compl.mem_nhds fun h => hx h.1] with y hy
      by_cases hyU : y ∈ U
      · rw [if_pos hyU]
        exact hc _ (by_contra fun h => hy ⟨hyU, abs_le.1 (by linarith [not_le.1 h])⟩)
      · exact if_neg hyU
  · by_cases h : x ∈ U
    · exact (if_pos h).trans (hc _ (hx h))
    · exact if_neg h

/-- **The neck cut-offs.**  Passing over in the arclength `[a, a + d]` of the ends, for necks long
enough, a cut-off shared with the piece and one supported in the collar have squares of sum
one and derivatives at most `C / d`. -/
theorem exists_neckCutoffs :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a d n : ℝ, endCoord (1 / 4) ≤ a → 0 < d → 2 ≤ n →
      2 / n ≤ Real.exp (-(a + d + 1)) →
      ∀ j : OpenPartialHomeomorph (endPiece hU) M, ⇑j = Subtype.val →
        j.source = Subtype.val ⁻¹' (U ∩ τ ⁻¹' Icc (-(1 / n)) (1 / n))ᶜ →
        j.target = (U ∩ τ ⁻¹' Icc (-(1 / n)) (1 / n))ᶜ →
      ∃ (χ : endPiece hU → ℝ) (χ' ψ : M → ℝ),
        IsSharedCutoff (stretchFrame U τ (cappedProfile n) e) j (C / d) χ χ' ∧
        IsSharedCutoff (stretchFrame U τ (cappedProfile n) e)
          (OpenPartialHomeomorph.ofSet U hU.isOpen) (C / d) ψ ψ ∧
        (∀ y, χ' y ^ 2 + ψ y ^ 2 = 1) ∧
        (∀ y, (y ∈ U → 1 / 4 ≤ |τ y|) → χ' y = 1 ∧ ψ y = 0) ∧
        ∀ y ∈ U, τ y ≠ 0 → endCoord (τ y) ≤ a → χ' y = 1 := by
  obtain ⟨C, hC0, hC⟩ := exists_endCutoff
  refine ⟨C, hC0, fun a d n ha hd hn hnd j hj0 hsrc htgt => ?_⟩
  obtain ⟨φ, ψ, hφs, hψs, hsq, hbd, hfar, hnear, hone⟩ := hC a d ha hd
  obtain ⟨χ', hχs, hχU, hχout, hχfar⟩ := hU.exists_extension hφs fun t ht => (hfar t ht).1
  obtain ⟨ψ', hψ's, hψU, hψout, hψfar⟩ := hU.exists_extension hψs fun t ht => (hfar t ht).2
  have hn0 : 0 < n := by linarith
  have hsq' : ∀ y, χ' y ^ 2 + ψ' y ^ 2 = 1 := fun y => by
    by_cases hy : y ∈ U
    · rw [hχU y hy, hψU y hy]
      exact hsq _
    · rw [hχout y hy, hψout y hy]
      norm_num
  have hdb : ∀ (P : ℝ → ℝ) (c : ℝ) (χ : M → ℝ), ContDiff ℝ ∞ P →
      (∀ t, |deriv P t| ≤ C / d * endProfile t) → (∀ t, |t| < 2 / n → deriv P t = 0) →
      (∀ x ∈ U, χ x = P (τ x)) → (∀ x ∉ U, χ =ᶠ[𝓝 x] fun _ => c) →
      ∀ i y, |frameDeriv (stretchFrame U τ (cappedProfile n) e) i χ y| ≤ C / d := by
    intro P c χ hP hPd hP0 hPU hPout i y
    by_cases hy : y ∈ U
    · have hev : χ =ᶠ[𝓝 y] fun z => P (τ z) := by
        filter_upwards [hU.isOpen.mem_nhds hy] with z hz
        exact hPU z hz
      have heq : frameDeriv (stretchFrame U τ (cappedProfile n) e) i χ y =
          frameDeriv (stretchFrame U τ (cappedProfile n) e) i (fun z => P (τ z)) y :=
        congrArg (fun L : TangentSpace I y →L[ℝ] ℝ =>
          L (stretchFrame U τ (cappedProfile n) e i y)) hev.mfderiv_eq
      rw [heq, hU.frameDeriv_stretchFrame_comp hy (hP.differentiable (by simp) _) i, abs_mul,
        abs_mul]
      have hp := one_le_cappedProfile n (τ y)
      have h1 : |(Pi.single 2 1 : Fin 3 → ℝ) i| ≤ 1 := by
        fin_cases i <;> simp
      refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
      rcases lt_or_ge |τ y| (2 / n) with hlt | hge
      · rw [hP0 _ hlt, abs_zero, mul_zero]
        positivity
      · rw [abs_inv, abs_of_pos (by linarith), inv_mul_le_iff₀ (by linarith), mul_comm]
        rw [cappedProfile_eq hn0 (le_trans ?_ hge)]
        · exact hPd _
        · exact (div_le_div_iff_of_pos_right hn0).2 one_le_two
    · rw [show frameDeriv (stretchFrame U τ (cappedProfile n) e) i χ y = 0 from ?_, abs_zero]
      · positivity
      · unfold frameDeriv
        rw [(hPout y hy).mfderiv_eq, mfderiv_const]
        rfl
  have hzero : ∀ t, |t| < 2 / n → deriv φ t = 0 ∧ deriv ψ t = 0 := fun t ht => by
    have hev : ∀ᶠ s in 𝓝 t, |s| ≤ Real.exp (-(a + d + 1)) := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const ht] with s hs
      linarith
    have h1 : φ =ᶠ[𝓝 t] fun _ => 0 := hev.mono fun s hs => hnear s hs
    have h2 : (fun s => ψ s ^ 2) =ᶠ[𝓝 t] fun _ => 1 := hev.mono fun s hs => by
      have := hsq s
      rw [hnear s hs] at this
      linarith
    refine ⟨by rw [h1.deriv_eq, deriv_const], ?_⟩
    have h3 := h2.deriv_eq
    rw [deriv_const, deriv_fun_pow (hψs.differentiable (by simp) _)] at h3
    have h4 : ψ t ≠ 0 := fun h => by
      have := h2.self_of_nhds
      simp [h] at this
    simpa [h4] using h3
  have hconst : ∀ (χ : M → ℝ) (c : ℝ), (∀ x, (x ∈ U → 1 / 4 ≤ |τ x|) → χ x = c) →
      ∀ x ∉ U, χ =ᶠ[𝓝 x] fun _ => c := fun χ c h x hx => by
    filter_upwards [hU.isClosed_core.isOpen_compl.mem_nhds fun h => hx h.1] with y hy
    exact h y fun hyU => by_contra fun h4 => hy ⟨hyU, abs_le.1 (by linarith [not_le.1 h4])⟩
  have hle : ∀ y, |χ' y| ≤ 1 ∧ |ψ' y| ≤ 1 := fun y => by
    have := hsq' y
    constructor <;> rw [← sq_le_one_iff_abs_le_one] <;>
      nlinarith [sq_nonneg (χ' y), sq_nonneg (ψ' y)]
  have hsub : tsupport χ' ⊆ j.target := by
    have hcl : IsClosed (U ∩ τ ⁻¹' Icc (-(1 / n)) (1 / n)) :=
      hU.isClosed_inter_preimage (one_div_le_one_div_of_le two_pos hn)
    have hO : IsOpen (U ∩ τ ⁻¹' Ioo (-(2 / n)) (2 / n)) :=
      hU.contMDiffOn.continuousOn.isOpen_inter_preimage hU.isOpen isOpen_Ioo
    rw [htgt]
    refine (closure_minimal (t := (U ∩ τ ⁻¹' Ioo (-(2 / n)) (2 / n))ᶜ)
      (fun y (hy : χ' y ≠ 0) hyO => hy ?_) hO.isClosed_compl).trans
      (compl_subset_compl.2 fun y hy => ⟨hy.1, ?_⟩)
    · rw [hχU y hyO.1]
      exact hnear _ (le_trans (abs_lt.2 hyO.2).le hnd)
    · have h12 : 1 / n < 2 / n := (div_lt_div_iff_of_pos_right hn0).2 one_lt_two
      exact abs_lt.1 (lt_of_le_of_lt (abs_le.2 hy.2) h12)
  refine ⟨fun x => χ' (x : M), χ', ψ', ?_, ?_, hsq', fun y hy => ⟨hχfar y hy, hψfar y hy⟩,
    fun y hy h0 hya => (hχU y hy).trans (hone _ h0 hya)⟩
  · exact
    { contMDiff := hχs.comp contMDiff_subtype_val
      contMDiff' := hχs
      tsupport_subset := by
        rw [hsrc]
        exact (tsupport_comp_subset_preimage χ' continuous_subtype_val).trans
          (preimage_mono (hsub.trans htgt.subset))
      tsupport_subset' := hsub
      apply_eq := fun x _ => by rw [hj0]
      abs_le := fun y => (hle y).1
      nonneg := by positivity
      abs_frameDeriv_le := hdb φ 1 χ' hφs (fun t => (hbd t).1) (fun t ht => (hzero t ht).1) hχU
        (hconst χ' 1 hχfar) }
  · have hsubψ : tsupport ψ' ⊆ U :=
      (closure_minimal (fun y (hy : ψ' y ≠ 0) => (⟨by_contra fun h => hy (hψout y h), by_contra fun h => hy
          (hψfar y fun hyU => by
            by_contra h4
            exact h (abs_le.1 (by linarith [not_le.1 h4])))⟩ :
          y ∈ U ∩ τ ⁻¹' Icc (-(1 / 2)) (1 / 2)))
        hU.isClosed_core).trans inter_subset_left
    exact
    { contMDiff := hψ's
      contMDiff' := hψ's
      tsupport_subset := hsubψ
      tsupport_subset' := hsubψ
      apply_eq := fun _ _ => rfl
      abs_le := fun y => (hle y).2
      nonneg := by positivity
      abs_frameDeriv_le := hdb ψ 0 ψ' hψs (fun t => (hbd t).2) (fun t ht => (hzero t ht).2) hψU
        (hconst ψ' 0 hψfar) }

end IsCollar

end SeibergWitten.Cylinder
