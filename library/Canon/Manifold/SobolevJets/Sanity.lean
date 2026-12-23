/-
Tests for the Sobolev space of order one as a space of jets.
-/
import Canon.Manifold.SobolevJets
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.WeakDerivModel
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Lemmas.Manifold.FrameComparison.Sobolev
import Canon.Lemmas.Manifold.CubeFrame
import Canon.Lemmas.Manifold.TorusFrame
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# Tests for the space of jets of order one

The space `Manifold.frameSobolevJets V he` is the Sobolev space `L²_1` with the weak derivatives
kept as data: the first component of a jet is a function of class `L²_1`, every function of class
`L²_1` is the first component of a jet, and on a Hausdorff, σ-compact manifold the first
component determines the jet.  On a compact Hausdorff manifold without boundary, for every
smooth frame, a continuously differentiable function with its derivatives along the frame is a
jet, and the jets of a second smooth frame are those of the first with the components of the
derivative changed by the matrix of the second frame in the first: the space does not depend on
the frame, nor on the metric for which the frame is orthonormal.

* On `Fin 3 → ℝ` with the coordinate frame a smooth function with compact support, together with
  its partial derivatives, is a jet.
* On the flat cube, of finite volume, the constants with zero derivatives and the flat coordinate
  `arctan (x 0)` with derivatives `1`, `0`, `0` are jets, while a pair of the zero function and a
  non-zero constant is not.
* For the frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, whose first field has divergence `-1`,
  the jets of smooth functions with compact support carry the classical derivatives along the
  frame, and the pair that forgets the divergence is not a jet.
* On the flat torus, a closed manifold, the characters with their derivatives `2 π i (n j) γ` are
  jets, the frequency is read off the jet, and a non-constant character with a vanishing
  derivative component is not a jet; the jets form a closed subspace of `L²`, so that `L²_1` is a
  Banach space.
-/

namespace Manifold

open scoped Manifold ContDiff
open MeasureTheory Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {he : IsLocalFrameOn I E ∞ e univ}

/-- The first component of a jet is a function of Sobolev class `L²_1`. -/
theorem memFrameL2Sobolev_one_of_mem_frameSobolevJets {J : Lp (V × (ι → V)) 2 (frameVolume e)}
    (hJ : J ∈ frameSobolevJets V he) : MemFrameL2Sobolev he 1 fun x => (J x).1 := by
  have hmem : MemLp (fun x => J x) 2 (frameVolume e) := Lp.memLp J
  refine ⟨hmem.fst, fun i x => (J x).2 i, fun i => ⟨hJ i, ?_⟩⟩
  exact (memLp_pi_iff.mp hmem.snd) i

/-- Every function of Sobolev class `L²_1` is, up to a null set, the first component of a
jet. -/
theorem exists_mem_frameSobolevJets_of_memFrameL2Sobolev_one {f : M → V}
    (hf : MemFrameL2Sobolev he 1 f) :
    ∃ J ∈ frameSobolevJets V he, (fun x => (J x).1) =ᵐ[frameVolume e] f := by
  obtain ⟨hf2, g, hg⟩ := hf
  have hmem : MemLp (fun x => (f x, fun i => g i x)) 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨hf2, memLp_pi_iff.mpr fun i => (hg i).2⟩
  have hae := hmem.coeFn_toLp
  have h1 : (fun x => (hmem.toLp _ x).1) =ᵐ[frameVolume e] f := by
    filter_upwards [hae] with x hx
    rw [hx]
  refine ⟨hmem.toLp _, fun i => ?_, h1⟩
  have h2 : (fun x => (hmem.toLp _ x).2 i) =ᵐ[frameVolume e] g i := by
    filter_upwards [hae] with x hx
    rw [hx]
  exact (hg i).1.congr h1.symm h2.symm

/-- The first component determines the jet: on a Hausdorff, σ-compact manifold two jets whose
first components agree almost everywhere are equal. -/
theorem eq_of_mem_frameSobolevJets_of_fst_ae_eq [T2Space M] [SigmaCompactSpace M]
    {J J' : Lp (V × (ι → V)) 2 (frameVolume e)} (hJ : J ∈ frameSobolevJets V he)
    (hJ' : J' ∈ frameSobolevJets V he)
    (h : (fun x => (J x).1) =ᵐ[frameVolume e] fun x => (J' x).1) : J = J' := by
  apply Lp.ext
  have h2 : ∀ i, (fun x => (J x).2 i) =ᵐ[frameVolume e] fun x => (J' x).2 i := fun i =>
    (hJ i).ae_eq ((hJ' i).congr h.symm (ae_eq_refl _))
  have h2' : ∀ᵐ x ∂frameVolume e, ∀ i, (J x).2 i = (J' x).2 i := ae_all_iff.mpr h2
  filter_upwards [h, h2'] with x hx1 hx2
  exact Prod.ext hx1 (funext hx2)

/-- On a compact Hausdorff manifold without boundary, for every smooth frame, a continuously
differentiable function together with its derivatives along the frame is a jet: the classical
derivatives are weak derivatives, by the divergence theorem for the frame. -/
theorem exists_mem_frameSobolevJets_of_contMDiff [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 1 f) :
    ∃ J ∈ frameSobolevJets V he,
      ∀ᵐ x ∂frameVolume e, J x = (f x, fun i => frameDeriv e i f x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hcont : Continuous fun x => (f x, fun i => frameDeriv e i f x) :=
    hf.continuous.prodMk (continuous_pi fun i =>
      continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hf le_rfl)
  have hF : MemLp (fun x => (f x, fun i => frameDeriv e i f x)) 2 (frameVolume e) :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hF.toLp _, fun i => ?_, hF.coeFn_toLp⟩
  refine (isWeakFrameDeriv_frameDeriv he i hf).congr ?_ ?_
  · filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  · filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]

/-- **The jets of another frame.**  Let `e` and `e'` be two smooth frames on a compact Hausdorff
manifold without boundary, with `e' i = ∑ j, A i j • e j` for the functions
`A i j = he.coeff j (e' i)`.  For every jet `J` of the frame `e` there is a jet of the frame
`e'` with the same function and with the derivatives `∑ j, A i j • (J ·).2 j`.  So the spaces
of jets of the two frames correspond, by the change of the components of the derivative: the
space `L²_1` with its derivatives does not depend on the frame, nor on the metric for which the
frame is orthonormal. -/
theorem exists_mem_frameSobolevJets_of_frames [T2Space M] [CompactSpace M]
    {e' : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {J : Lp (V × (ι → V)) 2 (frameVolume e)}
    (hJ : J ∈ frameSobolevJets V he) :
    ∃ J' ∈ frameSobolevJets V he', ∀ᵐ x ∂frameVolume e',
      J' x = ((J x).1, fun i => ∑ j, he.coeff j x (e' i x) • (J x).2 j) := by
  have hmem : MemLp (fun x => J x) 2 (frameVolume e) := Lp.memLp J
  have h1 : MemFrameL2Sobolev he 0 fun x => (J x).1 := hmem.fst
  have h2 : ∀ j, MemFrameL2Sobolev he 0 fun x => (J x).2 j :=
    fun j => (memLp_pi_iff.mp hmem.snd) j
  have hF : MemLp (fun x => ((J x).1, fun i => ∑ j, he.coeff j x (e' i x) • (J x).2 j)) 2
      (frameVolume e') := by
    refine memLp_prod_iff.mpr ⟨MemFrameL2Sobolev.of_frames he he' (k := 0) h1,
      memLp_pi_iff.mpr fun i => ?_⟩
    exact MemFrameL2Sobolev.of_frames he he' (k := 0) (MemFrameL2Sobolev.sum _ fun j _ =>
      (h2 j).smul_of_contMDiff (contMDiff_frameMatrix he he' i j))
  have hae := hF.coeFn_toLp
  refine ⟨hF.toLp _, fun i => ?_, hae⟩
  have e1 : (fun x => (hF.toLp _ x).1) =ᵐ[frameVolume e'] fun x => (J x).1 := by
    filter_upwards [hae] with x hx
    rw [hx]
  have e2 : (fun x => (hF.toLp _ x).2 i) =ᵐ[frameVolume e']
      fun x => ∑ j, he.coeff j x (e' i x) • (J x).2 j := by
    filter_upwards [hae] with x hx
    rw [hx]
  exact (IsWeakFrameDeriv.of_frames he he' hJ i).congr e1.symm e2.symm

end General

section Flat

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- On `Fin 3 → ℝ` with the coordinate frame, a smooth function with compact support together
with its partial derivatives is a jet. -/
theorem exists_mem_frameSobolevJets_stdFrame_of_smooth {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ J ∈ frameSobolevJets V isLocalFrameOn_stdFrame,
      (fun x => J x) =ᵐ[frameVolume stdFrame]
        fun x => (f x, fun i => fderiv ℝ f x (Pi.single i 1)) := by
  have hd : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ f x (Pi.single i 1)) 2
      (frameVolume stdFrame) := by
    intro i
    rw [frameVolume_stdFrame]
    exact ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1))
  have hf2 : MemLp f 2 (frameVolume stdFrame) := by
    rw [frameVolume_stdFrame]
    exact hf.continuous.memLp_of_hasCompactSupport hc
  have hmem : MemLp (fun x => (f x, fun i => fderiv ℝ f x (Pi.single i 1))) 2
      (frameVolume stdFrame) :=
    memLp_prod_iff.mpr ⟨hf2, memLp_pi_iff.mpr hd⟩
  have hae := hmem.coeFn_toLp
  refine ⟨hmem.toLp _, fun i => ?_, hae⟩
  have h1 : (fun x => (hmem.toLp _ x).1) =ᵐ[frameVolume stdFrame] f := by
    filter_upwards [hae] with x hx
    rw [hx]
  have h2 : (fun x => (hmem.toLp _ x).2 i) =ᵐ[frameVolume stdFrame]
      fun x => fderiv ℝ f x (Pi.single i 1) := by
    filter_upwards [hae] with x hx
    rw [hx]
  exact (isWeakFrameDeriv_stdFrame_of_contDiff (hf.of_le (by simp)) i).congr h1.symm h2.symm

end Flat

section Cube

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- On the flat cube, of finite volume, a constant function with zero derivatives is a jet. -/
theorem exists_mem_frameSobolevJets_cubeFrame_const (c : V) :
    ∃ J ∈ frameSobolevJets V isLocalFrameOn_cubeFrame,
      (fun x => J x) =ᵐ[frameVolume cubeFrame] fun _ => (c, fun _ => 0) := by
  have hmem : MemLp (fun _ : Fin 3 → ℝ => (c, fun _ : Fin 3 => (0 : V))) 2
      (frameVolume cubeFrame) := memLp_const _
  have hae := hmem.coeFn_toLp
  refine ⟨hmem.toLp _, fun i => ?_, hae⟩
  have h1 : (fun x => (hmem.toLp _ x).1) =ᵐ[frameVolume cubeFrame] fun _ => c := by
    filter_upwards [hae] with x hx
    rw [hx]
  have h2 : (fun x => (hmem.toLp _ x).2 i) =ᵐ[frameVolume cubeFrame] fun _ => (0 : V) := by
    filter_upwards [hae] with x hx
    rw [hx]
  have h := isWeakFrameDeriv_cubeFrame (contDiff_const : ContDiff ℝ 1 fun _ : Fin 3 → ℝ => c) i
  have h0 : frameDeriv cubeFrame i (fun _ : Fin 3 → ℝ => c) = fun _ => 0 := by
    funext x
    rw [frameDeriv_cubeFrame]
    simp
  rw [h0] at h
  exact h.congr h1.symm h2.symm

/-- The constant function `1` on the flat cube, with zero derivatives, is a jet. -/
theorem exists_mem_frameSobolevJets_cubeFrame_one :
    ∃ J ∈ frameSobolevJets ℝ isLocalFrameOn_cubeFrame,
      (fun x => J x) =ᵐ[frameVolume cubeFrame] fun _ => ((1 : ℝ), fun _ => (0 : ℝ)) :=
  exists_mem_frameSobolevJets_cubeFrame_const (1 : ℝ)

/-- A jet with a non-zero derivative: on the flat cube, with the frame
`(1 + (x i) ^ 2) ∂/∂(x i)`, the flat coordinate `θ = arctan (x 0)` together with the derivatives
`1`, `0`, `0` along the three frame fields is a jet. -/
theorem exists_mem_frameSobolevJets_cubeFrame_arctan :
    ∃ J ∈ frameSobolevJets ℝ isLocalFrameOn_cubeFrame,
      (fun x => J x) =ᵐ[frameVolume cubeFrame] fun x =>
        (Real.arctan (x 0), fun i => if i = 0 then (1 : ℝ) else 0) := by
  have hf : ContDiff ℝ 1 fun x : Fin 3 → ℝ => Real.arctan (x 0) :=
    (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0)).of_le le_top
  have hd : ∀ (i : Fin 3) (x : Fin 3 → ℝ),
      frameDeriv cubeFrame i (fun x : Fin 3 → ℝ => Real.arctan (x 0)) x =
        if i = 0 then 1 else 0 := by
    intro i x
    have h4 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.arctan (y 0))
        ((1 / (1 + x 0 ^ 2)) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) (f := fun y : Fin 3 → ℝ => y 0) x
        (Real.hasDerivAt_arctan (x 0)) (hasFDerivAt_apply 0 x)
    rw [frameDeriv_cubeFrame, h4.fderiv]
    by_cases hi : i = 0
    · subst hi
      have : (1 : ℝ) + x 0 ^ 2 ≠ 0 := by positivity
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, if_true]
      field_simp
    · have hi' : (0 : Fin 3) ≠ i := fun h => hi h.symm
      simp [hi, hi']
  have hmem : MemLp (fun x : Fin 3 → ℝ =>
      (Real.arctan (x 0), fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0)) 2
      (frameVolume cubeFrame) := by
    refine memLp_prod_iff.mpr ⟨?_, memLp_const _⟩
    exact MemLp.of_bound (Real.continuous_arctan.comp (continuous_apply 0)).aestronglyMeasurable
      (Real.pi / 2) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  have hae := hmem.coeFn_toLp
  refine ⟨hmem.toLp _, fun i => ?_, hae⟩
  have h1 : (fun x => (hmem.toLp _ x).1) =ᵐ[frameVolume cubeFrame]
      fun x => Real.arctan (x 0) := by
    filter_upwards [hae] with x hx
    rw [hx]
  have h2 : (fun x => (hmem.toLp _ x).2 i) =ᵐ[frameVolume cubeFrame]
      frameDeriv cubeFrame i (fun x : Fin 3 → ℝ => Real.arctan (x 0)) := by
    filter_upwards [hae] with x hx
    rw [hx, hd]
  exact (isWeakFrameDeriv_cubeFrame hf i).congr h1.symm h2.symm

/-- A pair that is not a jet: on the flat cube, a class whose first component vanishes almost
everywhere and whose derivative components are a non-zero constant is not a jet, because the
zero function has no other weak derivative than zero. -/
theorem notMem_frameSobolevJets_cubeFrame_zero_const {c : V} (hc : c ≠ 0)
    (J : Lp (V × (Fin 3 → V)) 2 (frameVolume cubeFrame))
    (hJ : (fun x => J x) =ᵐ[frameVolume cubeFrame] fun _ => (0, fun _ => c)) :
    J ∉ frameSobolevJets V isLocalFrameOn_cubeFrame := by
  intro hmem
  have h1 : (fun x => (J x).1) =ᵐ[frameVolume cubeFrame] fun _ => (0 : V) := by
    filter_upwards [hJ] with x hx
    rw [hx]
  have h2 : (fun x => (J x).2 0) =ᵐ[frameVolume cubeFrame] fun _ => c := by
    filter_upwards [hJ] with x hx
    rw [hx]
  have hz : IsWeakFrameDeriv isLocalFrameOn_cubeFrame 0 (fun _ : Fin 3 → ℝ => (0 : V))
      (fun _ => c) := (hmem 0).congr h1 h2
  have hae := hz.ae_eq (isWeakFrameDeriv_zero isLocalFrameOn_cubeFrame 0)
  have hne : {a : Fin 3 → ℝ | ¬ (c = 0)} = univ := by
    ext a
    simp [hc]
  have h0 := ae_iff.mp hae
  rw [hne] at h0
  exact frameVolume_cubeFrame_ne_zero (Measure.measure_univ_eq_zero.mp h0)

end Cube

section Divergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- In a frame with divergence: on `Fin 3 → ℝ` with the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, whose volume is `exp (-x 0) dx` and whose first field
has divergence `-1`, a smooth function `f` with compact support together with its derivatives
`∂₀ f`, `exp (x 0) ∂₁ f` and `∂₂ f` along the frame is a jet. -/
theorem exists_mem_frameSobolevJets_expFrame_of_smooth {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ J ∈ frameSobolevJets V isLocalFrameOn_expFrame,
      (fun x => J x) =ᵐ[frameVolume expFrame] fun x =>
        (f x, fun i => (if i = 1 then Real.exp (x 0) else 1) • fderiv ℝ f x (Pi.single i 1)) := by
  have : IsLocallyFiniteMeasure (frameVolume expFrame) := by
    rw [frameVolume_expFrame]
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (Real.continuous_exp.comp (continuous_apply 0).neg)
  have hd : ∀ i : Fin 3, MemLp (fun x : Fin 3 → ℝ =>
      (if i = 1 then Real.exp (x 0) else 1) • fderiv ℝ f x (Pi.single i 1)) 2
      (frameVolume expFrame) := by
    intro i
    have hcont : Continuous fun x : Fin 3 → ℝ => (if i = 1 then Real.exp (x 0) else (1 : ℝ)) := by
      split_ifs
      · exact Real.continuous_exp.comp (continuous_apply 0)
      · exact continuous_const
    exact (hcont.smul ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const)).memLp_of_hasCompactSupport
        ((hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)).smul_left)
  have hf2 : MemLp f 2 (frameVolume expFrame) := hf.continuous.memLp_of_hasCompactSupport hc
  have hmem : MemLp (fun x => (f x, fun i : Fin 3 =>
      (if i = 1 then Real.exp (x 0) else 1) • fderiv ℝ f x (Pi.single i 1))) 2
      (frameVolume expFrame) :=
    memLp_prod_iff.mpr ⟨hf2, memLp_pi_iff.mpr hd⟩
  have hae := hmem.coeFn_toLp
  refine ⟨hmem.toLp _, fun i => ?_, hae⟩
  have h1 : (fun x => (hmem.toLp _ x).1) =ᵐ[frameVolume expFrame] f := by
    filter_upwards [hae] with x hx
    rw [hx]
  have h2 : (fun x => (hmem.toLp _ x).2 i) =ᵐ[frameVolume expFrame]
      frameDeriv expFrame i f := by
    filter_upwards [hae] with x hx
    rw [hx, frameDeriv_expFrame_apply]
  exact (isWeakFrameDeriv_expFrame (hf.of_le (by simp)) i).congr h1.symm h2.symm

/-- The derivative components of a jet are the classical derivatives along the frame, also in a
frame with divergence: if the first component of a jet for the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` agrees almost everywhere with a function `f` of class
`C¹`, then its other components agree almost everywhere with `∂₀ f`, `exp (x 0) ∂₁ f` and
`∂₂ f`. -/
theorem snd_ae_eq_of_mem_frameSobolevJets_expFrame
    {J : Lp (V × (Fin 3 → V)) 2 (frameVolume expFrame)}
    (hJ : J ∈ frameSobolevJets V isLocalFrameOn_expFrame) {f : (Fin 3 → ℝ) → V}
    (hf : ContDiff ℝ 1 f) (h : (fun x => (J x).1) =ᵐ[frameVolume expFrame] f) (i : Fin 3) :
    (fun x => (J x).2 i) =ᵐ[frameVolume expFrame] fun x =>
      (if i = 1 then Real.exp (x 0) else 1) • fderiv ℝ f x (Pi.single i 1) := by
  have h2 : frameDeriv expFrame i f =
      fun x => (if i = 1 then Real.exp (x 0) else 1) • fderiv ℝ f x (Pi.single i 1) :=
    funext fun x => frameDeriv_expFrame_apply i f x
  rw [← h2]
  exact ((hJ i).congr h (ae_eq_refl _)).ae_eq (isWeakFrameDeriv_expFrame hf i)

/-- The divergence term is part of the notion: for the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` the pair of a function `f` of class `C¹` and of the
functions `∂₀ f - f`, `exp (x 0) ∂₁ f`, `∂₂ f`, which is what integration by parts against
`exp (-x 0) dx` gives when the divergence `-1` of the first field is forgotten, is not a jet
unless `f` vanishes almost everywhere. -/
theorem notMem_frameSobolevJets_expFrame_of_fst_sub
    (J : Lp (V × (Fin 3 → V)) 2 (frameVolume expFrame)) {f : (Fin 3 → ℝ) → V}
    (hf : ContDiff ℝ 1 f) (hne : ¬ f =ᵐ[frameVolume expFrame] 0)
    (h1 : (fun x => (J x).1) =ᵐ[frameVolume expFrame] f)
    (h2 : (fun x => (J x).2 0) =ᵐ[frameVolume expFrame]
      fun x => fderiv ℝ f x (Pi.single 0 1) - f x) :
    J ∉ frameSobolevJets V isLocalFrameOn_expFrame := by
  intro hJ
  apply hne
  have h3 := snd_ae_eq_of_mem_frameSobolevJets_expFrame hJ hf h1 0
  filter_upwards [h2, h3] with x hx2 hx3
  rw [hx2] at hx3
  simpa using hx3

end Divergence

section Torus

open FlatTorus Filter Topology

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- On a closed manifold: on the flat torus `ℝᵈ / ℤᵈ` with its coordinate frame, a function
whose pull-back to `ℝᵈ` is continuously differentiable, together with its derivatives along the
coordinate fields, is a jet. -/
theorem exists_mem_frameSobolevJets_torusFrame_of_contDiff {f : FlatTorus d → V}
    (hf : ContDiff ℝ 1 (f ∘ proj)) :
    ∃ J ∈ frameSobolevJets V (isLocalFrameOn_torusFrame (d := d)),
      (fun q => J q) =ᵐ[frameVolume torusFrame] fun q =>
        (f q, fun i => frameDeriv torusFrame i f q) := by
  have hmem : MemLp (fun q => (f q, fun i => frameDeriv torusFrame i f q)) 2
      (frameVolume (torusFrame (d := d))) := by
    rw [frameVolume_torusFrame_eq_haar]
    exact memLp_haar_of_continuous ((isQuotientMap_proj.continuous_iff.2 hf.continuous).prodMk
      (continuous_pi fun i => continuous_frameDeriv_torusFrame hf i)) 2
  have hae := hmem.coeFn_toLp
  refine ⟨hmem.toLp _, fun i => ?_, hae⟩
  have h1 : (fun q => (hmem.toLp _ q).1) =ᵐ[frameVolume torusFrame] f := by
    filter_upwards [hae] with q hq
    rw [hq]
  have h2 : (fun q => (hmem.toLp _ q).2 i) =ᵐ[frameVolume torusFrame]
      frameDeriv torusFrame i f := by
    filter_upwards [hae] with q hq
    rw [hq]
  exact (isWeakFrameDeriv_torusFrame hf i).congr h1.symm h2.symm

/-- A jet on a closed manifold, with its values: on the flat torus the character `γ` with
frequency `n`, induced by `x ↦ exp (2 π i ∑ j, n j * x j)`, together with its derivatives
`2 π i (n j) γ` along the coordinate fields, is a jet. -/
theorem exists_mem_frameSobolevJets_torusFrame_phase (n : Fin d → ℤ) :
    ∃ J ∈ frameSobolevJets ℂ (isLocalFrameOn_torusFrame (d := d)),
      (fun q => J q) =ᵐ[frameVolume torusFrame] fun q =>
        (torusPhase n q, fun i => (2 * Real.pi * (n i) * Complex.I) * torusPhase n q) := by
  obtain ⟨J, hJ, hae⟩ := exists_mem_frameSobolevJets_torusFrame_of_contDiff
    (f := torusPhase n) ((contDiff_torusPhase n).of_le (by simp))
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hae] with q hq
  rw [hq]
  exact Prod.ext rfl (funext fun i => frameDeriv_torusPhase n i q)

/-- The frequency of a character is read off its jet: a jet on the flat torus whose first
component is the character `γ` with frequency `n` has the component `2 π i (n i) γ` along the
`i`-th coordinate field, almost everywhere. -/
theorem snd_ae_eq_of_mem_frameSobolevJets_torusFrame_phase
    {J : Lp (ℂ × (Fin d → ℂ)) 2 (frameVolume (torusFrame (d := d)))}
    (hJ : J ∈ frameSobolevJets ℂ (isLocalFrameOn_torusFrame (d := d))) (n : Fin d → ℤ)
    (h : (fun q => (J q).1) =ᵐ[frameVolume torusFrame] torusPhase n) (i : Fin d) :
    (fun q => (J q).2 i) =ᵐ[frameVolume torusFrame]
      fun q => (2 * Real.pi * (n i) * Complex.I) * torusPhase n q := by
  have h2 : frameDeriv torusFrame i (torusPhase n) =
      fun q => (2 * Real.pi * (n i) * Complex.I) * torusPhase n q :=
    funext fun q => frameDeriv_torusPhase n i q
  rw [← h2]
  exact ((hJ i).congr h (ae_eq_refl _)).ae_eq
    (isWeakFrameDeriv_torusFrame ((contDiff_torusPhase n).of_le (by simp)) i)

/-- A pair that is not a jet on the torus: a class whose first component is a character with
non-zero frequency along the `i`-th coordinate, and whose component along the `i`-th coordinate
field vanishes almost everywhere, is not a jet. -/
theorem notMem_frameSobolevJets_torusFrame_phase_zero {n : Fin d → ℤ} {i : Fin d} (hn : n i ≠ 0)
    (J : Lp (ℂ × (Fin d → ℂ)) 2 (frameVolume (torusFrame (d := d))))
    (h1 : (fun q => (J q).1) =ᵐ[frameVolume torusFrame] torusPhase n)
    (h2 : (fun q => (J q).2 i) =ᵐ[frameVolume torusFrame] fun _ => 0) :
    J ∉ frameSobolevJets ℂ (isLocalFrameOn_torusFrame (d := d)) := by
  intro hJ
  have h3 := snd_ae_eq_of_mem_frameSobolevJets_torusFrame_phase hJ n h1 i
  have h4 : ∀ᵐ _ ∂frameVolume (torusFrame (d := d)), False := by
    filter_upwards [h2, h3] with q hq2 hq3
    rw [hq2] at hq3
    have hnorm := norm_torusPhase n q
    have hz : torusPhase n q = 0 := by
      rcases mul_eq_zero.mp hq3.symm with h | h
      · exfalso
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hni : ((n i : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hn
        simp [hpi, hni, Complex.I_ne_zero] at h
      · exact h
    rw [hz, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have : (ae (frameVolume (torusFrame (d := d)))).NeBot :=
    ae_neBot.mpr frameVolume_torusFrame_ne_zero
  exact Filter.eventually_const.mp h4

/-- The Sobolev space is complete on a closed manifold: on the flat torus the jets form a closed
subspace of the space `L²` of pairs, so that `L²_1` is a Banach space for the norm of a function
together with its derivatives. -/
theorem isClosed_setOf_mem_frameSobolevJets_torusFrame :
    IsClosed {J : Lp (V × (Fin d → V)) 2 (frameVolume (torusFrame (d := d))) |
      J ∈ frameSobolevJets V (isLocalFrameOn_torusFrame (d := d))} := by
  have hprob := isProbabilityMeasure_frameVolume_torusFrame (d := d)
  refine IsSeqClosed.isClosed fun J J₀ hJ hlim i w hw hc => ?_
  have hw1 : ContDiff ℝ 1 (w ∘ proj) :=
    ((contMDiff_iff_contDiff_comp_proj w).1 hw).of_le (by simp)
  have hcw : Continuous w := isQuotientMap_proj.continuous_iff.2 hw1.continuous
  have hcd : Continuous (frameDeriv torusFrame i w) := continuous_frameDeriv_torusFrame hw1 i
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous hcw
  obtain ⟨C', hC'⟩ := exists_norm_le_of_continuous hcd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hC0' : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  -- integrability of the two terms, for every class
  have int1 : ∀ K : Lp (V × (Fin d → V)) 2 (frameVolume (torusFrame (d := d))),
      Integrable (fun q => w q • (K q).2 i) (frameVolume torusFrame) := fun K =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => V) i).integrable_comp
      ((Lp.memLp K).integrable one_le_two).snd).bdd_smul C hcw.aestronglyMeasurable
        (ae_of_all _ hC))
  have int2 : ∀ K : Lp (V × (Fin d → V)) 2 (frameVolume (torusFrame (d := d))),
      Integrable (fun q => frameDeriv torusFrame i w q • (K q).1) (frameVolume torusFrame) :=
    fun K => ((Lp.memLp K).integrable one_le_two).fst.bdd_smul C' hcd.aestronglyMeasurable
      (ae_of_all _ hC')
  have hdiv : ∀ K : Lp (V × (Fin d → V)) 2 (frameVolume (torusFrame (d := d))),
      (fun q => (frameDeriv torusFrame i w q +
        frameDivergence (isLocalFrameOn_torusFrame (d := d)) i q * w q) • (K q).1) =
      fun q => frameDeriv torusFrame i w q • (K q).1 := by
    intro K
    funext q
    rw [frameDivergence_torusFrame, zero_mul, add_zero]
  -- the identity for the jets of the sequence
  have hzero : ∀ n, ∫ q, (w q • (J n q).2 i + frameDeriv torusFrame i w q • (J n q).1)
      ∂frameVolume torusFrame = 0 := by
    intro n
    obtain ⟨-, -, h3⟩ := hJ n i w hw hc
    rw [hdiv] at h3
    rw [integral_add (int1 _) (int2 _), h3, neg_add_cancel]
  -- convergence of the integrals
  have hbound : ∀ n, ∫⁻ q, ‖(w q • (J n q).2 i + frameDeriv torusFrame i w q • (J n q).1) -
      (w q • (J₀ q).2 i + frameDeriv torusFrame i w q • (J₀ q).1)‖ₑ ∂frameVolume torusFrame ≤
      ENNReal.ofReal (C + C') * eLpNorm (⇑(J n) - ⇑J₀) 2 (frameVolume torusFrame) := by
    intro n
    have hexp : eLpNorm (⇑(J n) - ⇑J₀) 1 (frameVolume (torusFrame (d := d))) ≤
        eLpNorm (⇑(J n) - ⇑J₀) 2 (frameVolume torusFrame) :=
      eLpNorm_le_eLpNorm_of_exponent_le one_le_two
        ((Lp.aestronglyMeasurable (J n)).sub (Lp.aestronglyMeasurable J₀))
    refine le_trans ?_ (mul_le_mul' le_rfl hexp)
    rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun q => ?_
    rw [← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (add_nonneg hC0 hC0')]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (w q • (J n q).2 i + frameDeriv torusFrame i w q • (J n q).1) -
        (w q • (J₀ q).2 i + frameDeriv torusFrame i w q • (J₀ q).1) =
        w q • ((J n q - J₀ q).2 i) + frameDeriv torusFrame i w q • (J n q - J₀ q).1 := by
      simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, smul_sub]
      abel
    have h1 : ‖(J n q - J₀ q).2 i‖ ≤ ‖J n q - J₀ q‖ :=
      (norm_le_pi_norm _ i).trans (norm_snd_le _)
    have h2 : ‖(J n q - J₀ q).1‖ ≤ ‖J n q - J₀ q‖ := norm_fst_le _
    rw [e1, Pi.sub_apply]
    calc ‖w q • ((J n q - J₀ q).2 i) + frameDeriv torusFrame i w q • (J n q - J₀ q).1‖
        ≤ ‖w q‖ * ‖(J n q - J₀ q).2 i‖ + ‖frameDeriv torusFrame i w q‖ * ‖(J n q - J₀ q).1‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul]
      _ ≤ C * ‖J n q - J₀ q‖ + C' * ‖J n q - J₀ q‖ :=
          add_le_add (mul_le_mul (hC q) h1 (norm_nonneg _) hC0)
            (mul_le_mul (hC' q) h2 (norm_nonneg _) hC0')
      _ = (C + C') * ‖J n q - J₀ q‖ := by ring
  have hto : Tendsto (fun n => eLpNorm (⇑(J n) - ⇑J₀) 2 (frameVolume (torusFrame (d := d))))
      atTop (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' J J₀).mp hlim
  have hto' : Tendsto (fun n => ENNReal.ofReal (C + C') *
      eLpNorm (⇑(J n) - ⇑J₀) 2 (frameVolume (torusFrame (d := d)))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C + C')) hto
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  have hlimint := tendsto_integral_of_L1
    (fun q => w q • (J₀ q).2 i + frameDeriv torusFrame i w q • (J₀ q).1)
    ((int1 J₀).add (int2 J₀)).aestronglyMeasurable
    (F := fun n q => w q • (J n q).2 i + frameDeriv torusFrame i w q • (J n q).1)
    (Eventually.of_forall fun n => (int1 (J n)).add (int2 (J n)))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hto'
      (fun _ => bot_le) hbound)
  simp only [hzero] at hlimint
  have h0 : ∫ q, (w q • (J₀ q).2 i + frameDeriv torusFrame i w q • (J₀ q).1)
      ∂frameVolume torusFrame = 0 := (tendsto_nhds_unique hlimint tendsto_const_nhds)
  rw [integral_add (int1 _) (int2 _)] at h0
  refine ⟨int1 J₀, ?_, ?_⟩
  · rw [hdiv]
    exact int2 J₀
  · rw [hdiv]
    exact eq_neg_of_add_eq_zero_left h0

/-- On the flat torus the space of jets, with the norm of `L²`, is complete. -/
theorem isComplete_setOf_mem_frameSobolevJets_torusFrame :
    IsComplete {J : Lp (V × (Fin d → V)) 2 (frameVolume (torusFrame (d := d))) |
      J ∈ frameSobolevJets V (isLocalFrameOn_torusFrame (d := d))} :=
  isClosed_setOf_mem_frameSobolevJets_torusFrame.isComplete

end Torus

end Manifold
