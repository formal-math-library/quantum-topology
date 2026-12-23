/-
Configurations of the solid torus which decay along the end.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Piece
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Square integrability on the solid torus

The coordinates of the end carry Lebesgue measure of one cell of the periods to the volume of the
frame, and the rest is compact.  So a continuous field which falls off exponentially in the
coordinate across is square integrable, and a periodic configuration of three-space which solves
the equations of the piece for some field and tends exponentially to the reference, with its
derivatives, is a monopole of the piece.  The
reference is the vortex of degree zero: the constant solution on the end.

## Main definitions

* `SeibergWitten.SolidTorus.pieceReference`: the reference.

## Main results

* `SeibergWitten.SolidTorus.IsSolidTorusCover.memLp_of_decay`: square integrability.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.isEndMonopole_coverMap`: the criterion.
* `SeibergWitten.SolidTorus.isTorusMonopole_zero`: the reference is a vortex.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Quaternion Manifold Real MeasureTheory

noncomputable section

namespace SeibergWitten.SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {q : ℝ → ℝ} {s ℓ r : ℝ} {Φ : (Fin 3 → ℝ) → M}

/-- The reference of the piece: the vortex of degree zero. -/
def pieceReference (Φ : (Fin 3 → ℝ) → M) (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (s r : ℝ) : M → ℍ[ℝ] × (Fin 3 → ℝ) :=
  coverMap Φ (endMonopole hqs hq s r 0 0 0)

/-- A cell of the periods beyond a height. -/
def endCell (ℓ T : ℝ) : Set (Fin 3 → ℝ) :=
  {u | u 0 ∈ Ico (0 : ℝ) ℓ ∧ u 1 ∈ Ico (0 : ℝ) (2 * π) ∧ T < u 2}

theorem measurableSet_endCell (ℓ T : ℝ) : MeasurableSet (endCell ℓ T) :=
  ((measurableSet_Ico.preimage (measurable_pi_apply 0)).inter
    ((measurableSet_Ico.preimage (measurable_pi_apply 1)).inter
      (measurableSet_Ioi.preimage (measurable_pi_apply 2))))

/-- The coordinates are injective on a cell up to the translations along the core. -/
theorem eq_of_mem_endCell {T : ℝ} {u u' : Fin 3 → ℝ} (hu : u ∈ endCell ℓ T)
    (hu' : u' ∈ endCell ℓ T) {m : ℤ} (h : endMap s u' = endMap s u + Pi.single 0 ((m : ℝ) * ℓ)) :
    u' = u := by
  obtain ⟨m', n, hd⟩ := mem_endLattice.1 (exists_endMap_add_iff.1 ⟨m, h⟩)
  have h0 := congrFun hd 0
  have h1 := congrFun hd 1
  have h2 := congrFun hd 2
  simp at h0 h1 h2
  have hm : m' = 0 := by
    have hℓ : 0 < ℓ := hu.1.1.trans_lt hu.1.2
    have h3 : (-1 : ℝ) < m' ∧ (m' : ℝ) < 1 := by
      constructor <;> nlinarith [hu.1.1, hu.1.2, hu'.1.1, hu'.1.2]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast abs_lt.2 h3)
  subst hm
  have hn : n = 0 := by
    simp at h1
    have h3 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
      constructor <;> nlinarith [hu.2.1.1, hu.2.1.2, hu'.2.1.1, hu'.2.1.2, pi_pos, h1]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast abs_lt.2 h3)
  subst hn
  funext i
  fin_cases i <;> simp at h0 h1 h2 ⊢ <;> linarith

/-- Every point at a height has a translate in a cell. -/
theorem exists_mem_endCell (hℓ : 0 < ℓ) {T : ℝ} {u : Fin 3 → ℝ} (hu : T < u 2) :
    ∃ u' ∈ endCell ℓ T, u' 2 = u 2 ∧
      ∃ m : ℤ, endMap s u' = endMap s u + Pi.single 0 ((m : ℝ) * ℓ) := by
  set m : ℤ := -⌊u 0 / ℓ⌋
  set n : ℤ := -⌊(u 1 - s * (m * ℓ)) / (2 * π)⌋
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine ⟨u + ![(m : ℝ) * ℓ, -(s * (m * ℓ)) + 2 * π * n, 0],
    ⟨?_, ?_, by simpa using hu⟩, by simp, exists_endMap_add_iff.2
      (mem_endLattice.2 ⟨m, n, by simp⟩)⟩
  · simp [m]
    constructor
    · linarith [(le_div_iff₀ hℓ).1 (Int.floor_le (u 0 / ℓ))]
    · linarith [(div_lt_iff₀ hℓ).1 (Int.lt_floor_add_one (u 0 / ℓ))]
  · have h1 := Int.floor_le ((u 1 - s * (m * ℓ)) / (2 * π))
    have h2 := Int.lt_floor_add_one ((u 1 - s * (m * ℓ)) / (2 * π))
    rw [le_div_iff₀ hp] at h1
    rw [div_lt_iff₀ hp] at h2
    simp only [Pi.add_apply, Matrix.cons_val_one, mem_Ico, n, Int.cast_neg, Matrix.cons_val_zero]
    constructor <;> nlinarith

/-- An exponential is square integrable on a cell. -/
theorem memLp_exp_endCell (ℓ C : ℝ) {μ : ℝ} (hμ : 0 < μ) (T : ℝ) :
    MemLp (fun u : Fin 3 → ℝ => C * exp (-(μ * u 2))) 2 (volume.restrict (endCell ℓ T)) := by
  have hm : AEStronglyMeasurable (fun u : Fin 3 → ℝ => C * exp (-(μ * u 2)))
      (volume.restrict (endCell ℓ T)) := (Continuous.aestronglyMeasurable (by fun_prop))
  refine (memLp_two_iff_integrable_sq hm).2 (IntegrableOn.integrable ?_)
  let g : Fin 3 → ℝ → ℝ := ![(Ico 0 ℓ).indicator fun _ => C ^ 2,
    (Ico 0 (2 * π)).indicator fun _ => 1, (Ioi T).indicator fun t => exp (-(2 * μ) * t)]
  have hg : ∀ i, Integrable (g i) volume := fun i => by
    fin_cases i
    · exact (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
    · exact (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
    · exact (integrableOn_exp_mul_Ioi (by linarith) T).integrable_indicator measurableSet_Ioi
  refine (Integrable.fintype_prod hg).integrableOn.congr_fun (fun u hu => ?_)
    (measurableSet_endCell ℓ T)
  simp only [g, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    indicator_of_mem hu.1, indicator_of_mem hu.2.1, indicator_of_mem (show u 2 ∈ Ioi T from hu.2.2)]
  rw [mul_one, mul_pow, ← exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The reference is a vortex. -/
theorem isTorusMonopole_zero (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (hℓ : 0 < ℓ)
    (hr : 0 < r) :
    IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r) (vortexSpinor r 0 0)
        (vortexGauge q s 0 0) ∧
      ContDiff ℝ ∞ (vortexSpinor r 0 0) ∧ ContDiff ℝ ∞ (vortexGauge q s 0 0) :=
  isTorusMonopole_vortex hqs hq hℓ hr (fun y k => endPerturbation_apply hqs hq y k)
    contDiffOn_const contDiffOn_const (fun σ _ => hasDerivWithinAt_const σ _ 0)
    (fun σ _ => by simp) (by simp)

/-- A vortex read in the end frame is smooth. -/
theorem contDiff_endMonopole (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) {k : ℕ}
    {v w : ℝ → ℝ} (hψ : ContDiff ℝ ∞ (vortexSpinor r k v))
    (ha : ContDiff ℝ ∞ (vortexGauge q s k w)) :
    ContDiff ℝ ∞ (endMonopole hqs hq s r k v w) := by
  have hA : ContDiff ℝ ∞ fun y (j l : Fin 3) => endFrameMatrix y j l :=
    contDiff_pi.2 fun j => contDiff_pi.2 fun l => contDiff_endFrameMatrix j l
  refine ContDiff.prodMk ?_ (contDiff_pi.2 fun m => ?_)
  · show ContDiff ℝ ∞ fun y => rotQ (frameMatrix _ _ y) (vortexSpinor r k v y)
    simp only [frameMatrix_endFrame hqs hq, rotQ_eq_reQL_add_rotImL]
    exact (reQL.contDiff.comp hψ).add
      (rotImL.isBoundedBilinearMap.contDiff.comp (hA.prodMk hψ))
  · simp only [frameMatrix_endFrame hqs hq]
    refine ContDiff.sum fun n _ => (contDiff_endFrameMatrix m n).mul
      ((contDiff_pi.1 ha n).sub ?_)
    exact contMDiff_iff_contDiff.1 (contMDiff_frameRotationForm
      (isLocalFrameOn_torusFrame hqs hq) (isLocalFrameOn_endFrame hqs hq)
      (contMDiff_torusFrame_zero hqs hq) torusFrame_zero_ne_zero n)

/-- On the end the reference is the constant solution. -/
theorem endMonopole_zero_endMap (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) (r : ℝ) {u : Fin 3 → ℝ} (hu : log 2 ≤ u 2) :
    endMonopole hqs hq s r 0 0 0 (endMap s u) = (((2 * √r : ℝ) : ℍ[ℝ]), 0) := by
  have h4 : 2 < exp (2 * u 2) :=
    calc (2 : ℝ) < exp (log 2) * exp (log 2) := by norm_num [exp_log]
      _ ≤ exp (2 * u 2) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  rw [endMonopole_endMap hqs hq hA r 0 0 0 h4 h4]
  refine Prod.ext ?_ ?_
  · simp [endSpinor, endProfile, spinorSMul]
  · have h0 : (fun i => endGauge 0 (0 : ℝ → ℝ) u i +
        2 * fderiv ℝ (fun z : Fin 3 → ℝ => -(((0 : ℕ) : ℝ) * endAngle s z)) u (Pi.single i 1)) =
        (0 : Fin 3 → ℝ) := by
      funext i
      fin_cases i <;> simp [endGauge, endProfileDeriv]
    simp only [h0, Matrix.mulVec_zero]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [BoundarylessManifold I M]

namespace IsSolidTorusCover

variable (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
  (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹)
include hΦ hqs hq hA

/-- **Exponential decay along the end gives square integrability.** -/
theorem memLp_of_decay {V : Type*} [NormedAddCommGroup V] [SecondCountableTopology V]
    {g : M → V} {T C μ : ℝ} (hμ : 0 < μ) (hg : Continuous g)
    (h : ∀ u : Fin 3 → ℝ, T < u 2 → ‖g (Φ (endMap s u))‖ ≤ C * exp (-(μ * u 2))) :
    MemLp g 2 (frameVolume (pieceFrame I Φ q s)) := by
  classical
  have he := hΦ.isLocalFrameOn_pieceFrame (s := s) hqs hq
  set ν := frameVolume (pieceFrame I Φ q s)
  set T' := max T (log 2)
  set Ψ : (Fin 3 → ℝ) → M := fun u => Φ (endMap s u)
  set O : Set (Fin 3 → ℝ) := {u | log 2 < u 2}
  have hO : IsOpen O := isOpen_Ioi.preimage (continuous_apply 2)
  have hΨ : ∀ u, MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) I Ψ u := fun u =>
    (hΦ.mdifferentiableAt _).comp u
      (contDiff_endMap.differentiable (n := 1) one_ne_zero u).mdifferentiableAt
  have hΨc : Continuous Ψ := hΦ.contMDiff.continuous.comp (contDiff_endMap (n := 0)).continuous
  set U := {x | 0 < pieceExhaustion Φ x}
  have hU := hΦ.isRotatedFlatRegion_piece (s := s) (he := he) hqs hq hA
  set A : M → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    if x ∈ U then Cylinder.axisTurn (direction he (pieceField I Φ q s) x) else 1
  have hAdet : ∀ x, |(A x).det| = 1 := fun x => by
    by_cases hx : x ∈ U
    · simp only [A, if_pos hx, (Cylinder.axisTurn_orthogonal (hU.direction_two x hx)
        (hU.sum_direction_sq x hx)).2, abs_one]
    · simp [A, if_neg hx]
  have hd : ∀ u ∈ O, ∀ i, mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Ψ u (Pi.single i 1) =
      ∑ j, A (Ψ u) i j • pieceFrame I Φ q s j (Ψ u) := fun u (hu : log 2 < u 2) i => by
    refine (hΦ.mfderiv_endMap hqs hq (he := he) hA hu.le i).trans ?_
    have hmem : Ψ u ∈ U := by
      show 0 < pieceExhaustion Φ (Φ (endMap s u))
      rw [hΦ.pieceExhaustion_endMap hu.le]
      linarith
    simp only [A, if_pos hmem]
    rfl
  have hcell : endCell ℓ T' ⊆ O := fun u hu => (le_max_right _ _).trans_lt hu.2.2
  have hinj : InjOn Ψ (endCell ℓ T') := fun u hu u' hu' he' => by
    obtain ⟨m, hm⟩ := (hΦ.eq_iff _ _).1 he'
    exact (eq_of_mem_endCell hu hu' hm).symm
  have hm : Measurable Ψ := hΨc.measurable
  have hmap : ν.restrict (Ψ '' endCell ℓ T') = (volume.restrict (endCell ℓ T')).map Ψ := by
    ext t ht
    rw [Measure.restrict_apply ht, Measure.map_apply hm ht,
      Measure.restrict_apply (hm ht), inter_comm t, ← image_inter_preimage, inter_comm]
    exact frameVolume_image_of_coordinateMap he hO (fun u _ => hΨ u) hAdet hd
      ((hm ht).inter (measurableSet_endCell ℓ T')) (inter_subset_right.trans hcell)
      (hinj.mono inter_subset_right)
  set K := {x | pieceExhaustion Φ x ≤ T' - log 2}
  have hK : IsCompact K := hΦ.isCompact_pieceExhaustion_le _
  have hcover : K ∪ Ψ '' endCell ℓ T' = univ := eq_univ_of_forall fun x => by
    by_cases hx : pieceExhaustion Φ x ≤ T' - log 2
    · exact Or.inl hx
    · push Not at hx
      obtain ⟨u, hu, rfl⟩ := hΦ.exists_endMap_eq_of_pos (s := s)
        (x := x) ((sub_nonneg.2 (le_max_right T (log 2))).trans_lt hx)
      rw [hΦ.pieceExhaustion_endMap hu.le] at hx
      obtain ⟨u', hu', -, m, hm'⟩ :=
        exists_mem_endCell (s := s) hΦ.period_pos (show T' < u 2 by linarith)
      exact Or.inr ⟨u', hu', by rw [show Ψ u' = Φ (endMap s u') from rfl, hm', hΦ.add_single]⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have : Fact (ν K < ⊤) := ⟨hK.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hK2 : MemLp g 2 (ν.restrict K) := MemLp.of_bound hg.aestronglyMeasurable B
    (ae_restrict_of_forall_mem hK.measurableSet hB)
  have hS2 : MemLp g 2 (ν.restrict (Ψ '' endCell ℓ T')) := by
    rw [hmap, memLp_map_measure_iff hg.aestronglyMeasurable hm.aemeasurable]
    refine (memLp_exp_endCell ℓ C hμ T').mono' (hg.comp hΨc).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_endCell ℓ T') fun u hu =>
        h u ((le_max_left _ _).trans_lt hu.2.2))
  have hint := Integrable.add_measure ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1
    hK2) ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hS2)
  refine ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 hint).mono_measure ?_
  conv_lhs => rw [← Measure.restrict_univ (μ := ν), ← hcover]
  exact Measure.restrict_union_le _ _

/-- **A periodic solution for a field which tends exponentially to the reference is a monopole
of that field.** -/
theorem isEndMonopole_coverMap (hr : 0 < r)
    {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ}
    {f : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)} (hfp : Periodic f (Pi.single 0 ℓ))
    (hf : ContDiff ℝ ∞ f) {w : (x : M) → TangentSpace I x}
    (heq : ∀ y, seibergWittenAt he w (pieceForm hqs hq s r he) (Φ y)
      (f y, fun i => frameDeriv (endFrame q s) i f y) = 0)
    {T C μ : ℝ} (hμ : 0 < μ)
    (hdecay : ∀ u : Fin 3 → ℝ, T < u 2 →
      ‖f (endMap s u) - (((2 * √r : ℝ) : ℍ[ℝ]), 0)‖ ≤ C * exp (-(μ * u 2)) ∧
      ∀ i, ‖fderiv ℝ (f ∘ endMap s) u (Pi.single i 1)‖ ≤ C * exp (-(μ * u 2))) :
    Cylinder.IsEndMonopole he w (pieceForm hqs hq s r he)
      (pieceReference Φ hqs hq s r) (coverMap Φ f) := by
  obtain ⟨hR₀, hψ₀, ha₀⟩ := isTorusMonopole_zero (s := s) hqs hq hΦ.period_pos hr
  have hRp : Periodic (endMonopole hqs hq s r 0 0 0) (Pi.single 0 ℓ) :=
    endMonopole_add hqs hq hR₀
  have hRs := contDiff_endMonopole hqs hq hψ₀ ha₀
  have hfM := hΦ.contMDiff_coverMap hfp hf
  have hRM : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (pieceReference Φ hqs hq s r) :=
    hΦ.contMDiff_coverMap hRp hRs
  have hd : ∀ i y, frameDeriv (pieceFrame I Φ q s) i (coverMap Φ f) (Φ y) =
      frameDeriv (endFrame q s) i f y := fun i y =>
    hΦ.frameDeriv_coverMap periodic_endFrame hfp hf i y
  have hdR : ∀ i y, frameDeriv (pieceFrame I Φ q s) i (pieceReference Φ hqs hq s r) (Φ y) =
      frameDeriv (endFrame q s) i (endMonopole hqs hq s r 0 0 0) y := fun i y =>
    hΦ.frameDeriv_coverMap periodic_endFrame hRp hRs i y
  refine ⟨hfM, fun x => ?_, hΦ.memLp_of_decay hqs hq hA (T := max T (log 2)) hμ (C := C) ?_ ?_,
    fun i => ?_⟩
  · obtain ⟨y, rfl⟩ := hΦ.surjective x
    simp only [hd, hΦ.coverMap_apply hfp]
    exact heq y
  · exact hfM.continuous.sub hRM.continuous
  · intro u hu
    rw [hΦ.coverMap_apply hfp, pieceReference, hΦ.coverMap_apply hRp,
      endMonopole_zero_endMap hqs hq hA r ((le_max_right _ _).trans hu.le)]
    exact (hdecay u ((le_max_left _ _).trans_lt hu)).1
  · refine hΦ.memLp_of_decay hqs hq hA (T := max T (log 2))
      (C := 3 * C) hμ ?_ fun u hu => ?_
    · exact (continuous_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)).continuous
        hfM (by simp)).sub (continuous_frameDeriv
        (contMDiffOn_univ.1 (he.contMDiffOn i)).continuous hRM (by simp))
    rw [hd, hdR]
    have h2 : 2 < exp (2 * u 2) :=
      calc (2 : ℝ) < exp (log 2) * exp (log 2) := by norm_num [exp_log]
        _ ≤ exp (2 * u 2) := by
          rw [← exp_add]; exact exp_le_exp.2 (by linarith [le_max_right T (log 2)])
    have hg : ∀ {F : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)}, ContDiff ℝ ∞ F →
        frameDeriv (endFrame q s) i F (endMap s u) =
          ∑ m, normalTurn s u i m • fderiv ℝ (F ∘ endMap s) u (Pi.single m 1) := fun {F} hF => by
      rw [frameDeriv, mfderiv_eq_fderiv]
      show fderiv ℝ F (endMap s u) (endFrame q s i (endMap s u)) = _
      rw [endFrame_endMap h2.le (hA _ h2.le), map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, fderiv_comp u (hF.differentiable (by simp) _)
        (contDiff_endMap.differentiable (n := 1) one_ne_zero u)]
      rfl
    have hR0 : ∀ m, fderiv ℝ (endMonopole hqs hq s r 0 0 0 ∘ endMap s) u (Pi.single m 1) = 0 :=
      fun m => by
      have hev : endMonopole hqs hq s r 0 0 0 ∘ endMap s =ᶠ[𝓝 u]
          fun _ => (((2 * √r : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ)) := by
        filter_upwards [(continuous_apply (2 : Fin 3)).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds ((le_max_right T (log 2)).trans_lt hu))] with z hz
        exact endMonopole_zero_endMap hqs hq hA r (le_of_lt hz)
      rw [hev.fderiv_eq]
      simp
    rw [hg hf, hg hRs]
    simp only [hR0, smul_zero, Finset.sum_const_zero, sub_zero]
    have hn : ∀ m, |normalTurn s u i m| ≤ 1 := fun m => by
      fin_cases i <;> fin_cases m <;>
        simp [normalTurn, abs_sin_le_one, abs_cos_le_one]
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ m, ‖normalTurn s u i m • fderiv ℝ (f ∘ endMap s) u (Pi.single m 1)‖ ≤
        C * exp (-(μ * u 2)) := fun m => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hn m)).trans
        ((hdecay u ((le_max_left _ _).trans_lt hu)).2 m)
    exact (Finset.sum_le_sum fun m _ => h3 m).trans_eq (by simp; ring)

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
