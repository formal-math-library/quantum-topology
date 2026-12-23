/-
Energy of equivariant maps and periodic variations.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Bochner
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Unfolding
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Energy and periodic variations

The energy of an equivariant map is the integral of its density over the fundamental set.  The
sum of the translates of a compactly supported map is a linearly equivariant map of finite energy,
and pairing it with an equivariant map unfolds to an integral over the whole space.

## Main definitions

* `SpineCalculus.InfinitesimalRigidity.energy`: the energy.
* `SpineCalculus.InfinitesimalRigidity.periodize`: the sum of the translates.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {F : Set UpperHalfSpace}
  {L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {c d : Γ → Fin 3 → ℂ}
  {f g : ℂ × ℝ → Fin 3 → ℂ}

/-- The energy of a map over a set. -/
def energy (F : Set UpperHalfSpace) (f : ℂ × ℝ → Fin 3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ p in F, ENNReal.ofReal (energyPair f f (coords p))

/-- The pairing of the differentials of two maps over a set. -/
def energyInner (F : Set UpperHalfSpace) (f g : ℂ × ℝ → Fin 3 → ℂ) : ℝ :=
  ∫ p in F, energyPair f g (coords p)

/-- The differential in the frame is linear in the map. -/
theorem frameField_add_smul {y : ℂ × ℝ} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (r : ℝ) :
    frameField (f + r • g) y = frameField f y + r • frameField g y := by
  funext i
  simp only [frameField, frameTriple, frameForm, Pi.add_apply, Pi.smul_apply]
  rw [fderiv_add hf (hg.const_smul r), fderiv_const_smul hg r]
  simp [frameAd_add, frameAd_smul, smul_comm y.2 r]

/-- The energy density is non-negative. -/
theorem energyPair_nonneg (f : ℂ × ℝ → Fin 3 → ℂ) (y : ℂ × ℝ) : 0 ≤ energyPair f f y :=
  tripleNormSq_nonneg _

/-- The energy density along a line of maps is a quadratic polynomial. -/
theorem energyPair_add_smul {y : ℂ × ℝ} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (r : ℝ) :
    energyPair (f + r • g) (f + r • g) y =
      energyPair f f y + 2 * r * energyPair f g y + r ^ 2 * energyPair g g y := by
  simp only [energyPair, frameField_add_smul hf hg, Pi.add_apply, Pi.smul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_smul_left,
    frobInner_smul_right, frobInner_smul_left, frobInner_smul_right]
  rw [frobInner_comm (frameField g y i) (frameField f y i)]
  ring

/-- The mixed energy density is bounded by the mean of the two densities. -/
theorem abs_energyPair_le (f g : ℂ × ℝ → Fin 3 → ℂ) (y : ℂ × ℝ) :
    |energyPair f g y| ≤ (energyPair f f y + energyPair g g y) / 2 := by
  simp only [energyPair, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := frobInner_sq_le (frameField f y i) (frameField g y i)
  have h1 := frobInner_self_nonneg (frameField f y i)
  have h2 := frobInner_self_nonneg (frameField g y i)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (frobInner (frameField f y i) (frameField f y i) -
    frobInner (frameField g y i) (frameField g y i))]

/-- The framed differential of a map of class two is of class one. -/
theorem contDiffOn_frameField (hf : ContDiffOn ℝ 2 f {y | 0 < y.2}) :
    ContDiffOn ℝ 1 (frameField f) {y | 0 < y.2} := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  have hd := hf.fderiv_of_isOpen hU (m := 1) le_rfl
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun l => ?_
  have hw : ∀ k, ContDiffOn ℝ 1 (fun y => fderiv ℝ f y (y.2 • tangentBasis i) k) {y | 0 < y.2} :=
    fun k => contDiffOn_pi.1 (hd.clm_apply (by fun_prop)) k
  have ht : ContDiffOn ℝ 1 (fun y : ℂ × ℝ => (y.2 : ℂ)) {y | 0 < y.2} :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn
  have hz : ContDiffOn ℝ 1 (fun y : ℂ × ℝ => y.1) {y | 0 < y.2} := contDiff_fst.contDiffOn
  fin_cases l
  · exact (((hw 0).add ((contDiffOn_const.mul hz).mul (hw 1))).sub ((hz.pow 2).mul (hw 2))).mul
      (ht.inv fun y hy => Complex.ofReal_ne_zero.2 (ne_of_gt (show (0 : ℝ) < y.2 from hy)))
  · exact (hw 1).sub (hz.mul (hw 2))
  · exact ht.mul (hw 2)

/-- The energy density of maps of class two is continuous. -/
theorem continuous_energyPair (hf : ContDiffOn ℝ 2 f {y | 0 < y.2})
    (hg : ContDiffOn ℝ 2 g {y | 0 < y.2}) :
    Continuous fun p : UpperHalfSpace => energyPair f g (coords p) := by
  have h : ∀ {u : ℂ × ℝ → Fin 3 → ℂ}, ContDiffOn ℝ 2 u {y | 0 < y.2} →
      Continuous fun p : UpperHalfSpace => frameField u (coords p) := fun hu =>
    (contDiffOn_frameField hu).continuousOn.comp_continuous continuous_coords fun p => p.t_pos
  have h1 : ∀ i l, Continuous fun p : UpperHalfSpace => frameField f (coords p) i l := fun i l =>
    (continuous_apply l).comp ((continuous_apply i).comp (h hf))
  have h2 : ∀ i l, Continuous fun p : UpperHalfSpace => frameField g (coords p) i l := fun i l =>
    (continuous_apply l).comp ((continuous_apply i).comp (h hg))
  have hterm : ∀ i l, Continuous fun p : UpperHalfSpace =>
      ((starRingEnd ℂ) (frameField f (coords p) i l) * frameField g (coords p) i l).re := fun i l =>
    Complex.continuous_re.comp ((Complex.continuous_conj.comp (h1 i l)).mul (h2 i l))
  exact continuous_finsetSum _ fun i _ =>
    ((hterm i 0).add (continuous_const.mul (hterm i 1))).add (hterm i 2)

/-- Maps of finite energy have an integrable pairing. -/
theorem integrableOn_energyPair (hf : ContDiffOn ℝ 2 f {y | 0 < y.2})
    (hg : ContDiffOn ℝ 2 g {y | 0 < y.2}) (hEf : energy F f ≠ ⊤) (hEg : energy F g ≠ ⊤) :
    IntegrableOn (fun p : UpperHalfSpace => energyPair f g (coords p)) F := by
  have hi : ∀ {u : ℂ × ℝ → Fin 3 → ℂ}, ContDiffOn ℝ 2 u {y | 0 < y.2} → energy F u ≠ ⊤ →
      IntegrableOn (fun p : UpperHalfSpace => energyPair u u (coords p)) F := fun hu hE =>
    ⟨(continuous_energyPair hu hu).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => energyPair_nonneg _ _)]
      exact lt_top_iff_ne_top.2 hE⟩
  refine (((hi hf hEf).add (hi hg hEg)).div_const 2).mono'
    (continuous_energyPair hf hg).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  exact abs_energyPair_le f g (coords p)

/-- A finite energy is the pairing of a map with itself. -/
theorem toReal_energy (hf : ContDiffOn ℝ 2 f {y | 0 < y.2}) (hE : energy F f ≠ ⊤) :
    (energy F f).toReal = energyInner F f f := by
  rw [energy, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_energyPair hf hf hE hE)
    (Eventually.of_forall fun p => energyPair_nonneg _ _), ENNReal.toReal_ofReal
    (integral_nonneg fun p => energyPair_nonneg _ _)]
  rfl

/-- The energy of a perturbation. -/
theorem energy_add_smul (hf : ContDiffOn ℝ 2 f {y | 0 < y.2})
    (hg : ContDiffOn ℝ 2 g {y | 0 < y.2}) (hEf : energy F f ≠ ⊤) (hEg : energy F g ≠ ⊤) (r : ℝ) :
    energy F (f + r • g) ≠ ⊤ ∧ (energy F (f + r • g)).toReal =
      (energy F f).toReal + 2 * r * energyInner F f g + r ^ 2 * (energy F g).toReal := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  have hd : ∀ {u : ℂ × ℝ → Fin 3 → ℂ}, ContDiffOn ℝ 2 u {y | 0 < y.2} → ∀ p : UpperHalfSpace,
      DifferentiableAt ℝ u (coords p) := fun hu p =>
    (hu.contDiffAt (hU.mem_nhds (show (0 : ℝ) < (coords p).2 from p.t_pos))).differentiableAt
      two_ne_zero
  have hpt : (fun p : UpperHalfSpace => energyPair (f + r • g) (f + r • g) (coords p)) = fun p =>
      energyPair f f (coords p) + 2 * r * energyPair f g (coords p) +
        r ^ 2 * energyPair g g (coords p) :=
    funext fun p => energyPair_add_smul (hd hf p) (hd hg p) r
  have i1 := integrableOn_energyPair hf hf hEf hEf
  have i2 := (integrableOn_energyPair hf hg hEf hEg).const_mul (2 * r)
  have i3 := (integrableOn_energyPair hg hg hEg hEg).const_mul (r ^ 2)
  have hint : IntegrableOn
      (fun p : UpperHalfSpace => energyPair (f + r • g) (f + r • g) (coords p)) F := by
    rw [hpt]
    exact (i1.add i2).add i3
  have hfin : energy F (f + r • g) ≠ ⊤ := by
    have := hint.2
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => energyPair_nonneg _ _)] at this
    exact this.ne
  refine ⟨hfin, ?_⟩
  have hfg : ContDiffOn ℝ 2 (f + r • g) {y | 0 < y.2} := hf.add (hg.const_smul r)
  rw [toReal_energy hfg hfin, toReal_energy hf hEf, toReal_energy hg hEg]
  simp only [energyInner, hpt]
  have i12 : IntegrableOn
      (fun p : UpperHalfSpace => energyPair f f (coords p) + 2 * r * energyPair f g (coords p)) F :=
    i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]

/-- An equivariant map whose density is bounded on a set of finite volume and vanishes at the
points whose orbit misses the set has finite energy. -/
theorem energy_ne_top_of_bounded (hL : IsLift L) (h : IsUnfolding Γ F) (hf : IsEquivariant L c f)
    {E : Set UpperHalfSpace} (hE : MeasurableSet E) (hvol : volume E ≠ ⊤)
    (hcov : ∀ p, energyPair f f (coords p) ≠ 0 → ∃ γ : Γ, γ • p ∈ E) {M : ℝ}
    (hM : ∀ p ∈ E, energyPair f f (coords p) ≤ M) : energy F f ≠ ⊤ := by
  have hD : ∀ p, ENNReal.ofReal (energyPair f f (coords p)) ≤
      ∑' γ : Γ, ENNReal.ofReal M * E.indicator 1 (γ • p) := fun p => by
    rcases eq_or_ne (energyPair f f (coords p)) 0 with h0 | h0
    · simp [h0]
    obtain ⟨γ, hγ⟩ := hcov p h0
    refine le_trans ?_ (ENNReal.le_tsum γ)
    rw [indicator_of_mem hγ, Pi.one_apply, mul_one, ← hf.energyPair_smul hL hf γ p]
    exact ENNReal.ofReal_le_ofReal (hM _ hγ)
  have := h.countable
  have hm : Measurable fun p : UpperHalfSpace => ENNReal.ofReal M * E.indicator 1 p :=
    measurable_const.mul (measurable_one.indicator hE)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hD)
  rw [lintegral_tsum (f := fun (γ : Γ) p => ENNReal.ofReal M * E.indicator 1 (γ • p))
      fun γ => (hm.comp (IsUnfolding.measurableEmbedding_smul γ).measurable).aemeasurable,
    ← h.lintegral_eq_tsum fun p => ENNReal.ofReal M * E.indicator 1 p,
    lintegral_const_mul _ (measurable_one.indicator hE), lintegral_indicator_one hE]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol

/-- The translate of a map by an element of the group. -/
def translateMap (L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (γ : Γ)
    (φ : ℂ × ℝ → Fin 3 → ℂ) (y : ℂ × ℝ) : Fin 3 → ℂ :=
  adjointActL (L γ) (φ (coordinateMap ((γ⁻¹ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y))

/-- The sum of the translates of a map. -/
def periodize (L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (φ : ℂ × ℝ → Fin 3 → ℂ) (y : ℂ × ℝ) : Fin 3 → ℂ :=
  ∑' γ : Γ, translateMap L γ φ y

/-- An isometry is smooth in coordinates at points of positive height. -/
theorem contDiffAt_coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) {y : ℂ × ℝ}
    (hy : 0 < y.2) : ContDiffAt ℝ 2 (coordinateMap γ) y := by
  obtain ⟨G, hG, hγ⟩ := exists_contDiffAt_isometry γ
  refine ((hG y hy).of_le ENat.LEInfty.out).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy] with y' hy'
  rw [coordinateMap, dif_pos hy']
  exact hγ _

/-- An isometry keeps the half-space in coordinates. -/
theorem coordinateMap_pos (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) {y : ℂ × ℝ} (hy : 0 < y.2) :
    0 < (coordinateMap γ y).2 := by
  rw [coordinateMap, dif_pos hy]
  exact (γ _).t_pos

/-- A translate of a map of class two is of class two. -/
theorem contDiffAt_translateMap {φ : ℂ × ℝ → Fin 3 → ℂ}
    (hφ : ContDiffOn ℝ 2 φ {y | 0 < y.2}) (γ : Γ) {y : ℂ × ℝ} (hy : 0 < y.2) :
    ContDiffAt ℝ 2 (translateMap L γ φ) y :=
  (adjointActL (L γ)).contDiff.contDiffAt.comp y ((hφ.contDiffAt
    ((isOpen_lt continuous_const continuous_snd).mem_nhds (coordinateMap_pos _ hy))).comp y
      (contDiffAt_coordinateMap _ hy))

/-- The translate of a map is the map moved by the element, with the adjoint action. -/
theorem translateMap_smul (φ : ℂ × ℝ → Fin 3 → ℂ) (γ : Γ) (p : UpperHalfSpace) :
    translateMap L γ φ (coords (γ • p)) = adjointAct (L γ) (φ (coords p)) := by
  rw [translateMap, adjointActL_apply, coordinateMap_coords]
  exact congrArg (fun q => adjointAct (L γ) (φ (coords q))) (inv_smul_smul γ p)

/-- The pairing with a translate is the moved pairing. -/
theorem energyPair_translateMap (hL : IsLift L) (hf : IsEquivariant L c f) {φ : ℂ × ℝ → Fin 3 → ℂ}
    (hφ : ContDiffOn ℝ 2 φ {y | 0 < y.2}) (γ : Γ) (p : UpperHalfSpace) :
    energyPair f (translateMap L γ φ) (coords (γ • p)) = energyPair f φ (coords p) := by
  obtain ⟨m, hm, hAd⟩ := hL.exists_matrix γ
  have hsmul : ∀ q, γ • q = moebius m q := fun q => by rw [hm]; rfl
  have e1 := fun v => hf.fderiv_covariant γ p v
  have e2 : ∀ v, fderiv ℝ (translateMap L γ φ) (coords (γ • p))
      (fderiv ℝ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (coords p) v) =
        adjointAct (L γ) (fderiv ℝ φ (coords p) v) := by
    intro v
    have hev : translateMap L γ φ ∘ coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        =ᶠ[𝓝 (coords p)] fun y => adjointActL (L γ) (φ y) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show 0 < (coords p).2 from p.t_pos)] with y hy
      rw [Function.comp_apply, coordinateMap, dif_pos hy]
      exact translateMap_smul φ γ (UpperHalfSpace.mk y.1 y.2 hy)
    have hd : DifferentiableAt ℝ (translateMap L γ φ)
        (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (coords p)) := by
      rw [coordinateMap_coords]
      exact (contDiffAt_translateMap hφ γ (γ • p).t_pos).differentiableAt two_ne_zero
    have h1 := hd.hasFDerivAt.comp (coords p)
      (differentiableAt_coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p).hasFDerivAt
    have h2 : HasFDerivAt (fun y => adjointActL (L γ) (φ y))
        ((adjointActL (L γ)).comp (fderiv ℝ φ (coords p))) (coords p) :=
      (adjointActL (L γ)).hasFDerivAt.comp (coords p)
        ((hφ.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (0 : ℝ) < (coords p).2 from p.t_pos))).differentiableAt two_ne_zero).hasFDerivAt
    have := DFunLike.congr_fun ((h1.congr_of_eventuallyEq hev.symm).unique h2) v
    rw [show γ • p = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p from rfl]
    simpa [coordinateMap_coords] using this
  simp only [hsmul, ← hm, hAd] at e1 e2
  rw [hsmul]
  exact energyPair_eq_of_covariant e1 e2

variable {φ : ℂ × ℝ → Fin 3 → ℂ} {K : Set (ℂ × ℝ)}

/-- The compact support of a map, as a set of points of the space. -/
theorem isCompact_preimage_coords (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) :
    IsCompact (coords ⁻¹' K) := by
  refine isOpenEmbedding_coords.isInducing.isCompact_preimage' hK ?_
  rw [range_coords]
  exact hKU

/-- Near a point only finitely many translates of a compactly supported map do not vanish. -/
theorem exists_finset_translateMap (h : IsUnfolding Γ F) (hK : IsCompact K)
    (hKU : K ⊆ {y | 0 < y.2}) (h0 : ∀ y ∉ K, φ y = 0) (p : UpperHalfSpace) :
    ∃ s : Finset Γ, ∀ᶠ y in 𝓝 (coords p), ∀ γ ∉ s, translateMap L γ φ y = 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_lt continuous_const continuous_snd : IsOpen {y : ℂ × ℝ | 0 < y.2}).mem_nhds
      (show (0 : ℝ) < (coords p).2 from p.t_pos))
  set C : Set UpperHalfSpace := coords ⁻¹' Metric.closedBall (coords p) r ∪ coords ⁻¹' K
  have hC : IsCompact C := (isCompact_preimage_coords (isCompact_closedBall _ _) hrU).union
    (isCompact_preimage_coords hK hKU)
  refine ⟨(h.finite_of_isCompact hC).toFinset, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (coords p) hr] with y hy γ hγ
  have hy0 : 0 < y.2 := hrU hy
  rw [translateMap, coordinateMap, dif_pos hy0, h0 _ fun hm => hγ ?_, map_zero]
  rw [Set.Finite.mem_toFinset]
  refine ⟨γ⁻¹ • UpperHalfSpace.mk y.1 y.2 hy0, Or.inr hm, Or.inl ?_⟩
  rw [smul_inv_smul]
  exact hy

/-- Near a point the periodic map is a finite sum of translates. -/
theorem exists_periodize_eq_sum (h : IsUnfolding Γ F) (hK : IsCompact K)
    (hKU : K ⊆ {y | 0 < y.2}) (h0 : ∀ y ∉ K, φ y = 0) (p : UpperHalfSpace) :
    ∃ s : Finset Γ, periodize L φ =ᶠ[𝓝 (coords p)] (fun y => ∑ γ ∈ s, translateMap L γ φ y) ∧
      ∀ γ ∉ s, translateMap L γ φ =ᶠ[𝓝 (coords p)] 0 := by
  obtain ⟨s, hs⟩ := exists_finset_translateMap (L := L) h hK hKU h0 p
  exact ⟨s, hs.mono fun y hy => tsum_eq_sum hy, fun γ hγ => hs.mono fun y hy => hy γ hγ⟩

/-- The periodic map is linearly equivariant. -/
theorem isEquivariant_periodize (h : IsUnfolding Γ F) (hφ : ContDiffOn ℝ 2 φ {y | 0 < y.2})
    (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) (h0 : ∀ y ∉ K, φ y = 0) :
    IsEquivariant L (0 : Γ → Fin 3 → ℂ) (periodize L φ) where
  contDiffOn y hy := by
    obtain ⟨s, hs, -⟩ := exists_periodize_eq_sum (L := L) h hK hKU h0
      (UpperHalfSpace.mk y.1 y.2 hy)
    exact ((ContDiffAt.sum fun γ _ => contDiffAt_translateMap hφ γ hy).congr_of_eventuallyEq
      hs).contDiffWithinAt
  map_smul δ p := by
    obtain ⟨s, hs, hs'⟩ := exists_periodize_eq_sum (L := L) h hK hKU h0 p
    have hsum : Summable fun γ : Γ => translateMap L γ φ (coords p) :=
      summable_of_ne_finset_zero fun γ hγ => (hs' γ hγ).eq_of_nhds
    rw [Pi.zero_apply, add_zero, ← adjointActL_apply, periodize, periodize,
      (adjointActL (L δ)).map_tsum hsum, ← (Equiv.mulLeft δ).tsum_eq]
    refine tsum_congr fun γ => ?_
    show translateMap L (δ * γ) φ _ = _
    simp only [translateMap, adjointActL_apply, map_mul, adjointAct_mul, coordinateMap_coords]
    refine congrArg (fun q => adjointAct (L δ) (adjointAct (L γ) (φ (coords q)))) ?_
    show (δ * γ)⁻¹ • (δ • p) = γ⁻¹ • p
    rw [mul_inv_rev, mul_smul, inv_smul_smul]

/-- The pairing with the periodic map is the sum of the moved pairings. -/
theorem energyPair_periodize (hL : IsLift L) (h : IsUnfolding Γ F) (hf : IsEquivariant L c f)
    (hφ : ContDiffOn ℝ 2 φ {y | 0 < y.2})
    (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) (h0 : ∀ y ∉ K, φ y = 0) (p : UpperHalfSpace) :
    energyPair f (periodize L φ) (coords p) = ∑' γ : Γ, energyPair f φ (coords (γ⁻¹ • p)) := by
  obtain ⟨s, hs, hs'⟩ := exists_periodize_eq_sum (L := L) h hK hKU h0 p
  have hd : ∀ γ, DifferentiableAt ℝ (translateMap L γ φ) (coords p) := fun γ =>
    (contDiffAt_translateMap hφ γ p.t_pos).differentiableAt two_ne_zero
  have hF : ∀ i, frameField (periodize L φ) (coords p) i =
      ∑ γ ∈ s, frameField (translateMap L γ φ) (coords p) i := by
    intro i
    simp only [frameField, frameTriple, frameForm]
    rw [hs.fderiv_eq, fderiv_fun_sum fun γ _ => hd γ, sum_apply]
    exact map_sum (AddMonoidHom.mk' (frameAd (coords p)) (frameAd_add _)) _ s
  have hmove : ∀ γ : Γ, energyPair f (translateMap L γ φ) (coords p) =
      energyPair f φ (coords (γ⁻¹ • p)) := fun γ => by
    conv_lhs => rw [← smul_inv_smul γ p]
    exact energyPair_translateMap hL hf hφ γ _
  rw [tsum_eq_sum (s := s) fun γ hγ => ?_]
  · rw [← Finset.sum_congr rfl fun γ _ => hmove γ]
    simp only [energyPair, hF]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => map_sum (frobInnerL (frameField f (coords p) i)) _ s
  · rw [← hmove]
    have : fderiv ℝ (translateMap L γ φ) (coords p) = 0 := by
      rw [(hs' γ hγ).fderiv_eq]
      exact fderiv_const_apply _
    simp [energyPair, frameField, frameTriple, frameForm, this, frobInner, frameAd]

/-- The pairing with a map of compact support has compact support. -/
theorem hasCompactSupport_energyPair (f : ℂ × ℝ → Fin 3 → ℂ) (hK : IsCompact K)
    (hKU : K ⊆ {y | 0 < y.2}) (h0 : ∀ y ∉ K, φ y = 0) :
    HasCompactSupport fun p : UpperHalfSpace => energyPair f φ (coords p) :=
  HasCompactSupport.intro (isCompact_preimage_coords hK hKU) fun p hp => by
    simp [energyPair, frameField, frameTriple, frameForm,
      fderiv_eq_zero_of_notMem hK.isClosed h0 hp,
      frobInner, frameAd]

/-- **Unfolding**: the pairing with a periodic map is the pairing with the map over the space. -/
theorem energyInner_periodize (hL : IsLift L) (h : IsUnfolding Γ F) (hf : IsEquivariant L c f)
    (hφ : ContDiffOn ℝ 2 φ {y | 0 < y.2})
    (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) (h0 : ∀ y ∉ K, φ y = 0) :
    energyInner F f (periodize L φ) = ∫ p : UpperHalfSpace, energyPair f φ (coords p) := by
  have := h.countable
  have : SMulInvariantMeasure Γ UpperHalfSpace volume :=
    ⟨fun γ _ hs => (IsUnfolding.measurePreserving_smul γ).measure_preimage hs.nullMeasurableSet⟩
  have : MeasurableConstSMul Γ UpperHalfSpace :=
    ⟨fun γ => (IsUnfolding.measurableEmbedding_smul γ).measurable⟩
  have hc := continuous_energyPair hf.contDiffOn hφ
  have hi := hc.integrable_of_hasCompactSupport
    (hasCompactSupport_energyPair f hK hKU h0) (μ := (volume : Measure UpperHalfSpace))
  rw [energyInner, h.isFundamentalDomain.integral_eq_tsum' _ hi,
    setIntegral_congr_fun h.measurableSet
      fun p _ => energyPair_periodize hL h hf hφ hK hKU h0 p]
  refine integral_tsum (fun γ => (hc.comp
    (γ⁻¹ : Γ).1.continuous).aestronglyMeasurable) ?_
  rw [← h.isFundamentalDomain.lintegral_eq_tsum'
    fun p => ‖energyPair f φ (coords p)‖ₑ]
  exact hi.2.ne

/-- A periodic map has finite energy. -/
theorem energy_periodize_ne_top (hL : IsLift L) (h : IsUnfolding Γ F)
    (hφ : ContDiffOn ℝ 2 φ {y | 0 < y.2})
    (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) (h0 : ∀ y ∉ K, φ y = 0) :
    energy F (periodize L φ) ≠ ⊤ := by
  have hΦ := isEquivariant_periodize (L := L) h hφ hK hKU h0
  have hC := isCompact_preimage_coords hK hKU
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn
    (continuous_energyPair hΦ.contDiffOn hΦ.contDiffOn).continuousOn
  refine energy_ne_top_of_bounded hL h hΦ hC.measurableSet hC.measure_lt_top.ne (fun p hp => ?_)
    fun p hp => (le_abs_self _).trans (hM p hp)
  by_contra hmiss
  simp only [not_exists] at hmiss
  refine hp ?_
  rw [energyPair_periodize hL h hΦ hφ hK hKU h0 p]
  refine (tsum_congr fun γ => ?_).trans tsum_zero
  simp [energyPair, frameField, frameTriple, frameForm,
    fderiv_eq_zero_of_notMem hK.isClosed h0 (show coords (γ⁻¹ • p) ∉ K from hmiss _),
    frobInner, frameAd]

end SpineCalculus.InfinitesimalRigidity

end
