/-
The sign of an adapted configuration persists at nearby data.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.NearOperator
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.UniformDefect
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeProjection
import Canon.Lemmas.SeibergWitten.Cylinder.EndPersistence.Pulled
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Persistence
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndSobolev
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Residual
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSignRepresentative

/-!
# Signs at nearby data

Let the data move to nearby classes, the weights tending uniformly to zero with their derivatives.
An adapted configuration with an injective linearisation keeps its sign against every outward
field: a configuration of a moved datum of the same direction, near it in `L⁴` when it is read in
the moved frame, has the same sign, and its linearisation and gauge directions are bounded below
by one constant.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_pieceSign_eq_of_near`: the sign.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_norm_le_of_near`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} {d : P.PreData b}
  {α : Type*} {l : Filter α} {S : α → d.Shift}

/-- The ratios of the volumes of the moved frames tend to one. -/
private theorem eventually_frameRatio_le
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε) :
    ∀ θ > 0, ∀ᶠ s in l, (∀ x, frameRatio d.isFrame (S s).frame x ≤ 1 + θ) ∧
      ∀ x, frameRatio (S s).isFrame d.frame x ≤ 1 + θ := by
  intro θ hθ
  set δ := θ / (3 * (1 + θ))
  have hδ : δ * (3 * (1 + θ)) = θ := div_mul_cancel₀ _ (by positivity)
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hw δ hδ0] with s hs
  have hd : ∀ x, |direction d.isFrame d.endField x ⬝ᵥ (S s).weight x| ≤ 3 * δ := fun x =>
    abs_dotProduct_shift_le fun i => (hs x i).1
  refine ⟨fun x => ?_, fun x => ?_⟩
  all_goals obtain ⟨hl, hu⟩ := abs_le.1 (hd x)
  all_goals have hpos := (S s).pos x
  · show frameRatio d.isFrame (shiftFrame d.isFrame d.endField (S s).weight) x ≤ _
    rw [frameRatio, frameMatrix_shiftFrame, det_shiftMatrix, abs_of_pos hpos,
      inv_le_iff_one_le_mul₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ 1 + θ)]
  · rw [frameRatio, show frameMatrix (S s).isFrame d.frame x = _ from
        frameMatrix_shiftFrame_symm (S s).isFrame hpos, det_shiftMatrix, dotProduct_smul,
      smul_eq_mul, show 1 + -(1 + direction d.isFrame d.endField x ⬝ᵥ (S s).weight x)⁻¹ *
        (direction d.isFrame d.endField x ⬝ᵥ (S s).weight x) =
        (1 + direction d.isFrame d.endField x ⬝ᵥ (S s).weight x)⁻¹ by field_simp; ring,
      abs_inv, inv_inv, abs_of_pos hpos]
    nlinarith

/-- A configuration which tends to the reference tends to the constant solution. -/
private theorem tendsto_constant (d : P.PreData b) {f : P.carrier → C₇}
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) :
    Tendsto f (comap d.exhaustion atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) :=
  tendsto_sub_nhds_zero_iff.1 (hf.congr' (((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono
    fun x hx => by rw [d.reference_eq hx]))

/-- Near a bijective operator operators are bounded below by one constant, through nearly
isometric changes of the values and bounded changes of the arguments. -/
private theorem exists_bound_of_near {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {T : X →L[ℝ] Z} (hT : Function.Bijective T) {R : ℝ} (hR : 0 ≤ R) :
    ∃ θ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ {X' Z' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X']
      [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] {T' : X' →L[ℝ] Z'}
      (V : X ≃L[ℝ] X') (U : Z ≃L[ℝ] Z'), (∀ a, ‖V a‖ ≤ R * ‖a‖) →
      (∀ F, (1 - θ) * ‖F‖ ≤ ‖U F‖ ∧ ‖U F‖ ≤ (1 + θ) * ‖F‖) →
      (∀ a, ‖T' (V a) - U (T a)‖ ≤ θ * ‖a‖) → ∀ J, ‖J‖ ≤ C * ‖T' J‖ := by
  obtain ⟨C, hC⟩ := T.antilipschitz_of_injective_of_isClosed_range hT.1
    (by rw [hT.2.range_eq]; exact isClosed_univ)
  refine ⟨1 / (2 * ((C : ℝ) + 1)), by positivity, 2 * R * C, by positivity,
    fun {X' Z'} _ _ _ _ {T'} V U hV hU hn J => ?_⟩
  obtain ⟨a, rfl⟩ := V.surjective J
  set θ := 1 / (2 * ((C : ℝ) + 1))
  have hθ : θ * ((C : ℝ) + 1) = 1 / 2 := by simp only [θ]; field_simp
  have h : ‖U (T a)‖ ≤ ‖T' (V a)‖ + θ * ‖a‖ :=
    (norm_le_norm_add_norm_sub' _ (T' (V a))).trans
      (add_le_add le_rfl (norm_sub_rev (T' (V a)) (U (T a)) ▸ hn a))
  have h1 := (hU (T a)).1.trans h
  have h2 : ‖a‖ ≤ C * ‖T a‖ := ZeroHomClass.bound_of_antilipschitz T hC a
  have h3 : ‖T a‖ ≤ 2 * ‖T' (V a)‖ := by
    have h4 : θ * ((C : ℝ) + 1) * ‖T a‖ = 1 / 2 * ‖T a‖ := by rw [hθ]
    linarith only [h1, h4, mul_le_mul_of_nonneg_left h2 (show 0 ≤ θ by positivity)]
  calc ‖V a‖ ≤ R * ‖a‖ := hV a
    _ ≤ R * (C * (2 * ‖T' (V a)‖)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 C.coe_nonneg)) hR
    _ = 2 * R * C * ‖T' (V a)‖ := by ring

/-- An injective linearisation at an adapted configuration is bijective. -/
theorem bijective_boundedLinearization_of_injective {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (Q : P.OutwardField) {f : P.carrier → C₇}
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hfm : MemLp (linearizationField d.isFrame u f) ∞ (frameVolume d.frame))
    (hinj : Function.Injective (boundedLinearization d.isFrame u f hfm)) :
    Function.Bijective (boundedLinearization d.isFrame u f hfm) := by
  have hcomap := d.comap_exhaustion_sub (max 1 0)
  obtain ⟨γ, hγ, hgap⟩ := exists_gap_perturbedSegment (d.isCylindricalEnd hdu)
    ⟨hu.contMDiff, hu.ne_zero⟩ (d.contMDiff_direction_turnedField Q)
    (fun x => dotProduct_direction_self d.isFrame _ (d.turnedField_ne_zero Q x))
    (d.memLp_defectTerm_turnedField Q) (R := turnDepth Q + 1 - max 1 0)
    (fun x hx => d.defectTerm_turnedField_eq_zero Q (by linarith))
    (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne'
    (d.memLp_top_linearizationField_of_tendsto hdu hu (d.continuous_turnedConfiguration Q)
      (d.tendsto_turnedConfiguration Q)) hfm
    (by rw [hcomap]; exact d.tendsto_turnedConfiguration Q)
    (by rw [hcomap]; exact tendsto_constant d hf)
  have h := (hgap 1 (right_mem_Icc.2 zero_le_one)).bijective_of_injective 0 (by rwa [abs_zero])
  simp only [perturbedSegment, AffineMap.lineMap_apply_one, zero_smul, sub_zero] at h
  exact h hinj

variable {u : P.Field} {u' : α → P.Field}
  (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
    ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε)
  (hu : IsEndField d.isFrame d.endField u)
  (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
  (hu' : ∀ s, IsEndField (S s).isFrame d.endField (u' s))
  (hdir : ∀ s, direction (S s).isFrame (u' s) = direction d.isFrame u)

include hw hu hdu hu' hdir in
/-- The parts of order zero tend to that of the datum uniformly, for bounded configurations. -/
theorem eventually_linearizationField_le {c : α → P.carrier → C₇} {c₀ : P.carrier → C₇}
    {B : ℝ} (hc₀ : ∀ x, ‖c₀ x‖ ≤ B) (hc : ∀ ε > 0, ∀ᶠ s in l, ∀ x, ‖c s x - c₀ x‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ s in l, ∀ x,
      ‖linearizationField (S s).isFrame (u' s) (c s) x - linearizationField d.isFrame u c₀ x‖ ≤
        ε := by
  obtain ⟨K, hK⟩ := d.exists_bound_structureFunction
  obtain ⟨D, hD⟩ := d.exists_bound_frameDeriv_direction_of_eq hdu hu
  have hA := d.eventually_abs_frameMatrix_sub_le hw
  refine eventually_norm_linearizationField_sub_le (e' := fun s => (S s).frame) (u' := u')
    (he' := fun s => (S s).isFrame)
    (fun s => (contMDiff_direction _ (u' s) (hu' s).contMDiff (hu' s).ne_zero).of_le (by simp))
    ((contMDiff_direction _ u hu.contMDiff hu.ne_zero).of_le (by simp))
    (R := max (max K D) (max 1 B))
    (fun x => ⟨fun i j k => (hK x i j k).trans (le_max_of_le_left (le_max_left _ _)),
      fun i => (hD x i).trans (le_max_of_le_left (le_max_right _ _)),
      (norm_direction_le_one _ u x).trans (le_max_of_le_right (le_max_left _ _)),
      (hc₀ x).trans (le_max_of_le_right (le_max_right _ _))⟩)
    (eventually_abs_structureFunction_sub_le hK hA
      (d.eventually_abs_frameDeriv_frameMatrix_le hw))
    (fun ε hε => ?_) (fun ε hε => Eventually.of_forall fun s x => ?_) hc
  · set δ := ε / (3 * (|D| + 1))
    have hδ : δ * (3 * (|D| + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    have hδ0 : 0 < δ := by positivity
    filter_upwards [hA δ hδ0] with s hs x i
    rw [hdir s, frameDeriv_eq_sum_frameMatrix_smul d.isFrame]
    set m := direction d.isFrame u
    have e : frameDeriv d.frame i m x =
        ∑ k, (1 : Matrix (Fin 3) (Fin 3) ℝ) i k • frameDeriv d.frame k m x := by
      simp [Matrix.one_apply]
    rw [e, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
      ((le_of_eq (by simp : ∑ _k : Fin 3, δ * (|D| + 1) = 3 * (δ * (|D| + 1)))).trans
        (by linarith)))
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hs x i k) ((hD x k).trans (by linarith [le_abs_self D])) (norm_nonneg _)
      hδ0.le
  · rw [hdir s, sub_self, norm_zero]
    exact hε.le

include hw in
/-- The defects of the turned fields tend to that of the datum uniformly. -/
private theorem eventually_defectTerm_le (Q : P.OutwardField) :
    ∀ ε > 0, ∀ᶠ s in l, ∀ x,
      ‖defectTerm (S s).isFrame (direction (S s).isFrame (d.turnedField Q)) x -
        defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)) x‖ ≤ ε := by
  obtain ⟨K, hK⟩ := d.exists_bound_structureFunction
  obtain ⟨D, hD⟩ := d.exists_bound_direction_frameDeriv
  obtain ⟨D', hD'⟩ := d.exists_bound_frameDeriv_direction_of_eq
    (fun x hx => d.direction_turnedField Q (show turnDepth Q + 1 < d.exhaustion x from hx))
    (d.isEndField_turnedField Q)
  refine eventually_norm_defectTerm_sub_le (e' := fun s => (S s).frame)
    (he' := fun s => (S s).isFrame) (R := max (max K D') 1)
    (fun x => ⟨fun i j k => (hK x i j k).trans (le_max_of_le_left (le_max_left _ _)),
      fun i => (hD' x i).trans (le_max_of_le_left (le_max_right _ _)),
      (norm_direction_le_one _ _ x).trans (le_max_right _ _)⟩)
    (eventually_abs_structureFunction_sub_le hK (d.eventually_abs_frameMatrix_sub_le hw)
      (d.eventually_abs_frameDeriv_frameMatrix_le hw)) ?_
  exact eventually_norm_direction_shiftFrame_sub_le
    ⟨d.isEndField.contMDiff, d.isEndField.ne_zero⟩
    ⟨d.contMDiff_turnedField Q, d.turnedField_ne_zero Q⟩
    (fun s => (S s).contMDiff_weight) (fun s => (S s).pos) (fun s => (S s).isFrame)
    (B := max D D') (fun x k => (hD x k).trans (le_max_left _ _))
    (fun x k => (hD' x k).trans (le_max_right _ _)) hw

include hw hu hdu hu' hdir in
/-- The parts of order zero at both ends tend to those of the datum, up to functions small in
`L⁴`. -/
private theorem eventually_fields_near (Q : P.OutwardField) {f : P.carrier → C₇}
    (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    {g : α → P.carrier → C₇} (hgc : ∀ s, Continuous (g s))
    (hg : Tendsto (fun s => eLpNorm (fun x => g s x -
      ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 4 (frameVolume (S s).frame))
      l (𝓝 0)) :
    ∀ η > 0, ∀ᶠ s in l, frameVolume (S s).frame ≤ ENNReal.ofReal 2 • frameVolume d.frame ∧
      (∀ x i k, |frameMatrix d.isFrame (S s).frame x i k -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ η) ∧
      (∀ x, ‖(linearizationField (S s).isFrame (u' s) (d.turnedConfiguration Q) x +
          defectTerm (S s).isFrame (direction (S s).isFrame (d.turnedField Q)) x ∘L
            (tripleEquiv : V₈ →L[ℝ] TripleSpace)) -
        (linearizationField d.isFrame u (d.turnedConfiguration Q) x +
          defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)) x ∘L
            (tripleEquiv : V₈ →L[ℝ] TripleSpace))‖ ≤ η) ∧
      ∃ r : P.carrier → ℝ, AEStronglyMeasurable r (frameVolume (S s).frame) ∧
        eLpNorm r 4 (frameVolume (S s).frame) ≤ ENNReal.ofReal η ∧
        ∀ x, ‖linearizationField (S s).isFrame (u' s) (g s) x -
          linearizationField d.isFrame u f x‖ ≤ η + r x := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_potentialAt_le
  obtain ⟨Bρ, hBρ⟩ := d.exists_bound_of_tendsto (d.continuous_turnedConfiguration Q)
    (d.tendsto_turnedConfiguration Q)
  obtain ⟨Bf, hBf⟩ := d.exists_bound_of_tendsto hfc (tendsto_constant d hf)
  have hA := d.eventually_abs_frameMatrix_sub_le hw
  have hread : ∀ ε > 0, ∀ᶠ s in l, ∀ x,
      ‖((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2) - f x‖ ≤ ε := fun ε hε => by
    set δ := ε / (3 * (|Bf| + 1))
    have hδ : δ * (3 * (|Bf| + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    have hδ0 : 0 < δ := by positivity
    filter_upwards [hA δ hδ0] with s hs x
    refine max_le (by simp [hε.le]) ((norm_mulVec_sub_le (hs x) _).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left (((norm_snd_le (f x)).trans (hBf x)).trans
      (le_abs_self Bf)) hδ0.le]
  intro η hη
  set L := ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖
  have hL : 0 ≤ L := ContinuousLinearMap.opNorm_nonneg _
  set δ := η / (L + K + 2)
  have hδ0 : 0 < δ := by positivity
  have hδ : δ * (L + K + 2) = η := div_mul_cancel₀ _ (by positivity)
  have hδK : 0 ≤ δ * K := by positivity
  have hδL : 0 ≤ δ * L := by positivity
  filter_upwards [hA δ hδ0, eventually_frameRatio_le hw 1 one_pos,
    eventually_linearizationField_le hw hu hdu hu' hdir (c := fun _ => d.turnedConfiguration Q)
      hBρ (fun ε hε => Eventually.of_forall fun _ x => by simpa using hε.le) δ hδ0,
    eventually_linearizationField_le hw hu hdu hu' hdir hBf hread δ hδ0,
    eventually_defectTerm_le hw Q δ hδ0,
    hg.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ0))] with s hAs hratio hlρ hlf hdef hgs
  set m := fun x => g s x - ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)
  refine ⟨frameVolume_le_smul_of_frameRatio_le d.isFrame (S s).isFrame fun x =>
      (hratio.1 x).trans (le_of_eq (by norm_num)),
    fun x i k => (hAs x i k).trans (by linarith), fun x => ?_,
    fun x => K * ‖m x‖, ?_, ?_, fun x => ?_⟩
  · rw [add_sub_add_comm, ← ContinuousLinearMap.sub_comp]
    refine (norm_add_le _ _).trans ((add_le_add (hlρ x)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hdef x) hL))).trans ?_)
    linarith
  · have hm : Continuous m := by
      refine (hgc s).sub (hfc.fst.prodMk ?_)
      exact Continuous.matrix_mulVec (continuous_matrix fun i k =>
        (contMDiff_frameMatrix d.isFrame (S s).isFrame i k).continuous) hfc.snd
    exact (hm.norm.const_mul K).aestronglyMeasurable
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := K) (g := m) (ae_of_all _ fun x => le_of_eq
      (by rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_nonneg hK0])) 4).trans
      ((mul_le_mul' le_rfl hgs).trans ?_)
    rw [← ENNReal.ofReal_mul hK0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h0 : linearizationField (S s).isFrame (u' s) (g s) x -
        linearizationField (S s).isFrame (u' s)
          (fun y => ((f y).1, frameMatrix d.isFrame (S s).frame y *ᵥ (f y).2)) x =
        potentialAt (direction (S s).isFrame (u' s) x) (m x) := by
      simp only [linearizationField, m, map_sub, add_sub_add_left_eq_sub]
    have h2 : ‖potentialAt (direction (S s).isFrame (u' s) x) (m x)‖ ≤ K * ‖m x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 (norm_nonneg _)) fun v =>
        hK _ (norm_direction_le_one _ _ x) _ v
    rw [← h0] at h2
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h2 (hlf x)).trans ?_)
    linarith

include hw hu hdu hu' hdir in
/-- The sign along a family of configurations of moved data. -/
private theorem eventually_pieceSign_eq (hP : P.numEnds ≠ 0) (Q : P.OutwardField)
    (h12 : ∀ s x i, |(S s).weight x i| ≤ 1 / 12) {f : P.carrier → C₇} (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hfm : MemLp (linearizationField d.isFrame u f) ∞ (frameVolume d.frame))
    (hinj : Function.Injective (boundedLinearization d.isFrame u f hfm))
    {g : α → P.carrier → C₇} (hgc : ∀ s, Continuous (g s))
    (hgl : ∀ s, Tendsto (fun x => g s x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hg : Tendsto (fun s => eLpNorm (fun x => g s x -
      ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 4 (frameVolume (S s).frame))
      l (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in l,
      ((S s).preData hP).pieceSign Q (u' s) (g s) = d.pieceSign Q u f ∧
      ∀ hgm : MemLp (linearizationField (S s).isFrame (u' s) (g s)) ∞ (frameVolume (S s).frame),
        ∀ J, ‖J‖ ≤ C * ‖boundedLinearization (S s).isFrame (u' s) (g s) hgm J‖ := by
  let d' : α → P.PreData b := fun s => (S s).preData hP
  let σ := 2 * Real.sqrt d.strength
  have hσ : σ ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne'
  let τ := fun x => d.exhaustion x - max 1 0
  have hcomap : comap τ atTop = comap d.exhaustion atTop := d.comap_exhaustion_sub (max 1 0)
  have hdu' : ∀ s x, 1 < d.exhaustion x → direction (S s).isFrame (u' s) x =
      direction (S s).isFrame d.endField x := fun s x hx => by
    rw [hdir s, (S s).direction_eq, hdu x hx]
  have hρl : Tendsto (d.turnedConfiguration Q) (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)) :=
    hcomap ▸ d.tendsto_turnedConfiguration Q
  have hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)) := hcomap ▸ tendsto_constant d hf
  have hgl' : ∀ s, Tendsto (g s) (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)) := fun s =>
    hcomap ▸ tendsto_constant d (hgl s)
  have hρ := d.memLp_top_linearizationField_of_tendsto hdu hu
    (d.continuous_turnedConfiguration Q) (d.tendsto_turnedConfiguration Q)
  have hρ' : ∀ s, MemLp (linearizationField (S s).isFrame (u' s) (d.turnedConfiguration Q)) ∞
      (frameVolume (S s).frame) := fun s =>
    (d' s).memLp_top_linearizationField_of_tendsto (hdu' s) (hu' s)
      (d.continuous_turnedConfiguration Q) (d.tendsto_turnedConfiguration Q)
  have hfm' : ∀ s, MemLp (linearizationField (S s).isFrame (u' s) (g s)) ∞
      (frameVolume (S s).frame) := fun s =>
    (d' s).memLp_top_linearizationField_of_tendsto (hdu' s) (hu' s) (hgc s)
      (tendsto_constant d (hgl s))
  have hD := d.memLp_defectTerm_turnedField Q
  have hD' : ∀ s, MemLp (defectTerm (S s).isFrame (direction (S s).isFrame (d.turnedField Q))) ∞
      (frameVolume (S s).frame) := fun s => (d' s).memLp_defectTerm_turnedField Q
  have hR : ∀ x, turnDepth Q + 1 - max 1 0 < τ x →
      defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)) x = 0 := fun x hx =>
    d.defectTerm_turnedField_eq_zero Q (by linarith)
  have hR' : ∀ s x, turnDepth Q + 1 - max 1 0 < τ x →
      defectTerm (S s).isFrame (direction (S s).isFrame (d.turnedField Q)) x = 0 := fun s x hx =>
    (d' s).defectTerm_turnedField_eq_zero Q (show _ < d.exhaustion x by linarith)
  have hb := fun s x => shiftFrame_bounds (S s).isFrame (x := x) (h12 s x)
  choose U V hU hV hUV hiso using fun s => exists_frameEquivs (he := d.isFrame) (S s).isFrame
    zero_le_two (fun x => (hb s x).1) (fun x => (hb s x).2.1) (fun x => (hb s x).2.2.1)
    (fun x => (hb s x).2.2.2)
  obtain ⟨Sob, hsob⟩ := d.exists_eLpNorm_four_le_jet (V := V₈)
  have hnear := eventually_fields_near hw hu hdu hu' hdir Q hfc hf hgc hg
  have hstart := eventually_norm_perturbed_sub_le_of_near_frame (fun J => (hsob J).1) hU hV
    hρ hD hρ' hD' fun η hη => (hnear η hη).mono fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hend := eventually_norm_sub_le_of_near_frame (fun J => (hsob J).1) hU hV
    (F := linearizationField d.isFrame u f)
    (F' := fun s => linearizationField (S s).isFrame (u' s) (g s))
    (coeFn_boundedLinearization_eq hfm) (fun s => coeFn_boundedLinearization_eq (hfm' s))
    fun η hη => (hnear η hη).mono fun s hs => ⟨hs.1, hs.2.1, hs.2.2.2⟩
  have hisoθ : ∀ θ > 0, ∀ᶠ s in l, ∀ F, (1 - θ) * ‖F‖ ≤ ‖U s F‖ ∧ ‖U s F‖ ≤ (1 + θ) * ‖F‖ :=
    fun θ hθ => (eventually_frameRatio_le hw θ hθ).mono fun s hs => hiso s θ hθ.le hs.1 hs.2
  obtain ⟨B₁, hB₁⟩ := d.exists_bound_frameDeriv_direction_of_eq hdu hu
  obtain ⟨B₂, hB₂⟩ := d.exists_bound_frameDeriv_direction_of_eq
    (fun x hx => d.direction_turnedField Q (show turnDepth Q + 1 < d.exhaustion x from hx))
    (d.isEndField_turnedField Q)
  choose B₁' hB₁' using fun s =>
    (d' s).exists_bound_frameDeriv_direction_of_eq (hdu' s) (hu' s)
  choose B₂' hB₂' using fun s => (d' s).exists_bound_frameDeriv_direction_of_eq
    (fun x hx => (d' s).direction_turnedField Q
      (show turnDepth Q + 1 < d.exhaustion x from hx))
    ((d' s).isEndField_turnedField Q)
  have hq := d.contMDiff_direction_turnedField Q
  have hq1 : ∀ x, direction d.isFrame (d.turnedField Q) x ⬝ᵥ
      direction d.isFrame (d.turnedField Q) x = 1 := fun x =>
    dotProduct_direction_self d.isFrame _ (d.turnedField_ne_zero Q x)
  have hpar := eventually_pieceParity_eq_of_equiv (l := l) (d.isCylindricalEnd hdu)
    ⟨hu.contMDiff, hu.ne_zero⟩ hq hq1 (B := max B₁ B₂)
    (fun i x => (hB₁ x i).trans (le_max_left _ _)) (fun i x => (hB₂ x i).trans (le_max_right _ _))
    hD hR hσ hρ hfm hρl hfl (d.isTurnedPiece_turnedConfiguration Q hdu) hinj
    (fun s => (d' s).isCylindricalEnd (hdu' s))
    (fun s => ⟨(hu' s).contMDiff, (hu' s).ne_zero⟩)
    (fun s => (d' s).contMDiff_direction_turnedField Q)
    (fun s x => dotProduct_direction_self (d' s).isFrame _ ((d' s).turnedField_ne_zero Q x))
    (B' := fun s => max (B₁' s) (B₂' s))
    (fun s i x => (hB₁' s x i).trans (le_max_left _ _))
    (fun s i x => (hB₂' s x i).trans (le_max_right _ _)) hD' hR' hρ' hfm' (fun _ => hρl) hgl'
    (fun s => (d' s).isTurnedPiece_turnedConfiguration Q (hdu' s)) U V hU hUV
    fun θ hθ => ((hisoθ θ hθ).and ((hstart θ hθ).and (hend θ hθ))).mono fun s hs =>
      ⟨hs.1, fun a => ⟨hs.2.1 a, hs.2.2 a⟩⟩
  have := completeSpace_frameSobolevJets (V := V₈) d.isFrame
  have hbij := bijective_boundedLinearization_of_injective hu hdu Q hf hfm hinj
  have hVb : ∀ s J, ‖V s J‖ ≤ √2 * (1 + 3 * 2) * ‖J‖ := fun s J =>
    norm_le_of_fst_ae_eq d.isFrame (S s).isFrame zero_le_two (fun x => (hb s x).1)
      (fun x => (hb s x).2.1) ((hV s J).mono fun x hx => by
        show ((V s J).1 x).1 = (J.1 x).1
        rw [hx]
        simp [jetMatrix_apply])
  obtain ⟨θ, hθ, C, hC, hbound⟩ := exists_bound_of_near hbij
    (show (0 : ℝ) ≤ √2 * (1 + 3 * 2) by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hpar, hisoθ θ hθ, hend θ hθ] with s hs hn hn'
  exact ⟨hs, fun hgm => hbound (V s) (U s) (hVb s) hn hn'⟩

/-- The gauge direction is bounded below when the operator is. -/
private theorem norm_le_gaugeImage {e : Fin 3 → P.Field}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : P.Field}
    {c : P.carrier → C₇} {hc : MemLp (linearizationField he v c) ∞ (frameVolume e)} {C : ℝ}
    (h : ∀ J, ‖J‖ ≤ C * ‖boundedLinearization he v c hc J‖) (k : ↥(frameSobolevJets ℝ he)) :
    ‖k‖ ≤ C * ‖gaugeImage he v c hc k‖ := by
  refine le_trans ?_ (h (jetCompL he functionTriple k))
  refine Lp.norm_le_norm_of_ae_le (f := k.1) (g := (jetCompL he functionTriple k).1) ?_
  filter_upwards [coeFn_jetCompL he functionTriple k] with x hx
  rw [hx]
  have hv : ∀ r : ℝ, ‖r‖ ≤ ‖functionTriple r‖ := fun r =>
    (norm_snd_le (functionTriple r).2).trans (norm_snd_le (functionTriple r))
  exact max_le ((hv _).trans (le_max_left _ _))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (hv _).trans
      ((norm_le_pi_norm (fun i => functionTriple ((k.1 x).2 i)) i).trans (le_max_right _ _)))

omit hu' hdir in
include hw hu hdu in
/-- The sign and the bound, with one radius. -/
private theorem exists_forall_near (hP : P.numEnds ≠ 0) (Q : P.OutwardField)
    {f : P.carrier → C₇} (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hfm : MemLp (linearizationField d.isFrame u f) ∞ (frameVolume d.frame))
    (hinj : Function.Injective (boundedLinearization d.isFrame u f hfm)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0, ∀ᶠ s in l, ∀ (u' : P.Field) (g : P.carrier → C₇),
      IsEndField (S s).isFrame d.endField u' →
      direction (S s).isFrame u' = direction d.isFrame u → Continuous g →
      Tendsto (fun x => g x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) →
      eLpNorm (fun x => g x - ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 4
        (frameVolume (S s).frame) ≤ ENNReal.ofReal δ →
      ((S s).preData hP).pieceSign Q u' g = d.pieceSign Q u f ∧
        ∀ hgm : MemLp (linearizationField (S s).isFrame u' g) ∞ (frameVolume (S s).frame),
          ∀ J, ‖J‖ ≤ C * ‖boundedLinearization (S s).isFrame u' g hgm J‖ := by
  let β := {p : α × P.Field × (P.carrier → C₇) // (∀ x i, |(S p.1).weight x i| ≤ 1 / 12) ∧
    IsEndField (S p.1).isFrame d.endField p.2.1 ∧
    direction (S p.1).isFrame p.2.1 = direction d.isFrame u ∧ Continuous p.2.2 ∧
    Tendsto (fun x => p.2.2 x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)}
  let N : β → ℝ≥0∞ := fun p => eLpNorm (fun x => p.1.2.2 x -
    ((f x).1, frameMatrix d.isFrame (S p.1.1).frame x *ᵥ (f x).2)) 4
    (frameVolume (S p.1.1).frame)
  obtain ⟨C, hC, H⟩ := eventually_pieceSign_eq (l := comap (fun p : β => p.1.1) l ⊓ comap N (𝓝 0))
    (S := fun p => S p.1.1) (u' := fun p => p.1.2.1)
    (fun ε hε => ((hw ε hε).comap _).filter_mono inf_le_left) hu hdu (fun p => p.2.2.1)
    (fun p => p.2.2.2.1) hP Q (fun p => p.2.1) hfc hf hfm hinj (g := fun p => p.1.2.2)
    (fun p => p.2.2.2.2.1) (fun p => p.2.2.2.2.2) (tendsto_comap.mono_left inf_le_right)
  obtain ⟨A, hA, O, hO, hAO⟩ := mem_inf_iff_superset.1 H
  obtain ⟨a, ha, haA⟩ := mem_comap.1 hA
  obtain ⟨o, ho, hoO⟩ := mem_comap.1 hO
  obtain ⟨c, hc, hco⟩ := ENNReal.nhds_zero_basis_Iic.mem_iff.1 ho
  have hc1 : min c 1 ≠ ⊤ := (min_le_right c 1).trans_lt ENNReal.one_lt_top |>.ne
  refine ⟨C, hC, (min c 1).toReal, ENNReal.toReal_pos (lt_min hc one_pos).ne' hc1, ?_⟩
  filter_upwards [ha, hw (1 / 12) (by norm_num)] with s hs h12 u' g hu' hdir hgc hgl hn
  rw [ENNReal.ofReal_toReal hc1] at hn
  exact hAO (a := ⟨(s, u', g), fun x i => (h12 x i).1, hu', hdir, hgc, hgl⟩)
    ⟨haA hs, hoO (hco (hn.trans (min_le_left _ _)))⟩

variable (d) in
omit hu' hdir in
include hw hu hdu in
/-- **Signs persist at nearby data**: configurations of the moved data with the direction of a
configuration with injective linearisation, near it in `L⁴` in the moved frames, have eventually
its sign and an injective linearisation. -/
theorem exists_pieceSign_eq_of_near (hP : P.numEnds ≠ 0) (Q : P.OutwardField)
    {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)} (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hfm : MemLp (linearizationField d.isFrame u f) ∞ (frameVolume d.frame))
    (hinj : Function.Injective (boundedLinearization d.isFrame u f hfm)) :
    ∃ δ > 0, ∀ᶠ s in l, ∀ (u' : P.Field) (g : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
      IsEndField (S s).isFrame d.endField u' →
      direction (S s).isFrame u' = direction d.isFrame u → Continuous g →
      Tendsto (fun x => g x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) →
      eLpNorm (fun x => g x - ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 4
        (frameVolume (S s).frame) ≤ ENNReal.ofReal δ →
      ((S s).preData hP).pieceSign Q u' g = d.pieceSign Q u f ∧
        ∀ hgm : MemLp (linearizationField (S s).isFrame u' g) ∞ (frameVolume (S s).frame),
          Function.Injective (boundedLinearization (S s).isFrame u' g hgm) := by
  obtain ⟨C, -, δ, hδ, h⟩ := exists_forall_near hw hu hdu hP Q hfc hf hfm hinj
  refine ⟨δ, hδ, h.mono fun s hs u' g h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨hsign, hbound⟩ := hs u' g h1 h2 h3 h4 h5
  refine ⟨hsign, fun hgm => (injective_iff_map_eq_zero _).2 fun J hJ => norm_le_zero_iff.1 ?_⟩
  simpa [hJ] using hbound hgm J

variable (d) in
omit hu' hdir in
include hw hu hdu in
/-- **The linearisation stays bounded below at nearby data**, with one constant, and with it the
gauge directions. -/
theorem exists_norm_le_of_near (hP : P.numEnds ≠ 0)
    {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)} (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hfm : MemLp (linearizationField d.isFrame u f) ∞ (frameVolume d.frame))
    (hinj : Function.Injective (boundedLinearization d.isFrame u f hfm)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0, ∀ᶠ s in l, ∀ (u' : P.Field)
      (g : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
      IsEndField (S s).isFrame d.endField u' →
      direction (S s).isFrame u' = direction d.isFrame u → Continuous g →
      Tendsto (fun x => g x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) →
      eLpNorm (fun x => g x - ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 4
        (frameVolume (S s).frame) ≤ ENNReal.ofReal δ →
      ∀ hgm : MemLp (linearizationField (S s).isFrame u' g) ∞ (frameVolume (S s).frame),
        (∀ J, ‖J‖ ≤ C * ‖boundedLinearization (S s).isFrame u' g hgm J‖) ∧
          ∀ k, ‖k‖ ≤ C * ‖gaugeImage (S s).isFrame u' g hgm k‖ := by
  obtain ⟨C, hC, δ, hδ, h⟩ := exists_forall_near hw hu hdu hP
    (Classical.choice (nonempty_outwardField d.isFrame)) hfc hf hfm hinj
  exact ⟨C, hC, δ, hδ, h.mono fun s hs u' g h1 h2 h3 h4 h5 hgm =>
    ⟨(hs u' g h1 h2 h3 h4 h5).2 hgm, norm_le_gaugeImage ((hs u' g h1 h2 h3 h4 h5).2 hgm)⟩⟩

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
