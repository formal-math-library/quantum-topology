/-
The slices along the knot.
-/
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Gap
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Height

/-!
# Slices

On functions of the four coordinates the system is the symbol along the knot after the derivative
along it, plus the system on three coordinates.  The latter has on each slice the bounds that
follow from the gap.

## Main definitions

* `KapustinWitten.KnotEstimate.IsTestFour`: smooth with compact support where `y > 0`.
* `KapustinWitten.KnotEstimate.System.opSpace`: the system along the three coordinates.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_slice_bound`: the bounds.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- Forgetting the coordinate along the knot. -/
def tailMap : Coord →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b.succ

/-- Its values. -/
theorem tailMap_apply (z : Coord) : tailMap z = Fin.tail z := rfl

/-- The distance to the axis is the radius of the last three coordinates. -/
theorem radius_tail (z : Coord) : radius (Fin.tail z) = axisDist z := by
  simp [radius, axisDist, Fin.tail, Fin.sum_univ_three]

/-- A point of the slice at `c`. -/
theorem hasFDerivAt_cons (c : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => (Fin.cons c y : Coord))
      (ContinuousLinearMap.pi (Fin.cons 0 fun b =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b)) x := by
  refine hasFDerivAt_pi.2 fun i => ?_
  cases i using Fin.cases with
  | zero => simpa using hasFDerivAt_const c x
  | succ b => simpa using hasFDerivAt_apply b x

/-- An inequality between the integrals over all slices gives one between the integrals. -/
theorem integral_le_of_slices {g h : Coord → ℝ} (hg : Integrable g) (hh : Integrable h)
    (hle : ∀ c : ℝ, ∫ x : Fin 3 → ℝ, g (Fin.cons c x) ≤ ∫ x : Fin 3 → ℝ, h (Fin.cons c x)) :
    ∫ z, g z ≤ ∫ z, h z := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm e
  have he : ∀ (c : ℝ) (x : Fin 3 → ℝ), e.symm (c, x) = Fin.cons c x := fun c x => by
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hgi := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 hg
  have hhi := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 hh
  rw [← hmp.integral_comp e.symm.measurableEmbedding g,
    ← hmp.integral_comp e.symm.measurableEmbedding h]
  refine (integral_prod _ hgi).trans_le (le_trans ?_ (integral_prod _ hhi).ge)
  exact integral_mono hgi.integral_prod_left hhi.integral_prod_left fun c => by
    simpa only [Function.comp_apply, he] using hle c

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A smooth function with compact support in the half space of four coordinates. -/
def IsTestFour (u : Coord → F) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ {z | 0 < z 3}

/-- A function smooth where `y > 0` that vanishes with a test function is a test function. -/
theorem IsTestFour.of_support {ψ g : Coord → F} (hψ : IsTestFour ψ)
    (hg : ∀ z, 0 < z 3 → ContDiffAt ℝ ∞ g z) (h0 : ∀ z, ψ z = 0 → g z = 0) : IsTestFour g := by
  have hsub : tsupport g ⊆ tsupport ψ := closure_mono fun x hx h => hx (h0 x h)
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hψ.2.1.of_isClosed_subset (isClosed_tsupport _)
    hsub, hsub.trans hψ.2.2⟩
  by_cases hx : x ∈ tsupport ψ
  · exact hg x (hψ.2.2 hx)
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    exact h0 y hy

omit [InnerProductSpace ℝ F] in
/-- A real function continuous where `y > 0` that vanishes off the support is integrable. -/
theorem integrable_of_four {u : Coord → F} (huc : HasCompactSupport u)
    (hus : tsupport u ⊆ {z | 0 < z 3}) {g : Coord → ℝ}
    (hg : ∀ z, 0 < z 3 → ContinuousAt g z) (h0 : ∀ z ∉ tsupport u, g z = 0) : Integrable g :=
  NahmPole.integrable_of_support
    (t := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
    huc (fun _ hz => hus hz) hg h0

/-- The slices of a test function are test functions, with the same derivatives. -/
theorem IsTestFour.slice {u : Coord → F} (hu : IsTestFour u) (c : ℝ) :
    IsTest (fun x : Fin 3 → ℝ => u (Fin.cons c x)) ∧
      ∀ (x : Fin 3 → ℝ) (b : Fin 3), fderiv ℝ (fun y : Fin 3 → ℝ => u (Fin.cons c y)) x
        (Pi.single b 1) = fderiv ℝ u (Fin.cons c x) (Pi.single b.succ 1) := by
  have hcons : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => (Fin.cons c y : Coord) := by
    refine contDiff_pi.2 fun i => ?_
    cases i using Fin.cases with
    | zero => simpa using contDiff_const
    | succ b => simpa using contDiff_apply ℝ ℝ b
  set K := tailMap '' tsupport u
  have hK : IsCompact K := hu.2.1.isCompact.image tailMap.continuous
  have hsupp : ∀ x : Fin 3 → ℝ, u (Fin.cons c x) ≠ 0 → x ∈ K := fun x hx =>
    ⟨Fin.cons c x, subset_tsupport u hx, funext fun b => by simp [tailMap]⟩
  refine ⟨⟨hu.1.comp hcons, HasCompactSupport.of_support_subset_isCompact hK fun x hx => hsupp x hx,
    (closure_minimal (fun x hx => hsupp x hx) hK.isClosed).trans ?_⟩, fun x b => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hu.2.2 hz
  · rw [show fderiv ℝ (fun y : Fin 3 → ℝ => u (Fin.cons c y)) x = _ from
      ((hu.1.differentiable (by simp) (Fin.cons c x)).hasFDerivAt.comp x
        (hasFDerivAt_cons c x)).fderiv, ContinuousLinearMap.comp_apply]
    congr 1
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [Pi.single_apply]

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The system along `x¹, x², y` on functions of the four coordinates. -/
def opSpace (u : Coord → F) (z : Coord) : F :=
  (∑ b : Fin 3, S.spatial b (fderiv ℝ u z (Pi.single b.succ 1))) + S.zero (Fin.tail z) (u z)

/-- The system splits along the knot. -/
theorem op_eq (u : Coord → F) (z : Coord) :
    S.op u z = S.symbol 0 (fderiv ℝ u z (Pi.single 0 1)) + S.opSpace u z := by
  simp [op, opSpace, spatial, Fin.sum_univ_three]
  abel

/-- It keeps supports. -/
theorem opSpace_eq_zero {u : Coord → F} {z : Coord} (hz : z ∉ tsupport u) :
    S.opSpace u z = 0 := by
  simp [opSpace, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]

/-- It is continuous where `y > 0`. -/
theorem continuousAt_opSpace {u : Coord → F} (hu : ContDiff ℝ 1 u) {z : Coord} (hz : 0 < z 3) :
    ContinuousAt (S.opSpace u) z :=
  (continuous_finsetSum _ fun b _ => (S.spatial b).continuous.comp
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousAt.add
    (((S.contDiffOn_zero.continuousOn.continuousAt
      (isOpen_upperThree.mem_nhds (tail_mem_upperThree hz))).comp
        tailMap.continuous.continuousAt).clm_apply hu.continuous.continuousAt)

/-- **The bounds on the slices.** -/
theorem exists_slice_bound [FiniteDimensional ℝ F] :
    ∃ γ > (1 / 2 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Coord → F, IsTestFour u →
      γ ^ 2 * (∫ z, (axisDist z)⁻¹ * ‖u z‖ ^ 2) ≤ ∫ z, axisDist z * ‖S.opSpace u z‖ ^ 2 ∧
      ∫ z, axisDist z * ((z 3 ^ 2)⁻¹ * ‖u z‖ ^ 2) ≤
        C * ∫ z, axisDist z * ‖S.opSpace u z‖ ^ 2 := by
  obtain ⟨γ, hγ, hgap⟩ := S.exists_gap
  obtain ⟨C, hC, hh⟩ := S.exists_height_bound
  refine ⟨γ, hγ, C * (1 + (γ ^ 2)⁻¹), by positivity, fun u hu => ?_⟩
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  have hR : ∀ z : Coord, ContinuousAt axisDist z := fun z => by
    simp only [← funext radius_tail]
    exact (continuous_radius.comp tailMap.continuous).continuousAt
  have hRp : ∀ z : Coord, 0 < z 3 → 0 < axisDist z := fun z hz =>
    radius_tail z ▸ radius_pos (tail_mem_upperThree hz)
  have i1 : Integrable fun z => γ ^ 2 * ((axisDist z)⁻¹ * ‖u z‖ ^ 2) :=
    (integrable_of_four hu.2.1 hu.2.2
      (fun z hz => ((hR z).inv₀ (hRp z hz).ne').mul (hu1.continuous.continuousAt.norm.pow 2))
      fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]).const_mul _
  have i2 : Integrable fun z => axisDist z * ‖S.opSpace u z‖ ^ 2 :=
    integrable_of_four hu.2.1 hu.2.2
      (fun z hz => (hR z).mul ((S.continuousAt_opSpace hu1 hz).norm.pow 2))
      fun z hz => by simp [S.opSpace_eq_zero hz]
  have i3 : Integrable fun z => axisDist z * ((z 3 ^ 2)⁻¹ * ‖u z‖ ^ 2) :=
    integrable_of_four hu.2.1 hu.2.2
      (fun z hz => (hR z).mul ((((continuous_apply 3).continuousAt.pow 2).inv₀
        (pow_ne_zero 2 hz.ne')).mul (hu1.continuous.continuousAt.norm.pow 2)))
      fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  -- the functions on one slice
  have key : ∀ c : ℝ, ∀ x : Fin 3 → ℝ, axisDist (Fin.cons c x) = radius x ∧
      S.opSpace u (Fin.cons c x) = S.opThree (fun y => u (Fin.cons c y)) x ∧
      (Fin.cons c x : Coord) 3 = x 2 := fun c x => by
    refine ⟨by rw [← radius_tail, Fin.tail_cons], ?_, rfl⟩
    simp [opSpace, opThree, (hu.slice c).2 x]
  have hgap' : ∀ c : ℝ, γ ^ 2 * mass (fun y => u (Fin.cons c y)) ≤
      ∫ x, radius x * ‖S.opThree (fun y => u (Fin.cons c y)) x‖ ^ 2 := fun c => by
    have hv := (hu.slice c).1
    rw [S.integral_radius_norm_sq_opThree hv.1 hv.2.1 hv.2.2]
    exact (hgap _ hv).trans (le_add_of_nonneg_left (mass_nonneg _))
  constructor
  · rw [← integral_const_mul]
    refine integral_le_of_slices i1 i2 fun c => ?_
    simp only [(key c _).1, (key c _).2.1, integral_const_mul]
    exact hgap' c
  · rw [← integral_const_mul]
    refine integral_le_of_slices i3 (i2.const_mul _) fun c => ?_
    simp only [(key c _).1, (key c _).2.1, (key c _).2.2, integral_const_mul]
    refine (hh _ (hu.slice c).1).trans ?_
    have h := hgap' c
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [add_mul, one_mul]
    exact add_le_add le_rfl ((le_inv_mul_iff₀ (by positivity)).2 h)

end KapustinWitten.KnotEstimate.System

end
