/-
The product of Haar measures in exponential coordinates around a tuple.
-/
import Canon.Lemmas.WittenVolume.SmoothLog
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The exponential chart around a tuple

Around a tuple `x` of a compact group the product of the Haar measures is a multiple of the
Lebesgue measure of the coordinates `v` of `(exp (v i) x i)`, with the product of the densities
of the exponential chart.

## Main statements

* `MeasureTheory.lintegral_fintype_prod_eq_prod`: the integral of a product of functions of
  separate coordinates.
* `WittenVolume.exists_coordChart`: the Haar measure in coordinates.
* `WittenVolume.setLIntegral_tupleChart`: the product measure around a tuple.
-/

open Filter Topology MeasureTheory NormedSpace
open scoped ENNReal

namespace MeasureTheory

/-- Fubini's theorem for a product of nonnegative functions of `n` separate coordinates. -/
theorem lintegral_fin_prod_eq_prod {n : ℕ} {E : Type*} [MeasurableSpace E]
    {μ : Fin n → Measure E} [∀ i, SigmaFinite (μ i)] {f : Fin n → E → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih (μ := fun i : Fin n => μ i.succ) (f := fun i : Fin n => f i.succ)
      (fun i : Fin n => hf i.succ)]
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.cons_zero]
    exact lintegral_prod_mul (hf 0).aemeasurable
      (Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ =>
        (hf i.succ).comp (measurable_pi_apply i)).aemeasurable

/-- Fubini's theorem for a product of nonnegative functions of separate coordinates. -/
theorem lintegral_fintype_prod_eq_prod {I : Type*} [Fintype I] {E : Type*} [MeasurableSpace E]
    {μ : I → Measure E} [∀ i, SigmaFinite (μ i)] {f : I → E → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  set e := (Fintype.equivFin I).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod_eq_prod fun i => hf (e i)

/-- A product of measures with densities has the product density. -/
theorem pi_withDensity {I : Type*} [Fintype I] {E : Type*} [MeasurableSpace E]
    (μ : I → Measure E) [∀ i, SigmaFinite (μ i)] {f : I → E → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h : ∀ x : I → E, (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) x =
      ∏ i, (s i).indicator (f i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [h]
  rw [lintegral_fintype_prod_eq_prod fun i => (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

end MeasureTheory

namespace WittenVolume

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] {ι : G →* 𝔸} {𝔤 : Submodule ℝ 𝔸}
  {ν : Type*} [Fintype ν] (bs : Module.Basis ν ℝ 𝔤)

/-- The density of the Haar measure in exponential coordinates. -/
noncomputable def coordDensity (w : ν → ℝ) : ℝ :=
  expDensity 𝔤 (bs.equivFun.symm w)

/-- The density is nonnegative. -/
theorem coordDensity_nonneg (w : ν → ℝ) : 0 ≤ coordDensity bs w :=
  abs_nonneg _

/-- The density is continuous. -/
theorem continuous_coordDensity : Continuous (coordDensity bs) :=
  (continuous_expDensity 𝔤).comp bs.equivFun.symm.toContinuousLinearEquiv.continuous

/-- The density is `1` at `0`. -/
theorem coordDensity_zero : coordDensity bs 0 = 1 := by
  rw [coordDensity, map_zero, expDensity_zero]

omit [T2Space G] in
/-- **The Haar measure in exponential coordinates.** -/
theorem exists_coordChart (hι : Continuous ι) (hinj : Function.Injective ι)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    {ec : (ν → ℝ) → G} (hec : ∀ w, ι (ec w) = exp (ofCoordCLM bs w)) :
    ∃ U₀ : Set (ν → ℝ), IsOpen U₀ ∧ (0 : ν → ℝ) ∈ U₀ ∧ IsOpen (ec '' U₀) ∧ Set.InjOn ec U₀ ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ.restrict (ec '' U₀) =
        c • Measure.map ec ((volume.restrict U₀).withDensity
          fun w => ENNReal.ofReal (coordDensity bs w)) := by
  let : MeasurableSpace 𝔤 := borel _
  have : BorelSpace 𝔤 := ⟨rfl⟩
  let L : (ν → ℝ) ≃L[ℝ] 𝔤 := bs.equivFun.symm.toContinuousLinearEquiv
  let vol : Measure 𝔤 := Measure.map L volume
  have : vol.IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  have he : ∀ X : 𝔤, ι (ec (L.symm X)) = exp (X : 𝔸) := fun X => by
    rw [hec]
    congr 1
    show ((L (L.symm X) : 𝔤) : 𝔸) = X
    rw [L.apply_symm_apply]
  obtain ⟨U, hUo, hU0, hUi, hinjU, c, hc0, hctop, hμ⟩ :=
    exists_haar_expChart hι hinj h𝔤 he vol μ
  have himage : ec '' (L ⁻¹' U) = (fun X => ec (L.symm X)) '' U := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨L w, hw, by simp⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨L.symm X, by simpa using hX, rfl⟩
  refine ⟨L ⁻¹' U, hUo.preimage L.continuous, by simpa using hU0, himage ▸ hUi,
    fun w hw w' hw' h => L.injective (hinjU hw hw' (by simpa using h)), c, hc0, hctop, ?_⟩
  rw [himage, hμ]
  congr 1
  have hec' : Measurable ec := by
    have := (continuous_expMap hι hinj he).measurable.comp L.continuous.measurable
    simpa [Function.comp_def] using this
  refine Measure.ext fun A hA => ?_
  rw [expMeasure_apply hι hinj he vol hA, Measure.map_apply hec' hA,
    withDensity_apply _ (hec' hA), Measure.restrict_restrict (hec' hA)]
  have hmeas : MeasurableSet ((fun X => ec (L.symm X)) ⁻¹' A ∩ U) :=
    ((hec'.comp L.symm.continuous.measurable) hA).inter hUo.measurableSet
  rw [show vol = Measure.map L volume from rfl, setLIntegral_map hmeas
    ((continuous_expDensity 𝔤).measurable.ennreal_ofReal) L.continuous.measurable]
  congr 2
  ext w
  simp

variable (ec : (ν → ℝ) → G)

/-- The tuple with exponential coordinates `v` around the tuple `x`. -/
def tupleChart {I : Type*} (x : I → G) (v : I → ν → ℝ) : I → G :=
  fun i => ec (v i) * x i

/-- The product of the densities of the coordinates. -/
noncomputable def tupleDensity {I : Type*} [Fintype I] (v : I → ν → ℝ) : ℝ :=
  ∏ i, coordDensity bs (v i)

variable {ec}

omit [T2Space G] in
/-- **The product of Haar measures around a tuple.** -/
theorem setLIntegral_tupleChart {I : Type*} [Fintype I] {U₀ : Set (ν → ℝ)}
    (hec : Continuous ec) (himg : IsOpen (ec '' U₀)) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)))
    (x : I → G) {F : (I → G) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in Set.univ.pi fun i => (fun z => z * x i) '' (ec '' U₀), F y ∂Measure.pi (fun _ => μ) =
      c ^ Fintype.card I * ∫⁻ v in Set.univ.pi fun _ => U₀,
        F (tupleChart ec x v) * ENNReal.ofReal (tupleDensity bs v) := by
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  set m : Measure (ν → ℝ) :=
    (volume.restrict U₀).withDensity fun w => c * ENNReal.ofReal (coordDensity bs w) with hm
  have hφ : ∀ i, Continuous fun w => ec w * x i := fun i => hec.mul continuous_const
  have h₁ : ∀ i, μ.restrict ((fun z => z * x i) '' (ec '' U₀)) =
      Measure.map (fun w => ec w * x i) m := by
    intro i
    have hpre : (fun z => z * x i) ⁻¹' ((fun z => z * x i) '' (ec '' U₀)) = ec '' U₀ :=
      (mul_left_injective (x i)).preimage_image _
    have himg' : MeasurableSet ((fun z => z * x i) '' (ec '' U₀)) :=
      ((Homeomorph.mulRight (x i)).isOpenMap _ himg).measurableSet
    conv_lhs => rw [← map_mul_right_eq_self μ (x i)]
    rw [Measure.restrict_map (measurable_mul_const _) himg', hpre, hμ, Measure.map_smul,
      Measure.map_map (measurable_mul_const _) hec.measurable, ← Measure.map_smul,
      ← withDensity_smul _ (continuous_coordDensity bs).measurable.ennreal_ofReal]
    rfl
  have hfin : ∀ i, IsFiniteMeasure (Measure.map (fun w => ec w * x i) m) := fun i =>
    h₁ i ▸ inferInstance
  have hmfin : IsFiniteMeasure m := by
    refine ⟨?_⟩
    by_cases hI : Nonempty I
    · obtain ⟨i⟩ := hI
      have := (hfin i).measure_univ_lt_top
      rwa [Measure.map_apply (hφ i).measurable MeasurableSet.univ, Set.preimage_univ] at this
    · have h := congrArg (fun ν : Measure G => ν Set.univ) hμ
      simp only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hec.measurable MeasurableSet.univ, Set.preimage_univ] at h
      rw [hm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_const_mul' _ _ hc]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
      exact h ▸ measure_lt_top μ _
  have hdens : ∀ v : I → ν → ℝ, ∏ i, c * ENNReal.ofReal (coordDensity bs (v i)) =
      c ^ Fintype.card I * ENNReal.ofReal (tupleDensity bs v) := fun v => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, tupleDensity,
      ENNReal.ofReal_prod_of_nonneg fun i _ => coordDensity_nonneg bs _]
  have hT : Measurable (tupleChart ec x) :=
    measurable_pi_lambda _ fun i => (hφ i).measurable.comp (measurable_pi_apply i)
  have hd : Measurable fun w => c * ENNReal.ofReal (coordDensity bs w) :=
    (continuous_coordDensity bs).measurable.ennreal_ofReal.const_mul c
  have : SigmaFinite ((volume.restrict U₀).withDensity
      fun w => c * ENNReal.ofReal (coordDensity bs w)) :=
    hm ▸ (inferInstance : SigmaFinite m)
  rw [Measure.restrict_pi_pi]
  simp_rw [h₁]
  rw [show Measure.pi (fun i => Measure.map (fun w => ec w * x i) m) =
      Measure.map (tupleChart ec x) (Measure.pi fun _ : I => m) from
    (Measure.pi_map_pi fun i => (hφ i).measurable.aemeasurable).symm,
    lintegral_map hF hT, hm,
    pi_withDensity (fun _ : I => volume.restrict U₀) fun _ => hd,
    ← Measure.restrict_pi_pi, ← volume_pi]
  have hP : Measurable fun v : I → ν → ℝ => ∏ i, c * ENNReal.ofReal (coordDensity bs (v i)) :=
    Finset.measurable_prod _ fun i _ => hd.comp (measurable_pi_apply i)
  rw [lintegral_withDensity_eq_lintegral_mul _ hP (g := fun v => F (tupleChart ec x v))
    (hF.comp hT)]
  simp only [Pi.mul_apply, hdens, mul_assoc]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
  simp only [mul_comm (ENNReal.ofReal _)]

end WittenVolume
