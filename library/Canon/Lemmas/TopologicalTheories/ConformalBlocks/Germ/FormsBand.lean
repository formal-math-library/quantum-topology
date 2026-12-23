/-
The sum of a series of forms across a node as a form on the plumbed curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Field
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FormsGlued
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Series of forms on plumbed curves

A series of forms whose coefficients at the branches cancel sums at a small parameter to a form on
the plumbed curve, with the summed expansions at the points and without periods on the glued
subgroup when no order has periods on the subgroup.  A form on a curve without periods is
determined by the polar parts of its expansions, so these sums are the normalised forms.

## Main results

* `FarTopology.ConformalBlocks.IsFormSeries.exists_form_of_isBandCurve`: the form.
* `FarTopology.ConformalBlocks.expansion_eq_of_polar_eq`: the uniqueness.
-/

noncomputable section

open BordismB BordismB.MarkedSurface CFT Filter Metric Set AlgebraicTopology
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- **A form without periods is determined by its polar parts**: two forms holomorphic off the
points, without periods and with the same coefficients of negative degree, have the same
expansions. -/
theorem expansion_eq_of_polar_eq {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} (hL : S.IsCupLagrangian L) :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∀ {κ : Type} [Fintype κ] (P : InsertionData S.carrier κ) {η η' : CovectorField S.carrier}
      {d d' : κ → LaurentSeries ℂ}, IsHolomorphicFormOn η (range P.point)ᶜ →
      HasZeroPeriods S η (range P.point)ᶜ L → (∀ j, IsFormExpansion η (P.coord j) (d j)) →
      IsHolomorphicFormOn η' (range P.point)ᶜ → HasZeroPeriods S η' (range P.point)ᶜ L →
      (∀ j, IsFormExpansion η' (P.coord j) (d' j)) →
      (∀ j, ∀ n : ℤ, n < 0 → (d j).coeff n = (d' j).coeff n) → d = d' := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  intro κ _ P η η' d d' hol hper hexp hol' hper' hexp' hpol
  have hC := C.hasRegularCharts
  set D : CovectorField S.carrier := η + (-1 : ℂ) • η'
  have hO : IsOpen (range P.point)ᶜ := (finite_range P.point).isClosed.isOpen_compl
  have hD : IsHolomorphicFormOn D (range P.point)ᶜ := hol.add (hol'.const_smul (-1))
  have hDexp : ∀ j, IsFormExpansion D (P.coord j) (d j + (-1 : ℂ) • d' j) := fun j =>
    (hexp j).add ((hexp' j).smul (-1))
  obtain ⟨D', hD', heq⟩ := exists_mem_holomorphicForms_eq P hC hD hDexp fun j n hn => by
    rw [HahnSeries.coeff_add, HahnSeries.coeff_smul, hpol j n hn, neg_one_smul, add_neg_cancel]
  have hzero : HasZeroPeriods S D' (range P.point)ᶜ L := fun a ha γ hγ hr => by
    rw [show pathIntegral D' γ = pathIntegral D γ from intervalIntegral.integral_congr fun τ _ =>
      DFunLike.congr_fun (heq _ (hr (mem_range_self τ))) _]
    show pathIntegral (η + (-1 : ℂ) • η') γ = 0
    rw [pathIntegral_add (hol.continuous_velocity hC C.contMDiffOn_chart hO hγ.1 hr)
      ((hol'.const_smul (-1)).continuous_velocity hC C.contMDiffOn_chart hO hγ.1 hr),
      hper a ha γ hγ hr, (hper'.const_smul (-1)) a ha γ hγ hr, add_zero]
  have h0 := eq_zero_of_hasZeroPeriods_compl C hL (finite_range P.point) hD' hzero
  funext j
  have hzeroexp : IsFormExpansion D (P.coord j) 0 := by
    refine ⟨0, Eventually.of_forall fun s => by simp, ?_⟩
    rw [coord_symm_zero P j]
    filter_upwards [eventually_notMem_of_finite (finite_range P.point) (P.point j)] with y hy v
    rw [← heq y hy, h0]
    simp
  have h1 := IsFormExpansion.unique hC (P.2 j).1 (zero_mem_coord_target P j) (hDexp j) hzeroexp
  ext n
  have h2 := congrArg (fun x : LaurentSeries ℂ => x.coeff n) h1
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_zero, smul_eq_mul,
    neg_one_mul] at h2
  exact add_neg_eq_zero.1 h2

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q g S'} {c : PointedCurve S m} {t δ ρ : ℝ} {w : S'.surface.carrier → ℂ}
  {c' : PointedCurve S' m}

/-- **The sum on the plumbed curve.** -/
theorem IsFormSeries.exists_form_of_isBandCurve {e s : PointIndex S m → ℕ} {M T : ℝ}
    {u : ℕ → CovectorField S.surface.carrier} {d : ℕ → PointIndex S m → LaurentSeries ℂ}
    (hF : letI := c.complexStructure.chartedSpace
      letI := c.complexStructure.isRiemannSurface
      letI P : InsertionData S.surface.carrier (PointIndex S m) := c.insertion
      IsFormSeries P ρ e s M T u d)
    (hband : IsBandCurve G c t δ w c') (hδ : δ ≤ ρ) (hδT : δ * (2 * T ^ 2) ≤ 1) (ht : t < δ ^ 2)
    (htT : t * T ^ 4 < 1)
    (hbranch : ∀ x ∈ ({p, q} : Set S.points), e (Sum.inl x) = 1 ∧ s (Sum.inl x) = 0)
    (hrest : ∀ j, j ≠ Sum.inl p → j ≠ Sum.inl q → e j = 0)
    (hper : ∀ k, HasZeroPeriods S.surface (u k) (range c.point)ᶜ S.lagrangian)
    (hmatch : ∀ i j : ℕ, branchCoeff (fun k => d k (Sum.inl p)) i j +
      branchCoeff (fun k => d k (Sum.inl q)) j i = 0) :
    letI := c'.complexStructure.chartedSpace
    letI := c'.complexStructure.isRiemannSurface
    letI P' : InsertionData S'.surface.carrier (PointIndex S' m) := c'.insertion
    ∃ η : CovectorField S'.surface.carrier, IsHolomorphicFormOn η (range c'.point)ᶜ ∧
      HasZeroPeriods S'.surface η (range c'.point)ᶜ S'.lagrangian ∧
      ∀ (i : PointIndex S' m) (D : LaurentSeries ℂ),
        (∀ n, D.coeff n = ∑' k, (t : ℂ) ^ k * (d k (glueingPointIndex G i)).coeff n) →
          IsFormExpansion η (P'.coord i) D := by
  classical
  let := c.complexStructure.chartedSpace
  have := c.complexStructure.isRiemannSurface
  have hC := c.complexStructure.hasRegularCharts
  set P : InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  have htpos := hband.parameter_pos
  have hδ0 := hband.radius.1
  have hT : 1 ≤ T := hF.one_le
  have hnt : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg htpos.le
  have ht4 : T ^ 4 * ‖(t : ℂ)‖ < 1 := by rw [hnt, mul_comm]; exact htT
  have ht1 : T * ‖(t : ℂ)‖ < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hT (by norm_num)) (norm_nonneg _)) ht4
  -- at radii above half that of the band the series converges
  have hbig : ∀ z : ℂ, δ / 2 < ‖z‖ → T ^ 2 * ‖(t : ℂ) / z‖ < 1 := fun z hz => by
    have hz0 : 0 < ‖z‖ := (half_pos hδ0).trans hz
    rw [norm_div, hnt, mul_div, div_lt_one hz0]
    have h1 : δ * (δ * (2 * T ^ 2)) ≤ δ * 1 := mul_le_mul_of_nonneg_left hδT hδ0.le
    have h2 : T ^ 2 * t < T ^ 2 * δ ^ 2 :=
      mul_lt_mul_of_pos_left ht (pow_pos (one_pos.trans_le hT) 2)
    nlinarith
  have hρ2 : 2 * ρ * T ^ 2 ≤ 1 := hF.small
  have hp : e (Sum.inl p) = 1 ∧ s (Sum.inl p) = 0 := hbranch p (Or.inl rfl)
  have hq : e (Sum.inl q) = 1 ∧ s (Sum.inl q) = 0 := hbranch q (Or.inr rfl)
  set a : PointIndex S m → ℝ := fun j => if j = Sum.inl p ∨ j = Sum.inl q then δ / 2 else 0
    with hadef
  have ha0 : ∀ j, 0 ≤ a j := fun j => by
    simp only [hadef]
    split_ifs
    exacts [(half_pos hδ0).le, le_rfl]
  have hta : ∀ j (z : ℂ), a j < ‖z‖ → ‖z‖ < 2 * ρ →
      T * ‖(t : ℂ)‖ * (T / ‖z‖) ^ e j < 1 := fun j z hz _ => by
    by_cases hj : j = Sum.inl p ∨ j = Sum.inl q
    · simp only [hadef, if_pos hj] at hz
      have hej : e j = 1 := by rcases hj with rfl | rfl; exacts [hp.1, hq.1]
      refine lt_of_eq_of_lt ?_ (hbig z hz)
      rw [hej, pow_one, norm_div]
      ring
    · rw [not_or] at hj
      rw [hrest j hj.1 hj.2, pow_zero, mul_one]
      exact ht1
  -- the band
  set F : ℂ → ℂ := fun z => annulusSeries (branchCoeff fun k => d k (Sum.inl p)) (t : ℂ) z / z
  set Gb : ℂ → ℂ :=
    annulusSeries (annulusPrimitive (branchCoeff fun k => d k (Sum.inl p))) (t : ℂ)
  have hsmallz : ∀ z : ℂ, ‖z‖ < δ → T ^ 2 * ‖z‖ < 1 := fun z hz =>
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hz (pow_pos (one_pos.trans_le hT) 2)) (by nlinarith)
  have hcol : ∀ z : ℂ, δ / 2 < ‖z‖ → ‖z‖ < δ → ∀ j, e j = 1 ∧ s j = 0 →
      primitiveSum (fun k => d k j) (t : ℂ) z =
        annulusSeries (annulusPrimitive (branchCoeff fun k => d k j)) (t : ℂ) z :=
    fun z hl hu j hj =>
    (hF.coefficientSum_eq hj.1 hj.2 ht1 (mem_ball_zero_iff.2 (by linarith [hF.disc.pos]))
      (norm_pos_iff.1 ((half_pos hδ0).trans hl)) (hbig z hl)).2
  have hband' : IsBandPrimitive G c t δ ρ w c' (formSeriesSum u (t : ℂ))
      (fun j => coefficientSum (fun k => d k j) (t : ℂ))
      (fun j => primitiveSum (fun k => d k j) (t : ℂ)) a F Gb := by
    refine ⟨hband, hδ, hF.hasDiscPrimitives_sum hC ht4 hta ha0, ⟨if_pos (Or.inl rfl),
      if_pos (Or.inr rfl)⟩, fun i h1 h2 => if_neg (not_or.2 ⟨h1, h2⟩), fun z hl hu => ?_,
      fun z hl hu => ((hcol z hl hu _ hp)).symm, fun z hl hu => ?_⟩
    · have hz0 : 0 < ‖z‖ := (div_pos htpos hδ0).trans hl
      refine hF.hasDerivAt_bandPrimitive _ ht1 (norm_pos_iff.1 hz0) (hsmallz z hu) ?_
      refine hsmallz _ ?_
      rw [norm_div, hnt, div_lt_iff₀ hz0, mul_comm]
      exact (div_lt_iff₀ hδ0).1 hl
    · have hz0 : z ≠ 0 := norm_pos_iff.1 ((half_pos hδ0).trans hl)
      show Gb ((t : ℂ) / z) = primitiveSum (fun k => d k (Sum.inl q)) (t : ℂ) z
      rw [hcol z hl hu _ hq]
      show annulusSeries _ (t : ℂ) ((t : ℂ) / z) = _
      rw [annulusSeries_div _ (Complex.ofReal_ne_zero.2 htpos.ne') hz0]
      congr 1
      funext i k
      rw [annulusPrimitive, annulusPrimitive, eq_neg_of_add_eq_zero_left (hmatch k i),
        ← neg_sub (i : ℂ) (k : ℂ), neg_div_neg_eq]
  -- the cut-off
  let f : ContDiffBump (0 : ℂ) := ⟨5 * δ / 8, 3 * δ / 4, by linarith, by linarith⟩
  set β : ℂ → ℂ := fun z => (f z : ℂ)
  have hβ : IsDiscCutOff ρ a (5 * δ / 8) β := by
    refine ⟨ha0, fun j => ?_, Complex.ofRealCLM.contDiff.comp f.contDiff, fun z hz => ?_,
      by linarith [hF.disc.pos], ?_⟩
    · simp only [hadef]
      split_ifs <;> linarith
    · show ((f z : ℝ) : ℂ) = 1
      rw [f.one_of_mem_closedBall (ball_subset_closedBall hz), Complex.ofReal_one]
    · refine (tsupport_comp_subset Complex.ofReal_zero f).trans ?_
      rw [f.tsupport_eq]
      exact closedBall_subset_ball (show 3 * δ / 4 < 2 * ρ by linarith)
  have hsm : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier,
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ φ φ.source := fun φ hφ =>
    PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve c.complexStructure hφ
  refine ⟨gluedForm G c δ w (formSeriesSum u (t : ℂ)) F, hband'.isHolomorphicFormOn_gluedForm,
    hband'.hasZeroPeriods_gluedForm hβ ⟨by linarith, by linarith⟩ fun b hb γ hγ hr => ?_,
    fun i D hD => hband'.isFormExpansion_gluedForm i ?_⟩
  · exact hF.pathIntegral_smoothedField_eq_zero hC hβ hsm ht4 hta hγ.1 hγ.2.1 hr
      fun k => hper k b hb γ hγ hr
  · exact hF.isFormExpansion_formSeriesSum hC ht1
      (hrest _ (PointedCurve.glueingPointIndex_ne G i).1
        (PointedCurve.glueingPointIndex_ne G i).2) hD

end FarTopology.ConformalBlocks

end
