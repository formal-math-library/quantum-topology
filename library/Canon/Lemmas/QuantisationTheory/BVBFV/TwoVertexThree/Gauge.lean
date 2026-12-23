/-
The forms of mirrored coordinates and a shifted propagator.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.FieldTheory.BVBFV.SymmetricPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricRepresentatives
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Mirror
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Values

/-!
# Mirrored coordinates and shifted propagators

For mirrored coordinates on a manifold of dimension three the differential of a short loop
vanishes, so short loops contribute nothing to any interaction.  Without boundary a propagator
stays one, and stays symmetric up to smooth forms, if the pull-back of a closed two-form along
the first point is subtracted.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexThree.isMirrored_gaugeData`: the pairing of the coordinates.
* `QuantisationTheory.BVBFV.TwoVertexThree.IsMirrored.shortLoopsContributeZero`
* `QuantisationTheory.BVBFV.TwoVertexThree.exists_productIntegral_ne_zero`: a product that is not
  zero.
* `QuantisationTheory.BVBFV.TwoVertexThree.exists_shiftedGauge`: the shifted propagator.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology Manifold.BoundaryKernel

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexThree

open _root_.BVBFV

variable {P : PolarisedManifold 2} {gf : GaugeFixing P} {c : ResidualBases gf}

/-- **Mirrored coordinates pair to one with their duals alone.** -/
theorem isMirrored_gaugeData [DecidableEq c.gaugeData.Res]
    {mirror : c.gaugeData.Res → c.gaugeData.Res} (hinv : ∀ r, mirror (mirror r) = r)
    (hm : ∀ r, c.gaugeData.deg (mirror r) + c.gaugeData.deg r = 3 ∧
      leafA c.gaugeData (mirror r) = leafB c.gaugeData r) :
    IsMirrored c.gaugeData mirror := by
  refine ⟨hinv, fun r => (hm r).1, fun r => (hm r).2, fun a b => ?_⟩
  obtain ⟨p, i⟩ := a
  obtain ⟨q, j⟩ := b
  refine (productIntegral_pair _ _).trans ?_
  by_cases hpq : p = q
  · subst hpq
    have hp : (p : ℕ) + (2 + 1 - p) = 3 := by omega
    refine (wedgeIntegral_comm hp _ _).trans ((c.duality p j i).trans ?_)
    by_cases hij : i = j
    · exact (if_pos hij.symm).trans (if_pos (by rw [hij])).symm
    · exact (if_neg (Ne.symm hij)).trans
        (if_neg fun e : (⟨p, i⟩ : c.gaugeData.Res) = ⟨p, j⟩ =>
          hij (eq_of_heq (Sigma.ext_iff.1 e).2)).symm
  · refine (P.wedgeIntegral_eq_zero_of_ne (fun e => hpq (Fin.ext ?_)) _ _).trans
      (if_neg fun e => hpq (Sigma.mk.inj e).1).symm
    change 2 + 1 - (q : ℕ) + (p : ℕ) = 2 + 1 at e
    omega

/-- The differential of a short loop is zero in mirrored coordinates. -/
theorem IsMirrored.shortLoopDifferential_eq_zero {G : GaugeData 2 P.M P.N} [DecidableEq G.Res]
    {mirror : G.Res → G.Res} (h : IsMirrored G mirror) (x : P.M)
    (u : Fin (2 + 1) → EuclideanSpace ℝ (Fin (2 + 1))) : shortLoopDifferential G x u = 0 := by
  let at' : SomeForm P → HomForm (EuclideanSpace ℝ (Fin (2 + 1))) := fun f => ⟨f.1, f.2 x⟩
  have hval : ∀ r, crossValue (G.chi r x) (G.chiDual r x) (fun i => (u i, u i)) =
      wedgeValue [at' (leafA G r), at' (leafB G r)] u := fun r => by
    have hmap := wedgeValue_map_comp
      [(⟨G.deg r, (show EuclideanSpace ℝ (Fin (2 + 1)) [⋀^Fin (G.deg r)]→L[ℝ] ℝ from
          G.chi r x).compContinuousLinearMap (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin (2 + 1))) (EuclideanSpace ℝ (Fin (2 + 1))))⟩ :
          HomForm (EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1)))),
        ⟨2 + 1 - G.deg r, (show EuclideanSpace ℝ (Fin (2 + 1)) [⋀^Fin (2 + 1 - G.deg r)]→L[ℝ] ℝ from
          G.chiDual r x).compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _)⟩]
      ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)) u
    exact hmap.symm
  have hneg : ∀ r, (-1 : ℝ) ^ (2 + (2 + 1) * G.deg (mirror r)) *
        crossValue (G.chi (mirror r) x) (G.chiDual (mirror r) x) (fun i => (u i, u i)) =
      -((-1 : ℝ) ^ (2 + (2 + 1) * G.deg r) *
        crossValue (G.chi r x) (G.chiDual r x) fun i => (u i, u i)) := fun r => by
    rw [hval, hval, h.leafA_mirror, h.leafB_mirror, wedgeValue_swap (at' (leafB G r))]
    have e := h.deg_add r
    have hle : G.deg r ≤ 3 := by omega
    have hm : G.deg (mirror r) = 3 - G.deg r := by omega
    rw [hm, show (at' (leafB G r)).1 = 2 + 1 - G.deg r from rfl,
      show (at' (leafA G r)).1 = G.deg r from rfl]
    rcases (show G.deg r = 0 ∨ G.deg r = 1 ∨ G.deg r = 2 ∨ G.deg r = 3 by omega) with
      d | d | d | d <;> rw [d] <;> norm_num
  refine Finset.sum_involution (fun r _ => mirror r) (fun r _ => by rw [hneg]; ring)
    (fun r _ _ e => ?_) (fun r _ => Finset.mem_univ _) fun r _ => h.involutive r
  have := h.deg_add r
  rw [e] at this
  omega

/-- **Short loops contribute zero** in mirrored coordinates, whatever the interaction. -/
theorem IsMirrored.shortLoopsContributeZero {G : GaugeData 2 P.M P.N} [DecidableEq G.Res]
    {mirror : G.Res → G.Res} (h : IsMirrored G mirror) (V : Interaction 2 P.M (Fin 2)) :
    ShortLoopsContributeZero V G := fun _ x u =>
  mul_eq_zero_of_right _ (h.shortLoopDifferential_eq_zero x u)

variable [IsEmpty P.N]

omit [IsEmpty P.N] in
/-- Products with the same values have the same integral. -/
theorem productIntegral_congr {L L' : List (SomeForm P)}
    (h : ∀ (x : P.M) (w : Fin (2 + 1) → EuclideanSpace ℝ (Fin (2 + 1))),
      wedgeValue (formsAt L x) w = wedgeValue (formsAt L' x) w) :
    productIntegral L = productIntegral L' :=
  congrArg (Manifold.integral (𝓡∂ (2 + 1)) P.orientation) (funext fun x =>
    ContinuousAlternatingMap.ext fun w =>
      (wedgeForm_apply _ w).trans ((h x w).trans (wedgeForm_apply _ w).symm))

section Scalar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsEmpty P.N] in
/-- A function between a form and a two-form multiplies. -/
theorem wedgeValue_scalar_middle (a : HomForm V) (f : V [⋀^Fin 0]→L[ℝ] ℝ)
    (t : V [⋀^Fin 2]→L[ℝ] ℝ) {N : ℕ} (w : Fin N → V) :
    wedgeValue [a, ⟨0, f⟩, ⟨2, t⟩] w = f ![] * wedgeValue [⟨2, t⟩, a] w := by
  rw [← wedgeValue_reverse a ⟨0, f⟩ ⟨2, t⟩ rfl rfl w, wedgeValue_swap ⟨2, t⟩ ⟨0, f⟩ [a],
    wedgeValue_cons_scalar]
  simp

omit [IsEmpty P.N] in
/-- A function multiplies the product of a two-form with a one-form. -/
theorem wedgeValue_scalar_top (f : V [⋀^Fin 0]→L[ℝ] ℝ) (t : V [⋀^Fin 2]→L[ℝ] ℝ)
    (a : V [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin (2 + 1) → V) :
    wedgeValue [⟨0, f⟩, ⟨2 + 1, wedgeAt t a⟩] w = f ![] * wedgeValue [⟨2, t⟩, ⟨1, a⟩] w := by
  rw [wedgeValue_pair f (wedgeAt t a) (Nat.zero_add _), wedgeAt_degree_zero,
    wedgeValue_pair t a rfl]
  rfl

end Scalar

/-- A top form is closed, and without boundary it satisfies both conditions. -/
theorem exists_closedA_top {γ : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin (2 + 1)]→L[ℝ] ℝ}
    (hγ : IsSmoothForm (𝓡∂ (2 + 1)) γ) : ∃ α : P.closedA (2 + 1), α.1.1 = γ :=
  ⟨⟨⟨γ, hγ, fun y => isEmptyElim y⟩, LinearMap.mem_ker.2 (funext fun _ =>
    PolarisedManifold.alternating_eq_zero (Nat.lt_succ_self _) _)⟩, rfl⟩

/-- The constant one is closed with both conditions. -/
theorem exists_closedB_one : ∃ β : P.closedB 0, β.1.1 = constantForm (n := 2) 1 :=
  ⟨⟨⟨constantForm 1, isSmoothForm_constantForm 1, fun y => isEmptyElim y⟩,
    LinearMap.mem_ker.2 (extDeriv_constantForm 1)⟩, rfl⟩

omit [IsEmpty P.N] in
/-- A function times a top form, as a product of three. -/
theorem wedgeIntegral_scalar (f : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 0]→L[ℝ] ℝ)
    (t : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ)
    (a : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ) :
    P.wedgeIntegral f (wedgeForms t a) = productIntegral [⟨1, a⟩, ⟨0, f⟩, ⟨2, t⟩] :=
  (productIntegral_pair f (wedgeForms t a)).symm.trans (productIntegral_congr fun x w =>
    (wedgeValue_scalar_top (V := EuclideanSpace ℝ (Fin (2 + 1))) (f x) (t x) (a x) w).trans
      (wedgeValue_scalar_middle (V := EuclideanSpace ℝ (Fin (2 + 1))) ⟨1, a x⟩ (f x) (t x) w).symm)

omit [IsEmpty P.N] in
/-- One times a top form. -/
theorem productIntegral_one (t : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ)
    (a : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ) :
    productIntegral [⟨1, a⟩, ⟨0, constantForm (n := 2) 1⟩, ⟨2, t⟩] = P.wedgeIntegral t a :=
  (productIntegral_congr (L := [⟨1, a⟩, ⟨0, constantForm (n := 2) 1⟩, ⟨2, t⟩])
      (L' := [⟨2, t⟩, ⟨1, a⟩]) fun x w =>
    (wedgeValue_scalar_middle (V := EuclideanSpace ℝ (Fin (2 + 1))) ⟨1, a x⟩
      (constantForm (n := 2) 1 x) (t x) w).trans (one_mul _)).trans (productIntegral_pair t a)

/-- **A product that is not zero**: with the dual of an element of degree one as the two-form. -/
theorem exists_productIntegral_ne_zero (i : Fin (c.rank 1)) :
    ∃ rb : c.gaugeData.Res, c.gaugeData.deg rb = 3 ∧
      productIntegral [leafA c.gaugeData ⟨1, i⟩, leafB c.gaugeData rb,
        ⟨2, c.gaugeData.chiDual ⟨1, i⟩⟩] ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨γ, hγ⟩ := exists_closedA_top (P := P)
    (γ := wedgeForms (c.gaugeData.chiDual ⟨1, i⟩) (c.gaugeData.chi ⟨1, i⟩))
    (WedgeAlgebra.isSmoothForm_wedgeForms (gf.repB _ (c.basisB 1 i)).1.2.1
      (gf.repA _ (c.basisA 1 i)).1.2.1)
  obtain ⟨one, hone⟩ := exists_closedB_one (P := P)
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing (2 + 1) 0
  have hlin : Φ.flip (P.classA _ γ) = 0 := (c.basisB 3).ext fun j => by
    show Φ (c.basisB 3 j) (P.classA _ γ) = 0
    rw [← gf.classB_repB _ (c.basisB 3 j)]
    refine (hΦ _ γ).trans ?_
    rw [hγ]
    exact (wedgeIntegral_scalar _ _ _).trans (hcon ⟨3, j⟩ rfl)
  have h1 : P.wedgeIntegral one.1.1 γ.1.1 = 0 := by
    rw [← hΦ]
    exact LinearMap.congr_fun hlin _
  rw [hone, hγ] at h1
  refine zero_ne_one (h1.symm.trans ((wedgeIntegral_scalar _ _ _).trans
    ((productIntegral_one _ _).trans ?_)))
  exact (c.duality 1 i i).trans (if_pos rfl)

omit [IsEmpty P.N] in
/-- The pull-back along the first point is the pull-back by the projection. -/
theorem firstPoint_eq_pullback (θ : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ) :
    firstPoint θ = pullback ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) Prod.fst θ := by
  funext p
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [pullback_apply, mfderiv_fst]
  rfl

/-- **Subtracting a closed two-form at the first point** keeps a propagator, for the same
coordinates, and keeps it symmetric up to smooth forms. -/
theorem exists_shiftedGauge (c : ResidualBases gf) (hsym : IsSymmetricUpToSmooth gf.propagator)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (2 + 1)) θ) (hθd : extDeriv (𝓡∂ (2 + 1)) θ = 0) :
    ∃ (gf' : GaugeFixing P) (c' : ResidualBases gf'),
      IsSymmetricUpToSmooth gf'.propagator ∧
        c'.gaugeData = withEta c.gaugeData (gf.propagator - firstPoint θ) := by
  set η := gf.propagator
  set γ := firstPoint θ with hγdef
  have hγe := firstPoint_eq_pullback θ
  have hγ : IsSmoothForm ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) γ := by
    rw [hγdef, hγe]
    exact hθ.pullback contMDiff_fst
  have hγd : extDeriv ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) γ = 0 := by
    rw [hγdef, hγe, Manifold.extDeriv_pullback hθ contMDiff_fst, hθd, pullback_zero]
  obtain ⟨hη, -, -, ⟨r, eA, eB, hdual, hdη⟩, hlim⟩ := gf.isPropagator
  have hoff : η ∈ smoothFormsOn (I := ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1)))) unrestricted
      {q : P.M × P.M | q.1 ≠ q.2} 2 :=
    fun q hq => ⟨hη.contDiffWithinAt q hq, trivial⟩
  have hprop : IsPropagator P gf.repA gf.repB (η - γ) :=
    ⟨hη.sub (isSmoothOnTwoPoints_of_isSmoothForm hγ), fun z => isEmptyElim z,
      fun z => isEmptyElim z, ⟨r, eA, eB, hdual, fun x hx w => by
        rw [extDeriv_sub_apply (P := unrestricted) hoff
          (IsSmoothForm.mem_smoothFormsOn_unrestricted hγ _) hx, hγd, Pi.zero_apply, sub_zero]
        exact hdη x hx w⟩,
      fun y hy => tendsto_integral_spherePair_sub hη hγ hy (hlim y hy)⟩
  let gf' : GaugeFixing P :=
    ⟨gf.repA, gf.classA_repA, gf.repB, gf.classB_repB, η - γ, hprop⟩
  refine ⟨gf', ⟨c.rank, c.basisA, c.basisB, c.duality⟩, ?_, rfl⟩
  obtain ⟨D, hD, hDe⟩ := hsym
  set T := (fun q => γ q - (-1 : ℝ) ^ (2 + 1) • FieldTheoryResults.BVBFV.transposeForm γ q : P.PairForm 2)
    with hT
  have hTs : IsSmoothForm ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) T :=
    hγ.sub ((FieldTheoryResults.BVBFV.isSmoothForm_transposeForm hγ).const_smul _)
  refine ⟨D - T, fun x hx => ?_, fun x hx w => ?_⟩
  · have hint : (extChartAt ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) (x, x)).target ∈
        𝓝 (extChartAt ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) (x, x) (x, x)) := by
      have hrange : range ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) ∈
          𝓝 (extChartAt ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) (x, x) (x, x)) := by
        refine mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff).1 ?_ |> fun h =>
          interior_mono (extChartAt_target_subset_range _) h)
        show _ ∈ ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))).interior (P.M × P.M)
        rw [ModelWithCorners.interior_prod]
        exact ⟨hx, hx⟩
      have := extChartAt_target_mem_nhdsWithin (I := (𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) (x, x)
      rwa [nhdsWithin_eq_nhds.2 hrange] at this
    rw [Manifold.formInChart_sub]
    exact (hD x hx).sub ((hTs (x, x)).contDiffAt hint)
  · have e : FieldTheoryResults.BVBFV.transposeForm γ x w = γ x.swap fun i => ((w i).2, (w i).1) :=
      FieldTheoryResults.BVBFV.transposeForm_apply γ x w
    show D x w - (γ x w - (-1 : ℝ) ^ (2 + 1) * FieldTheoryResults.BVBFV.transposeForm γ x w) = _
    rw [hDe x hx w, e]
    show _ = (η x w - γ x w) - (-1 : ℝ) ^ (2 + 1) *
      (η x.swap (fun i => ((w i).2, (w i).1)) - γ x.swap fun i => ((w i).2, (w i).1))
    ring

end QuantisationTheory.BVBFV.TwoVertexThree

end
