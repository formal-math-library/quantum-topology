/-
Line bundles with connection of constant curvature on the flat four-torus.
-/
import Canon.Lemmas.Manifold.FlatTorusTwoForm
import Canon.Lemmas.Manifold.HermitianLineConnection.Curvature
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Lemmas.Manifold.Integral.ModelSpace
import Canon.Manifold.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Line bundles of constant curvature on the flat four-torus

For integers `a` and `b` the quotient of `ℝ⁴ × ℂ` by the lattice, with the multipliers of the
connection `d - 2π i (a x₀ dx₁ + b x₂ dx₃)`, is a line bundle with connection over `ℝ⁴ / ℤ⁴`.
Its frames over the chart domains are read here against the representatives in the unit cube.

## Main definitions

* `Manifold.FlatTorus.lineBundle a b`: the bundle with connection.
* `Manifold.FlatTorus.lineCurvature a b`: its curvature form `a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃`.

## Main results

* `Manifold.FlatTorus.hasCurvature_lineBundle`: the curvature of the bundle.
* `Manifold.FlatTorus.eq_lineCurvature_of_extDeriv_form`: the common derivative of its connection
  forms.
* `Manifold.FlatTorus.integral_wedgeForms_lineCurvature`: `∫ w ∧ w = 2 a b`.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.FlatTorus

/-- The constant form `a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃`. -/
def lineCurvature (a b : ℝ) : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ :=
  a • coordTwoForm 0 1 + b • coordTwoForm 2 3

/-- The connection form in the chart at `q`: `-2π (a s₀ dx₁ + b s₂ dx₃)` at the representative
`s` of the point in the chart. -/
def lineForm (a b : ℝ) (q : FlatTorus 4) :
    (y : FlatTorus 4) → TangentSpace (𝓡 4) y [⋀^Fin 1]→L[ℝ] ℝ := fun y =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
    ((-(2 * Real.pi) * a * extChartAt (𝓡 4) q y 0) • EuclideanSpace.proj 1 +
      (-(2 * Real.pi) * b * extChartAt (𝓡 4) q y 2) • EuclideanSpace.proj 3)

/-- The value of the connection form. -/
theorem lineForm_apply (a b : ℝ) (q y : FlatTorus 4) (v : TangentSpace (𝓡 4) y) :
    lineForm a b q y ![v] =
      -(2 * Real.pi) * a * extChartAt (𝓡 4) q y 0 * (show EuclideanSpace ℝ (Fin 4) from v) 1 +
        -(2 * Real.pi) * b * extChartAt (𝓡 4) q y 2 * (show EuclideanSpace ℝ (Fin 4) from v) 3 :=
  rfl

/-- The frame in the chart at `q`, read against the representative in the unit cube. -/
def lineFrame (a b : ℝ) (q y : FlatTorus 4) : ℂ :=
  Complex.exp (((-(2 * Real.pi) * (a * (extChartAt (𝓡 4) q y 0 - lift y 0) * lift y 1 +
    b * (extChartAt (𝓡 4) q y 2 - lift y 2) * lift y 3) : ℝ) : ℂ) * Complex.I)

/-- The exponent of the transition function from the chart at `q` to that at `q'`. -/
def linePhase (a b : ℝ) (u u' : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  -(2 * Real.pi) * (a * (u' 0 - u 0) * u 1 + b * (u' 2 - u 2) * u 3)

/-- Representatives of one point differ by integers. -/
theorem exists_int_chart_sub (q : FlatTorus 4) {y : FlatTorus 4}
    (hy : y ∈ (extChartAt (𝓡 4) q).source) {u : EuclideanSpace ℝ (Fin 4)} (hu : proj u = y)
    (k : Fin 4) :
    ∃ n : ℤ, extChartAt (𝓡 4) q y k - u k = n :=
  proj_eq_proj_iff.1 (hu.trans (proj_extChartAt q hy).symm) k

/-- The transition functions of the frames. -/
theorem inner_lineFrame (a b : ℤ) {q q' y : FlatTorus 4}
    (hq : y ∈ (extChartAt (𝓡 4) q).source) (hq' : y ∈ (extChartAt (𝓡 4) q').source) :
    inner ℂ (lineFrame a b q y) (lineFrame a b q' y) =
      Complex.exp ((linePhase a b (extChartAt (𝓡 4) q y) (extChartAt (𝓡 4) q' y) : ℂ) *
        Complex.I) := by
  obtain ⟨m, hm⟩ := exists_int_chart_sub q' hq' (proj_extChartAt q hq) 0
  obtain ⟨k, hk⟩ := exists_int_chart_sub q' hq' (proj_extChartAt q hq) 2
  obtain ⟨n, hn⟩ := exists_int_chart_sub q hq (proj_lift y) 1
  obtain ⟨l, hl⟩ := exists_int_chart_sub q hq (proj_lift y) 3
  rw [RCLike.inner_apply, lineFrame, lineFrame, ← Complex.exp_conj, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨a * m * n + b * k * l, ?_⟩
  have e1 : extChartAt (𝓡 4) q' y 0 = extChartAt (𝓡 4) q y 0 + m := by linarith
  have e2 : extChartAt (𝓡 4) q' y 2 = extChartAt (𝓡 4) q y 2 + k := by linarith
  have e3 : extChartAt (𝓡 4) q y 1 = lift y 1 + n := by linarith
  have e4 : extChartAt (𝓡 4) q y 3 = lift y 3 + l := by linarith
  simp only [linePhase, e1, e2, e3, e4, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- Near a point of a chart domain the chart is a translation of the chart at the point. -/
theorem exists_eventually_chart_eq {q x : FlatTorus 4} (hx : x ∈ (extChartAt (𝓡 4) q).source) :
    ∃ p : EuclideanSpace ℝ (Fin 4), ∀ᶠ z in 𝓝 (extChartAt (𝓡 4) x x),
      extChartAt (𝓡 4) q (proj z) = z + p :=
  ⟨_, eventually_extChartAt_proj q
    (by rwa [proj_extChartAt x (mem_extChartAt_source x)])⟩

/-- The derivative of the transition function. -/
theorem hasMFDerivAt_transition (a b : ℤ) {q q' x : FlatTorus 4}
    (hq : x ∈ (extChartAt (𝓡 4) q).source) (hq' : x ∈ (extChartAt (𝓡 4) q').source) :
    ∃ L : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℂ,
      HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => inner ℂ (lineFrame a b q y) (lineFrame a b q' y)) x L ∧
      ∀ v : EuclideanSpace ℝ (Fin 4),
        L v = Complex.I * ((lineForm a b q' x ![v] - lineForm a b q x ![v] : ℝ) : ℂ) *
        inner ℂ (lineFrame a b q x) (lineFrame a b q' x) := by
  obtain ⟨p, hp⟩ := exists_eventually_chart_eq hq
  obtain ⟨p', hp'⟩ := exists_eventually_chart_eq hq'
  set z₀ : (EuclideanSpace ℝ (Fin 4)) := extChartAt (𝓡 4) x x with hz₀
  have hx : proj z₀ = x := proj_extChartAt x (mem_extChartAt_source x)
  have hu : extChartAt (𝓡 4) q x = z₀ + p := by rw [← hp.self_of_nhds, hx]
  have hu' : extChartAt (𝓡 4) q' x = z₀ + p' := by rw [← hp'.self_of_nhds, hx]
  set φ : (EuclideanSpace ℝ (Fin 4)) → ℝ := fun z => linePhase a b (z + p) (z + p')
  set T : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ :=
    (-(2 * Real.pi) * a * (p' 0 - p 0)) • EuclideanSpace.proj 1 +
      (-(2 * Real.pi) * b * (p' 2 - p 2)) • EuclideanSpace.proj 3 with hT
  have hφ : HasFDerivAt φ T z₀ := by
    have h : φ = fun z => T z + linePhase a b p p' := by
      funext z
      simp [φ, hT, linePhase]
      ring
    rw [h]
    exact T.hasFDerivAt.add_const _
  have hg := ((Complex.ofRealCLM.hasFDerivAt.comp z₀ hφ).mul_const Complex.I).cexp
  have hev : ∀ᶠ z in 𝓝 z₀, inner ℂ (lineFrame a b q (proj z)) (lineFrame a b q' (proj z)) =
      Complex.exp ((φ z : ℂ) * Complex.I) := by
    have hs := (isOpen_extChartAt_source (I := 𝓡 4) q).inter
      (isOpen_extChartAt_source (I := 𝓡 4) q')
    filter_upwards [hp, hp', continuous_proj.continuousAt.preimage_mem_nhds
      (hs.mem_nhds (hx.symm ▸ ⟨hq, hq'⟩))] with z h1 h2 h3
    rw [inner_lineFrame a b h3.1 h3.2, h1, h2]
  refine ⟨Complex.exp ((φ z₀ : ℂ) * Complex.I) • Complex.I • (Complex.ofRealCLM ∘L T),
    ⟨?_, ?_⟩, fun v => ?_⟩
  · have hc : ContinuousAt (fun y : FlatTorus 4 =>
        (fun z => Complex.exp ((φ z : ℂ) * Complex.I)) (extChartAt (𝓡 4) x y)) x :=
      ContinuousAt.comp (g := fun z => Complex.exp ((φ z : ℂ) * Complex.I))
        (f := fun y : FlatTorus 4 => extChartAt (𝓡 4) x y) hg.continuousAt
        (continuousAt_extChartAt (I := 𝓡 4) x)
    refine hc.congr ?_
    filter_upwards [(continuousAt_extChartAt (I := 𝓡 4) x).preimage_mem_nhds hev,
      extChartAt_source_mem_nhds (I := 𝓡 4) x] with y hy hy'
    rw [← hy, proj_extChartAt x hy']
  · rw [modelWithCornersSelf_coe, range_id]
    refine HasFDerivAt.hasFDerivWithinAt ?_
    simp only [writtenInExtChartAt, extChartAt_self_eq]
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    simp only [Function.comp_apply, extChartAt_symm_apply]
    exact hz
  · rw [inner_lineFrame a b hq hq', hu, hu']
    erw [lineForm_apply, lineForm_apply]
    rw [hu, hu']
    simp [φ, hT]
    ring

/-- For integers `a` and `b`, the line bundle with connection of curvature
`a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃` on the flat four-torus. -/
abbrev lineBundle (a b : ℤ) : HermitianLineConnection (𝓡 4) (FlatTorus 4) where
  Line _ := ℂ
  finrank_line _ := Module.finrank_self ℂ
  Index := FlatTorus 4
  domain q := (extChartAt (𝓡 4) q).source
  isOpen_domain q := isOpen_extChartAt_source q
  exists_mem_domain x := ⟨x, mem_extChartAt_source x⟩
  frame q y := lineFrame a b q y
  norm_frame q y _ := Complex.norm_exp_ofReal_mul_I _
  contMDiffOn_transition q q' := by
    have hG : ContDiff ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) =>
        Complex.exp ((linePhase a b p.1 p.2 : ℂ) * Complex.I)) := by
      have h : ContDiff ℝ ∞ 
          fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => linePhase a b p.1 p.2 := by
        unfold linePhase
        fun_prop
      exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp
    refine ((hG.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt.mono ?_).prodMk_space (contMDiffOn_extChartAt.mono ?_)))).congr
      fun y hy => inner_lineFrame a b hy.1 hy.2
    · exact fun y hy => by simpa using hy.1
    · exact fun y hy => by simpa using hy.2
  form q := lineForm a b q
  contDiffOn_form q x₀ := by
    intro z hz
    have hev : ∀ z' ∈ (extChartAt (𝓡 4) x₀).target ∩
        (extChartAt (𝓡 4) x₀).symm ⁻¹' (extChartAt (𝓡 4) q).source,
        formInChartB (𝓡 4) x₀ (lineForm a b q) z' = pullback (lineForm a b q) z' :=
      fun z' hz' => formInChart_eq_pullback x₀ _ hz'.1
    refine ContDiffWithinAt.congr ?_ hev (hev z hz)
    refine ContDiffAt.contDiffWithinAt ?_
    have hzq : proj z ∈ (extChartAt (𝓡 4) q).source := by
      have := hz.2
      rwa [mem_preimage, extChartAt_symm_apply] at this
    have hG : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 4) =>
        ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
        (E := (EuclideanSpace ℝ (Fin 4))) (F := ℝ) (0 : Fin 1)
        ((-(2 * Real.pi) * a * w 0) • EuclideanSpace.proj 1 +
          (-(2 * Real.pi) * b * w 2) • EuclideanSpace.proj 3) := by
      fun_prop
    refine ((hG.comp (contDiff_id.add (contDiff_const
      (c := extChartAt (𝓡 4) q (proj z) - z)))).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [eventually_extChartAt_proj q hzq] with w hw
    show lineForm a b q (proj w) = _
    unfold lineForm
    rw [hw]
    rfl
  mfderiv_transition q q' x hx v := by
    obtain ⟨L, hL, hLv⟩ := hasMFDerivAt_transition a b hx.1 hx.2
    rw [hL.mfderiv]
    exact hLv v

/-- The curvature of `lineBundle a b`. -/
theorem hasCurvature_lineBundle (a b : ℤ) :
    (lineBundle a b).HasCurvature (lineCurvature a b) := by
  intro q x hx
  obtain ⟨z, rfl⟩ := proj_surjective x
  have hev := eventually_extChartAt_proj q (w₀ := z) hx
  set p : (EuclideanSpace ℝ (Fin 4)) := extChartAt (𝓡 4) q (proj z) - z
  set η : (w : EuclideanSpace ℝ (Fin 4)) → TangentSpace (𝓡 4) w [⋀^Fin 1]→L[ℝ] ℝ := fun w =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
      ((-(2 * Real.pi) * a * (w + p) 0) • EuclideanSpace.proj 1 +
        (-(2 * Real.pi) * b * (w + p) 2) • EuclideanSpace.proj 3)
  have hloc : ∀ᶠ w in 𝓝 z, pullback (lineForm a b q) w = η w := by
    filter_upwards [hev] with w hw
    show lineForm a b q (proj w) = _
    unfold lineForm
    rw [hw]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl]
  change pullback (Manifold.extDeriv (𝓡 4) (lineForm a b q)) z ![v 0, v 1] = _
  rw [pullback_extDeriv_self, extDeriv_congr_of_eventuallyEq hloc]
  refine (extDeriv_apply_of_forall_apply_eq_add (η := η)
      (L := (-(2 * Real.pi) * a * p 0) • EuclideanSpace.proj 1 +
        (-(2 * Real.pi) * b * p 2) • EuclideanSpace.proj 3)
      (T := (EuclideanSpace.proj 0).smulRight ((-(2 * Real.pi) * a) • EuclideanSpace.proj 1) +
        (EuclideanSpace.proj 2).smulRight ((-(2 * Real.pi) * b) • EuclideanSpace.proj 3))
      (fun w u => by
        change ((-(2 * Real.pi) * a * (w + p) 0) • EuclideanSpace.proj 1 +
          (-(2 * Real.pi) * b * (w + p) 2) • EuclideanSpace.proj 3 :
            EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) u = _
        simp
        ring) z (v 0) (v 1)).trans ?_
  have hcoord : ∀ (i j : Fin 4) (u u' : EuclideanSpace ℝ (Fin 4)),
      coordTwoForm i j (proj z) ![u, u'] =
      u i * u' j - u' i * u j := fun i j u u' => by
    change (CoordinateForm.coordForm ℝ i j)
      (fun t => EuclideanSpace.equiv (Fin 4) ℝ (![u, u'] t)) = _
    rw [show (fun t => EuclideanSpace.equiv (Fin 4) ℝ (![u, u'] t)) =
        ![EuclideanSpace.equiv (Fin 4) ℝ u, EuclideanSpace.equiv (Fin 4) ℝ u'] from
      funext fun t => by fin_cases t <;> rfl, CoordinateForm.coordForm_apply]
    rfl
  have key : ∀ (T : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ),
      T = (EuclideanSpace.proj (0 : Fin 4)).smulRight
          ((-(2 * Real.pi) * a) • EuclideanSpace.proj (1 : Fin 4)) +
        (EuclideanSpace.proj (2 : Fin 4)).smulRight
          ((-(2 * Real.pi) * b) • EuclideanSpace.proj (3 : Fin 4)) →
      ∀ u u' : (EuclideanSpace ℝ (Fin 4)), T u u' - T u' u =
      -(2 * Real.pi * (a * coordTwoForm 0 1 (proj z) ![u, u'] +
          b * coordTwoForm 2 3 (proj z) ![u, u'])) := fun T hT u u' => by
    rw [hcoord, hcoord, hT]
    simp
    ring
  exact key _ rfl (v 0) (v 1)

/-- A coordinate two-form on a pair of standard vectors, as an integer. -/
def coordValue (i j k l : Fin 4) : ℤ :=
  (if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = k then 1 else 0)

/-- The values of `a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃` on the standard basis. -/
theorem lineCurvature_coordBasis (a b : ℝ) (k l : Fin 4) (q : FlatTorus 4) :
    lineCurvature a b q ![coordBasis q k, coordBasis q l] =
      a * coordValue 0 1 k l + b * coordValue 2 3 k l := by
  simp only [lineCurvature, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [coordTwoForm_coordBasis, coordTwoForm_coordBasis]
  fin_cases k <;> fin_cases l <;> simp [coordValue]

/-- `∫ w ∧ w = 2 a b` for `w = a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃`. -/
theorem integral_wedgeForms_lineCurvature (a b : ℝ) :
    integral (𝓡 4) (orientation 4) (wedgeForms (lineCurvature a b) (lineCurvature a b)) =
      2 * a * b := by
  set c : EuclideanSpace ℝ (Fin 4) [⋀^Fin (2 + 2)]→L[ℝ] ℝ :=
    wedgeAt (show EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ from lineCurvature a b 0)
      (show EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ from lineCurvature a b 0) with hc
  refine Eq.trans (b := c fun i => EuclideanSpace.single i (1 : ℝ)) ?_ ?_
  · change integral (𝓡 4) (orientation 4) (fun _ : FlatTorus 4 => c) = _
    unfold integral
    rw [dif_pos finrank_euclideanSpace_fin.symm]
    refine (chartSum_flatTorus 4 (α := fun _ : FlatTorus 4 => c) continuous_const
      (finBasis ℝ (EuclideanSpace ℝ (Fin 4)))
      (chartPartition (𝓡 4) (FlatTorus 4)).1.toPartitionOfUnity id
      (chartPartition_isSubordinate (𝓡 4))).trans ?_
    change ∫ _ in {z : EuclideanSpace ℝ (Fin 4) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
      c (fun i => EuclideanSpace.single i (1 : ℝ)) = _
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, volume_unitCube,
      ENNReal.toReal_one, one_smul]
  have hb : ∀ k, coordBasis (0 : FlatTorus 4) k = EuclideanSpace.single k (1 : ℝ) := fun k => by
    show (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis k = _
    simp
  have hv : ∀ (σ : Equiv.Perm (Fin 4)),
      (show EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ from lineCurvature a b 0)
          ![EuclideanSpace.single (σ 0) (1 : ℝ), EuclideanSpace.single (σ 1) (1 : ℝ)] *
        (show EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ from lineCurvature a b 0)
          ![EuclideanSpace.single (σ 2) (1 : ℝ), EuclideanSpace.single (σ 3) (1 : ℝ)] =
      (a * coordValue 0 1 (σ 0) (σ 1) + b * coordValue 2 3 (σ 0) (σ 1)) *
        (a * coordValue 0 1 (σ 2) (σ 3) + b * coordValue 2 3 (σ 2) (σ 3)) := by
    intro σ
    refine Eq.trans ?_ (congrArg₂ (· * ·) (lineCurvature_coordBasis a b (σ 0) (σ 1) 0)
      (lineCurvature_coordBasis a b (σ 2) (σ 3) 0))
    rw [hb, hb, hb, hb]
    rfl
  have hsum : ∀ i j i' j' : Fin 4, ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((coordValue i j (σ 0) (σ 1) : ℝ) * coordValue i' j' (σ 2) (σ 3)) =
      ((∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
        (coordValue i j (σ 0) (σ 1) * coordValue i' j' (σ 2) (σ 3)) : ℤ) : ℝ) := by
    intros
    push_cast
    rfl
  have hAA := hsum 0 1 0 1
  have hAB := hsum 0 1 2 3
  have hBA := hsum 2 3 0 1
  have hBB := hsum 2 3 2 3
  rw [show (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
        (coordValue 0 1 (σ 0) (σ 1) * coordValue 0 1 (σ 2) (σ 3))) = 0 by decide] at hAA
  rw [show (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
        (coordValue 0 1 (σ 0) (σ 1) * coordValue 2 3 (σ 2) (σ 3))) = 4 by decide] at hAB
  rw [show (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
        (coordValue 2 3 (σ 0) (σ 1) * coordValue 0 1 (σ 2) (σ 3))) = 4 by decide] at hBA
  rw [show (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
        (coordValue 2 3 (σ 0) (σ 1) * coordValue 2 3 (σ 2) (σ 3))) = 0 by decide] at hBB
  rw [hc, WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum]
  have hpair : ∀ (σ : Equiv.Perm (Fin 4)) (r : Fin 2 → Fin 4),
      ((fun i => EuclideanSpace.single i (1 : ℝ)) ∘ ⇑σ) ∘ r =
        ![EuclideanSpace.single (σ (r 0)) (1 : ℝ), EuclideanSpace.single (σ (r 1)) (1 : ℝ)] :=
    fun σ r => funext fun i => by fin_cases i <;> rfl
  simp only [hpair]
  refine (congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ (hv σ))).trans ?_
  rw [smul_eq_mul, Finset.sum_congr rfl fun σ _ => show
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((a * coordValue 0 1 (σ 0) (σ 1) + b * coordValue 2 3 (σ 0) (σ 1)) *
          (a * coordValue 0 1 (σ 2) (σ 3) + b * coordValue 2 3 (σ 2) (σ 3))) =
      a * a * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((coordValue 0 1 (σ 0) (σ 1) : ℝ) * coordValue 0 1 (σ 2) (σ 3))) +
        a * b * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((coordValue 0 1 (σ 0) (σ 1) : ℝ) * coordValue 2 3 (σ 2) (σ 3))) +
        b * a * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((coordValue 2 3 (σ 0) (σ 1) : ℝ) * coordValue 0 1 (σ 2) (σ 3))) +
        b * b * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((coordValue 2 3 (σ 0) (σ 1) : ℝ) * coordValue 2 3 (σ 2) (σ 3))) by ring]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hAA, hAB, hBA, hBB]
  norm_num
  ring

/-- A two-form equal to the derivative of each connection form of `lineBundle a b` is
`-2π (a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃)`. -/
theorem eq_lineCurvature_of_extDeriv_form {a b : ℤ}
    {F : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ∀ i, ∀ q ∈ (lineBundle a b).domain i,
      extDeriv (𝓡 4) ((lineBundle a b).form i) q = F q) :
    F = lineCurvature (-(2 * Real.pi) * a) (-(2 * Real.pi) * b) := by
  funext q
  obtain ⟨i, hi⟩ := (lineBundle a b).exists_mem_domain q
  rw [← hF i q hi, hasCurvature_lineBundle a b i q hi]
  simp [lineCurvature, smul_add, smul_smul, neg_smul, add_comm]

end Manifold.FlatTorus

end
