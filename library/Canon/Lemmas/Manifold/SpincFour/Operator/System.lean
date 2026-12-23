/-
The linear operator of Seiberg-Witten theory and the symmetric operator it makes.
-/
import Canon.Lemmas.Analysis.DiracSystem.SystemSum
import Canon.Lemmas.Manifold.HodgeDecomposition.HalfDeRham
import Canon.Lemmas.Manifold.LiouvilleExists
import Canon.Lemmas.Manifold.SpincFour.CliffordInChart
import Canon.Lemmas.Manifold.SpincFour.DiracExistence
import Canon.Lemmas.Manifold.SpincFour.Operator.SpinorCharts

/-!
# The Seiberg-Witten operator

For a connection `A` with Dirac operator `D`, the operator `L (φ, a) = (D φ, ((da)⁺, d*a))` is in
every chart cut down to the spinor frames a first order system with conformal symbol, so the
operator `T = [[0, L*], [L, 0]]` is of Dirac type.

## Main definitions

* `Manifold.SpincStructureFour.formOperator`: the part `a ↦ ((da)⁺, d*a)`.
* `Manifold.SpincStructureFour.operator S D`: the operator `L`.
* `Manifold.SpincStructureFour.DeterminantConnection.fullOperator`: the operator `T`.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.isSystem_operator`,
  `Manifold.SpincStructureFour.DeterminantConnection.isDirac_fullOperator`.
-/

open Module Set Filter Matrix MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

noncomputable section

namespace FormCoeff

/-- Between one-forms and functions with self-dual two-forms the symbol of `d + d*` is that of
`a ↦ (d*a, (da)⁺)`. -/
theorem selfDualProj_clifford_oneEmbed (k : Fin 4) :
    selfDualProj ∘L clifford k ∘L oneEmbed = halfDiracUnit k := by
  refine ContinuousLinearMap.ext fun p => ?_
  rw [halfDiracUnit_apply]
  simp only [ContinuousLinearMap.comp_apply, selfDualProj_apply, clifford, _root_.sub_apply,
    PiLp.sub_apply, wedge_apply, contraction_apply, oneEmbed_apply, posSign]
  fin_cases k <;> ext l <;> fin_cases l <;>
    simp +decide [Fin.sum_univ_four, HodgeRiemann.Coord.placeSign]

end FormCoeff

namespace Manifold

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Forms

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

/-- The function `d*a` of a smooth one-form is smooth. -/
theorem IsSmoothForm.contMDiff_codifferentialOne
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (codifferentialOne g o a) := by
  refine (isSmoothForm_constOfIsEmpty_iff _).1 ?_
  have e : (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 4) x) (Fin 0)
      (codifferentialOne g o a x)) = Manifold.codiff g o 0 a :=
    funext fun y => zeroFormOf_scalarPart (Manifold.codiff g o 0 a y)
  exact e ▸ ha.codiff

/-- The two-form and number read from a frame are those of the self-dual part. -/
theorem IsPosOrthoFrame.selfDualCoeff_selfDualPart {x : M}
    {L : E4 →L[ℝ] TangentSpace (𝓡 4) x} (hL : IsPosOrthoFrame g o x L)
    (β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) :
    selfDualCoeff L (selfDualPart g o β x, r) = selfDualCoeff L (β x, r) := by
  set u := pointCoeff L (formSingle 2 β x)
  have hstar : pointCoeff L (formSingle 2 (hodgeStar g o 2 β) x) = FormCoeff.star u := by
    rw [← pointStar_formSingle_two, pointCoeff_apply, hL.formCoeff_pointStar, ← pointCoeff_apply]
  have hsd : pointCoeff L (singleDegree 2 (selfDualPart g o β x)) =
      (2 : ℝ)⁻¹ • (u + FormCoeff.star u) := by
    rw [← hstar, ← map_add, ← map_smul]
    refine congrArg (pointCoeff L) (funext fun q => ?_)
    rcases eq_or_ne q 2 with rfl | hq
    · simp only [singleDegree, LinearMap.coe_single, Pi.single_eq_same, Pi.smul_apply,
        Pi.add_apply, congrFun (formSingle_same _ _) x]
      rfl
    · simp [Pi.single_eq_of_ne hq, congrFun (formSingle_of_ne hq _) x]
  have hu : pointCoeff L (singleDegree 2 (β x)) = u := rfl
  show FormCoeff.selfDualProj (pointCoeff L _) = FormCoeff.selfDualProj (pointCoeff L _)
  simp only [LinearMap.coprod_apply, map_add, hsd, hu]
  congr 1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := FormCoeff.starSign_pairs
  have hdeg : FormCoeff.degree 2 u = u := degree_two_pointCoeff L β
  have h0 : u ∅ = 0 := by
    rw [← hdeg, FormCoeff.degree_apply]
    simp
  have h0' : u Finset.univ = 0 := by
    rw [← hdeg, FormCoeff.degree_apply]
    simp
  refine PiLp.ext fun k => ?_
  fin_cases k <;>
    simp +decide [FormCoeff.selfDualProj_apply, FormCoeff.star_apply, h0, h0', h1, h2, h3,
      h4, h5, h6,
      show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide,
      show ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} by decide,
      show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} by decide,
      show ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} by decide,
      show ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} by decide,
      show ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} by decide] <;>
    ring

end Forms

namespace SpincStructureFour

private abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)
private abbrev F2 : Type := WithLp 2 (C2 × E4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The spinor of a section of `S⁺ ⊕ Λ¹`. -/
def domainSpinor : S.domainCharts.sections →ₗ[ℝ] S.plusSections where
  toFun p := ⟨fun x => (p.1 (Refined.toBase.symm x)).1,
    (S.mem_plusCharts_sections_iff _).1 ((S.plusCharts.fstSection S.oneFormCharts p).2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The one-form of a section of `S⁺ ⊕ Λ¹`. -/
def domainForm :
    S.domainCharts.sections →ₗ[ℝ] (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ where
  toFun p x := (p.1 (Refined.toBase.symm x)).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The self-dual exterior derivative and the codifferential of a one-form as a section. -/
theorem formPart_mem {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) :
    (fun x : S.Cover => ((selfDualPart g o (extDeriv (𝓡 4) a)) x.base,
      codifferentialOne g o a x.base)) ∈ S.selfDualCharts.sections :=
  (S.mem_selfDualCharts_sections_iff _ _).2
    ⟨ha.extDeriv.selfDualPart, isSelfDual_selfDualPart _, ha.contMDiff_codifferentialOne⟩

/-- The one-form of a section of one-forms is smooth. -/
theorem isSmoothForm_oneForm (q : S.oneFormCharts.sections) :
    IsSmoothForm (𝓡 4) fun x => q.1 (Refined.toBase.symm x) :=
  (S.mem_oneFormCharts_sections_iff _).1 q.2

/-- The part `a ↦ ((da)⁺, d*a)` of the operator. -/
def formOperator : S.oneFormCharts.sections →ₗ[ℝ] S.selfDualCharts.sections where
  toFun q := ⟨_, S.formPart_mem (S.isSmoothForm_oneForm q)⟩
  map_add' q r := Subtype.ext <| funext fun x => by
    set a := fun x => q.1 (Refined.toBase.symm x)
    set b := fun x => r.1 (Refined.toBase.symm x)
    refine Prod.ext ?_ ?_
    · show selfDualPart g o (extDeriv (𝓡 4) (a + b)) x.base = _
      rw [show extDeriv (𝓡 4) (a + b) = _ from
        extDeriv_add (S.isSmoothForm_oneForm q) (S.isSmoothForm_oneForm r), map_add]
      rfl
    · show codiff g o 0 (a + b) x.base ![] = _
      rw [show codiff g o 0 (a + b) = _ from
        codiff_add (S.isSmoothForm_oneForm q) (S.isSmoothForm_oneForm r)]
      rfl
  map_smul' t q := Subtype.ext <| funext fun x => by
    set a := fun x => q.1 (Refined.toBase.symm x)
    refine Prod.ext ?_ ?_
    · show selfDualPart g o (extDeriv (𝓡 4) (t • a)) x.base = _
      rw [show extDeriv (𝓡 4) (t • a) = _ from extDeriv_smul t a, map_smul]
      rfl
    · show codiff g o 0 (t • a) x.base ![] = _
      rw [show codiff g o 0 (t • a) = _ from codiff_smul t a]
      rfl

/-- An operator on spinors as a map of sections. -/
def spinorOperator (D : S.plusSections →ₗ[ℂ] S.minusSections) :
    S.plusCharts.sections →ₗ[ℝ] S.minusCharts.sections where
  toFun q := ⟨fun x : S.Cover =>
      (D ⟨fun x => q.1 (Refined.toBase.symm x), (S.mem_plusCharts_sections_iff _).1 q.2⟩).1 x.base,
    (S.mem_minusCharts_sections_iff _).2 (D _).2⟩
  map_add' q r := Subtype.ext <| funext fun x => by
    show (D (⟨_, (S.mem_plusCharts_sections_iff _).1 q.2⟩ +
      ⟨_, (S.mem_plusCharts_sections_iff _).1 r.2⟩)).1 x.base = _
    rw [map_add]
    rfl
  map_smul' t q := Subtype.ext <| funext fun x => by
    show (D ((t : ℂ) • ⟨_, (S.mem_plusCharts_sections_iff _).1 q.2⟩)).1 x.base = _
    rw [map_smul]
    rfl

/-- The operator `L (φ, a) = (D φ, ((da)⁺, d*a))`. -/
def operator (D : S.plusSections →ₗ[ℂ] S.minusSections) :
    S.domainCharts.sections →ₗ[ℝ] S.codomainCharts.sections :=
  S.minusCharts.pairSection S.selfDualCharts ∘ₗ
    (S.spinorOperator D ∘ₗ S.plusCharts.fstSection S.oneFormCharts).prod
      (S.formOperator ∘ₗ S.plusCharts.sndSection S.oneFormCharts)

/-- The symbol of the form part in a chart. -/
def formSymbol (c : S.Cover) (i : Fin 4) (y : E4) : E4 →L[ℝ] E4 :=
  FormCoeff.selfDualProj ∘L Manifold.operatorSymbol g o c.base i y ∘L FormCoeff.oneEmbed

/-- The term of order zero of the form part in a chart. -/
def formZero (c : S.Cover) (y : E4) : E4 →L[ℝ] E4 :=
  FormCoeff.selfDualProj ∘L Manifold.operatorZero g o c.base y ∘L FormCoeff.oneEmbed

/-- **The form part is in every chart a first order system.** -/
theorem isSystem_formOperator :
    S.oneFormCharts.IsSystem S.selfDualCharts (fun i : Fin 4 => FormCoeff.stdBasis 4 i)
      S.formOperator S.formSymbol S.formZero := by
  refine ⟨fun c i => contDiffOn_const.clm_comp ((((contDiffOn_operatorSymbol c.base i).mono
      (Refined.extChartAt_target_subset c))).clm_comp contDiffOn_const),
    fun c => contDiffOn_const.clm_comp ((((contDiffOn_operatorZero c.base).mono
      (Refined.extChartAt_target_subset c))).clm_comp contDiffOn_const), fun c q y hy => ?_⟩
  set a := fun x => q.1 (Refined.toBase.symm x) with ha'
  have ha : IsSmoothForm (𝓡 4) a := S.isSmoothForm_oneForm q
  have hy' := Refined.extChartAt_target_subset c hy
  set x := (extChartAt (𝓡 4) c.base).symm y
  have hL : IsPosOrthoFrame g o x (positiveFrameMap g o c.base x) :=
    isPosOrthoFrame_positiveFrameMap ((extChartAt (𝓡 4) c.base).map_target hy')
  set s := formSection g o a ha with hs
  have hu : (formCharts g o).reading c.base s.1 =
      fun z => FormCoeff.oneEmbed (S.oneFormCharts.reading c q.1 z) :=
    funext fun z => (IsPosOrthoFrame.oneEmbed_oneFormCoeff _ _).symm
  have hdiff := ((q.2.2 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hy)).differentiableAt
    (by simp)
  have hfd : fderiv ℝ ((formCharts g o).reading c.base s.1) y =
      FormCoeff.oneEmbed ∘L fderiv ℝ (S.oneFormCharts.reading c q.1) y := by
    rw [hu]
    exact (FormCoeff.oneEmbed.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
  have h := congrArg FormCoeff.selfDualProj (reading_totalOperator (g := g) (o := o) c.base s hy')
  have hl : FormCoeff.selfDualProj ((formCharts g o).reading c.base (totalOperator g o s).1 y) =
      S.selfDualCharts.reading c (S.formOperator q).1 y := by
    show _ = selfDualCoeff (positiveFrameMap g o c.base x)
      (selfDualPart g o (extDeriv (𝓡 4) a) x, codifferentialOne g o a x)
    rw [hL.selfDualCoeff_selfDualPart]
    have e2 : (totalOperator g o s).1 x 2 = extDeriv (𝓡 4) a x := by
      show extDeriv (𝓡 4) (fun z => s.1 z 1) x + codiff g o 2 (fun z => s.1 z 3) x = _
      have h3 : (fun z => s.1 z 3) =
          (0 : (z : M) → TangentSpace (𝓡 4) z [⋀^Fin 3]→L[ℝ] ℝ) :=
        formSingle_of_ne (by decide) a
      rw [h3, show (fun z => s.1 z 1) = a from formSingle_same 1 a, codiff, map_zero,
        show extDeriv (𝓡 4) (0 : (z : M) → TangentSpace (𝓡 4) z [⋀^Fin _]→L[ℝ] ℝ) = 0 from by
          simpa using extDeriv_smul (I := 𝓡 4) (0 : ℝ)
            (0 : (z : M) → TangentSpace (𝓡 4) z [⋀^Fin _]→L[ℝ] ℝ), map_zero, smul_zero]
      exact add_zero _
    have e0 : scalarPart ((totalOperator g o s).1 x 0) = codifferentialOne g o a x := by
      show ((0 : TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] ℝ) + codiff g o 0 (fun z => s.1 z 1) x) ![] = _
      rw [show (fun z => s.1 z 1) = a from formSingle_same 1 a, zero_add]
      rfl
    rw [← e2, ← e0]
    exact (selfDualCoeff_eq_selfDualProj _ _).symm
  rw [← hl, h, map_add, map_sum, hfd, hu]
  rfl

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)

/-- The spinor symbol in a chart. -/
def spinorSymbol (S : SpincStructureFour g o) (c : S.Cover) (i : Fin 4) (y : E4) : C2 →L[ℝ] C2 :=
  ∑ k, positiveFrameInChart g o c.base y (FormCoeff.stdBasis 4 k) i •
    matrixRealCLM fun a b => S.clifford (S.indexAt c.base) ((extChartAt (𝓡 4) c.base).symm y)
      (positiveFrameMap g o c.base ((extChartAt (𝓡 4) c.base).symm y)
        (FormCoeff.stdBasis 4 k)) a b

/-- The term of order zero of the Dirac operator in a chart. -/
def spinorZero (c : S.Cover) (y : E4) : C2 →L[ℝ] C2 :=
  ∑ k, matrixRealCLM (fun a b => S.clifford (S.indexAt c.base) ((extChartAt (𝓡 4) c.base).symm y)
      (positiveFrameMap g o c.base ((extChartAt (𝓡 4) c.base).symm y)
        (FormCoeff.stdBasis 4 k)) a b) ∘L
    matrixRealCLM (fun a b => A.spinPlus (S.indexAt c.base) ((extChartAt (𝓡 4) c.base).symm y)
      (positiveFrameMap g o c.base ((extChartAt (𝓡 4) c.base).symm y)
        (FormCoeff.stdBasis 4 k)) a b)

/-- The fields of the frame of a chart are smooth. -/
theorem contMDiffAt_frameField {c x : M} (hx : x ∈ (extChartAt (𝓡 4) c).source) (w : E4) :
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun z => (⟨z, positiveFrameMap g o c z w⟩ : TangentBundle (𝓡 4) M)) x := by
  have hs : (extChartAt (𝓡 4) c).source ∈ 𝓝 x := (isOpen_extChartAt_source c).mem_nhds hx
  refine ((trivializationAt E4 (TangentSpace (𝓡 4)) c).contMDiffAt_section_iff
    (by rw [extChartAt_source] at hx; exact hx)).2 ?_
  refine ((((contDiffOn_positiveFrameInChart (g := g) (o := o) c).clm_apply
    (contDiffOn_const (c := w))).contDiffAt
    ((isOpen_extChartAt_target c).mem_nhds ((extChartAt (𝓡 4) c).map_source hx))).contMDiffAt.comp x
      ((contMDiffOn_extChartAt (I := 𝓡 4) (x := c) (n := ∞)).contMDiffAt
        (by rw [← extChartAt_source (I := 𝓡 4)]; exact hs))).congr_of_eventuallyEq ?_
  filter_upwards [hs] with z hz
  show tangentCoordChange (𝓡 4) z c z (positiveFrameMap g o c z w) =
    positiveFrameInChart g o c (extChartAt (𝓡 4) c z) w
  rw [positiveFrameInChart, (extChartAt (𝓡 4) c).left_inv hz]
  rfl

/-- A smooth matrix field on a frame's domain read over a chart of the cover. -/
theorem contDiffOn_matrixReading {S : SpincStructureFour g o} (c : S.Cover)
    {Φ : (x : M) → Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : ∀ x ∈ (extChartAt (𝓡 4) c.base).source ∩ S.baseSet (S.indexAt c.base), ∀ a b,
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun z => Φ z a b) x) :
    ContDiffOn ℝ ∞ (fun y => (matrixRealCLM fun a b => Φ ((extChartAt (𝓡 4) c.base).symm y) a b :
      C2 →L[ℝ] C2)) (extChartAt (𝓡 4) c).target := by
  refine matrixRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_)
  have hon : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun z => Φ z a b)
      ((extChartAt (𝓡 4) c.base).source ∩ S.baseSet (S.indexAt c.base)) :=
    fun x hx => (hΦ x hx a b).contMDiffWithinAt
  exact (hon.comp ((contMDiffOn_extChartAt_symm _).mono fun z hz =>
    Refined.extChartAt_target_subset c hz) fun z hz =>
      ⟨(extChartAt (𝓡 4) c.base).map_target (Refined.extChartAt_target_subset c hz),
        Refined.toBase_symm_mem c hz⟩).contDiffOn

/-- The derivative of a field along a vector of the frame of a chart, read in the chart. -/
theorem mfderiv_frameField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : M} {y : E4}
    (hy : y ∈ (extChartAt (𝓡 4) c).target) {f : M → V}
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, V) f ((extChartAt (𝓡 4) c).symm y)) (w : E4) :
    (show V from mfderiv (𝓡 4) 𝓘(ℝ, V) f ((extChartAt (𝓡 4) c).symm y)
        (positiveFrameMap g o c ((extChartAt (𝓡 4) c).symm y) w)) =
      fderiv ℝ (f ∘ (extChartAt (𝓡 4) c).symm) y (positiveFrameInChart g o c y w) := by
  set x := (extChartAt (𝓡 4) c).symm y
  have hx : x ∈ (extChartAt (𝓡 4) c).source := (extChartAt (𝓡 4) c).map_target hy
  have hxy : extChartAt (𝓡 4) c x = y := (extChartAt (𝓡 4) c).right_inv hy
  have hs : MDifferentiableAt (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) c).symm y :=
    ((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hy) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ _ y).mdifferentiableAt
        (by simp)
  have hm := mfderiv_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 4) hx
  rw [hxy] at hm
  have hmap : positiveFrameMap g o c x w = tangentCoordChange (𝓡 4) c x x
      (positiveFrameInChart g o c y w) := by
    rw [positiveFrameMap_eq hx, hxy]
    rfl
  have hcomp : fderiv ℝ (f ∘ (extChartAt (𝓡 4) c).symm) y =
      (mfderiv (𝓡 4) 𝓘(ℝ, V) f x).comp (mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) c).symm y) :=
    (mfderiv_eq_fderiv).symm.trans (mfderiv_comp y hf hs)
  show mfderiv (𝓡 4) 𝓘(ℝ, V) f x (positiveFrameMap g o c x w) = _
  rw [hmap, hcomp, ← hm]
  rfl

/-- Clifford multiplication by a vector of the frame, read over a chart of the cover. -/
theorem contDiffOn_cliffordReading {S : SpincStructureFour g o} (c : S.Cover) (w : E4) :
    ContDiffOn ℝ ∞ (fun y => (matrixRealCLM fun a b =>
      S.clifford (S.indexAt c.base) ((extChartAt (𝓡 4) c.base).symm y)
        (positiveFrameMap g o c.base ((extChartAt (𝓡 4) c.base).symm y) w) a b : C2 →L[ℝ] C2))
      (extChartAt (𝓡 4) c).target :=
  contDiffOn_matrixReading c
    (Φ := fun z => S.clifford (S.indexAt c.base) z (positiveFrameMap g o c.base z w))
    fun _x hx a b => S.contMDiffAt_clifford_apply hx.2 (contMDiffAt_frameField hx.1 w) a b

/-- The spin connection along a vector of the frame, read over a chart of the cover. -/
theorem contDiffOn_spinPlusReading (c : S.Cover) (w : E4) :
    ContDiffOn ℝ ∞ (fun y => (matrixRealCLM fun a b =>
      A.spinPlus (S.indexAt c.base) ((extChartAt (𝓡 4) c.base).symm y)
        (positiveFrameMap g o c.base ((extChartAt (𝓡 4) c.base).symm y) w) a b : C2 →L[ℝ] C2))
      (extChartAt (𝓡 4) c).target :=
  contDiffOn_matrixReading c
    (Φ := fun z => A.spinPlus (S.indexAt c.base) z (positiveFrameMap g o c.base z w))
    fun _x hx a b => A.contMDiffAt_spinPlus hx.2 (contMDiffAt_frameField hx.1 w) a b

/-- **The Dirac operator is in every chart a first order system.** -/
theorem isSystem_spinorOperator {D : S.plusSections →ₗ[ℂ] S.minusSections}
    (hD : A.IsDiracOperator D) :
    S.plusCharts.IsSystem S.minusCharts (fun i : Fin 4 => FormCoeff.stdBasis 4 i)
      (S.spinorOperator D) (spinorSymbol S) A.spinorZero := by
  refine ⟨fun c i => ContDiffOn.sum fun k _ => ?_,
    fun c => ContDiffOn.sum fun k _ => ?_, fun c q y hy => ?_⟩
  · exact ((contDiffOn_euclidean.1 (((contDiffOn_positiveFrameInChart c.base).clm_apply
      (contDiffOn_const (c := FormCoeff.stdBasis 4 k))).mono
        (Refined.extChartAt_target_subset c))) i).smul (contDiffOn_cliffordReading c _)
  · exact (contDiffOn_cliffordReading c _).clm_comp (A.contDiffOn_spinPlusReading c _)
  obtain rfl := hD.eq_diracPlus
  set ψ : S.plusSections :=
    ⟨fun x => q.1 (Refined.toBase.symm x), (S.mem_plusCharts_sections_iff _).1 q.2⟩
  set i₀ := S.indexAt c.base
  set x := (extChartAt (𝓡 4) c.base).symm y
  have hy' := Refined.extChartAt_target_subset c hy
  have hxs : x ∈ (extChartAt (𝓡 4) c.base).source := (extChartAt (𝓡 4) c.base).map_target hy'
  have hx : x ∈ S.baseSet i₀ := Refined.toBase_symm_mem c hy
  obtain ⟨B, hB, hon, -⟩ := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hxs
  have hf : ∀ k l, g.inner x (positiveFrameMap g o c.base x (FormCoeff.stdBasis 4 k))
      (positiveFrameMap g o c.base x (FormCoeff.stdBasis 4 l)) = if k = l then 1 else 0 :=
    fun k l => by rw [hB, hB, hon]
  set u := S.plusCharts.reading c q.1 with hu
  have hu' : u = fun z => WithLp.toLp 2
      (S.plusCoord i₀ ψ.1 ((extChartAt (𝓡 4) c.base).symm z)) := rfl
  have hm : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i₀ ψ.1) x :=
    ((ψ.2 i₀).contMDiffAt ((S.isOpen_baseSet i₀).mem_nhds hx)).mdifferentiableAt (by simp)
  have hdiff : DifferentiableAt ℝ u y :=
    ((q.2.2 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hy)).differentiableAt (by simp)
  have hfd : fderiv ℝ (S.plusCoord i₀ ψ.1 ∘ (extChartAt (𝓡 4) c.base).symm) y =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ : C2 →L[ℝ] Fin 2 → ℂ) ∘L fderiv ℝ u y :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).hasFDerivAt.comp y
      hdiff.hasFDerivAt).fderiv
  have hk : ∀ w, (show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i₀ ψ.1) x
      (positiveFrameMap g o c.base x w)) =
        WithLp.ofLp (fderiv ℝ u y (positiveFrameInChart g o c.base y w)) := fun w =>
    (mfderiv_frameField hy' hm w).trans (congrArg
      (fun T : E4 →L[ℝ] Fin 2 → ℂ => T (positiveFrameInChart g o c.base y w)) hfd)
  set e := fun k => positiveFrameInChart g o c.base y (FormCoeff.stdBasis 4 k)
  set C := fun k => S.clifford i₀ x (positiveFrameMap g o c.base x (FormCoeff.stdBasis 4 k))
  set P := fun k => A.spinPlus i₀ x (positiveFrameMap g o c.base x (FormCoeff.stdBasis 4 k))
  have key : S.minusCoord i₀ (A.diracPlus ψ).1 x =
      ∑ k, C k *ᵥ (WithLp.ofLp (fderiv ℝ u y (e k)) + P k *ᵥ WithLp.ofLp (u y)) :=
    (A.minusCoord_diracPlus ψ hx hf).trans (Finset.sum_congr rfl fun k _ =>
      congrArg (fun d => C k *ᵥ (d + P k *ᵥ S.plusCoord i₀ ψ.1 x)) (hk _))
  show WithLp.toLp 2 (S.minusCoord i₀ (A.diracPlus ψ).1 x) =
    (∑ i, (∑ k, e k i • matrixRealCLM (fun a b => C k a b))
      (fderiv ℝ u y (FormCoeff.stdBasis 4 i))) +
    (∑ k, matrixRealCLM (fun a b => C k a b) ∘L matrixRealCLM (fun a b => P k a b)) (u y)
  rw [key]
  simp only [WithLp.toLp_sum, mulVec_add, WithLp.toLp_add, Finset.sum_add_distrib,
    _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, matrixRealCLM_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [← (FormCoeff.stdBasis 4).sum_repr (e k)]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    WithLp.toLp_sum, WithLp.toLp_smul]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- The symbol of the operator in a chart. -/
def _root_.Manifold.SpincStructureFour.operatorSymbol (S : SpincStructureFour g o) (c : S.Cover)
    (i : Fin 4) (y : E4) : F2 →L[ℝ] F2 :=
  DiracSystem.blockDiagonal (spinorSymbol S c i y) (S.formSymbol c i y)

/-- The term of order zero of the operator in a chart. -/
def operatorZero (c : S.Cover) (y : E4) : F2 →L[ℝ] F2 :=
  DiracSystem.blockDiagonal (A.spinorZero c y) (S.formZero c y)

/-- **The operator is in every chart a first order system.** -/
theorem isSystem_operator {D : S.plusSections →ₗ[ℂ] S.minusSections}
    (hD : A.IsDiracOperator D) :
    S.domainCharts.IsSystem S.codomainCharts (fun i : Fin 4 => FormCoeff.stdBasis 4 i)
      (S.operator D) S.operatorSymbol A.operatorZero :=
  (A.isSystem_spinorOperator hD).sum S.isSystem_formOperator

/-- The spinor symbol on the covectors of an orthonormal frame is conformal. -/
theorem inner_clifford_add {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {f : Fin 4 → TangentSpace (𝓡 4) x}
    (hf : ∀ a b, g.inner x (f a) (f b) = if a = b then 1 else 0) (k l : Fin 4) (p q : C2) :
    ⟪matrixRealCLM (fun a b => S.clifford i x (f k) a b) p,
        matrixRealCLM (fun a b => S.clifford i x (f l) a b) q⟫ +
      ⟪matrixRealCLM (fun a b => S.clifford i x (f l) a b) p,
        matrixRealCLM (fun a b => S.clifford i x (f k) a b) q⟫ =
      if k = l then 2 * ⟪p, q⟫ else 0 := by
  have key : ∀ a b : Fin 2 → ℂ,
      ⟪(WithLp.toLp 2 a : C2), WithLp.toLp 2 b⟫ = (star a ⬝ᵥ b).re := fun a b => by
    simp [PiLp.inner_apply, Complex.inner, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [matrixRealCLM_apply, matrixRealCLM_apply, matrixRealCLM_apply, matrixRealCLM_apply, key,
    key, ← Complex.add_re, star_mulVec, star_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec, ← dotProduct_add, ← add_mulVec,
    S.conjTranspose_clifford_mul_add hx, hf]
  split_ifs with h
  · rw [← WithLp.toLp_ofLp 2 p, ← WithLp.toLp_ofLp 2 q, key]
    simp [add_mulVec, two_smul, dotProduct_add, mul_comm]
    ring
  · simp

/-- The symbol of the operator is conformal for the metric of the frame. -/
theorem inner_operatorSymbol (c : S.Cover) {y : E4} (hy : y ∈ (extChartAt (𝓡 4) c).target)
    (i j : Fin 4) (p q : F2) :
    ⟪S.operatorSymbol c i y p, S.operatorSymbol c j y q⟫ +
        ⟪S.operatorSymbol c j y p, S.operatorSymbol c i y q⟫ =
      2 * (∑ k, positiveFrameInChart g o c.base y (FormCoeff.stdBasis 4 k) i *
        positiveFrameInChart g o c.base y (FormCoeff.stdBasis 4 k) j) * ⟪p, q⟫ := by
  obtain ⟨B, hB, hon, -⟩ := isPosOrthoFrame_positiveFrameMap (g := g) (o := o)
    ((extChartAt (𝓡 4) c.base).map_target (Refined.extChartAt_target_subset c hy))
  have h1 := inner_clifford_add (S := S) (i := S.indexAt c.base) (Refined.toBase_symm_mem c hy)
    (f := fun k => positiveFrameMap g o c.base ((extChartAt (𝓡 4) c.base).symm y)
      (FormCoeff.stdBasis 4 k)) fun k l => by rw [hB, hB, hon]
  set Λ := fun k m => positiveFrameInChart g o c.base y (FormCoeff.stdBasis 4 k) m with hΛ
  have main : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (a : Fin 4 → V →L[ℝ] V), (∀ k l, ∀ r s, ⟪a k r, a l s⟫ + ⟪a l r, a k s⟫ =
        if k = l then 2 * ⟪r, s⟫ else 0) → ∀ r s,
      ⟪(∑ k, Λ k i • a k) r, (∑ k, Λ k j • a k) s⟫ +
        ⟪(∑ k, Λ k j • a k) r, (∑ k, Λ k i • a k) s⟫ =
          2 * (∑ k, Λ k i * Λ k j) * ⟪r, s⟫ := fun {V} _ _ a ha r s => by
    simp only [_root_.sum_apply, _root_.smul_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.mul_sum]
    calc _ = (∑ k, ∑ l, Λ k i * Λ l j * ⟪a k r, a l s⟫) +
          ∑ k, ∑ l, Λ k i * Λ l j * ⟪a l r, a k s⟫ := by
          congr 1
          · exact Finset.sum_comm.trans
              (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring)
          · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k, ∑ l, Λ k i * Λ l j * (⟪a k r, a l s⟫ + ⟪a l r, a k s⟫) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = _ := by
          simp only [ha, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hform : ∀ m, S.formSymbol c m y = ∑ k, Λ k m • FormCoeff.halfDiracUnit k := fun m => by
    simp only [formSymbol, Manifold.operatorSymbol, ← FormCoeff.selfDualProj_clifford_oneEmbed]
    ext1 w
    simp [hΛ]
  simp only [operatorSymbol, DiracSystem.inner_blockDiagonal, hform]
  rw [add_add_add_comm]
  refine (congrArg₂ (· + ·) (main _ h1 _ _)
    (main _ FormCoeff.inner_halfDiracUnit_add _ _)).trans ?_
  rw [← mul_add]
  rfl

variable [T2Space M] [CompactSpace M]

/-- The operator `T = [[0, L*], [L, 0]]`. -/
def fullOperator {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D) :
    End ℝ (S.domainCharts.prod S.codomainCharts).sections :=
  S.domainCharts.offDiagonalOperator S.codomainCharts (A.isSystem_operator hD)

variable [MeasurableSpace E4] [BorelSpace E4] (μ : Measure E4) [μ.IsAddHaarMeasure]

/-- **The operator `T` is of Dirac type.** -/
theorem isDirac_fullOperator {D : S.plusSections →ₗ[ℂ] S.minusSections}
    (hD : A.IsDiracOperator D) :
    letI := (S.domainCharts.prod S.codomainCharts).normedAddCommGroup μ
    letI := (S.domainCharts.prod S.codomainCharts).innerProductSpace μ
    ((S.domainCharts.prod S.codomainCharts).readings μ).IsDirac
      (fun i : Fin 4 => FormCoeff.stdBasis 4 i)
      (A.fullOperator hD : End ℝ (S.domainCharts.prod S.codomainCharts).SmoothSection)
      (fun c => DiracSystem.SectionCharts.offDiagonalSymbol S.operatorSymbol (c : S.Cover))
      (fun c => S.domainCharts.offDiagonalZero (fun i : Fin 4 => FormCoeff.stdBasis 4 i)
        S.operatorSymbol A.operatorZero (c : S.Cover)) := by
  refine S.domainCharts.isDirac_offDiagonalOperator S.codomainCharts μ rfl rfl
    (A.isSystem_operator hD)
    (g := fun c i j y => ∑ k, positiveFrameInChart g o (Cover.base c) y (FormCoeff.stdBasis 4 k) i *
      positiveFrameInChart g o (Cover.base c) y (FormCoeff.stdBasis 4 k) j)
    (fun c i j => ContDiffOn.sum fun k _ => ?_)
    (fun c i j y hy p q => inner_operatorSymbol c hy i j p q) fun c y hy ξ hξ => ?_
  · have h := ((contDiffOn_positiveFrameInChart (g := g) (o := o) (Cover.base c)).clm_apply
      (contDiffOn_const (c := FormCoeff.stdBasis 4 k))).mono (Refined.extChartAt_target_subset c)
    exact (contDiffOn_euclidean.1 h i).mul (contDiffOn_euclidean.1 h j)
  · set Λ := positiveFrameInChart g o (Cover.base c) y
    have e : ∑ i, ∑ j, (∑ k, Λ (FormCoeff.stdBasis 4 k) i * Λ (FormCoeff.stdBasis 4 k) j) *
        (ξ i * ξ j) = ∑ k, (∑ i, Λ (FormCoeff.stdBasis 4 k) i * ξ i) ^ 2 := by
      simp only [Fin.sum_univ_four]
      ring
    rw [e]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) fun h0 => hξ ?_
    have hk : ∀ k, ∑ i, Λ (FormCoeff.stdBasis 4 k) i * ξ i = 0 := fun k => pow_eq_zero_iff
      two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h0.symm k
        (Finset.mem_univ k))
    obtain ⟨e', he'⟩ := isInvertible_positiveFrameInChart (g := g) (o := o)
      (Refined.extChartAt_target_subset c hy)
    have hzero : ∀ u, ∑ i, Λ u i * ξ i = 0 := fun u => by
      conv_lhs => rw [← (FormCoeff.stdBasis 4).sum_repr u]
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hk, mul_zero, Finset.sum_const_zero]
    have h := hzero (e'.symm (WithLp.toLp 2 ξ))
    rw [show Λ (e'.symm (WithLp.toLp 2 ξ)) = WithLp.toLp 2 ξ by
      show positiveFrameInChart g o (Refined.toBase c) y _ = _
      rw [← he']; exact e'.apply_symm_apply _] at h
    exact funext fun i => mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (ξ i)).1 h i
        (Finset.mem_univ i))

end DeterminantConnection

end SpincStructureFour

end Manifold

end
