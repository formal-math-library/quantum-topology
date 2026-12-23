/-
Windows round the boundary points of a solution with a Nahm pole.
-/
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pole
import Canon.Lemmas.StatementNotions.NahmPole.KernelRegularity.ChartChange
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.GaugeChange
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Window

/-!
# Windows round the boundary points

The boundary condition gives at each boundary point a product chart, a gauge and a coframe of the
boundary.  Extended by `dy` the coframe is defined over the tangential coordinates of the chart,
so on an open set of coordinates round the point, and in this gauge the components of a solution
form a window there.

## Main results

* `KapustinWitten.StatementNotions.isPoleWindow_of_isGaugedCoframe`: windows from a chart.
* `KapustinWitten.IsPoleChart.exists_isPoleWindow`: windows at a point with the boundary condition.
* `KapustinWitten.StatementNotions.exists_isPoleWindow`: the windows.
-/

open Set Filter Topology
open scoped Manifold ContDiff Bundle Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten.StatementNotions

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → Matrix n n ℂ} {F : Fields P}

/-- **Windows from a chart.**  In a chart, a gauge smooth up to the boundary and a coframe of the
product form a solution has a window where it has the bounds of the pole. -/
theorem isPoleWindow_of_isGaugedCoframe (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (hsol : IsSolution g o F) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : IsOrientedChart o φ) {i : P.ι} (hi : φ.source ⊆ P.baseSet i)
    {u v : Coord → Matrix n n ℂ} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hframe : IsGaugedCoframe g φ G e u v) {Ω : Set Coord} (hΩ : IsOpen Ω)
    (hΩd : Ω ∩ closedUpperPart ⊆ domain φ) (he : ∀ a μ, ContDiffOn ℝ ∞ (fun z => e z a μ) Ω)
    (hdet : ∀ z ∈ Ω, 0 < (e z).det)
    (hprod : ∀ z ∈ Ω, e z 3 3 = 1 ∧ ∀ a : Fin 3, e z a.castSucc 3 = 0 ∧ e z 3 a.castSucc = 0)
    (htan : ∀ z ∈ Ω, ∀ z' ∈ Ω, Fin.init z = Fin.init z' → e z = e z') {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ∀ μ,
      ‖v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1)‖ ≤
          C * z 3 ^ (ε - 1) ∧
        ‖v z * F.higgsIn φ i z μ * u z - poleForm t e z μ‖ ≤ C * z 3 ^ (ε - 1)) :
    IsPoleWindow G t ε Ω e
      (fun z μ => v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
      (fun z μ => v z * F.higgsIn φ i z μ * u z) := by
  have hΩp : Ω ∩ upperPart ⊆ domain φ ∩ {z | 0 < z 3} :=
    fun z hz => ⟨hΩd ⟨hz.1, show 0 ≤ z 3 from le_of_lt hz.2⟩, hz.2⟩
  have hPo : IsOpen (domain φ ∩ {z | 0 < z 3}) := isOpen_domain_inter_pos φ
  have hu' : ContDiffOn ℝ ∞ u (domain φ ∩ {z | 0 < z 3}) :=
    hframe.contDiffOn_gauge.1.mono inter_subset_left
  have hv' : ContDiffOn ℝ ∞ v (domain φ ∩ {z | 0 < z 3}) :=
    hframe.contDiffOn_gauge.2.mono inter_subset_left
  have huv := hframe.gauge
  have hF : ∀ μ, ContDiffOn ℝ ∞ (fun z => F.connectionIn φ i z μ) (domain φ ∩ {z | 0 < z 3}) ∧
      ContDiffOn ℝ ∞ (fun z => F.higgsIn φ i z μ) (domain φ ∩ {z | 0 < z 3}) := fun μ =>
    ⟨fun z hz => (contDiffAt_connectionIn_higgsIn F hφ.1 hi hz.1 hz.2 μ).1.contDiffWithinAt,
      fun z hz => (contDiffAt_connectionIn_higgsIn F hφ.1 hi hz.1 hz.2 μ).2.contDiffWithinAt⟩
  refine
    { exponent := hε
      isOpen := hΩ
      coframe := he
      det_pos := hdet
      product := hprod
      tangential := htan
      connection := fun μ => ?_
      higgs := fun μ => ((hv'.mul (hF μ).2).mul hu').mono hΩp
      mem := fun z hz μ => ?_
      equations := fun z hz => ?_
      bound := hbound }
  · exact (((hv'.mul (hF μ).1).mul hu').add
      (hv'.mul ((hu'.fderiv_of_isOpen hPo le_rfl).clm_apply contDiffOn_const))).mono hΩp
  · obtain ⟨hzd, hz3⟩ := hΩp hz
    obtain ⟨huG, hvG, huv', hvu⟩ := huv z hzd
    obtain ⟨hA, hΦ⟩ := connectionIn_higgsIn_mem F φ i z μ
    have hc : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        v z * X * u z ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX =>
      Gauge.units_conj_mem_span_lieAlgebra ⟨v z, u z, hvu, huv'⟩ hvG huG hX
    exact ⟨add_mem (hc _ hA) (mul_fderiv_mem_span_lieAlgebra hG hPo
      (fun w hw => (huv w hw.1).1) ⟨hzd, hz3⟩
      ((hu'.contDiffAt (hPo.mem_nhds ⟨hzd, hz3⟩)).differentiableAt (by simp)) hvG hvu _),
      hc _ hΦ⟩
  · have hzP := hΩp hz
    have hg : ∀ w ∈ domain φ, (e w)ᵀ * e w = gram g φ w := hframe.transpose_mul_self
    have hdiv : divCoeff (fun w => (e w)ᵀ * e w) Ω z = divCoeff (gram g φ) (domain φ) z := by
      have hev : ∀ᶠ w in 𝓝 z, (e w)ᵀ * e w = gram g φ w :=
        mem_of_superset (hPo.mem_nhds hzP) fun w hw => hg w hw.1
      funext ν
      simp only [divCoeff, hg z hzP.1]
      refine congrArg _ (Finset.sum_congr rfl fun μ _ => ?_)
      rw [fderivWithin_of_mem_nhds (hΩ.mem_nhds hz.1),
        fderivWithin_of_mem_nhds (mem_of_superset (hPo.mem_nhds hzP) inter_subset_left),
        EventuallyEq.fderiv_eq (f₁ := fun w => Real.sqrt ((e w)ᵀ * e w).det *
            ((e w)ᵀ * e w)⁻¹ μ ν) (f := fun w => Real.sqrt (gram g φ w).det *
            (gram g φ w)⁻¹ μ ν) (hev.mono fun w hw => by simp only [hw])]
    rw [hg z hzP.1, hdiv]
    exact jetEquations_gauge hPo hu' hv' (fun w hw => (huv w hw.1).2.2.1)
      (fun w hw => (huv w hw.1).2.2.2) (fun μ => (hF μ).1) (fun μ => (hF μ).2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hzP
      (hsol φ hφ i z hzP.1 hzP.2 (hi (param_mem_source hzP.1)))

/-- **Windows from the data of the boundary condition.**  In a chart with these data each point has
an open set of coordinates round it, whose part in `y ≥ 0` lies in the chart, and on which the
components of a solution form a window, in a gauge and an orthonormal coframe smooth up to the
boundary. -/
theorem _root_.KapustinWitten.IsPoleChart.exists_isPoleWindow
    (hG : Gauge.IsCompactSimpleUnitaryGroup G) (hsol : IsSolution g o F) {ε : ℝ} (hε : 0 < ε)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι}
    (hP : IsPoleChart g o t F ε φ i) {x : W} (hxφ : x ∈ φ.source) :
    ∃ (u v : Coord → Matrix n n ℂ) (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (Ω : Set Coord),
      IsGaugedCoframe g φ G e u v ∧ coords φ x ∈ Ω ∧ Ω ∩ closedUpperPart ⊆ domain φ ∧
      IsPoleWindow G t ε Ω e
        (fun z μ => v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
        (fun z μ => v z * F.higgsIn φ i z μ * u z) := by
  obtain ⟨u, v, e₃, C, ⟨hφ, hprod, hi⟩, ⟨hu, hv, huv⟩, ⟨he₃, hge⟩, hbound⟩ := hP
  set e : Coord → Matrix (Fin 4) (Fin 4) ℝ := fun z => extendFrame (e₃ (Fin.init z)) with he
  set O : Set Coord := Fin.init ⁻¹' (Fin.init '' domain φ) with hOdef
  have hdet : ∀ z ∈ O, 0 < (e₃ (Fin.init z)).det := by
    rintro z ⟨z', hz', hzz'⟩
    rw [← hzz']
    exact (hge z' hz').1
  have hinit : ContDiff ℝ ∞ (Fin.init : Coord → Fin 3 → ℝ) :=
    contDiff_pi.2 fun b => contDiff_apply ℝ ℝ b.castSucc
  have hOo : IsOpen O := (isOpen_image_init_domain φ).preimage hinit.continuous
  have h3 : (Fin.last 3 : Fin 4) = 3 := rfl
  have heO : ∀ a b, ContDiffOn ℝ ∞ (fun z => e z a b) O := by
    intro a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    case last.last => simpa [he, h3, (extendFrame_apply _ 0 0).2.2.2] using contDiffOn_const
    case last.cast b =>
      simpa [he, h3, fun M => (extendFrame_apply M 0 b).2.2.1] using contDiffOn_const
    case cast.last a =>
      simpa [he, h3, fun M => (extendFrame_apply M a 0).2.1] using contDiffOn_const
    case cast.cast a b =>
      simp only [he, fun M => (extendFrame_apply M a b).1]
      exact (he₃ a b).comp hinit.contDiffOn fun z hz => hz
  have hdO : domain φ ⊆ O := fun z hz => mem_image_of_mem _ hz
  have hframe : IsGaugedCoframe g φ G e u v := by
    refine ⟨fun a b => (heO a b).mono hdO, ⟨hu, hv⟩, fun z hz => ?_, fun z hz => ?_, huv⟩
    · rw [he, det_extendFrame]; exact (hge z hz).1
    · obtain ⟨h33, hz3⟩ := hprod.2.1 z hz
      have hsymm : ∀ a b, gram g φ z a b = gram g φ z b a := fun a b => by simp [gram, g.symm]
      rw [he, extendFrame_transpose, extendFrame_mul, (hge z hz).2]
      ext a b
      induction a using Fin.lastCases <;> induction b using Fin.lastCases
      case last.last => rw [h3, h33, (extendFrame_apply _ 0 0).2.2.2]
      case last.cast b => rw [h3, hsymm, hz3, (extendFrame_apply _ 0 b).2.2.1]
      case cast.last a => rw [h3, hz3, (extendFrame_apply _ a 0).2.1]
      case cast.cast a b => rw [(extendFrame_apply _ a b).1]; rfl
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have htr : openExtension (domain φ) ∩ closedUpperPart = domain φ :=
    openExtension_inter_closedUpperPart ⟨U, hU, hUe⟩
  set Ω := openExtension (domain φ) ∩ O with hΩ
  have hΩd : Ω ∩ closedUpperPart ⊆ domain φ := fun z hz => htr ▸ ⟨hz.1.1, hz.2⟩
  have hmem0 : coords φ x ∈ domain φ := coords_mem_domain hxφ
  refine ⟨u, v, e, Ω, hframe, ⟨(htr.ge hmem0).1, hdO hmem0⟩, hΩd,
    isPoleWindow_of_isGaugedCoframe hG hsol hφ hi hframe ((isOpen_openExtension _).inter hOo) hΩd
      (fun a μ => (heO a μ).mono inter_subset_right) (fun z hz => ?_) (fun z _ =>
        ⟨(extendFrame_apply _ 0 0).2.2.2, fun a =>
          ⟨(extendFrame_apply _ a 0).2.1, (extendFrame_apply _ 0 a).2.2.1⟩⟩)
      (fun z _ z' _ h => by simp only [he, h]) hε fun K _ hKΩ => ⟨C, fun z hz μ => ?_⟩⟩
  · rw [he, det_extendFrame]; exact hdet z hz.2
  · have hzd : z ∈ domain φ := hΩd ⟨hKΩ hz.1, show 0 ≤ z 3 from le_of_lt hz.2⟩
    have hT : poleForm t e z μ =
        (z 3)⁻¹ • (Fin.snoc (fun b => ∑ a, e₃ (Fin.init z) a b • t a) 0 :
          Fin 4 → Matrix n n ℂ) μ := by
      simp only [poleForm, he]
      refine congrArg _ ?_
      induction μ using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, h3]
        exact Finset.sum_eq_zero fun a _ => by rw [(extendFrame_apply _ a 0).2.1, zero_smul]
      | cast b =>
        rw [Fin.snoc_castSucc]
        exact Finset.sum_congr rfl fun a _ => by rw [(extendFrame_apply _ a b).1]
    rw [hT]
    exact hbound z hzd hz.2 μ

/-- **Windows round the boundary points.**  At a solution with a Nahm pole each boundary point has
an oriented chart in a member of the cover, a gauge and an orthonormal coframe smooth up to the
boundary, and an open set of coordinates round it, whose part in `y ≥ 0` lies in the chart, on
which the components in this gauge form a window; one exponent serves all points. -/
theorem exists_isPoleWindow (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (hsol : IsSolution g o F) (hpole : IsNahmPole g o t F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (𝓡∂ 4).boundary W,
      ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
        (u v : Coord → Matrix n n ℂ) (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (Ω : Set Coord),
        x ∈ φ.source ∧ IsOrientedChart o φ ∧ φ.source ⊆ P.baseSet i ∧
        IsGaugedCoframe g φ G e u v ∧ coords φ x ∈ Ω ∧ Ω ∩ closedUpperPart ⊆ domain φ ∧
        IsPoleWindow G t ε Ω e
          (fun z μ => v z * F.connectionIn φ i z μ * u z +
            v z * fderiv ℝ u z (Pi.single μ 1))
          (fun z μ => v z * F.higgsIn φ i z μ * u z) := by
  obtain ⟨ε, hε, hcharts⟩ := hpole.exists_isPoleChart
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨φ, i, hxφ, hP⟩ := hcharts x hx
  obtain ⟨u, v, e, Ω, h⟩ := hP.exists_isPoleWindow hG hsol hε hxφ
  exact ⟨φ, i, u, v, e, Ω, hxφ, hP.isOrientedChart, hP.source_subset, h⟩

end KapustinWitten.StatementNotions

end
