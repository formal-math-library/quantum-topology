/-
The diagonal part of a polar family is a smooth closed form.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Contraction
import Canon.Lemmas.Gauge.AxelrodSinger.Family.FamilyKernel
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.AngularPullback
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourSmooth

/-!
# The diagonal part of a polar family

On the blown-up diagonal a component of a polar family is its diagonal part less a multiple of the
angular form of the data.  The component is closed up to that face and the angular form is closed,
so the diagonal part, read in a parallel section, is a smooth closed two-form of the parameter and
the place.

## Main results

* `StatementNotions.AxelrodSinger.isSmoothFormOn_familyDiagComponent`: it is smooth and closed.
-/

open Set Filter Manifold Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel)

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of the parameter and the points. -/
private abbrev J₁ : ModelWithCorners ℝ (ℝ × E₃) (ModelProd ℝ E₃) := 𝓘(ℝ, ℝ).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E} {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {U : Set M} {s : M → P.E} [T2Space M]

/-- The extension of a component to polar coordinates is closed up to the face. -/
theorem extDeriv_eq_zero_of_family (h : IsPolarFamily Θ B τ α Ω ρ) (hs : IsParallelSection Θ U s)
    (ξ ζ : E) (x₀ : M) {F : ℝ × PolarSpace → (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ chartPairDomain x₀ U))
    (hFp : ∀ q : ℝ × PolarSpace, q.2 ∈ chartPairDomain x₀ U → 0 < q.2.2.1 →
      F q = Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel
        (fun w => (w.1, chartPair x₀ w.2)) (familyComponent Ω s ξ ζ) q)
    {q : ℝ × PolarSpace} (hq : q.2 ∈ chartPairDomain x₀ U) (h0 : q.2.2.1 = 0) :
    _root_.extDeriv F q = 0 := by
  set dom : Set (ℝ × PolarSpace) := univ ×ˢ chartPairDomain x₀ U
  have hdom : IsOpen dom := isOpen_univ.prod (isOpen_chartPairDomain x₀ hs.1)
  have hopen := isOpen_parameterDistinctPairs (M := M) hs.1
  have hpos : ∀ y ∈ dom, 0 < familyDepth y → _root_.extDeriv F y = 0 := fun y hy hy0 => by
    have hmem : (y.1, chartPair x₀ y.2) ∈
        {z : ℝ × (M × M) | z.2.1 ∈ U ∧ z.2.2 ∈ U ∧ z.2.1 ≠ z.2.2} :=
      ⟨hy.2.2.2.1, hy.2.2.2.2.1, chartPair_ne hy.2 hy0.ne'⟩
    have hnear : ∀ᶠ w in 𝓝 y, w ∈ dom ∧ 0 < familyDepth w :=
      (hdom.eventually_mem hy).and (familyDepth.continuous.continuousAt.eventually_const_lt hy0)
    have h1 := extDeriv_pullback_apply (I := 𝓘(ℝ, ℝ × PolarSpace)) (x := y)
      (f := familyChartPair x₀) (η := familyComponent Ω s ξ ζ)
      (hnear.mono fun w hw => contMDiffAt_familyChartPair hw.1.2.1 hw.1.2.2.1)
      ((((h.contDiffOn_familyComponent hs ξ ζ _).contDiffAt
        (chart_mem_nhds hopen hmem)).differentiableAt (by simp)).differentiableWithinAt)
    rw [pullback_apply_congr (f := familyChartPair x₀) (x := y) (η' := 0)
      (h.familyComponent_closed hs ξ ζ hmem), Manifold.pullback_zero] at h1
    refine Eq.trans ?_ ((congrFun (extDeriv_self (E := ℝ × PolarSpace) (fun y =>
      (show (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace)
        familyModel (familyChartPair x₀) (familyComponent Ω s ξ ζ) y))) y).symm.trans h1)
    exact Filter.EventuallyEq.extDeriv_eq (hnear.mono fun w hw => hFp w hw.1.2 hw.2)
  have hc : ContDiffOn ℝ ∞ (_root_.extDeriv F) dom :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 2) ℝ (ℝ × PolarSpace) ℝ).contDiff
      |>.comp_contDiffOn (hF.fderiv_of_isOpen hdom (by simp))
  exact eq_of_eventually_pos hdom (ℓ := familyDepth) (e := (0, 0, 1, 0)) one_pos
    ⟨mem_univ _, hq⟩ h0 (hc.continuousOn.continuousAt (hdom.mem_nhds ⟨mem_univ _, hq⟩))
    continuousAt_const hpos

/-- **The diagonal part of a polar family**, read in a parallel section, is smooth and closed. -/
theorem isSmoothFormOn_familyDiagComponent (h : IsPolarFamily Θ B τ α Ω ρ)
    (hd : IsFamilyData o τ α) (hs : IsParallelSection Θ U s) (ξ ζ : E) :
    Manifold.IsSmoothFormOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (univ ×ˢ U) (familyDiagComponent ρ s ξ ζ) ∧
      ∀ y ∈ (univ : Set ℝ) ×ˢ U,
        Manifold.extDeriv (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyDiagComponent ρ s ξ ζ) y = 0 := by
  have key : ∀ y₀ ∈ (univ : Set ℝ) ×ˢ U, ∃ O, IsOpen O ∧ y₀ ∈ O ∧
      Manifold.IsSmoothFormOn J₁ O (familyDiagComponent ρ s ξ ζ) ∧
      ∀ y ∈ O, Manifold.extDeriv J₁ (familyDiagComponent ρ s ξ ζ) y = 0 := by
    rintro ⟨t₀, x₀⟩ ⟨-, hx₀⟩
    obtain ⟨F, hF, hFp, hFf⟩ := h.boundary x₀ U s hs ξ ζ
    set φ := extChartAt (𝓡 3) x₀
    set u₀ : E₃ := EuclideanSpace.single 0 1
    set j : ℝ × M → ℝ × PolarSpace := fun y => (y.1, φ y.2, 0, u₀)
    set O : Set (ℝ × M) := univ ×ˢ (φ.source ∩ U)
    have hO : IsOpen O := isOpen_univ.prod ((isOpen_extChartAt_source x₀).inter hs.1)
    set dom : Set (ℝ × PolarSpace) := univ ×ˢ chartPairDomain x₀ U
    have hdom : IsOpen dom := isOpen_univ.prod (isOpen_chartPairDomain x₀ hs.1)
    have hj : ∀ y ∈ O, ContMDiffAt J₁ 𝓘(ℝ, ℝ × PolarSpace) ∞ j y := fun y hy =>
      ((contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt.comp_contMDiffAt
        (g := fun z : ℝ × E₃ => ((z.1, z.2, 0, u₀) : ℝ × PolarSpace))
        (contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt'
          (by rw [← extChartAt_source (𝓡 3)]; exact hy.2.1)).comp y contMDiffAt_snd)))
    have hjd : ∀ y ∈ O, j y ∈ dom := fun y hy => by
      have hz : φ y.2 + (0 : ℝ) • u₀ = φ y.2 := by rw [zero_smul, add_zero]
      have hU : φ.symm (φ y.2) ∈ U := by rw [φ.left_inv hy.2.1]; exact hy.2.2
      refine ⟨mem_univ _, φ.map_source hy.2.1, ?_, hU, ?_, by simp [j, u₀]⟩
      · show φ y.2 + (0 : ℝ) • u₀ ∈ φ.target
        rw [hz]
        exact φ.map_source hy.2.1
      · show φ.symm (φ y.2 + (0 : ℝ) • u₀) ∈ U
        rwa [hz]
    -- the extension with the angular form taken away
    set A := angularForm (fun q : ℝ × PolarSpace => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
      (familyConnection α x₀)
    have hdir : ∀ q ∈ dom, ContDiffAt ℝ ∞
        (fun q : ℝ × PolarSpace => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2)) q := fun q hq =>
      (hd.contDiffAt_framedDirection x₀ (w := (q.1, q.2.1, q.2.2.2)) hq.2.1).comp q
        (f := fun v : ℝ × PolarSpace => (v.1, v.2.1, v.2.2.2))
        (contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
          ((contDiffAt_snd.comp _ contDiffAt_snd).comp _ contDiffAt_snd)))
    have hne : ∀ q ∈ dom, framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2) ≠ 0 := fun q hq =>
      framedDirection_ne_zero _ x₀ hq.2.1 hq.2.2.2.2.2
    have hA : ∀ q ∈ dom, ContDiffAt ℝ ∞ A q := fun q hq =>
      contDiffAt_angularForm (hdir q hq) (hd.contDiffAt_familyConnection x₀ hq.2.1) (hne q hq)
    have hFat : ∀ q ∈ dom, ContDiffAt ℝ ∞ F q := fun q hq => hF.contDiffAt (hdom.mem_nhds hq)
    set Φ := F + B ξ ζ • A
    have hΦ : ContDiffOn ℝ ∞ Φ dom := fun q hq =>
      ((hFat q hq).add ((hA q hq).const_smul (B ξ ζ))).contDiffWithinAt
    have hΦd : ∀ q ∈ dom, q.2.2.1 = 0 → _root_.extDeriv Φ q = 0 := fun q hq h0 => by
      rw [extDeriv_add ((hFat q hq).differentiableAt (by simp))
        (((hA q hq).differentiableAt (by simp)).const_smul _), _root_.extDeriv_smul,
        extDeriv_eq_zero_of_family h hs ξ ζ x₀ hF hFp hq.2 h0,
        extDeriv_angularForm (hdir q hq) (hd.contDiffAt_familyConnection x₀ hq.2.1) (hne q hq),
        smul_zero, add_zero]
    have hΦs := isSmoothFormOn_of_contDiffOn hdom hΦ
    have heq : ∀ y ∈ O, familyDiagComponent ρ s ξ ζ y =
        Manifold.pullback J₁ 𝓘(ℝ, ℝ × PolarSpace) j Φ y := fun y hy => by
      have hjy := ((hj y hy).mdifferentiableAt (by simp)).hasMFDerivAt
      set L : ℝ × E₃ →L[ℝ] ℝ × PolarSpace := mfderiv J₁ 𝓘(ℝ, ℝ × PolarSpace) j y
      have hdepth : ∀ v, (L v).2.2.1 = 0 := fun v => by
        have h1 := (familyDepth.hasFDerivAt.hasMFDerivAt.comp y hjy).mfderiv
        exact (congrArg (fun T : ℝ × E₃ →L[ℝ] ℝ => T v)
          (h1.symm.trans (mfderiv_const (c := (0 : ℝ)))))
      have hplace : ∀ v, placeDifferential x₀ (j y) (L v) = v := fun v => by
        have h1 := ((hasMFDerivAt_familyPlace (hjd y hy).2.1).comp y hjy).mfderiv
        have h2 : (familyPlace x₀ ∘ j) =ᶠ[𝓝 y] id := eventually_of_mem (hO.mem_nhds hy)
          fun w hw => Prod.ext rfl (φ.left_inv hw.2.1)
        exact (congrArg (fun T : ℝ × E₃ →L[ℝ] ℝ × E₃ => T v)
          (h1.symm.trans (h2.mfderiv_eq.trans mfderiv_id)))
      refine ContinuousAlternatingMap.ext ?_
      show ∀ v : Fin 2 → ℝ × E₃, _
      intro v
      have hv : (fun i => L (v i)) = ![L (v 0), L (v 1)] := funext fun i => by fin_cases i <;> rfl
      have hv' : ![v 0, v 1] = v := funext fun i => by fin_cases i <;> rfl
      have h1 := hFf (j y) (hjd y hy).2 rfl _ _ (hdepth (v 0)) (hdepth (v 1))
      rw [hplace, hplace, show (chartPair x₀ (j y).2).1 = y.2 from φ.left_inv hy.2.1, hv'] at h1
      refine Eq.trans ?_ (pullback_apply _ _ _ _).symm
      show ρ (y.1, s y.2) v ξ ζ = F (j y) (fun i => L (v i)) + B ξ ζ * A (j y) fun i => L (v i)
      rw [hv, h1]
      exact (sub_add_cancel _ _).symm
    refine ⟨O, hO, ⟨mem_univ _, mem_extChartAt_source x₀, hx₀⟩,
      (hΦs.pullback hO hj hjd).congr hO heq, fun y hy => ?_⟩
    rw [extDeriv_congr_of_eqOn hO heq hy, hΦs.extDeriv_pullback hO hj hjd hy]
    refine (pullback_apply_congr (η' := 0) ?_).trans ?_
    · exact (congrFun (extDeriv_self Φ) (j y)).trans (hΦd _ (hjd y hy) rfl)
    · rw [Manifold.pullback_zero]
      rfl
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨O, -, hyO, hs, hd⟩ := key y hy
  · exact hs y hyO
  · exact hd y hyO

end StatementNotions.AxelrodSinger

end
