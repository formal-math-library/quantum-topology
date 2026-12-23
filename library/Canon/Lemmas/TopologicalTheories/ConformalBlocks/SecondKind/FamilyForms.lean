/-
Smooth families of one-forms: combinations, differentials and pullbacks.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyPeriods

/-!
# Smooth families of one-forms

Combinations with smooth real coefficients and differentials of smooth families of functions are
smooth families of one-forms, and a smooth family pulled back along a smooth family of curves in the
plane gives a smooth function of parameter and variable.

## Main results

* `FarTopology.ConformalBlocks.IsSmoothFormFamilyOn.add`, `.sum_smul`: combinations.
* `FarTopology.ConformalBlocks.isSmoothFormFamilyOn_differential`: differentials.
* `FarTopology.ConformalBlocks.IsSmoothFormFamilyOn.contDiffAt_pullback`: pullbacks.
-/

open Set Filter BordismB StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Set (P × X)}
  {Ω Ω' : P → CovectorField X}

/-- A sum of smooth families is smooth. -/
theorem IsSmoothFormFamilyOn.add (hΩ : IsSmoothFormFamilyOn Ω O)
    (hΩ' : IsSmoothFormFamilyOn Ω' O) : IsSmoothFormFamilyOn (fun p => Ω p + Ω' p) O := fun x =>
  ((hΩ x).add (hΩ' x)).congr fun _ _ => ContinuousLinearMap.ext fun _ => rfl

/-- A combination with smooth real coefficients of smooth families is smooth. -/
theorem IsSmoothFormFamilyOn.sum_smul {ι : Type*} [Fintype ι] {θ : ι → P → CovectorField X}
    (hθ : ∀ j, IsSmoothFormFamilyOn (θ j) O) {r : ι → P → ℝ} {V : Set P}
    (hr : ∀ j, ContDiffOn ℝ ∞ (r j) V) (hV : ∀ q ∈ O, q.1 ∈ V) :
    IsSmoothFormFamilyOn (fun p => ∑ j, r j p • θ j p) O := by
  intro x
  have hr' : ∀ j, ContDiffOn ℝ ∞ (fun q : P × EuclideanSpace ℝ (Fin 2) => r j q.1)
      {q | q.2 ∈ (extChartAt (𝓡 2) x).target ∧ (q.1, (extChartAt (𝓡 2) x).symm q.2) ∈ O} :=
    fun j => (hr j).comp contDiffOn_fst fun q hq => hV _ hq.2
  refine (ContDiffOn.sum (s := Finset.univ) fun j _ => (hr' j).smul (hθ j x)).congr fun q _ => ?_
  beta_reduce
  rw [Finset.sum_apply]
  exact (map_sum (AddMonoidHom.mk'
    (fun A : TangentSpace (𝓡 2) ((extChartAt (𝓡 2) x).symm q.2) →L[ℝ] ℂ => A.comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (extChartAt (𝓡 2) x).symm q.2))
    fun A A' => ContinuousLinearMap.ext fun v => rfl) _ _).trans
      (Finset.sum_congr rfl fun j _ => ContinuousLinearMap.ext fun v => rfl)

/-- **Differentials of smooth families of functions are smooth.** -/
theorem isSmoothFormFamilyOn_differential [IsManifold (𝓡 2) ∞ X] {G : P → X → ℂ} (hO : IsOpen O)
    (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × X => G q.1 q.2) O) :
    IsSmoothFormFamilyOn (fun p y => coordinateDifferential (G p) y) O := by
  intro x
  set φ := extChartAt (𝓡 2) x
  set W : Set (P × EuclideanSpace ℝ (Fin 2)) := {q | q.2 ∈ φ.target ∧ (q.1, φ.symm q.2) ∈ O}
  set j : P × EuclideanSpace ℝ (Fin 2) → P × X := fun q => (q.1, φ.symm q.2)
  have hj : ContMDiffOn 𝓘(ℝ, P × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, P).prod (𝓡 2)) ∞ j
      (univ ×ˢ φ.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm x).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
  have hW : W = (univ ×ˢ φ.target) ∩ j ⁻¹' O := Set.ext fun q =>
    ⟨fun h => ⟨⟨trivial, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  have hWo : IsOpen W := hW ▸ hj.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod (isOpen_extChartAt_target x)) hO
  have hT : ContDiffOn ℝ ∞ (fun q : P × EuclideanSpace ℝ (Fin 2) => G q.1 (φ.symm q.2)) W :=
    contMDiffOn_iff_contDiffOn.1
      (hG.comp (hj.mono (hW ▸ inter_subset_left)) fun q hq => hq.2)
  refine ((hT.fderiv_of_isOpen hWo (m := ∞) le_rfl).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ P (EuclideanSpace ℝ (Fin 2))))).congr
      fun q hq => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨hq1, hq2⟩ := hq
  have hd : DifferentiableAt ℝ (fun q : P × EuclideanSpace ℝ (Fin 2) => G q.1 (φ.symm q.2)) q :=
    (hT.contDiffAt (hWo.mem_nhds ⟨hq1, hq2⟩)).differentiableAt (by simp)
  have hs : HasFDerivAt (fun w => G q.1 (φ.symm w))
      ((fderiv ℝ (fun q : P × EuclideanSpace ℝ (Fin 2) => G q.1 (φ.symm q.2)) q).comp
        (ContinuousLinearMap.inr ℝ P (EuclideanSpace ℝ (Fin 2)))) q.2 :=
    (hd.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2) :)
  have hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (G q.1) (φ.symm q.2) :=
    (((hG.contMDiffAt (hO.mem_nhds hq2)).comp (φ.symm q.2)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp) :)
  have hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm q.2 :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hq1)).mdifferentiableAt (by simp)
  refine (mfderiv_comp_apply q.2 hg hφ v).symm.trans ?_
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => A v) hs.fderiv

/-- **Pullbacks along smooth families of plane curves are smooth**: the value on the derivative in
the variable. -/
theorem IsSmoothFormFamilyOn.contDiffAt_pullback [IsManifold (𝓡 2) ∞ X]
    (hΩ : IsSmoothFormFamilyOn Ω O) (hO : IsOpen O) {g : P → ℂ → X} {p : P} {s : ℂ}
    (hgO : (p, g p s) ∈ O)
    (hg : ContMDiffAt 𝓘(ℝ, P × ℂ) (𝓡 2) ∞ (fun b : P × ℂ => g b.1 b.2) (p, s)) :
    ContDiffAt ℝ ∞
      (fun b : P × ℂ => Ω b.1 (g b.1 b.2) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (g b.1) b.2 (1 : ℂ))) (p, s) := by
  set x := g p s
  set φ := extChartAt (𝓡 2) x
  set T : P × ℂ → EuclideanSpace ℝ (Fin 2) := fun b => φ (g b.1 b.2)
  have hT : ContDiffAt ℝ ∞ T (p, s) := contMDiffAt_iff_contDiffAt.1
    (((contMDiffOn_extChartAt (I := 𝓡 2) (x := x) (n := ∞)).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin 2)) x).open_source.mem_nhds
        (mem_chart_source _ x))).comp (p, s) hg)
  have hin : ∀ᶠ b in 𝓝 (p, s), g b.1 b.2 ∈ φ.source ∧ (b.1, g b.1 b.2) ∈ O ∧
      DifferentiableAt ℝ T b := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓡 2) x).mem_nhds (mem_extChartAt_source x)),
      (continuousAt_fst.prodMk hg.continuousAt).preimage_mem_nhds (hO.mem_nhds hgO),
      ((hT.of_le (m := 1) (by simp)).eventually (by simp))] with b h1 h2 h3
    exact ⟨h1, h2, h3.differentiableAt one_ne_zero⟩
  have hmem : {q : P × EuclideanSpace ℝ (Fin 2) | q.2 ∈ φ.target ∧ (q.1, φ.symm q.2) ∈ O} ∈
      𝓝 (p, φ x) := by
    refine inter_mem (continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))) ?_
    refine ContinuousAt.preimage_mem_nhds (f := fun q : P × EuclideanSpace ℝ (Fin 2) =>
      (q.1, φ.symm q.2)) (continuousAt_fst.prodMk ((continuousAt_extChartAt_symm x).comp_of_eq
        continuousAt_snd rfl)) ?_
    rw [φ.left_inv (mem_extChartAt_source x)]
    exact hO.mem_nhds hgO
  refine ((((hΩ x).contDiffAt hmem).comp (p, s) (contDiffAt_fst.prodMk hT)).clm_apply
    ((hT.fderiv_right (m := ∞) le_rfl).clm_apply
      (contDiffAt_const (c := ((0 : P), (1 : ℂ)))))).congr_of_eventuallyEq ?_
  filter_upwards [hin.eventually_nhds] with b hb
  obtain ⟨hbφ, -, hbd⟩ := hb.self_of_nhds
  have hs : HasFDerivAt (fun w => T (b.1, w))
      ((fderiv ℝ T b).comp (ContinuousLinearMap.inr ℝ P ℂ)) b.2 :=
    (hbd.hasFDerivAt.comp b.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) b.1 b.2) :)
  have hev : g b.1 =ᶠ[𝓝 b.2] φ.symm ∘ fun w => T (b.1, w) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      (show ∀ᶠ c in 𝓝 (b.1, b.2), g c.1 c.2 ∈ φ.source from hb.mono fun c h => h.1)] with w hw
    exact (φ.left_inv hw).symm
  have hφd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm (T b) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (φ.map_source hbφ))).mdifferentiableAt (by simp)
  have e : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (g b.1) b.2 (1 : ℂ) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm (T b) (fderiv ℝ T b (0, 1)) := by
    rw [hev.mfderiv_eq]
    refine (mfderiv_comp_apply b.2 hφd hs.differentiableAt.mdifferentiableAt (1 : ℂ)).trans ?_
    rw [mfderiv_eq_fderiv, hs.fderiv]
    rfl
  have h0 : φ.symm (T b) = g b.1 b.2 := φ.left_inv hbφ
  show Ω b.1 (g b.1 b.2) _ = Ω b.1 (φ.symm (T b)) _
  rw [e, h0]
  rfl

end FarTopology.ConformalBlocks

end
