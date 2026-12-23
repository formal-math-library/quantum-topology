/-
Contractions near convex sets of charts and what they do to closed forms.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.LocalCohomology.Forms
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Contractions near convex sets of charts

Near a compact set which a chart carries onto a convex one, the identity of a manifold without
boundary is smoothly homotopic to a constant through maps of the whole manifold into a given
neighbourhood.  Pulled back along the two ends of a smooth homotopy into an open set, a closed
form on this set gives forms which differ by an exact one.

## Main results

* `Manifold.LocalCohomology.exists_contraction`
* `Manifold.LocalCohomology.pullback_sub_mem_exactForms`
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- No condition on the forms. -/
def unrestricted (q : ℕ) (x : M) : Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) := ⊤

/-- The exterior derivative keeps the empty condition. -/
theorem isStableUnderExtDeriv_unrestricted :
    IsStableUnderExtDeriv (unrestricted (I := I) (M := M)) := fun _ _ _ _ _ _ _ => trivial

/-- A smooth form satisfies the empty condition on every set. -/
theorem IsSmoothForm.mem_smoothFormsOn_unrestricted {q : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h : IsSmoothForm I η) (U : Set M) :
    η ∈ smoothFormsOn (unrestricted (I := I) (M := M)) U q :=
  fun x _ => ⟨h.contDiffWithinAt x, trivial⟩

/-- An exact form is a coboundary on every set. -/
theorem mem_coboundariesOn_of_mem_exactForms {q : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h : η ∈ exactForms I M q) (U : Set M) :
    η ∈ coboundariesOn (unrestricted (I := I) (M := M)) U q := by
  cases q with
  | zero => exact fun x _ => congrFun ((Submodule.mem_bot ℝ).1 h) x
  | succ m =>
    obtain ⟨⟨α, hα⟩, hαd⟩ := h
    exact ⟨α, IsSmoothForm.mem_smoothFormsOn_unrestricted hα U, fun x _ => congrFun hαd x⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}

/-- The pull-back along a smooth map into an open set of a form closed there is smooth and
closed. -/
theorem isSmoothForm_pullback_of_mapsTo {U : Set M} {q : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ cocyclesOn P U q)
    {f : N → M} (hf : ContMDiff J I ∞ f) (hfU : ∀ y, f y ∈ U) :
    IsSmoothForm J (pullback J I f η) ∧ Manifold.extDeriv J (pullback J I f η) = 0 := by
  refine ⟨isSmoothForm_of_forall_contDiffWithinAt fun y =>
    contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun z => hf z)
      (hη.1 _ (hfU y)).1, funext fun y => ?_⟩
  rw [extDeriv_pullback_apply (Eventually.of_forall fun z => hf z)
    (differentiableWithinAt_of_mem hη.1 (hfU y))]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, hη.2 _ (hfU y)]
  rfl

/-- **Homotopy invariance.**  Pulled back along the ends of a smooth homotopy into an open set, a
form closed there gives forms which differ by an exact one. -/
theorem pullback_sub_mem_exactForms [J.Boundaryless] [FiniteDimensional ℝ E'] {U : Set M} {q : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ cocyclesOn P U q)
    {G : N × ℝ → M} (hG : ContMDiff (J.prod 𝓘(ℝ)) I ∞ G) (hGU : ∀ z, G z ∈ U) :
    pullback J I (fun y => G (y, 0)) η - pullback J I (fun y => G (y, 1)) η ∈
      exactForms J N q := by
  obtain ⟨hs, hd⟩ := isSmoothForm_pullback_of_mapsTo hη hG hGU
  have h := pullback_slice_sub_mem_exactForms hs hd (1 : ℝ) 0
  rwa [← pullback_comp (hG.mdifferentiable (by simp))
      ((contMDiff_slice (I := J) (M := N) (0 : ℝ)).mdifferentiable (by simp)),
    ← pullback_comp (hG.mdifferentiable (by simp))
      ((contMDiff_slice (I := J) (M := N) (1 : ℝ)).mdifferentiable (by simp))] at h

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The pull-back along a constant map vanishes in positive degrees. -/
theorem pullback_const_eq_zero {q : ℕ} (c : M)
    (η : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    pullback J I (fun _ : N => c) η = 0 := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply]
  exact (η c).map_coord_zero 0 (by rw [mfderiv_const]; rfl)

variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **Contraction.**  For a compact convex piece of the image of a chart which is carried into an
open set `U`, there is a smooth homotopy of the manifold into `U` which starts with the identity
near the preimage of the piece and ends with a constant map. -/
theorem exists_contraction {c : M} {C : Set E} (hC : IsCompact C) (hCc : Convex ℝ C) {p : E}
    (hp : p ∈ C) (hCt : C ⊆ (extChartAt I c).target) {U : Set M} (hU : IsOpen U)
    (hCU : (extChartAt I c).symm '' C ⊆ U) :
    ∃ (G : M × ℝ → M) (V : Set M), ContMDiff (I.prod 𝓘(ℝ)) I ∞ G ∧ IsOpen V ∧
      (extChartAt I c).symm '' C ⊆ V ∧ V ⊆ U ∧ (∀ z, G z ∈ U) ∧ (∀ x ∈ V, G (x, 0) = x) ∧
      ∀ x, G (x, 1) = (extChartAt I c).symm p := by
  classical
  set e := extChartAt I c
  have hG₀ : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hU
  obtain ⟨δ, hδ, hδG⟩ := hC.exists_thickening_subset_open hG₀ fun z hz =>
    ⟨hCt hz, hCU (mem_image_of_mem _ hz)⟩
  set O := Metric.thickening δ C
  have hO : Convex ℝ O := hCc.thickening δ
  have hCO : C ⊆ O := Metric.self_subset_thickening hδ C
  set W := e.source ∩ e ⁻¹' O
  have hW : IsOpen W := (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) Metric.isOpen_thickening
  have hLW : e.symm '' C ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨e.map_target (hCt hz), ?_⟩
    rw [mem_preimage, e.right_inv (hCt hz)]
    exact hCO hz
  have hWU : W ⊆ U := fun x hx => by
    have h := (hδG hx.2).2
    rwa [mem_preimage, e.left_inv hx.1] at h
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have := Manifold.metrizableSpace I M
  obtain ⟨f, hf0, hf1, hfI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hW.isClosed_compl (hC.image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono hCt)).isClosed
    (disjoint_compl_left_iff_subset.2 hLW)
  set g : M × ℝ → E := fun z => p + ((1 - Real.smoothTransition z.2) * f z.1) • (e z.1 - p)
  have hgO : ∀ z : M × ℝ, z.1 ∈ W → g z ∈ O := fun z hz =>
    hO.add_smul_sub_mem (hCO hp) hz.2 ⟨mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (hfI z.1).1, mul_le_one₀ (sub_le_self _ (Real.smoothTransition.nonneg _)) (hfI z.1).1
        (hfI z.1).2⟩
  set G : M × ℝ → M := fun z => if z.1 ∈ W then e.symm (g z) else e.symm p
  have hGW : ∀ z, G z ∈ U := fun z => by
    show (if z.1 ∈ W then e.symm (g z) else e.symm p) ∈ U
    split_ifs with h
    · exact (hδG (hgO z h)).2
    · exact (hδG (hCO hp)).2
  refine ⟨G, W ∩ interior {x | f x = 1}, fun z => ?_, hW.inter isOpen_interior,
    subset_inter hLW (subset_interior_iff_mem_nhdsSet.2 hf1), inter_subset_left.trans hWU, hGW,
    fun x hx => ?_, fun x => ?_⟩
  · by_cases hz : z.1 ∈ W
    · have hz' : z.1 ∈ (chartAt H c).source := by
        rw [← extChartAt_source I]
        exact hz.1
      have h1 : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ g z :=
        contMDiffAt_const.add (((contMDiffAt_const.sub
          (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd).contMDiffAt).mul
            (f.contMDiff.comp contMDiff_fst).contMDiffAt).smul
          (((contMDiffAt_extChartAt' hz').comp z contMDiffAt_fst).sub contMDiffAt_const))
      have h2 : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm (g z) :=
        (contMDiffOn_extChartAt_symm c).contMDiffAt
          ((isOpen_extChartAt_target c).mem_nhds (hδG (hgO z hz)).1)
      refine (h2.comp z h1).congr_of_eventuallyEq ?_
      filter_upwards [(hW.preimage continuous_fst).mem_nhds hz] with w hw
      exact if_pos hw
    · refine (contMDiffAt_const (c := e.symm p)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds
        (subset_interior_iff_mem_nhdsSet.2 hf0 hz : z.1 ∈ interior {x | f x = 0})] with w hw
      have h0 : f w.1 = 0 := interior_subset (s := {x | f x = 0}) hw
      show (if w.1 ∈ W then e.symm (g w) else e.symm p) = e.symm p
      rw [show g w = p by simp [g, h0], ite_self]
  · have h1 : f x = 1 := interior_subset (s := {y | f y = 1}) hx.2
    show (if x ∈ W then e.symm (g (x, 0)) else e.symm p) = x
    rw [if_pos hx.1, show g (x, 0) = e x by simp [g, h1]]
    exact e.left_inv hx.1.1
  · show (if x ∈ W then e.symm (g (x, 1)) else e.symm p) = e.symm p
    rw [show g (x, 1) = p by simp [g], ite_self]

end Manifold.LocalCohomology
