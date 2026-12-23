/-
One-forms and self-dual two-forms as sections read in positive orthonormal frames.
-/
import Canon.Lemmas.Analysis.DiracSystem.SubCharts
import Canon.Lemmas.Manifold.SpincFour.Operator.Cover
import Canon.Lemmas.Manifold.SpincFour.Operator.Forms

/-!
# The form bundles of the Seiberg-Witten operator

Over the charts cut down to the spinor frames one-forms, and pairs of a self-dual two-form and a
function, are read in the positive orthonormal frames of the charts as parts of the coefficients
of forms of all degrees, with the Riemannian volume as density.

## Main definitions

* `Manifold.SpincStructureFour.oneFormCharts`, `Manifold.SpincStructureFour.selfDualCharts`.

## Main results

* `Manifold.SpincStructureFour.mem_oneFormCharts_sections_iff`,
  `Manifold.SpincStructureFour.mem_selfDualCharts_sections_iff`: the sections are the smooth ones.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

/-- The two-form of coefficients that are self-dual in degree two is self-dual. -/
theorem formVector_two_mem_selfDualSubmodule {c x : M} (hx : x ∈ (extChartAt (𝓡 4) c).source)
    {u : FormCoeff.Coeff 4} (hu : FormCoeff.star (FormCoeff.degree 2 u) = FormCoeff.degree 2 u) :
    formVector g o c x u 2 ∈ selfDualSubmodule g o x := by
  classical
  set w := formVector g o c x u with hw
  set L := positiveFrameMap g o c x
  have hL := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx
  have hcw : pointCoeff L w = u := (formCharts g o).coord_vector c x hx u
  have e : pointCoeff L (singleDegree 2 (pointStar g o x w 2)) = pointCoeff L (singleDegree 2 (w 2)) := by
    rw [← degree_pointCoeff, ← degree_pointCoeff]
    refine Eq.trans (congrArg _ (hL.formCoeff_pointStar w)) ?_
    rw [← pointCoeff_apply, hcw, FormCoeff.degree_two_star, hu]
  have h2 : pointStar g o x w 2 = w 2 := by
    have hv := congrArg (formVector g o c x) e
    have e1 := (formCharts g o).vector_coord c x hx (singleDegree 2 (pointStar g o x w 2))
      Submodule.mem_top
    have e2 := (formCharts g o).vector_coord c x hx (singleDegree 2 (w 2)) Submodule.mem_top
    simpa using congrFun (e1.symm.trans (hv.trans e2)) 2
  let β : (y : M) → TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ := Pi.single x (w 2)
  have hβ : β x = w 2 := by simp [β]
  rw [← hβ, mem_selfDualSubmodule_iff, hβ]
  refine Eq.trans (show hodgeStar g o 2 β x = pointStar g o x w 2 from ?_) h2
  simp [pointStar, hodgeStar, hβ]

end

namespace SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- One-forms read in the positive orthonormal frames of the charts. -/
def oneFormCharts : DiracSystem.SectionCharts (𝓡 4) S.Cover OneFormAt E4 where
  fibre _ := ⊤
  coord c x := oneFormCoeff (positiveFrameMap g o c.base x.base)
  vector c x := (LinearMap.proj (R := ℝ)
      (φ := fun q => TangentSpace (𝓡 4) x.base [⋀^Fin q]→L[ℝ] ℝ) 1) ∘ₗ
    formVector g o c.base x.base ∘ₗ FormCoeff.oneEmbed.toLinearMap
  vector_mem _ _ _ _ := Submodule.mem_top
  coord_vector c x hx p := by
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe]
    rw [oneFormCoeff_eq_oneProj, ← FormCoeff.oneProj_oneEmbed p]
    exact congrArg _ ((formCharts g o).coord_vector c.base x.base
      ((Refined.extChartAt_source c).subset hx).1 _) |>.trans (by simp)
  vector_coord c x hx w _ := by
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe]
    rw [IsPosOrthoFrame.oneEmbed_oneFormCoeff]
    exact (congrFun ((formCharts g o).vector_coord c.base x.base
      ((Refined.extChartAt_source c).subset hx).1 (singleDegree 1 w) Submodule.mem_top) 1).trans
        (by simp)
  inner_coord c d x hc hd w _ w' _ :=
    (isPosOrthoFrame_positiveFrameMap ((Refined.extChartAt_source d).subset hd).1).inner_oneFormCoeff
      (isPosOrthoFrame_positiveFrameMap ((Refined.extChartAt_source c).subset hc).1) w w'
  contDiffOn_transition c d f O hO hOd hf := by
    have h := ((formCharts g o).refine S.frameNhds).contDiffOn_transition c d _ O hO hOd
      (FormCoeff.oneEmbed.contDiff.comp_contDiffOn hf)
    refine (FormCoeff.oneProj.contDiff.comp_contDiffOn h).congr fun y _ => ?_
    simp only [DiracSystem.SectionCharts.refine, formCharts, LinearMap.comp_apply,
      Function.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe]
    exact oneFormCoeff_eq_oneProj _ _
  density := ((formCharts g o).refine S.frameNhds).density
  contDiffOn_density := ((formCharts g o).refine S.frameNhds).contDiffOn_density
  density_pos := ((formCharts g o).refine S.frameNhds).density_pos

/-- Self-dual two-forms and functions read in the positive orthonormal frames of the charts. -/
def selfDualCharts : DiracSystem.SectionCharts (𝓡 4) S.Cover TwoFormScalarAt E4 where
  fibre x := (selfDualSubmodule g o x.base).prod ⊤
  coord c x := selfDualCoeff (positiveFrameMap g o c.base x.base)
  vector c x :=
    ((LinearMap.proj (R := ℝ) (φ := fun q => TangentSpace (𝓡 4) x.base [⋀^Fin q]→L[ℝ] ℝ) 2).prod
      (scalarPart ∘ₗ LinearMap.proj (R := ℝ)
        (φ := fun q => TangentSpace (𝓡 4) x.base [⋀^Fin q]→L[ℝ] ℝ) 0)) ∘ₗ
    formVector g o c.base x.base ∘ₗ FormCoeff.selfDualEmbed.toLinearMap
  vector_mem c x hx p :=
    ⟨formVector_two_mem_selfDualSubmodule ((Refined.extChartAt_source c).subset hx).1
      (FormCoeff.star_degree_two_selfDualEmbed p), trivial⟩
  coord_vector c x hx p := by
    simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod, LinearMap.proj_apply,
      ContinuousLinearMap.coe_coe]
    rw [selfDualCoeff_eq_selfDualProj, ← FormCoeff.selfDualProj_selfDualEmbed p]
    exact congrArg _ ((formCharts g o).coord_vector c.base x.base
      ((Refined.extChartAt_source c).subset hx).1 _) |>.trans (by simp)
  vector_coord c x hx w hw := by
    simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod, LinearMap.proj_apply,
      ContinuousLinearMap.coe_coe]
    have hx' : x.base ∈ (extChartAt (𝓡 4) c.base).source :=
      ((Refined.extChartAt_source c).subset hx).1
    rw [(isPosOrthoFrame_positiveFrameMap hx').selfDualEmbed_selfDualCoeff hw.1]
    have e := (formCharts g o).vector_coord c.base x.base hx'
      (singleDegree 2 w.1 + singleDegree 0 (zeroFormOf w.2)) Submodule.mem_top
    simp only [show formVector g o c.base x.base (pointCoeff (positiveFrameMap g o c.base x.base)
      (singleDegree 2 w.1 + singleDegree 0 (zeroFormOf w.2))) = _ from e]
    simp
  inner_coord c d x hc hd w hw w' hw' :=
    (isPosOrthoFrame_positiveFrameMap ((Refined.extChartAt_source d).subset hd).1).inner_selfDualCoeff
      (isPosOrthoFrame_positiveFrameMap ((Refined.extChartAt_source c).subset hc).1) hw.1 hw'.1
  contDiffOn_transition c d f O hO hOd hf := by
    have h := ((formCharts g o).refine S.frameNhds).contDiffOn_transition c d _ O hO hOd
      (FormCoeff.selfDualEmbed.contDiff.comp_contDiffOn hf)
    refine (FormCoeff.selfDualProj.contDiff.comp_contDiffOn h).congr fun y _ => ?_
    simp only [DiracSystem.SectionCharts.refine, formCharts, LinearMap.comp_apply,
      LinearMap.prod_apply, Function.prod, Function.comp_apply, LinearMap.proj_apply,
      ContinuousLinearMap.coe_coe]
    exact selfDualCoeff_eq_selfDualProj _ _
  density := ((formCharts g o).refine S.frameNhds).density
  contDiffOn_density := ((formCharts g o).refine S.frameNhds).contDiffOn_density
  density_pos := ((formCharts g o).refine S.frameNhds).density_pos

/-- **The sections of one-forms are the smooth one-forms.** -/
theorem mem_oneFormCharts_sections_iff (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (fun x : S.Cover => a x.base) ∈ S.oneFormCharts.sections ↔ IsSmoothForm (𝓡 4) a := by
  set s : ∀ x : M, FormsAt 4 x := fun x => singleDegree 1 (a x) with hs
  have key : s ∈ (formCharts g o).sections ↔ IsSmoothForm (𝓡 4) a := by
    rw [mem_sections_formCharts_iff]
    refine ⟨fun h => by simpa [hs] using h 1, fun h q => ?_⟩
    rcases eq_or_ne q 1 with rfl | hq
    · simpa [hs] using h
    · simp only [hs, singleDegree, LinearMap.coe_single, Pi.single_eq_of_ne hq]
      exact isSmoothForm_zero
  rw [← key, ← DiracSystem.SectionCharts.mem_sections_refine (formCharts g o) S.frameNhds s]
  constructor
  · intro h
    exact ⟨fun _ => Submodule.mem_top, fun c =>
      (FormCoeff.oneEmbed.contDiff.comp_contDiffOn (h.2 c)).congr fun y _ =>
        (IsPosOrthoFrame.oneEmbed_oneFormCoeff _ _).symm⟩
  · intro h
    exact ⟨fun _ => Submodule.mem_top, fun c =>
      (FormCoeff.oneProj.contDiff.comp_contDiffOn (h.2 c)).congr fun y _ => rfl⟩

/-- **The sections of the last bundle are the smooth self-dual two-forms and functions.** -/
theorem mem_selfDualCharts_sections_iff
    (β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (f : M → ℝ) :
    (fun x : S.Cover => (β x.base, f x.base)) ∈ S.selfDualCharts.sections ↔
      IsSmoothForm (𝓡 4) β ∧ IsSelfDual g o β ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f := by
  set s : ∀ x : M, FormsAt 4 x :=
    fun x => singleDegree 2 (β x) + singleDegree 0 (zeroFormOf (f x)) with hs
  have hfib : (∀ x : S.Cover, β x.base ∈ selfDualSubmodule g o x.base) ↔ IsSelfDual g o β :=
    ⟨fun h => funext fun x => (mem_selfDualSubmodule_iff β x).1 (h (Refined.toBase.symm x)),
      fun h x => (mem_selfDualSubmodule_iff β x.base).2 (congrFun h x.base)⟩
  have key : s ∈ (formCharts g o).sections ↔
      IsSmoothForm (𝓡 4) β ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f := by
    rw [mem_sections_formCharts_iff, ← isSmoothForm_constOfIsEmpty_iff f]
    refine ⟨fun h => ⟨by simpa [hs] using h 2, by simpa [hs, zeroFormOf] using h 0⟩, fun h q => ?_⟩
    rcases eq_or_ne q 2 with rfl | h2
    · simpa [hs] using h.1
    rcases eq_or_ne q 0 with rfl | h0
    · simpa [hs, zeroFormOf] using h.2
    · simp only [hs, singleDegree, LinearMap.coe_single, Pi.add_apply, Pi.single_eq_of_ne h2,
        Pi.single_eq_of_ne h0, add_zero]
      exact isSmoothForm_zero
  rw [show (IsSmoothForm (𝓡 4) β ∧ IsSelfDual g o β ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) ↔
      IsSelfDual g o β ∧ (IsSmoothForm (𝓡 4) β ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) from and_left_comm,
    ← key, ← DiracSystem.SectionCharts.mem_sections_refine (formCharts g o) S.frameNhds s, ← hfib]
  constructor
  · intro h
    exact ⟨fun x => (h.1 x).1, fun _ => Submodule.mem_top, fun c =>
      (FormCoeff.selfDualEmbed.contDiff.comp_contDiffOn (h.2 c)).congr fun y hy =>
        ((isPosOrthoFrame_positiveFrameMap ((Refined.extChartAt_source c).subset
          ((extChartAt (𝓡 4) c).map_target hy)).1).selfDualEmbed_selfDualCoeff (h.1 _).1).symm⟩
  · intro h
    exact ⟨fun x => ⟨h.1 x, trivial⟩, fun c =>
      (FormCoeff.selfDualProj.contDiff.comp_contDiffOn (h.2.2 c)).congr fun y _ => rfl⟩

end SpincStructureFour

end Manifold

end
