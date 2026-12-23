/-
The simplicial set of families of metrics on a surface is contractible.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Families
import Canon.Lemmas.StableMappingClass.Classifying.FaceExtension
import Canon.Lemmas.StableMappingClass.Classifying.SimplexPoint
import Canon.Lemmas.StableMappingClass.Recon.Structures.Normalise
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Families of metrics over simplices

The families over extended simplices of metrics on a compact surface with the area density of a
fixed metric, that is, of complex structures, form a simplicial set, which is trivially fibrant:
families on the boundary hyperplanes extend as fields of symmetric forms, a smooth cut-off
combines the extension, where it is positive, with the fixed metric, and the result is normalised.

## Main definitions

* `StableMappingClass.Recon.metricClass g₀`: the families of metrics with the area of `g₀`.

## Main results

* `StableMappingClass.Recon.exists_isMetricFamilyOn`: metrics exist.
* `StableMappingClass.Recon.trivialFibrations_toUnit_metricClass`: contractibility.
-/

open Set Metric Filter Topology Function HigherBord CategoryTheory Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint simplexPoint_val contDiff_simplexPoint)

/-- The forms on the plane. -/
abbrev PlaneForm : Type :=
  Plane →L[ℝ] Plane →L[ℝ] ℝ

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X]

/-- A family of fields over the extended simplex, on the ambient space. -/
def ambientFamily {l : ℕ} (g : X → ExtSimplex l → PlaneForm) (v : Fin (l + 1) → ℝ) :
    MetricField X :=
  fun x => g x (simplexPoint v)

/-- A smooth family of symmetric forms. -/
structure IsFormFamily (l : ℕ) (g : X → ExtSimplex l → PlaneForm) : Prop where
  contDiffOn : ∀ x₀, ContDiffOn ℝ ∞
    (fun w : (Fin (l + 1) → ℝ) × Plane => metricInChart (ambientFamily g w.1) x₀ w.2)
    (univ ×ˢ (extChartAt (𝓡 2) x₀).target)
  symm : ∀ v x a b, g x (simplexPoint v) a b = g x (simplexPoint v) b a

set_option maxSynthPendingDepth 3 in
omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- Symmetric families of forms allow extensions from the boundary. -/
theorem isExtensionClass_isFormFamily :
    Classifying.IsExtensionClass (V := fun _ : X => PlaneForm)
      fun l g => IsFormFamily l g where
  zero l := ⟨fun x₀ => contDiffOn_const (c := (0 : PlaneForm)) |>.congr fun w _ => by
    ext a b
    simp [metricInChart, pullbackField, ambientFamily], fun _ _ _ _ => rfl⟩
  add {l g h} hg hh := ⟨fun x₀ => ((hg.contDiffOn x₀).add (hh.contDiffOn x₀)).congr fun w _ => by
    ext a b
    simp [metricInChart, pullbackField, ambientFamily], fun v x a b => by
      simp [hg.symm v x a b, hh.symm v x a b]⟩
  sub {l g h} hg hh := ⟨fun x₀ => ((hg.contDiffOn x₀).sub (hh.contDiffOn x₀)).congr fun w _ => by
    ext a b
    simp [metricInChart, pullbackField, ambientFamily], fun v x a b => by
      simp [hg.symm v x a b, hh.symm v x a b]⟩
  coord_smul {l g} i hg := ⟨fun x₀ => by
    have hc : ContDiff ℝ ∞ fun w : (Fin (l + 1) → ℝ) × Plane => (simplexPoint w.1).1 i :=
      ((contDiff_apply ℝ ℝ i).comp contDiff_simplexPoint).comp contDiff_fst
    refine (hc.contDiffOn.smul (hg.contDiffOn x₀)).congr fun w _ => ?_
    ext a b
    simp [metricInChart, pullbackField, ambientFamily], fun v x a b => by simp [hg.symm v x a b]⟩
  comp_map {m l g} f hg := by
    have hf : ContDiff ℝ ∞ fun v : Fin (m + 1) → ℝ => (ExtSimplex.map f (simplexPoint v)).1 := by
      simpa [ExtSimplex.map_val, Function.comp_def] using
        (ExtSimplex.pushforward f).contDiff.comp (contDiff_simplexPoint (l := m))
    refine ⟨fun x₀ => ?_, fun v x a b => ?_⟩
    · refine (ContDiffOn.comp (g := fun w : (Fin (l + 1) → ℝ) × Plane =>
        metricInChart (ambientFamily g w.1) x₀ w.2)
        (f := fun w : (Fin (m + 1) → ℝ) × Plane => ((ExtSimplex.map f (simplexPoint w.1)).1, w.2))
        (hg.contDiffOn x₀) ((hf.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun w hw => ⟨trivial, hw.2⟩).congr fun w _ => ?_
      simp [ambientFamily, metricInChart, pullbackField, simplexPoint_val]
    · have h := hg.symm (ExtSimplex.map f (simplexPoint v)).1 x a b
      rwa [simplexPoint_val] at h

/-- The families over extended simplices of metrics with the area density of `g₀`. -/
def metricClass (g₀ : MetricField X) : Classifying.FamilyClass X PlaneForm where
  good l g := IsMetricFamilyOn univ (ambientFamily g) ∧
    ∀ x s, formDet (g x s) = formDet (g₀ x)
  good_map {m l} f g hg' := by
    obtain ⟨hg, hdet⟩ := hg'
    refine ⟨?_, fun x s => hdet x _⟩
    have hf : ContDiff ℝ ∞ fun v : Fin (m + 1) → ℝ => (ExtSimplex.map f (simplexPoint v)).1 := by
      simpa [ExtSimplex.map_val, Function.comp_def] using
        (ExtSimplex.pushforward f).contDiff.comp (contDiff_simplexPoint (l := m))
    have h := hg.comp_param (V := univ) hf.contDiffOn (mapsTo_univ _ _)
    have e : ambientFamily (fun x s => g x (ExtSimplex.map f s)) =
        fun v => ambientFamily g (ExtSimplex.map f (simplexPoint v)).1 := by
      funext v x
      simp [ambientFamily, simplexPoint_val]
    rw [e]
    exact h

set_option maxSynthPendingDepth 3 in
omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- A finite sum of families of fields with smooth charts. -/
theorem contDiffOn_metricInChart_sum {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Type*} (t : Finset ι) {g : ι → P → MetricField X} {x₀ : X} {O : Set (P × Plane)}
    (h : ∀ i ∈ t, ContDiffOn ℝ ∞ (fun w : P × Plane => metricInChart (g i w.1) x₀ w.2) O) :
    ContDiffOn ℝ ∞ (fun w : P × Plane => metricInChart (∑ i ∈ t, g i w.1) x₀ w.2) O := by
  refine (ContDiffOn.sum h).congr fun w _ => ?_
  ext a b
  simp [metricInChart, pullbackField, Finset.sum_apply]

set_option maxSynthPendingDepth 3 in
/-- **Metrics exist.** -/
theorem exists_isMetricFamilyOn :
    ∃ g₀ : MetricField X, ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
      IsMetricFamilyOn (univ : Set P) fun _ => g₀ := by
  classical
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 2) (ι := X)
    (s := (univ : Set X)) isClosed_univ (fun x => (chartAt Plane x).source)
    (fun x => (chartAt Plane x).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source Plane x⟩
  have hfin : {i | (support (χ i)).Nonempty}.Finite := χ.locallyFinite.finite_nonempty_of_compact
  set t := hfin.toFinset
  -- the Euclidean forms pulled back along the charts, cut off
  set E : PlaneForm := innerSL ℝ
  set term : X → MetricField X := fun i x =>
    χ i x • pullbackField (extChartAt (𝓡 2) i) (fun _ => E) x with hterm
  refine ⟨∑ i ∈ t, term i, fun P _ _ => ⟨fun x₀ => ?_, fun p _ x a b => ?_, fun p _ x a ha => ?_⟩⟩
  · refine (contDiffOn_metricInChart_sum (g := fun i (_ : P) => term i) t fun i _ => ?_)
    rintro ⟨p, z⟩ ⟨-, hz⟩
    set φ := extChartAt (𝓡 2) x₀
    have hφ : ContinuousAt φ.symm z := continuousAt_extChartAt_symm'' hz
    have hfst : ContinuousAt (fun w : P × Plane => φ.symm w.2) (p, z) :=
      hφ.comp (f := Prod.snd) (x := (p, z)) continuousAt_snd
    by_cases hi : φ.symm z ∈ (chartAt Plane i).source
    · have hcoord : ∀ᶠ w : P × Plane in 𝓝 (p, z),
          w.2 ∈ φ.target ∧ φ.symm w.2 ∈ (chartAt Plane i).source :=
        (continuousAt_snd.eventually ((isOpen_extChartAt_target x₀).eventually_mem hz)).and
          (hfst.eventually ((chartAt Plane i).open_source.eventually_mem hi))
      have hh : ContDiffAt ℝ ∞ (extChartAt (𝓡 2) i ∘ φ.symm) z :=
        ((contMDiffAt_extChartAt' (n := ∞) (I := 𝓡 2) hi).comp z
          ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
            ((isOpen_extChartAt_target x₀).mem_nhds hz))).contDiffAt
      have hD : ContDiffAt ℝ ∞
          (fun w : P × Plane => fderiv ℝ (extChartAt (𝓡 2) i ∘ φ.symm) w.2) (p, z) :=
        (hh.fderiv_right (le_of_eq rfl)).comp (f := Prod.snd) (p, z) contDiffAt_snd
      have hc₁ : ContDiffAt ℝ ∞ (χ i ∘ φ.symm) z :=
        (((χ i).contMDiff.contMDiffAt).comp z ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hz))).contDiffAt
      have hc : ContDiffAt ℝ ∞ (fun w : P × Plane => χ i (φ.symm w.2)) (p, z) :=
        hc₁.comp (f := Prod.snd) (p, z) contDiffAt_snd
      refine ((hc.smul (contDiffAt_bilinearComp (contDiffAt_const (c := E))
        hD)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hcoord] with w hw
      have hm : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) i) (φ.symm w.2) :=
        mdifferentiableAt_extChartAt hw.2
      have e : planeDeriv (extChartAt (𝓡 2) i ∘ φ.symm) w.2 =
          fderiv ℝ (extChartAt (𝓡 2) i ∘ φ.symm) w.2 := mfderiv_eq_fderiv
      have e' : planeDeriv (extChartAt (𝓡 2) i ∘ φ.symm) w.2 =
          (planeDeriv (extChartAt (𝓡 2) i) (φ.symm w.2)).comp (planeDeriv φ.symm w.2) :=
        mfderiv_comp _ hm (mdifferentiableAt_extChartAt_symm x₀ hw.1)
      ext a b
      change (χ i (φ.symm w.2) • pullbackField (extChartAt (𝓡 2) i) (fun _ => E) (φ.symm w.2))
          (planeDeriv φ.symm w.2 a) (planeDeriv φ.symm w.2 b) =
        (χ i (φ.symm w.2) • E.bilinearComp (fderiv ℝ (extChartAt (𝓡 2) i ∘ φ.symm) w.2)
          (fderiv ℝ (extChartAt (𝓡 2) i ∘ φ.symm) w.2)) a b
      rw [← e, e']
      rfl
    · have h0 : ∀ᶠ w : P × Plane in 𝓝 (p, z), χ i (φ.symm w.2) = 0 := by
        have hn : φ.symm z ∉ tsupport (χ i) := fun h => hi (hχ i h)
        exact hfst.eventually ((notMem_tsupport_iff_eventuallyEq.1 hn))
      refine ((contDiffAt_const (c := (0 : PlaneForm))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [h0] with w hw
      ext a b
      change (χ i (φ.symm w.2) • pullbackField (extChartAt (𝓡 2) i) (fun _ => E) (φ.symm w.2))
          (planeDeriv φ.symm w.2 a) (planeDeriv φ.symm w.2 b) = 0
      rw [hw, zero_smul]
      rfl
  · simp only [Finset.sum_apply, hterm, pullbackField, sum_apply,
      smul_apply, ContinuousLinearMap.bilinearComp_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [innerSL_apply_apply, innerSL_apply_apply,
      real_inner_comm]
  · simp only [Finset.sum_apply, hterm, pullbackField, sum_apply,
      smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
    obtain ⟨i, hi⟩ := χ.exists_pos_of_mem (mem_univ x)
    have hsrc : x ∈ (chartAt Plane i).source := hχ i (subset_tsupport _ hi.ne')
    refine Finset.sum_pos' (fun j _ => mul_nonneg (χ.nonneg j x) ?_)
      ⟨i, hfin.mem_toFinset.2 ⟨x, hi.ne'⟩, mul_pos hi ?_⟩
    · rw [innerSL_apply_apply]; exact real_inner_self_nonneg
    · rw [innerSL_apply_apply]
      refine real_inner_self_pos.2 fun h0 => ha ?_
      have hinj : Injective (planeDeriv (extChartAt (𝓡 2) i) x) :=
        (isInvertible_mfderiv_extChartAt (I := 𝓡 2) (by rwa [extChartAt_source])).injective
      exact hinj (h0.trans (map_zero _).symm)

set_option maxSynthPendingDepth 3 in
omit [T2Space X] in
/-- Positivity of a smooth family of forms is an open condition on the parameter. -/
theorem isOpen_setOf_pos {l : ℕ} {g : X → ExtSimplex l → PlaneForm} (hg : IsFormFamily l g) :
    IsOpen ({v | ∀ x u, u ≠ 0 → 0 < g x (simplexPoint v) u u} : Set (Fin (l + 1) → ℝ)) := by
  refine isOpen_iff_mem_nhds.2 fun v hv => ?_
  have hloc : ∀ x₀ ∈ (univ : Set X), ∀ᶠ w in 𝓝 (v, x₀), ∀ u, u ≠ 0 →
      0 < g w.2 (simplexPoint w.1) u u := by
    intro x₀ _
    set φ := extChartAt (𝓡 2) x₀
    have hz : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
    have hO : IsOpen (((univ : Set (Fin (l + 1) → ℝ)) ×ˢ φ.target) ×ˢ (univ : Set Plane)) :=
      (isOpen_univ.prod (isOpen_extChartAt_target x₀)).prod isOpen_univ
    have hc : ContinuousOn (fun w : ((Fin (l + 1) → ℝ) × Plane) × Plane =>
        metricInChart (ambientFamily g w.1.1) x₀ w.1.2 w.2 w.2) ((univ ×ˢ φ.target) ×ˢ univ) :=
      ((((hg.contDiffOn x₀).continuousOn.comp continuousOn_fst fun w hw => hw.1).clm_apply
        continuousOn_snd).clm_apply continuousOn_snd)
    have hnear : ∀ u ∈ sphere (0 : Plane) 1, ∀ᶠ w in 𝓝 ((v, φ x₀), u),
        0 < metricInChart (ambientFamily g w.1.1) x₀ w.1.2 w.2 w.2 := fun u hu => by
      refine (hc.continuousAt (hO.mem_nhds ⟨⟨trivial, hz⟩, trivial⟩)).eventually (lt_mem_nhds ?_)
      refine hv _ _ fun h0 => ?_
      have := (bijective_planeDeriv_symm x₀ hz).1 (h0.trans (map_zero _).symm)
      simp only at this
      simp [this] at hu
    have h1 : ∀ᶠ p in 𝓝 (v, φ x₀), ∀ u ∈ sphere (0 : Plane) 1,
        0 < metricInChart (ambientFamily g p.1) x₀ p.2 u u :=
      (isCompact_sphere (0 : Plane) 1).eventually_forall_of_forall_eventually hnear
    have hback : ContinuousAt (fun w : (Fin (l + 1) → ℝ) × X => (w.1, φ w.2)) (v, x₀) :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt x₀).comp (f := Prod.snd) continuousAt_snd)
    filter_upwards [hback.eventually h1, continuousAt_snd.eventually
      ((chartAt Plane x₀).open_source.eventually_mem (mem_chart_source Plane x₀))] with
      w hw hws u hu
    have hwφ : w.2 ∈ φ.source := by rwa [extChartAt_source]
    obtain ⟨a, ha⟩ := (bijective_planeDeriv_symm x₀ (φ.map_source hwφ)).2 u
    have ha0 : a ≠ 0 := fun h => hu (by rw [← ha, h, map_zero])
    have h := hw (‖a‖⁻¹ • a) (by simp [norm_smul, ha0])
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    have h2 : 0 < metricInChart (ambientFamily g w.1) x₀ (φ w.2) a a := by
      by_contra hle
      nlinarith [mul_pos (inv_pos.2 (norm_pos_iff.2 ha0)) (inv_pos.2 (norm_pos_iff.2 ha0))]
    have e : metricInChart (ambientFamily g w.1) x₀ (φ w.2) a a =
        g (φ.symm (φ w.2)) (simplexPoint w.1) (planeDeriv φ.symm (φ w.2) a)
          (planeDeriv φ.symm (φ w.2) a) := rfl
    rwa [e, ha, φ.left_inv hwφ] at h2
  exact (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun v' x => ∀ u, u ≠ 0 → 0 < g x (simplexPoint v') u u) hloc).mono
      fun v' h x => h x (mem_univ x)

set_option maxSynthPendingDepth 3 in
omit [T2Space X] in
/-- **Families of metrics of a given area are contractible.** -/
theorem trivialFibrations_toUnit_metricClass {g₀ : MetricField X}
    (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
      IsMetricFamilyOn (univ : Set P) fun _ => g₀) :
    SSet.trivialFibrations (CartesianMonoidalCategory.toUnit (metricClass g₀).toSSet) := by
  refine (metricClass g₀).trivialFibrations_toUnit
    ⟨fun x _ => g₀ x, hg₀ _, fun _ _ => rfl⟩ fun l g hg' => ?_
  have hg := fun j => (hg' j).1
  have hform : ∀ j : Fin (l + 2), IsFormFamily l fun x s => g x (ExtSimplex.map j.succAbove s) :=
    fun j => ⟨(hg j).contDiffOn, fun v x a b => (hg j).symm v trivial x a b⟩
  obtain ⟨G₁, hG₁, hG₁g⟩ :=
    (isExtensionClass_isFormFamily (X := X)).exists_eq_on_boundary (l := l) (fun x => g x) hform
  set O := ({v | ∀ x u, u ≠ 0 → 0 < G₁ x (simplexPoint v) u u} : Set (Fin (l + 2) → ℝ)) with hO
  set B := ({v | ∃ j, (simplexPoint v).1 j = 0} : Set (Fin (l + 2) → ℝ))
  have hBc : IsClosed B := by
    rw [show B = ⋃ j : Fin (l + 2), ({v | (simplexPoint v).1 j = 0} : Set (Fin (l + 2) → ℝ)) by
      ext v; simp [B, mem_iUnion]]
    exact isClosed_iUnion_of_finite fun j => isClosed_eq
      ((continuous_apply j).comp contDiff_simplexPoint.continuous) continuous_const
  have hBO : B ⊆ O := by
    rintro v ⟨j, hj⟩ x u hu
    rw [hG₁g j x _ hj, ← ExtSimplex.map_faceProj j _ hj]
    have h := (hg j).pos (ExtSimplex.faceProj j (simplexPoint v)).1 trivial x u hu
    simpa [ambientFamily, simplexPoint_val] using h
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (n := ⊤) 𝓘(ℝ, Fin (l + 2) → ℝ) (isOpen_setOf_pos hG₁).isClosed_compl hBc
    (disjoint_left.2 fun v hv hvB => hv (hBO hvB))
  set c : X → ExtSimplex (l + 1) → PlaneForm := fun x s =>
    (1 - χ s.1) • g₀ x + χ s.1 • G₁ x s with hcdef
  have hd₀ : ∀ x, 0 < formDet (g₀ x) := fun x =>
    formDet_pos ((hg₀ ℝ).symm 0 trivial x) ((hg₀ ℝ).pos 0 trivial x)
  suffices hc : IsMetricFamilyOn univ (ambientFamily c) ∧
      ∀ j x s, s.1 j = 0 → c x s = g x s by
    refine ⟨fun x s => normalise g₀ (fun y => c y s) x,
      ⟨(hg₀ _).normalise hc.1, fun x s => ?_⟩, fun j x s hs => ?_⟩
    · have h := hc.1.pos s.1 trivial x
      have h' := hc.1.symm s.1 trivial x
      simp only [ambientFamily, simplexPoint_val] at h h'
      exact formDet_normalise (hd₀ x) (formDet_pos h' h)
    · obtain ⟨-, hdet⟩ := hg' j
      have e : formDet (c x s) = formDet (g₀ x) := by
        rw [hc.2 j x s hs, ← ExtSimplex.map_faceProj j _ hs]
        exact hdet x _
      simp only [Recon.normalise]
      rw [e, div_self (hd₀ x).ne', Real.sqrt_one, one_smul, hc.2 j x s hs]
  refine ⟨⟨fun x₀ => ?_, fun v _ x a b => ?_, fun v _ x u hu => ?_⟩, fun j x s hs => ?_⟩
  · have hχd : ContDiff ℝ ∞ fun w : (Fin (l + 2) → ℝ) × Plane => χ (simplexPoint w.1).1 :=
      (χ.contMDiff.contDiff.comp contDiff_simplexPoint).comp contDiff_fst
    refine (((contDiff_const (c := (1 : ℝ))).sub hχd).contDiffOn.smul
      ((hg₀ (Fin (l + 2) → ℝ)).contDiffOn x₀) |>.add
        (hχd.contDiffOn.smul (hG₁.contDiffOn x₀))).congr fun w _ => ?_
    ext a b
    simp [metricInChart, pullbackField, ambientFamily, hcdef]
  · simp [ambientFamily, hcdef, hG₁.symm v x a b,
      (hg₀ (Fin (l + 2) → ℝ)).symm v trivial x a b]
  · have h0 := (hg₀ (Fin (l + 2) → ℝ)).pos v trivial x u hu
    simp only [ambientFamily, hcdef, add_apply, smul_apply, smul_eq_mul]
    by_cases hv : (simplexPoint v).1 ∈ O
    · have h1 : 0 < G₁ x (simplexPoint v) u u := by
        have := hv x u hu
        rwa [simplexPoint_val] at this
      obtain ⟨hlo, hhi⟩ := hχI (simplexPoint v).1
      rcases hhi.eq_or_lt with e | e
      · rw [e]; linarith
      · nlinarith [mul_pos (sub_pos.2 e) h0, mul_nonneg hlo h1.le]
    · rw [hχ0 (show (simplexPoint v).1 ∈ Oᶜ from hv)]
      simpa using h0
  · have h : χ s.1 = 1 := hχ1 ⟨j, by rwa [simplexPoint_val]⟩
    simp [hcdef, h, hG₁g j x s hs]

end StableMappingClass.Recon
