/-
Framed points in the section over the boundary of a surface: standard position after a shrink.
-/
import Canon.Lemmas.Skein.Relative.Rails.CornerArcs
import Canon.Lemmas.Skein.Relative.FlatCollar
import Canon.Lemmas.Skein.RelFibred.Basic
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.SurfaceDiagram.PlaneChart

/-!
# Standard position of framed points in the section over the boundary

Let `p : W → F` be a smooth map with a smooth section `s` over a surface `F` with boundary, as
for a bundle of intervals and its zero section.  Framed points of `W` whose arcs lie in the
section over the boundary of `F` need not be in standard position
(`Skein.RelFibred.IsStandardEnds`): standard position asks for half-plane charts `χ i` of `F`
in which the arc `ξ i` is the edge `t ↦ s ((χ i).symm (0, t))` of a collar band, with its own
parameter.  This file shows that standard position is reached by shrinking each arc about its
centre, `t ↦ ξ i (δ i * t)`: the change of parameter along the boundary is absorbed into the
chart.

The projection `γ = p ∘ ξ i` is a smooth arc with nowhere vanishing velocity in the boundary of
`F`, so in a chart of `F` at `γ 0` it has the coordinates `(0, G t)` with `G' ≠ 0`
(`Skein.exists_boundary_coordinate`).  The inverse function theorem makes `G` a local
diffeomorphism `e` of the line near `0` (`Skein.exists_openPartialHomeomorph_of_contDiffOn`), and
the chart `χ i` is the chart of `F` followed by the inverse of the chart
`(x, y) ↦ (δ x, e (δ y))` of the half-plane (`Skein.stretchChart`); for small `δ` its image
contains the half disc of radius `2`.

## Main results

* `Skein.stretchChart`: the chart `(x, y) ↦ (a x, e (c y))` of the closed half-plane, smooth in
  both directions when `e` is.
* `Skein.exists_isSmoothChart_collarBand`: one arc.
* `Skein.exists_isStandardEnds_shrink_of_isSectioned`, `Skein.exists_isStandardEnds_shrink`:
  framed points in the section over the boundary are in standard position after a shrink.
* `Skein.RelFibred.IsStandardEnds.isChartCollar_flatCollar`: the collar bands of standard ends
  whose charts are small are collars in one chart of `W`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

/-! ### Local diffeomorphisms of the line -/

/-- A smooth function on `[-1, 1]` with nowhere vanishing derivative is, near `0`, a local
diffeomorphism of the line: it agrees on an open neighbourhood of `0` inside `(-1, 1)` with a
local homeomorphism which is smooth in both directions. -/
theorem exists_openPartialHomeomorph_of_contDiffOn {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Icc (-1) 1))
    (hG' : ∀ t ∈ Icc (-1 : ℝ) 1, derivWithin G (Icc (-1) 1) t ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, (0 : ℝ) ∈ e.source ∧ e.source ⊆ Ioo (-1) 1 ∧
      (∀ t ∈ e.source, e t = G t) ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have hat : ∀ t ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ ∞ G t := fun t ht =>
    hG.contDiffAt (Icc_mem_nhds ht.1 ht.2)
  have hder : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt G (deriv G t) t ∧ deriv G t ≠ 0 := fun t ht => by
    refine ⟨((hat t ht).differentiableAt (by simp)).hasDerivAt, ?_⟩
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hG' t (Ioo_subset_Icc_self ht)
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e₀ : OpenPartialHomeomorph ℝ ℝ :=
    (hat 0 h0).toOpenPartialHomeomorph G ((hder 0 h0).1.hasFDerivAt_equiv (hder 0 h0).2) hn
  have h0e : (0 : ℝ) ∈ e₀.source :=
    (hat 0 h0).mem_toOpenPartialHomeomorph_source ((hder 0 h0).1.hasFDerivAt_equiv (hder 0 h0).2) hn
  refine ⟨e₀.restrOpen (Ioo (-1) 1) isOpen_Ioo, ⟨h0e, h0⟩, fun t ht => ht.2, fun t _ => rfl,
    fun t ht => ((hat t ht.2).congr_of_eventuallyEq ?_).contDiffWithinAt, fun y hy => ?_⟩
  · exact Filter.Eventually.of_forall fun t => rfl
  · have hy' : y ∈ (e₀.restrOpen (Ioo (-1) 1) isOpen_Ioo).target := hy
    have hsrc := (e₀.restrOpen (Ioo (-1) 1) isOpen_Ioo).map_target hy'
    exact (OpenPartialHomeomorph.contDiffAt_symm_deriv _ (hder _ hsrc.2).2 hy' (hder _ hsrc.2).1
      (hat _ hsrc.2)).contDiffWithinAt

/-! ### Charts of the closed half-plane -/

section HalfPlane

/-- A map of the closed half-plane into itself which is given on the points of a set `S` of the
plane by a map of the plane which is smooth on `S`, is smooth there. -/
theorem contMDiffOn_halfSpace_of_coe {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hg : ContDiffOn ℝ ∞ g S)
    {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} (hf : ∀ z, z.1 ∈ S → (f z).1 = g z.1) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ f (Subtype.val ⁻¹' S) := by
  have hnn : ∀ z : EuclideanHalfSpace 2, z.1 ∈ S → 0 ≤ g z.1 0 := fun z hz => by
    rw [← hf z hz]
    exact (f z).2
  have h : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (fun z : EuclideanHalfSpace 2 => (𝓡∂ 2).symm (g z.1))
      (Subtype.val ⁻¹' S) :=
    (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp
      (hg.contMDiffOn.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2)).contMDiffOn fun _ hx => hx)
      fun z hz => by
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact hnn z hz
  refine h.congr fun z hz => Subtype.ext ?_
  rw [hf z hz, SurfaceDiagram.coe_symm_of_nonneg (hnn z hz)]

/-- The map `(x, y) ↦ (a x, d f (c y))` of the plane is continuous where `f` is. -/
theorem continuousOn_stretch (a c d : ℝ) {f : ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fun v : EuclideanSpace ℝ (Fin 2) => !₂[a * v 0, d * f (c * v 1)])
      {v | c * v 1 ∈ S} := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn
    (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact continuousOn_const.mul (hf.comp (by fun_prop) fun v hv => hv)

/-- The map `(x, y) ↦ (a x, d f (c y))` of the plane is smooth where `f` is. -/
theorem contDiffOn_stretch (a c d : ℝ) {f : ℝ → ℝ} {S : Set ℝ} (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => !₂[a * v 0, d * f (c * v 1)])
      {v | c * v 1 ∈ S} := by
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact contDiffOn_const.mul (hf.comp (by fun_prop) fun v hv => hv)

/-- The chart `(x, y) ↦ (a x, e (c y))` of the closed half-plane, for `a > 0`, `c ≠ 0` and a
local homeomorphism `e` of the line.  Its inverse is `(x, y) ↦ (x / a, e⁻¹ y / c)`. -/
noncomputable def stretchChart (a c : ℝ) (ha : 0 < a) (hc : c ≠ 0)
    (e : OpenPartialHomeomorph ℝ ℝ) :
    OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) where
  toFun z := ⟨!₂[a * z.1 0, e (c * z.1 1)], by
    simp only [Fin.isValue, Matrix.cons_val_zero]
    exact mul_nonneg ha.le z.2⟩
  invFun w := ⟨!₂[a⁻¹ * w.1 0, c⁻¹ * e.symm (w.1 1)], by
    simp only [Fin.isValue, Matrix.cons_val_zero]
    exact mul_nonneg (inv_pos.2 ha).le w.2⟩
  source := {z | c * z.1 1 ∈ e.source}
  target := {w | w.1 1 ∈ e.target}
  map_source' z hz := by
    simp only [Fin.isValue, mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact e.map_source hz
  map_target' w hw := by
    simp only [Fin.isValue, mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_inv_cancel_left₀ hc]
    exact e.map_target hw
  left_inv' z hz := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · simp [ha.ne']
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [e.left_inv hz, inv_mul_cancel_left₀ hc]
  right_inv' w hw := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · simp [ha.ne']
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mul_inv_cancel_left₀ hc, e.right_inv hw]
  open_source := e.open_source.preimage (by fun_prop)
  open_target := e.open_target.preimage (by fun_prop)
  continuousOn_toFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h : ContinuousOn (fun z : EuclideanHalfSpace 2 => !₂[a * z.1 0, 1 * e (c * z.1 1)])
        {z | c * z.1 1 ∈ e.source} :=
      (continuousOn_stretch a c 1 e.continuousOn).comp continuous_subtype_val.continuousOn
        fun _ hz => hz
    simp only [one_mul] at h
    exact h
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h : ContinuousOn
        (fun w : EuclideanHalfSpace 2 => !₂[a⁻¹ * w.1 0, c⁻¹ * e.symm (1 * w.1 1)])
        {w | 1 * w.1 1 ∈ e.target} :=
      (continuousOn_stretch a⁻¹ 1 c⁻¹ e.continuousOn_symm).comp
        continuous_subtype_val.continuousOn fun _ hz => hz
    simp only [one_mul] at h
    exact h

variable {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0) (e : OpenPartialHomeomorph ℝ ℝ)

/-- The domain of the chart `stretchChart a c ha hc e`. -/
theorem mem_stretchChart_source {z : EuclideanHalfSpace 2} :
    z ∈ (stretchChart a c ha hc e).source ↔ c * z.1 1 ∈ e.source :=
  Iff.rfl

/-- The coordinates of the image of a point under the chart `stretchChart a c ha hc e`. -/
theorem coe_stretchChart_apply (z : EuclideanHalfSpace 2) :
    (stretchChart a c ha hc e z).1 = !₂[a * z.1 0, e (c * z.1 1)] :=
  rfl

/-- The chart `stretchChart a c ha hc e` is smooth if `e` is. -/
theorem contMDiffOn_stretchChart (he : ContDiffOn ℝ ∞ e e.source) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (stretchChart a c ha hc e) (stretchChart a c ha hc e).source :=
  contMDiffOn_halfSpace_of_coe (contDiffOn_stretch a c 1 he) fun z _ => by
    rw [coe_stretchChart_apply, one_mul]

/-- The inverse of the chart `stretchChart a c ha hc e` is smooth if the inverse of `e` is. -/
theorem contMDiffOn_stretchChart_symm (he : ContDiffOn ℝ ∞ e.symm e.target) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (stretchChart a c ha hc e).symm
      (stretchChart a c ha hc e).target := by
  have h := contMDiffOn_halfSpace_of_coe (contDiffOn_stretch a⁻¹ 1 c⁻¹ he)
    (f := (stretchChart a c ha hc e).symm) fun z _ => by
      rw [one_mul]
      rfl
  refine h.mono fun w hw => ?_
  rw [mem_preimage, mem_ofPred_eq, one_mul]
  exact hw

/-- For a local homeomorphism `e` of the line defined at `0` and an open subset `T` of the
closed half-plane containing the point `(0, e 0)`, the charts `(x, y) ↦ (δ x, e (δ y))` with
`δ` small carry the half disc of radius `2` into `T`. -/
theorem exists_stretchChart_mem (h0 : (0 : ℝ) ∈ e.source)
    {T : Set (EuclideanHalfSpace 2)} (hT : IsOpen T) {z₀ : EuclideanHalfSpace 2}
    (hz₀ : z₀.1 = !₂[0, e 0]) (hz₀T : z₀ ∈ T) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧ ∀ w : EuclideanHalfSpace 2, ‖w.1‖ < 2 →
      w ∈ (stretchChart δ δ hδ hδ.ne' e).source ∧ stretchChart δ δ hδ hδ.ne' e w ∈ T := by
  set S₁ := stretchChart 1 1 one_pos one_ne_zero e with hS₁
  have hA : IsOpen (S₁.source ∩ S₁ ⁻¹' T) := S₁.isOpen_inter_preimage hT
  have h0A : (0 : EuclideanHalfSpace 2) ∈ S₁.source ∩ S₁ ⁻¹' T := by
    have h1 : (1 : ℝ) * (0 : EuclideanHalfSpace 2).1 1 = 0 := by
      rw [one_mul]
      rfl
    refine ⟨by rw [hS₁, mem_stretchChart_source, h1]; exact h0, ?_⟩
    have h2 : S₁ 0 = z₀ := by
      refine Subtype.ext ?_
      rw [hz₀, hS₁, coe_stretchChart_apply, h1]
      congr 2
    rw [mem_preimage, h2]
    exact hz₀T
  obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.1 hA
  have h0O : (0 : EuclideanSpace ℝ (Fin 2)) ∈ O := by
    have : (0 : EuclideanHalfSpace 2) ∈ Subtype.val ⁻¹' O := by rw [hOA]; exact h0A
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO 0 h0O
  have hδ : 0 < min 1 (ε / 2) := by positivity
  refine ⟨min 1 (ε / 2), hδ, min_le_left _ _, fun w hw => ?_⟩
  have hz : (0 : ℝ) ≤ (min 1 (ε / 2) • w.1) 0 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hδ.le w.2
  have hmem : (⟨min 1 (ε / 2) • w.1, hz⟩ : EuclideanHalfSpace 2) ∈ S₁.source ∩ S₁ ⁻¹' T := by
    rw [← hOA]
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul, Real.norm_of_nonneg hδ.le]
    calc min 1 (ε / 2) * ‖w.1‖ ≤ ε / 2 * ‖w.1‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < ε := by nlinarith [norm_nonneg w.1]
  obtain ⟨h1, h2⟩ := hmem
  have h3 : (1 : ℝ) * (min 1 (ε / 2) • w.1) 1 = min 1 (ε / 2) * w.1 1 := by
    rw [one_mul, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [mem_stretchChart_source]
    rw [hS₁, mem_stretchChart_source, h3] at h1
    exact h1
  · have h4 : S₁ ⟨min 1 (ε / 2) • w.1, hz⟩ = stretchChart _ _ hδ hδ.ne' e w := by
      refine Subtype.ext ?_
      rw [hS₁, coe_stretchChart_apply, coe_stretchChart_apply, h3, one_mul, PiLp.smul_apply,
        smul_eq_mul]
    rw [← h4]
    exact h2

end HalfPlane

/-! ### Arcs in the section over the boundary -/

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A smooth arc with nowhere vanishing velocity in the boundary of a surface, inside the domain
of a chart, has in this chart the coordinates `(0, G t)` for a smooth function `G` with nowhere
vanishing derivative. -/
theorem exists_boundary_coordinate {γ : ℝ → F} (b : F)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc (-1) 1))
    (hγ' : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc (-1) 1) t ≠ 0)
    (hγb : ∀ t ∈ Icc (-1 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (γ t))
    (hγc : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ (chartAt (EuclideanHalfSpace 2) b).source) :
    ∃ G : ℝ → ℝ, ContDiffOn ℝ ∞ G (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, derivWithin G (Icc (-1) 1) t ≠ 0) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, (chartAt (EuclideanHalfSpace 2) b (γ t)).1 = !₂[0, G t] := by
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => extChartAt (𝓡∂ 2) b (γ t) with hf
  have hfsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ f (Icc (-1) 1) :=
    (contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := b)).comp hγ hγc
  have hfc : ContDiffOn ℝ ∞ f (Icc (-1) 1) := contMDiffOn_iff_contDiffOn.1 hfsm
  have hf0 : ∀ t ∈ Icc (-1 : ℝ) 1, f t 0 = 0 := fun t ht =>
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (hγc t ht)).1 (hγb t ht)
  have hG : ContDiffOn ℝ ∞ (fun t => f t 1) (Icc (-1) 1) := (contDiffOn_piLp (p := 2)).1 hfc 1
  have hfG : ∀ t ∈ Icc (-1 : ℝ) 1, f t = f t 1 • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    intro t ht
    ext i
    fin_cases i
    · simpa using hf0 t ht
    · simp
  have hmaps : MapsTo f (Icc (-1) 1) (extChartAt (𝓡∂ 2) b).target := fun t ht =>
    (extChartAt (𝓡∂ 2) b).map_source (by rw [extChartAt_source]; exact hγc t ht)
  refine ⟨fun t => f t 1, hG, fun t ht h0 => ?_, fun t ht => ?_⟩
  · have hfd : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f (Icc (-1) 1) t ≠ 0 := by
      refine mfderivWithin_ne_zero_of_comp (g := (extChartAt (𝓡∂ 2) b).symm)
        (S := (extChartAt (𝓡∂ 2) b).target) (J' := 𝓡∂ 2) ht ?_ ?_ hmaps ?_
      · exact (contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) (n := ∞) b _
          (hmaps ht)).mdifferentiableWithinAt (by simp)
      · exact (hfsm t ht).mdifferentiableWithinAt (by simp)
      · have heq : EqOn ((extChartAt (𝓡∂ 2) b).symm ∘ f) γ (Icc (-1) 1) := fun u hu =>
          (extChartAt (𝓡∂ 2) b).left_inv (by rw [extChartAt_source]; exact hγc u hu)
        rw [mfderivWithin_congr_of_mem heq ht]
        exact hγ' t ht
    apply hfd
    rw [mfderivWithin_eq_zero_iff_derivWithin]
    have hd : HasDerivWithinAt (fun t => f t 1) (derivWithin (fun t => f t 1) (Icc (-1) 1) t)
        (Icc (-1) 1) t := (hG.differentiableOn (by simp) t ht).hasDerivWithinAt
    have hd' : HasDerivWithinAt f (derivWithin (fun t => f t 1) (Icc (-1) 1) t •
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) (Icc (-1) 1) t :=
      (hd.smul_const _).congr_of_mem hfG ht
    rw [hd'.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht), h0, zero_smul]
  · have h1 : (chartAt (EuclideanHalfSpace 2) b (γ t)).1 = f t := rfl
    rw [h1]
    ext i
    fin_cases i
    · simpa using hf0 t ht
    · simp

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {p : W → F} {s : F → W}

/-- A boundary arc of the total space which lies in the section over the boundary of the
surface is, after a shrink about its centre, the edge of the collar band of a smooth half-plane
chart of the surface; the image of the chart contains the half disc of radius `2` and its
domain lies in a given neighbourhood of the point under the centre. -/
theorem exists_isSmoothChart_collarBand [IsManifold I ∞ W]
    (hps : Fibred.IsSectioned I (𝓡∂ 2) p s) {α : ℝ → W} (hα : IsFramedArc I ∅ α)
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, α t ∈ s '' (𝓡∂ 2).boundary F) {U : Set F} (hU : IsOpen U)
    (hbU : p (α 0) ∈ U) :
    ∃ (δ : ℝ) (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)), 0 < δ ∧ δ ≤ 1 ∧
      SurfaceDiagram.IsSmoothChart (𝓡∂ 2) χ ∧
      {z : EuclideanHalfSpace 2 | ‖z.1‖ < 2} ⊆ χ.target ∧ χ.source ⊆ U ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, α (δ * t) = RelFibred.collarBand s χ (0, t) := by
  set b := p (α 0) with hbdef
  set c := chartAt (EuclideanHalfSpace 2) b with hcdef
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hγs : ∀ t ∈ Icc (-1 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (p (α t)) ∧ s (p (α t)) = α t := by
    intro t ht
    obtain ⟨y, hy, hyt⟩ := hb t ht
    have : p (α t) = y := by rw [← hyt, hps.proj_section]
    rw [this]
    exact ⟨hy, hyt⟩
  have hV : IsOpen (c.source ∩ U) := c.open_source.inter hU
  have hbV : b ∈ c.source ∩ U := ⟨mem_chart_source _ b, hbU⟩
  -- a first shrink brings the arc over the domain of the chart
  have hγc : ContinuousOn (p ∘ α) (Icc (-1) 1) :=
    hps.contMDiff_proj.continuous.comp_continuousOn hα.1.continuousOn
  obtain ⟨δ₁, hδ₁, hδ₁1, hδ₁V⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, p (α (δ₁ * t)) ∈ c.source ∩ U := by
    have hcat : ContinuousAt (p ∘ α) 0 :=
      (hγc 0 h00).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have hpre : (p ∘ α) ⁻¹' (c.source ∩ U) ∈ 𝓝 (0 : ℝ) := hcat (hV.mem_nhds hbV)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
    refine ⟨min 1 (ε / 2), by positivity, min_le_left _ _, fun t ht => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity)]
    have ht1 : |t| ≤ 1 := abs_le.2 ht
    calc min 1 (ε / 2) * |t| ≤ ε / 2 * 1 :=
          mul_le_mul (min_le_right _ _) ht1 (abs_nonneg _) (by positivity)
      _ < ε := by linarith
  have hφ₁ : IsSubArcParam fun t => δ₁ * t := by
    have := IsSubArcParam.affine (c := δ₁) (d := 0) hδ₁ (by linarith) (by linarith)
    simpa using this
  have hα₁ : IsFramedArc I ∅ (α ∘ fun t => δ₁ * t) := hα.comp hφ₁
  set γ : ℝ → F := fun t => p (α (δ₁ * t)) with hγdef
  have hγsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc (-1) 1) :=
    hps.contMDiff_proj.comp_contMDiffOn hα₁.1
  have hγ' : ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc (-1) 1) t ≠ 0 := by
    intro t ht
    refine mfderivWithin_ne_zero_of_comp (g := s) (S := univ) (J' := I) ht ?_ ?_
      (mapsTo_univ _ _) ?_
    · exact (hps.contMDiff_section.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    · exact (hγsm t ht).mdifferentiableWithinAt (by simp)
    · have heq : EqOn (s ∘ γ) (α ∘ fun t => δ₁ * t) (Icc (-1) 1) := fun u hu =>
        (hγs _ (hφ₁.2.2 hu)).2
      rw [mfderivWithin_congr_of_mem heq ht]
      exact hα₁.2.1 t ht
  obtain ⟨G, hG, hG', hGc⟩ := exists_boundary_coordinate b hγsm hγ'
    (fun t ht => (hγs _ (hφ₁.2.2 ht)).1) (fun t ht => (hδ₁V t ht).1)
  obtain ⟨e, he0, hesrc, heG, hesm, hesm'⟩ := exists_openPartialHomeomorph_of_contDiffOn hG hG'
  have hT : IsOpen (c '' (c.source ∩ U)) := c.isOpen_image_of_subset_source hV inter_subset_left
  have hcb : (c b).1 = !₂[0, e 0] := by
    have h := hGc 0 h00
    rw [hγdef] at h
    simp only [mul_zero] at h
    rw [heG 0 he0]
    exact h
  obtain ⟨δ, hδ, hδ1, hδT⟩ := exists_stretchChart_mem e he0 hT hcb (mem_image_of_mem c hbV)
  set S := stretchChart δ δ hδ hδ.ne' e with hS
  have hχsrc : ((c.restrOpen U hU).trans S.symm).source ⊆ c.source ∩ U := fun y hy => hy.1
  have hχtgt : ∀ w, w ∈ ((c.restrOpen U hU).trans S.symm).target ↔
      w ∈ S.source ∧ S w ∈ c.target ∧ c.symm (S w) ∈ U := fun w => Iff.rfl
  refine ⟨δ₁ * δ, (c.restrOpen U hU).trans S.symm, by positivity, ?_, ⟨?_, ?_⟩, ?_,
    hχsrc.trans inter_subset_right, ?_⟩
  · calc δ₁ * δ ≤ 1 * 1 := mul_le_mul hδ₁1 hδ1 hδ.le (by norm_num)
      _ = 1 := one_mul 1
  · have h1 : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (S.symm ∘ c)
        ((c.restrOpen U hU).trans S.symm).source :=
      (contMDiffOn_stretchChart_symm hδ hδ.ne' e hesm').comp
        ((contMDiffOn_chart (I := 𝓡∂ 2) (n := ∞) (x := b)).mono fun y hy => (hχsrc hy).1)
        fun y hy => hy.2
    exact h1
  · have h1 : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (c.symm ∘ S)
        ((c.restrOpen U hU).trans S.symm).target :=
      (contMDiffOn_chart_symm (I := 𝓡∂ 2) (n := ∞) (x := b)).comp
        ((contMDiffOn_stretchChart hδ hδ.ne' e hesm).mono fun w hw => ((hχtgt w).1 hw).1)
        fun w hw => ((hχtgt w).1 hw).2.1
    exact h1
  · intro w hw
    obtain ⟨h1, v, hv, hvw⟩ := hδT w hw
    refine (hχtgt w).2 ⟨h1, ?_, ?_⟩
    · rw [← hvw]
      exact c.map_source hv.1
    · rw [← hvw, c.left_inv hv.1]
      exact hv.2
  · intro t ht
    have hw : ‖(RelFibred.halfPoint 0 t).1‖ < 2 := by
      have h1 : ‖(RelFibred.halfPoint 0 t).1‖ = |t| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [RelFibred.halfPoint, Real.sqrt_sq_eq_abs]
      rw [h1]
      exact lt_of_le_of_lt (abs_le.2 ht) (by norm_num)
    have hτe : δ * t ∈ e.source := by
      have h1 := (hδT _ hw).1
      rw [mem_stretchChart_source] at h1
      have hp1 : (RelFibred.halfPoint 0 t).1 1 = t := by simp [RelFibred.halfPoint]
      rwa [hp1] at h1
    have hτ : δ * t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hesrc hτe)
    have hSw : S (RelFibred.halfPoint 0 t) = c (γ (δ * t)) := by
      have hp0 : (RelFibred.halfPoint 0 t).1 0 = 0 := by simp [RelFibred.halfPoint]
      have hp1 : (RelFibred.halfPoint 0 t).1 1 = t := by simp [RelFibred.halfPoint]
      refine Subtype.ext ?_
      rw [hGc _ hτ, hS, coe_stretchChart_apply, hp0, hp1, heG _ hτe, mul_zero]
    have h2 : RelFibred.collarBand s ((c.restrOpen U hU).trans S.symm) (0, t) =
        s (c.symm (S (RelFibred.halfPoint 0 t))) := rfl
    rw [h2, hSw, c.left_inv (hδ₁V _ hτ).1, (hγs _ (hφ₁.2.2 hτ)).2, mul_assoc]

/-- **Standard ends after a shrink.**  Let `p : W → F` be a smooth map with a smooth section
`s` over a surface `F` with boundary.  Framed points of `W` whose arcs lie in the section over
the boundary of `F` become, after shrinking each arc about its centre, framed points in standard
position with respect to suitable half-plane charts of `F`.  The charts can be chosen so small
that the section over the domain of each of them lies in the domain of the chart of `W` at the
centre of the framed point. -/
theorem exists_isStandardEnds_shrink_of_isSectioned [IsManifold I ∞ W] [T2Space W]
    (hps : Fibred.IsSectioned I (𝓡∂ 2) p s) {k : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ)
    (hb : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ s '' (𝓡∂ 2).boundary F) :
    ∃ (δ : Fin k → ℝ) (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)),
      (∀ i, 0 < δ i ∧ δ i ≤ 1) ∧ IsFramedPoints I univ (fun i t => ξ i (δ i * t)) ∧
      RelFibred.IsStandardEnds s (fun i t => ξ i (δ i * t)) χ ∧
      ∀ i, s '' (χ i).source ⊆ (chartAt H (ξ i 0)).source := by
  have hinj : Function.Injective s := fun x y h => by
    rw [← hps.proj_section x, h, hps.proj_section]
  have hsc : Continuous s := hps.contMDiff_section.continuous
  have : T2Space F := T2Space.of_injective_continuous hinj hsc
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hξ' := isFramedPoints_univ_iff.1 hξ
  have hcentre : ∀ i, s (p (ξ i 0)) = ξ i 0 := fun i => by
    obtain ⟨y, -, hy⟩ := hb i 0 h00
    rw [← hy, hps.proj_section]
  have hbinj : Function.Injective fun i => p (ξ i 0) := fun i j h => by
    by_contra hij
    refine hξ'.2 i j hij 0 h00 0 h00 ?_
    rw [← hcentre i, ← hcentre j]
    exact congrArg s h
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range fun i => p (ξ i 0)).t2_separation
  choose δ χ hδ0 hδ1 hχsm hχball hχsrc hχeq using fun i =>
    exists_isSmoothChart_collarBand hps (hξ'.1 i) (hb i)
      ((hU (p (ξ i 0))).2.inter (((chartAt H (ξ i 0)).open_source).preimage hsc))
      ⟨(hU (p (ξ i 0))).1, by
        rw [mem_preimage, hcentre i]
        exact mem_chart_source H (ξ i 0)⟩
  refine ⟨δ, χ, fun i => ⟨hδ0 i, hδ1 i⟩, ?_, ⟨hχsm, hχball, fun i j hij => ?_, hχeq⟩, ?_⟩
  · have hφ : ∀ j, IsSubArcParam fun t => δ j * t := fun j => by
      have := IsSubArcParam.affine (c := δ j) (d := 0) (hδ0 j) (by linarith [hδ1 j])
        (by linarith [hδ1 j])
      simpa using this
    exact hξ.comp_univ hφ
  · exact (hUd (mem_range_self i) (mem_range_self j) (hbinj.ne hij)).mono
      (fun y hy => (hχsrc i hy).1) fun y hy => (hχsrc j hy).1
  · rintro i _ ⟨y, hy, rfl⟩
    exact (hχsrc i hy).2

/-- **Standard ends after a shrink**, for a bundle of intervals with zero section over a surface
with boundary: framed points whose arcs lie in the zero section over the boundary of the surface
become, after shrinking each arc about its centre, framed points in standard position, with
charts so small that the zero section over the domain of each of them lies in the domain of the
chart of `W` at the centre of the framed point. -/
theorem exists_isStandardEnds_shrink [IsManifold I ∞ W] [T2Space W]
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {k : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ)
    (hb : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ s '' (𝓡∂ 2).boundary F) :
    ∃ (δ : Fin k → ℝ) (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)),
      (∀ i, 0 < δ i ∧ δ i ≤ 1) ∧ IsFramedPoints I univ (fun i t => ξ i (δ i * t)) ∧
      RelFibred.IsStandardEnds s (fun i t => ξ i (δ i * t)) χ ∧
      ∀ i, s '' (χ i).source ⊆ (chartAt H (ξ i 0)).source :=
  exists_isStandardEnds_shrink_of_isSectioned hps.isSectioned hξ hb

/-- **The collar bands of standard ends are chart collars.**  For framed points in standard
position whose charts are so small that the zero section over the domain of each of them lies
in the domain of one chart of `W`, the flat collar of the `i`-th chart, read in that chart of
`W`, is a collar of the whole `i`-th framed point. -/
theorem RelFibred.IsStandardEnds.isChartCollar_flatCollar [IsManifold I ∞ W]
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {k : ℕ} {ξ : Fin k → ℝ → W}
    {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hst : RelFibred.IsStandardEnds s ξ χ) (i : Fin k) {x₀ : W}
    (hsrc : s '' (χ i).source ⊆ (chartAt H x₀).source) :
    IsChartCollar I ξ i x₀ (-1) 1 fun q => extChartAt I x₀ (flatCollar s (χ i) 1 q) := by
  have htarget : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      HalfPlaneBand.pt σ t ∈ (χ i).target := by
    intro σ hσ t ht
    refine hst.ball_subset i ?_
    have h1 : ‖(HalfPlaneBand.pt σ t).1‖ ^ 2 = σ ^ 2 + t ^ 2 := by
      rw [HalfPlaneBand.pt_val, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [max_eq_left hσ.1]
    have h2 : ‖(HalfPlaneBand.pt σ t).1‖ ^ 2 < 2 ^ 2 := by
      rw [h1]
      nlinarith [hσ.1, hσ.2, ht.1, ht.2]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2
  refine hps.isChartCollar_flatCollar (hst.isSmoothChart i).1 (hst.isSmoothChart i).2
    (by norm_num) le_rfl le_rfl one_pos htarget (fun σ hσ t ht => ?_) fun t ht => ?_
  · exact hsrc ⟨_, (χ i).map_target (htarget σ hσ t ht), rfl⟩
  · rw [hst.apply_eq i t ht]
    change s ((χ i).symm (RelFibred.halfPoint 0 t)) = s ((χ i).symm (HalfPlaneBand.pt 0 t))
    congr 2
    exact Subtype.ext (HalfPlaneBand.pt_val 0 t).symm

end Skein
