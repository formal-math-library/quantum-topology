import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.CellWallExists
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ShellLevel
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Retractions of the shell onto a wall

A cylinder in the shell, closed there, whose circles go once round the axis is a retract of the
shell: the height and the logarithm of the deviation of the angle extend by Tietze.

## Main results

* `Canon.Smoothing.exists_shellRetraction`
* `Canon.Smoothing.nonempty_cellWall_of_chart`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A closed cylinder in the shell with one circle keeping its angle has a retraction. -/
theorem exists_cylinder_retraction {f : C(ℝ × Circle, shellCylinder)} (hf : IsClosedEmbedding f)
    {t₀ : ℝ} (h₀ : ∀ z, shellAngle (f (t₀, z)) = z) :
    ∃ r : C(shellCylinder, ℝ × Circle), ∀ q, r (f q) = q := by
  have hang : Continuous fun x : shellCylinder ↦ shellAngle x :=
    continuousOn_shellAngle.comp_continuous continuous_subtype_val
      fun x ↦ pos_of_mem_shellCylinder x.2
  let u : C(ℝ × Circle, Circle) := ⟨fun q ↦ shellAngle (f q) / q.2, by
    have := hang.comp f.continuous
    fun_prop⟩
  let H : C(I × (ℝ × Circle), Circle) :=
    ⟨fun p ↦ u (t₀ + (p.1 : ℝ) * (p.2.1 - t₀), p.2.2), u.continuous.comp (by fun_prop)⟩
  have H0 : ∀ q, H (0, q) = Circle.exp ((ContinuousMap.const (ℝ × Circle) (0 : ℝ)) q) :=
    fun q ↦ by simp [H, u, h₀]
  let θ : C(ℝ × Circle, ℝ) := (Circle.isCoveringMap_exp.liftHomotopy H (.const _ 0) H0).comp
    ⟨fun q ↦ (1, q), by fun_prop⟩
  have hθ : ∀ q, Circle.exp (θ q) = shellAngle (f q) / q.2 := fun q ↦ by
    refine (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H (.const _ 0) H0) (1, q)).trans
      ?_
    simp [H, u]
  obtain ⟨T, hT⟩ := ContinuousMap.exists_extension' hf
    (⟨Prod.fst, continuous_fst⟩ : C(ℝ × Circle, ℝ))
  obtain ⟨Θ, hΘ⟩ := ContinuousMap.exists_extension' hf θ
  refine ⟨⟨fun x ↦ (T x, shellAngle x / Circle.exp (Θ x)), T.continuous.prodMk
    (hang.div' (Circle.exp.continuous.comp Θ.continuous))⟩, fun q ↦ ?_⟩
  refine Prod.ext (congrFun hT q) ?_
  show shellAngle (f q) / Circle.exp (Θ (f q)) = q.2
  rw [show Θ (f q) = θ q from congrFun hΘ q, hθ, div_div_cancel]

variable {N : Type*} [TopologicalSpace N]

/-- A wall with a chart that is the given map at an end is a retract of the image of the shell. -/
theorem exists_shellRetraction {e : E3 → N} (he : IsOpenEmbedding (shellCylinder.domRestrict e))
    {A : Set N} (hA : IsClosed (Subtype.val ⁻¹' A : Set (e '' shellCylinder)))
    (hAs : A ⊆ e '' shellCylinder) {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    {w : E3 → N}
    (hw : IsOpenEmbedding ((wallBand η).domRestrict w)) {t₀ : ℝ}
    (hwend : ∀ x, cylinderRadius x = 3 / 2 → x 0 = t₀ → w x = e x)
    (hwA : w '' {x | cylinderRadius x = 3 / 2} = A) :
    ∃ r : N → N, ContinuousOn r (e '' shellCylinder) ∧ MapsTo r (e '' shellCylinder) A ∧
      ∀ y ∈ A, r y = y := by
  classical
  let E : shellCylinder ≃ₜ range (shellCylinder.domRestrict e) := he.isEmbedding.toHomeomorph
  have hrange : range (shellCylinder.domRestrict e) = e '' shellCylinder := range_domRestrict _ _
  let P : ℝ × Circle → E3 := fun q ↦ shellPoint q.1 (3 / 2) q.2
  have hP : ∀ q, cylinderRadius (P q) = 3 / 2 := fun q ↦
    cylinderRadius_shellPoint (by norm_num) _ _
  have hPc : Continuous P := continuous_shellPoint.comp
    (by fun_prop : Continuous fun q : ℝ × Circle ↦ (q.1, (3 / 2 : ℝ), q.2))
  let W : ℝ × Circle → range (shellCylinder.domRestrict e) := fun q ↦
    ⟨w (P q), hrange ▸ hAs (hwA ▸ mem_image_of_mem w (hP q))⟩
  let c : ℝ × Circle → wallBand η := fun q ↦ ⟨P q, roundWall_subset_wallBand hη (hP q)⟩
  have hW : IsEmbedding W := by
    refine IsEmbedding.of_comp (hw.continuous.comp (hPc.subtype_mk fun q ↦ (c q).2) |>.subtype_mk _)
      continuous_subtype_val (hw.isEmbedding.comp (f := c) ?_)
    refine IsEmbedding.of_leftInverse (f := fun x : wallBand η ↦ ((x : E3) 0, shellAngle x))
      (fun q ↦ ?_)
      (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).prodMk ?_)
      (hPc.subtype_mk _)
    · exact Prod.ext (shellPoint_apply_zero q.1 (3 / 2) q.2)
        (shellAngle_shellPoint (by norm_num) _ _)
    · exact continuousOn_shellAngle.comp_continuous continuous_subtype_val fun x ↦
        show 0 < cylinderRadius x by
          linarith [(abs_lt.1 (show |cylinderRadius x - 3 / 2| < η from x.2)).1]
  have hWA : range W = Subtype.val ⁻¹' A := by
    ext y
    refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ hwA ▸ mem_image_of_mem w (hP q), fun hy ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := hwA.ge hy
    refine ⟨(x 0, shellAngle x), Subtype.ext ?_⟩
    show w (shellPoint (x 0) (3 / 2) (shellAngle x)) = y
    rw [← show cylinderRadius x = 3 / 2 from hx, shellPoint_coords (by rw [hx]; norm_num), hxy]
  have hWc : IsClosed (range W) := by
    rw [hWA]
    exact hA.preimage (continuous_subtype_val.subtype_mk fun y ↦ hrange ▸ y.2)
  let f : C(ℝ × Circle, shellCylinder) :=
    ⟨fun q ↦ E.symm (W q), E.symm.continuous.comp hW.continuous⟩
  have hf : IsClosedEmbedding f := E.symm.isClosedEmbedding.comp ⟨hW, hWc⟩
  have hfe : ∀ q, e (f q) = w (P q) := fun q ↦ congrArg Subtype.val (E.apply_symm_apply (W q))
  obtain ⟨r, hr⟩ := exists_cylinder_retraction hf (t₀ := t₀) fun z ↦ by
    have hmem : P (t₀, z) ∈ shellCylinder := shellPoint_mem z (by norm_num) (by norm_num)
    have h : (f (t₀, z) : E3) = P (t₀, z) := injOn_iff_injective.2 he.injective (f (t₀, z)).2 hmem
      ((hfe _).trans (hwend _ (hP _) (shellPoint_apply_zero _ _ _)))
    rw [h, shellAngle_shellPoint (by norm_num)]
  let ret : N → N := fun y ↦ if hy : y ∈ range (shellCylinder.domRestrict e) then
    w (P (r (E.symm ⟨y, hy⟩))) else y
  refine ⟨ret, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← hrange, continuousOn_iff_continuous_domRestrict]
    refine ((continuous_subtype_val.comp hW.continuous).comp
      (r.continuous.comp E.symm.continuous)).congr fun y ↦ ?_
    simp only [comp_apply, domRestrict_apply, ret, dif_pos y.2]
    rfl
  · rw [← hrange] at hy
    simp only [ret, dif_pos hy]
    exact hwA ▸ mem_image_of_mem w (hP _)
  · have hy' : y ∈ range (shellCylinder.domRestrict e) := hrange ▸ hAs hy
    obtain ⟨q, hq⟩ : (⟨y, hy'⟩ : range (shellCylinder.domRestrict e)) ∈ range W := hWA ▸ hy
    simp only [ret, dif_pos hy']
    rw [← hq, show E.symm (W q) = f q from rfl, hr]
    exact congrArg Subtype.val hq

section Chart

open scoped Manifold ContDiff

variable [ChartedSpace E3 N]

/-- A wall function with a chart of a band gives a cell wall: its zeros are a retract. -/
theorem nonempty_cellWall_of_chart {e : E3 → N} (he : IsOpenEmbedding (shellCylinder.domRestrict e))
    {H : N → ℝ} (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H (e '' shellCylinder))
    (hend : ∀ x ∈ shellCylinder, 2 ≤ |x 0| → H (e x) = cylinderRadius x - 3 / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ x ∈ shellCylinder,
      (cylinderRadius x ≤ 1 + δ → H (e x) < 0) ∧ (2 - δ ≤ cylinderRadius x → 0 < H (e x)))
    {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    {w : E3 → N} (hw : IsOpenEmbedding ((wallBand η).domRestrict w))
    (hwreg : wallBand η ⊆ regularSet w) (hwS : MapsTo w (wallBand η) (e '' shellCylinder))
    (hwend : ∀ x ∈ wallBand η, 11 / 5 ≤ |x 0| → w x = e x)
    (hwH : ∀ x ∈ wallBand η, H (w x) = cylinderRadius x - 3 / 2)
    (hwA : w '' {x | cylinderRadius x = 3 / 2} = shellZeros e H) : Nonempty (CellWall e) := by
  obtain ⟨r, hr, hrA, hrfix⟩ := exists_shellRetraction he (A := shellZeros e H)
    (by
      convert isClosed_eq (continuousOn_iff_continuous_domRestrict.1 hH.continuousOn)
        (continuous_const (y := (0 : ℝ))) using 1
      ext y
      exact and_iff_right y.2)
    (fun _ h ↦ h.1) hη hη2 hw (t₀ := 3) (fun x hx hx0 ↦ hwend x
      (roundWall_subset_wallBand hη hx) (by rw [hx0]; norm_num)) hwA
  exact nonempty_cellWall he hH hend hδ0 hδ hη hη2 hw hwreg hwS hwend hwH hwA hr hrA
    fun y hy h0 ↦ hrfix y ⟨hy, h0⟩

end Chart

end Canon.Smoothing
