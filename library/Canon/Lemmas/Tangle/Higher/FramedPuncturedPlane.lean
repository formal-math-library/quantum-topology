import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Lemmas.Tangle.Higher.GaussExamples
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The punctured plane with two framings

The punctured plane, the group of units of the complex numbers with its manifold structure as an
open subset of the plane, has many framings: every continuous family `a` of non-zero complex
numbers gives the framing that sends a tangent vector `v` at `z` to `v * a z`.  Two of them are
the flat framing, `a z = 1`, which is the framing of the plane by itself restricted to the open
subset, and the invariant framing, `a z = z⁻¹`, which is invariant under the multiplication of
the group.

The unit circle is a framed submanifold of the punctured plane for the invariant framing: its
Gauss map is constant, at the real axis.  For the flat framing it is not: the Gauss map sends `z`
to the line through `z` and has degree two.  So the framing of the ambient manifold decides
whether a submanifold can be framed.

## Main results

* `HigherTangle.isLocalEquationAt_units_iff`, `HigherTangle.tangentSpaceAt_units`: local
  equations and tangent spaces of a subset of the group of units of a complete normed algebra are
  those of the subset of the algebra.
* `HigherTangle.continuous_tangentBundle_units_snd`,
  `HigherTangle.continuous_tangentBundle_units_mk`: the tangent bundle of the group of units is
  trivial.
* `HigherTangle.StableFraming.unitsMul`: the framing of the punctured plane by a family of units.
* `HigherTangle.nonempty_framing_unitsInv_circle`: the unit circle is framed for the invariant
  framing.
* `HigherTangle.isEmpty_framing_unitsFlat_circle`: the unit circle is not framed for the flat
  framing.
-/

open scoped Manifold ContDiff Topology

open Bundle

namespace HigherTangle

/-! ### The group of units of a complete normed algebra as a manifold -/

section Units

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Every chart of the group of units is the inclusion into the algebra. -/
theorem extChartAt_units_apply (x y : Rˣ) : extChartAt 𝓘(ℝ, R) x y = (y : R) :=
  rfl

/-- The charts of the group of units have the set of invertible elements as their target. -/
theorem extChartAt_units_target (x : Rˣ) :
    (extChartAt 𝓘(ℝ, R) x).target = Set.range (Units.val : Rˣ → R) := by
  simp [extChartAt]

/-- The inverse of a chart of the group of units sends an invertible element to itself. -/
theorem coe_extChartAt_units_symm (x : Rˣ) {z : R} (hz : z ∈ Set.range (Units.val : Rˣ → R)) :
    (((extChartAt 𝓘(ℝ, R) x).symm z : Rˣ) : R) = z :=
  (extChartAt 𝓘(ℝ, R) x).right_inv (by rwa [extChartAt_units_target])

/-- The local equations at a unit `x` of the part of a subset `S` of the algebra that lies in the
group of units are the local equations of `S` at `x` in the algebra. -/
theorem isLocalEquationAt_units_iff {S : Set R} {x : Rˣ} {c : ℕ} {F : R → Fin c → ℝ} :
    IsLocalEquationAt 𝓘(ℝ, R) (Units.val ⁻¹' S) x F ↔
      HigherBord.IsLocalEquation S (x : R) F := by
  have hopen : IsOpen (Set.range (Units.val : Rˣ → R)) := Units.isOpenEmbedding_val.isOpen_range
  have hpre : (extChartAt 𝓘(ℝ, R) x).symm ⁻¹' (Units.val ⁻¹' S) ∩
      Set.range (Units.val : Rˣ → R) = S ∩ Set.range (Units.val : Rˣ → R) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      rw [coe_extChartAt_units_symm x h2] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [coe_extChartAt_units_symm x h2]
      exact ⟨h1, h2⟩
  simp only [IsLocalEquationAt, HigherBord.IsLocalEquation, extChartAt_units_apply,
    extChartAt_units_target, hpre, modelWithCornersSelf_coe, Set.range_id,
    posTangentConeAt_univ, Set.mem_univ, true_and, Function.Surjective]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨U, hU, hxU, h⟩
    refine ⟨Set.range (Units.val : Rˣ → R) ∩ U, hopen.inter hU, ⟨⟨x, rfl⟩, hxU⟩, ?_⟩
    rw [← Set.inter_assoc, ← Set.inter_assoc]
    exact h
  · rintro ⟨U, hU, hxU, h⟩
    refine ⟨U, hU, hxU, ?_⟩
    rw [Set.inter_right_comm S, Set.inter_right_comm (F ⁻¹' {0}), h]

/-- The tangent space at a unit `x` of the part of a subset `S` of the algebra that lies in the
group of units is the tangent space of `S` at `x` in the algebra. -/
theorem tangentSpaceAt_units [FiniteDimensional ℝ R] (S : Set R) (x : Rˣ) :
    tangentSpaceAt 𝓘(ℝ, R) (Units.val ⁻¹' S) x = HigherBord.tangentSpace S (x : R) := by
  refine Submodule.ext fun (v : R) => ?_
  have h := mem_tangentSpaceAt_iff (I := 𝓘(ℝ, R)) (M₀ := Units.val ⁻¹' S) (x := x) (v := v)
  simp only [isLocalEquationAt_units_iff, extChartAt_units_apply] at h
  exact h.trans HigherBord.mem_tangentSpace_iff.symm

/-- Every chart of the tangent bundle of the group of units sends a tangent vector to its base
point and itself. -/
theorem chartAt_tangentBundle_units_apply (p q : TangentBundle 𝓘(ℝ, R) Rˣ) :
    chartAt (ModelProd R R) p q = ((q.1 : R), q.2) := by
  have h : chartAt (ModelProd R R) p q = ((q.1 : R),
      fderivWithin ℝ ((extChartAt 𝓘(ℝ, R) q.1) ∘ (extChartAt 𝓘(ℝ, R) q.1).symm)
        (Set.range 𝓘(ℝ, R)) (extChartAt 𝓘(ℝ, R) q.1 q.1) q.2) := rfl
  have eq_nhd : ((extChartAt 𝓘(ℝ, R) q.1) ∘ (extChartAt 𝓘(ℝ, R) q.1).symm)
      =ᶠ[𝓝[Set.range 𝓘(ℝ, R)] (extChartAt 𝓘(ℝ, R) q.1 q.1)] id :=
    Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin q.1)
      (fun _ => (extChartAt 𝓘(ℝ, R) q.1).right_inv)
  have hd : fderivWithin ℝ ((extChartAt 𝓘(ℝ, R) q.1) ∘ (extChartAt 𝓘(ℝ, R) q.1).symm)
      (Set.range 𝓘(ℝ, R)) (extChartAt 𝓘(ℝ, R) q.1 q.1) = ContinuousLinearMap.id ℝ R := by
    rw [eq_nhd.fderivWithin_eq
      ((extChartAt 𝓘(ℝ, R) q.1).right_inv (mem_extChartAt_target q.1))]
    exact fderivWithin_id (𝓘(ℝ, R).uniqueDiffOn _ (Set.mem_range_self _))
  rw [h, hd]
  rfl

/-- Every chart of the tangent bundle of the group of units is defined everywhere. -/
theorem chartAt_tangentBundle_units_source (p : TangentBundle 𝓘(ℝ, R) Rˣ) :
    (chartAt (ModelProd R R) p).source = Set.univ := by
  ext q
  simp [TangentBundle.mem_chart_source_iff]

/-- A tangent vector of the group of units, as an element of the algebra, depends continuously
on the point of the tangent bundle. -/
theorem continuous_tangentBundle_units_snd :
    Continuous fun p : TangentBundle 𝓘(ℝ, R) Rˣ => (p.2 : R) := by
  let p₀ : TangentBundle 𝓘(ℝ, R) Rˣ := ⟨1, (0 : R)⟩
  have hc : Continuous (chartAt (ModelProd R R) p₀) := by
    rw [← continuousOn_univ, ← chartAt_tangentBundle_units_source p₀]
    exact (chartAt (ModelProd R R) p₀).continuousOn
  have h2 : Continuous fun p : TangentBundle 𝓘(ℝ, R) Rˣ => (chartAt (ModelProd R R) p₀ p).2 :=
    continuous_snd.comp hc
  simpa only [chartAt_tangentBundle_units_apply] using h2

/-- A map into the tangent bundle of the group of units is continuous as soon as its base point
and its vector, as an element of the algebra, are. -/
theorem continuous_tangentBundle_units_mk {Y : Type*} [TopologicalSpace Y] {f : Y → Rˣ}
    {g : Y → R} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => (⟨f y, g y⟩ : TangentBundle 𝓘(ℝ, R) Rˣ) := by
  let p₀ : TangentBundle 𝓘(ℝ, R) Rˣ := ⟨1, (0 : R)⟩
  have he := (chartAt (ModelProd R R) p₀).isOpenEmbedding
    (chartAt_tangentBundle_units_source p₀)
  rw [he.isInducing.continuous_iff]
  have : (chartAt (ModelProd R R) p₀ : TangentBundle 𝓘(ℝ, R) Rˣ → ModelProd R R) ∘
      (fun y => (⟨f y, g y⟩ : TangentBundle 𝓘(ℝ, R) Rˣ)) = fun y => ((f y : R), g y) := by
    funext y
    exact chartAt_tangentBundle_units_apply _ _
  rw [this]
  exact (Units.continuous_val.comp hf).prodMk hg

end Units

/-! ### Framings of the punctured plane -/

section PuncturedPlane

/-- The framing of the punctured plane given by a continuous family `a` of non-zero complex
numbers: the tangent vector `v` at the point `z` goes to `v * a z`. -/
noncomputable def StableFraming.unitsMul (a : ℂˣ → ℂˣ) (ha : Continuous a) :
    StableFraming 𝓘(ℝ, ℂ) ℂˣ (Fin 0 → ℝ) ℂ :=
  ⟨fun z => (ContinuousLinearEquiv.prodUnique ℝ ℂ (Fin 0 → ℝ)).trans
      ((ContinuousLinearEquiv.unitsEquivAut ℂ (a z)).restrictScalars ℝ),
    (continuous_tangentBundle_units_snd.comp continuous_fst).mul
      (Units.continuous_val.comp (ha.comp
        ((FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ) (M := ℂˣ))).comp continuous_fst))),
    (continuous_tangentBundle_units_mk continuous_fst
      (continuous_snd.mul (Units.continuous_val.comp
        (continuous_inv.comp (ha.comp continuous_fst))))).prodMk continuous_const⟩

/-- The value of the framing by a family of units. -/
theorem StableFraming.unitsMul_apply (a : ℂˣ → ℂˣ) (ha : Continuous a) (z : ℂˣ) (v : ℂ)
    (w : Fin 0 → ℝ) :
    (StableFraming.unitsMul a ha).1 z (v, w) = v * a z :=
  rfl

/-- The invariant framing of the punctured plane: the tangent vector `v` at `z` goes to
`v * z⁻¹`. -/
noncomputable def StableFraming.unitsInv : StableFraming 𝓘(ℝ, ℂ) ℂˣ (Fin 0 → ℝ) ℂ :=
  StableFraming.unitsMul (fun z => z⁻¹) continuous_inv

/-- The flat framing of the punctured plane, the restriction of the framing of the plane by
itself: the tangent vector `v` at `z` goes to `v`. -/
noncomputable def StableFraming.unitsFlat : StableFraming 𝓘(ℝ, ℂ) ℂˣ (Fin 0 → ℝ) ℂ :=
  StableFraming.unitsMul (fun _ => 1) continuous_const

/-- The Gauss plane, for the framing of the punctured plane by a family `a` of units, of the
part of a subset `S` of the plane that lies in the punctured plane: the orthogonal complement of
the tangent space of `S` multiplied by `a z`. -/
theorem StableFraming.gaussPlane_unitsMul (a : ℂˣ → ℂˣ) (ha : Continuous a) (S : Set ℂ)
    (z : ℂˣ) :
    (StableFraming.unitsMul a ha).gaussPlane (Units.val ⁻¹' S) z =
      ((HigherBord.tangentSpace S (z : ℂ)).map
        (((ContinuousLinearEquiv.unitsEquivAut ℂ (a z)).restrictScalars ℝ : ℂ ≃L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ))ᗮ := by
  have h : ((tangentSpaceAt 𝓘(ℝ, ℂ) (Units.val ⁻¹' S) z).prod ⊤).map
      ((StableFraming.unitsMul a ha).1 z :
        TangentSpace 𝓘(ℝ, ℂ) z × (Fin 0 → ℝ) →ₗ[ℝ] ℂ) =
      (HigherBord.tangentSpace S (z : ℂ)).map
        (((ContinuousLinearEquiv.unitsEquivAut ℂ (a z)).restrictScalars ℝ : ℂ ≃L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) := by
    rw [← tangentSpaceAt_units]
    ext u
    simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, and_true, Prod.exists]
    constructor
    · rintro ⟨v, w, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, 0, hv, rfl⟩
  rw [StableFraming.gaussPlane, h]

/-- Multiplication by a complex number `z` of norm one preserves orthogonality to the real
axis: `w * z` is orthogonal to `z` exactly when `w` is orthogonal to `1`. -/
theorem inner_mul_self_eq {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    inner ℝ z (w * z) = inner ℝ (1 : ℂ) w := by
  have hn : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    linarith
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, map_one]
  linear_combination w.re * hn

/-- The Gauss plane of the unit circle for the invariant framing of the punctured plane is the
real axis, at every point. -/
theorem StableFraming.gaussPlane_unitsInv_circle {z : ℂˣ} (hz : ‖(z : ℂ)‖ = 1) :
    StableFraming.unitsInv.gaussPlane (Units.val ⁻¹' Metric.sphere (0 : ℂ) 1) z =
      ℝ ∙ (1 : ℂ) := by
  rw [StableFraming.unitsInv, StableFraming.gaussPlane_unitsMul, tangentSpace_circle hz]
  have h : ((ℝ ∙ (z : ℂ))ᗮ).map
      (((ContinuousLinearEquiv.unitsEquivAut ℂ z⁻¹).restrictScalars ℝ : ℂ ≃L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) = (ℝ ∙ (1 : ℂ))ᗮ := by
    ext w
    simp only [Submodule.mem_map, Submodule.mem_orthogonal_singleton_iff_inner_right]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [← inner_mul_self_eq hz]
      have : (((ContinuousLinearEquiv.unitsEquivAut ℂ z⁻¹).restrictScalars ℝ : ℂ ≃L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) v * (z : ℂ) = v := by
        show v * ((z⁻¹ : ℂˣ) : ℂ) * (z : ℂ) = v
        rw [mul_assoc, Units.inv_mul, mul_one]
      rw [this]
      exact hv
    · intro hw
      refine ⟨w * (z : ℂ), ?_, ?_⟩
      · rw [inner_mul_self_eq hz]
        exact hw
      · show w * (z : ℂ) * ((z⁻¹ : ℂˣ) : ℂ) = w
        rw [mul_assoc, Units.mul_inv, mul_one]
  rw [h, Submodule.orthogonal_orthogonal]

/-- The Gauss plane of the unit circle for the flat framing of the punctured plane is the line
through the point. -/
theorem StableFraming.gaussPlane_unitsFlat_circle {z : ℂˣ} (hz : ‖(z : ℂ)‖ = 1) :
    StableFraming.unitsFlat.gaussPlane (Units.val ⁻¹' Metric.sphere (0 : ℂ) 1) z =
      (StarProjection.lineProj ((z : ℂ) ^ 2)).range := by
  rw [StableFraming.unitsFlat, StableFraming.gaussPlane_unitsMul,
    ← orthogonal_tangentSpace_circle hz]
  congr 1
  ext w
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have : (((ContinuousLinearEquiv.unitsEquivAut ℂ 1).restrictScalars ℝ : ℂ ≃L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) v = v := by
      show v * ((1 : ℂˣ) : ℂ) = v
      rw [Units.val_one, mul_one]
    rw [this]
    exact hv
  · intro hw
    refine ⟨w, hw, ?_⟩
    show w * ((1 : ℂˣ) : ℂ) = w
    rw [Units.val_one, mul_one]

/-! ### The unit circle -/

/-- The unit circle is a framed submanifold of the punctured plane with its invariant framing,
in codimension one and with the real axis as base line: its Gauss map is constant. -/
theorem nonempty_framing_unitsInv_circle :
    Nonempty (Framing StableFraming.unitsInv 1 (Units.val ⁻¹' Metric.sphere (0 : ℂ) 1)
      (ℝ ∙ (1 : ℂ))) := by
  have h1 : (StarProjection.lineProj (1 : ℂ)).range = ℝ ∙ (1 : ℂ) := by
    have := range_lineProj_sq (z := (1 : ℂ)) (by simp)
    rwa [one_pow] at this
  refine ⟨{
    isSubmanifold := fun x hx => ⟨circleEq, isLocalEquationAt_units_iff.mpr
      (isLocalEquation_circle (mem_sphere_zero_iff_norm.1 hx))⟩
    toFun := fun _ _ => ⟨StarProjection.lineProj 1,
      StarProjection.isStarProjection_lineProj (by simp),
      StarProjection.finrank_range_lineProj (by simp)⟩
    continuous_toFun := continuous_const
    map_zero := fun x => h1.trans
      (StableFraming.gaussPlane_unitsInv_circle (mem_sphere_zero_iff_norm.1 x.2)).symm
    map_one := fun _ => h1 }⟩

/-- The unit circle is not a framed submanifold of the punctured plane with its flat framing,
whatever the base line: its Gauss map, which sends `z` to the line through `z`, winds twice
around the circle of lines of the plane.  So whether a submanifold can be framed depends on the
framing of the ambient manifold. -/
theorem isEmpty_framing_unitsFlat_circle (P₀ : Submodule ℝ ℂ) :
    IsEmpty (Framing StableFraming.unitsFlat 1 (Units.val ⁻¹' Metric.sphere (0 : ℂ) 1) P₀) := by
  have hne : ∀ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ≠ 0 := fun z h => by
    have := mem_sphere_zero_iff_norm.1 z.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  let toM : Metric.sphere (0 : ℂ) 1 → ↥(Units.val ⁻¹' Metric.sphere (0 : ℂ) 1) := fun z =>
    ⟨Units.mk0 (z : ℂ) (hne z), z.2⟩
  have htoM : Continuous toM := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.isEmbedding_val₀.isInducing.continuous_iff]
    exact continuous_subtype_val
  refine ⟨fun F => not_exists_homotopy_lineProj_sq
    ⟨fun p => (F.toFun (toM p.1) p.2).1, (F.toFun (toM ⟨1, by simp⟩) 1).1,
      continuous_subtype_val.comp
        (F.continuous_toFun.comp ((htoM.comp continuous_fst).prodMk continuous_snd)),
      fun p => (F.toFun (toM p.1) p.2).2.1, fun z => ?_, fun z => ?_⟩⟩
  · have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    refine (ContinuousLinearMap.IsStarProjection.ext_iff (F.toFun (toM z) 0).2.1
      (StarProjection.isStarProjection_lineProj (by simp [hz]))).mpr ?_
    exact (F.map_zero (toM z)).trans (StableFraming.gaussPlane_unitsFlat_circle hz)
  · exact (ContinuousLinearMap.IsStarProjection.ext_iff (F.toFun (toM z) 1).2.1
      (F.toFun (toM ⟨1, by simp⟩) 1).2.1).mpr
        ((F.map_one (toM z)).trans (F.map_one (toM ⟨1, by simp⟩)).symm)

end PuncturedPlane

end HigherTangle
