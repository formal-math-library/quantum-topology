/-
The tangent space of the blow-up at a point and its Sobolev norms.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PathOperator
import Canon.Lemmas.MonopoleFloer.Signs.ZeroDirection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair

/-!
# The tangent space of the blow-up

The variations `(b, t, η)` which are tangent to the blow-up at a point `c = (a, r, φ)` are a vector
space, and so are those which are tangent to the gauge orbit.  The Sobolev norms of a variation are
those of the pair `(b, η + t φ)` which holds it, up to constants.

## Main definitions

* `RefinedNotions.Monopole.tangentSpace he hc`: the smooth tangent space.
* `RefinedNotions.Monopole.orbitSpace he u c`: the tangent space of the gauge orbit.
* `RefinedNotions.Monopole.tangentNorm e k v`: the Sobolev norm of order `k`.
* `RefinedNotions.Monopole.heldPair c`: the pairs which hold the variations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions.Monopole

section Pairs

variable {Y : Type*}

/-- The pair `(b, η + t φ)` which holds the variation `(b, t, η)` at the point `(a, r, φ)`. -/
def heldPair (c : BlownUp Y) : Tangent Y →ₗ[ℝ] MonopoleFloer.Field Y where
  toFun v := (v.1, v.2.2 + v.2.1 • c.spinor)
  map_add' v w := Prod.ext rfl (by
    simp only [Prod.snd_add, Prod.fst_add]
    module)
  map_smul' r v := Prod.ext rfl (by
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]
    module)

end Pairs

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) {c : BlownUp Y}

variable (e) in
/-- The Sobolev norm of order `k` of the variation `(b, t, η)`: that of the pair `(b, η)` and the
absolute value of `t`. -/
def tangentNorm (k : ℕ) (v : Tangent Y) : ℝ :=
  fieldNorm e k (v.1, v.2.2) + |v.2.1|

variable (c) in
omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The variations which are tangent to the gauge orbit. -/
def orbitSpace : Submodule ℝ (Tangent Y) where
  carrier := {v | IsOrbitTangent (e := e) he u c v}
  zero_mem' := ⟨0, contMDiff_const, (gaugeDirection_zero c).symm⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, (gaugeDirection_add c hf hg).symm⟩
  smul_mem' := by
    rintro r _ ⟨f, hf, rfl⟩
    exact ⟨r • f, (r • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hf,
      (gaugeDirection_smul c r hf).symm⟩

variable [CompactSpace Y] (hc : IsConfiguration e c)

/-- The smooth tangent space of the blow-up at a point. -/
def tangentSpace : Submodule ℝ (Tangent Y) where
  carrier := {v | IsTangent e c v}
  zero_mem' := ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩
  add_mem' hv hw := by simpa using isTangent_add_smul he hc hv hw 1
  smul_mem' r v hv := by
    simpa using isTangent_add_smul he hc (v := 0) ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩ hv r

variable {v : Tangent Y}

omit [CompactSpace Y] in
/-- The pair held by a smooth variation is smooth. -/
theorem isSmoothField_heldPair (hc : IsConfiguration e c) (hv : IsTangent e c v) :
    IsSmoothField (heldPair c v) :=
  ⟨hv.1.1, hv.1.2.add ((v.2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2)⟩

omit [CompactSpace Y] in
/-- The pair which holds the variation held by a pair. -/
theorem heldPair_toTangent (x : MonopoleFloer.Field Y) : heldPair c (toTangent e c x) = x :=
  Prod.ext rfl (funext fun _ => sub_add_cancel _ _)

variable {he u} in
include hc in
omit [CompactSpace Y] in
/-- Gauge directions are tangent to the blow-up. -/
theorem isTangent_of_isOrbitTangent
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u))
    (hv : IsOrbitTangent (e := e) he u c v) : IsTangent e c v := by
  obtain ⟨f, hf, rfl⟩ := hv
  exact ⟨isSmoothField_gaugeDirection he hn hc.1 hf, integral_inner_gaugeDirection c f⟩

include he hc in
/-- The variation held by the pair of a tangent variation. -/
theorem toTangent_heldPair (hv : IsTangent e c v) : toTangent e c (heldPair c v) = v :=
  toTangent_of_isTangent he hc hv

include he hc in
/-- The norm of a pair is bounded by that of the variation. -/
theorem exists_fieldNorm_heldPair_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, IsTangent e c v →
    fieldNorm e k (heldPair c v) ≤ C * tangentNorm e k v := by
  have hφ : IsSmoothField ((0, c.spinor) : MonopoleFloer.Field Y) := ⟨contMDiff_const, hc.1.2⟩
  have h0 (x : MonopoleFloer.Field Y) : 0 ≤ fieldNorm e k x := Real.sqrt_nonneg _
  refine ⟨1 + fieldNorm e k (0, c.spinor), add_nonneg zero_le_one (h0 _), fun v hv => ?_⟩
  have h1 : heldPair c v = (v.1, v.2.2) + v.2.1 • (0, c.spinor) :=
    Prod.ext (by simp [heldPair]) rfl
  have h2 := fieldNorm_add_le he k hv.1 (isSmoothField_smul hφ v.2.1)
  rw [← h1, fieldNorm_smul he k hφ] at h2
  refine h2.trans ?_
  have h3 := h0 (0, c.spinor)
  have h4 := h0 (v.1, v.2.2)
  have h5 := abs_nonneg v.2.1
  rw [tangentNorm]
  nlinarith [mul_nonneg h3 h4]

include he hc in
/-- The norm of a variation is bounded by that of the pair. -/
theorem exists_tangentNorm_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, IsTangent e c v →
    tangentNorm e k v ≤ C * fieldNorm e k (heldPair c v) := by
  have hφ : IsSmoothField ((0, c.spinor) : MonopoleFloer.Field Y) := ⟨contMDiff_const, hc.1.2⟩
  have h0 (k : ℕ) (x : MonopoleFloer.Field Y) : 0 ≤ fieldNorm e k x := Real.sqrt_nonneg _
  set A := fieldNorm e k (0, c.spinor)
  set B := fieldNorm e 0 (0, c.spinor)
  refine ⟨1 + B * (A + 1), add_nonneg zero_le_one (mul_nonneg (h0 0 _)
    (add_nonneg (h0 k _) zero_le_one)), fun v hv => ?_⟩
  have hx := isSmoothField_heldPair hc hv
  have h1 : (v.1, v.2.2) = heldPair c v + (-v.2.1) • (0, c.spinor) := by
    refine Prod.ext (by simp [heldPair]) ?_
    simp only [heldPair, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.smul_snd]
    module
  have h2 := fieldNorm_add_le he k hx (isSmoothField_smul hφ (-v.2.1))
  rw [← h1, fieldNorm_smul he k hφ, abs_neg] at h2
  have h3 : |v.2.1| ≤ B * fieldNorm e k (heldPair c v) := by
    have h4 : v.2.1 = fieldInner e (0, c.spinor) (heldPair c v) := by
      conv_lhs => rw [← toTangent_of_isTangent he hc hv]
      simp [fieldInner, heldPair, toTangent]
    rw [h4]
    exact (abs_fieldInner_le he hφ hx).trans (mul_le_mul_of_nonneg_left
      (fieldNorm_mono (Nat.zero_le k) _) (h0 0 _))
  have h4 : 0 ≤ A := h0 k _
  rw [tangentNorm]
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

include he in
/-- Smooth variations of norm zero are zero. -/
theorem eq_zero_of_tangentNorm_le (hv : IsTangent e c v) {k : ℕ} (h : tangentNorm e k v ≤ 0) :
    v = 0 := by
  have h0 (k : ℕ) (x : MonopoleFloer.Field Y) : 0 ≤ fieldNorm e k x := Real.sqrt_nonneg _
  have h1 := abs_nonneg v.2.1
  rw [tangentNorm] at h
  have h2 : fieldNorm e 0 (v.1, v.2.2) = 0 := le_antisymm
    ((fieldNorm_mono (Nat.zero_le k) _).trans (by linarith)) (h0 0 _)
  have h3 := abs_fieldInner_le he hv.1 hv.1
  rw [h2, mul_zero] at h3
  have h4 := eq_zero_of_fieldInner_self he hv.1 (abs_nonpos_iff.1 h3)
  exact Prod.ext (congrArg (fun x : MonopoleFloer.Field Y => x.1) h4)
    (Prod.ext (abs_nonpos_iff.1 (by linarith [h0 k (v.1, v.2.2)]))
      (congrArg (fun x : MonopoleFloer.Field Y => x.2) h4))

end RefinedNotions.Monopole
