/-
The conjugate of a Spin^c structure of a four-manifold.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.TangentSection
import Mathlib.LinearAlgebra.Orientation

/-!
# Conjugate `Spin^c` structures

In dimension four `J` and `-J` induce the same orientation, so `(J, P) ↦ (-J, P)` is an involution
of the pairs that respects homology.  Along a boundary piece the complex tangencies stay the same
plane field with the other orientation, so the conjugate structure restricts for the reversed
orientation of the piece to the same class of normal fields.

## Main definitions

* `FloerAnalysis.AlmostComplexPair.conjugate`: the pair `(-J, P)`.
* `FloerAnalysis.SpinCStructure.conjugate`: the conjugate structure.

## Main results

* `FloerAnalysis.RestrictsTo.conjugate`: its restriction for the reversed orientation.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace FloerAnalysis

/-- Changing the signs of the basis vectors by units multiplies the orientation by the inverse of
their product, read on any numbering. -/
theorem orientation_reindex_unitsSMul {V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (b : Basis (Fin n) ℝ V) (w : Fin n → ℝˣ) (e : Fin n ≃ Fin m) :
    ((b.unitsSMul w).reindex e).orientation = (∏ i, w i)⁻¹ • (b.reindex e).orientation := by
  have hr : (b.unitsSMul w).reindex e = (b.reindex e).unitsSMul fun i => w (e.symm i) :=
    Basis.eq_of_apply_eq fun i => by simp [Basis.unitsSMul_apply]
  rw [hr, Basis.orientation_unitsSMul, e.symm.prod_comp]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- The negative of a continuous family of almost complex structures is one, for the same
orientation. -/
theorem IsAlmostComplexFamilyOn.neg {U : Set X}
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hH : IsAlmostComplexFamilyOn oX U H) :
    IsAlmostComplexFamilyOn oX U fun t x => -H t x := by
  refine ⟨Manifold.continuousOn_tangent_neg (p := fun p : ℝ × TangentBundle (𝓡∂ 4) X => p.2.1)
    (σ := fun p => H p.1 p.2.1 p.2.2) hH.1, fun t ht x hx => ⟨fun v => ?_, fun b hb1 hb3 => ?_⟩⟩
  · simp [(hH.2 t ht x hx).1 v]
  · have h := (hH.2 t ht x hx).2 (b.unitsSMul ![1, -1, 1, -1]) ?_ ?_
    · rw [orientation_reindex_unitsSMul] at h
      rw [← h]
      simp [Fin.prod_univ_four]
    · simp [Basis.unitsSMul_apply, hb1]
    · simp [Basis.unitsSMul_apply, hb3]

namespace AlmostComplexPair

/-- The *conjugate pair* `(-J, P)`. -/
def conjugate (S : AlmostComplexPair oX) : AlmostComplexPair oX where
  punctures := S.punctures
  isInterior := S.isInterior
  J x := -S.J x
  eq_zero p hp := by rw [S.eq_zero p hp, neg_zero]
  isAlmostComplex := S.isAlmostComplex.neg

/-- Conjugates of homologous pairs are homologous. -/
theorem Homologous.conjugate {S S' : AlmostComplexPair oX} (h : S.Homologous S') :
    S.conjugate.Homologous S'.conjugate := by
  obtain ⟨C, H, hC, hsub, hH, hend⟩ := h
  exact ⟨C, fun t x => -H t x, hC, hsub, hH.neg, fun x hx =>
    ⟨congrArg Neg.neg (hend x hx).1, congrArg Neg.neg (hend x hx).2⟩⟩

end AlmostComplexPair

/-- The *conjugate* `Spin^c` structure, the class of `(-J, P)`. -/
def SpinCStructure.conjugate : SpinCStructure oX → SpinCStructure oX :=
  Quot.map AlmostComplexPair.conjugate fun _ _ => AlmostComplexPair.Homologous.conjugate

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- A positive normal of the complex tangencies of `J` is one of those of `-J` for the reversed
orientation. -/
theorem IsPositiveNormal.conjugate
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {v : ∀ y : Y, TangentSpace (𝓡 3) y} (h : IsPositiveNormal oY j J v) :
    IsPositiveNormal (-oY) j (fun x => -J x) v := by
  intro y
  obtain ⟨h1, h2⟩ := h y
  refine ⟨fun w hw => h1 (-w) ?_, fun b hb0 hb => ?_⟩
  · rw [map_neg, ← hw]
    simp
  · have h3 := h2 (b.unitsSMul ![1, 1, -1]) ?_ ?_
    · rw [orientation_reindex_unitsSMul] at h3
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul] at h3
      rw [inv_neg, inv_one, Module.Ray.units_smul_of_neg _ (by norm_num)] at h3
      rw [Manifold.Orientation.neg_toFun, ← h3]
      exact (_root_.Orientation.neg_neg_eq _).symm
    · simp [Basis.unitsSMul_apply, hb0]
    · simp [Basis.unitsSMul_apply, ← hb]

/-- **The conjugate structure restricts to the same class for the reversed orientation.** -/
theorem RestrictsTo.conjugate {s : SpinCStructure oX} {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (h : RestrictsTo oY j s t) : RestrictsTo (-oY) j s.conjugate t := by
  obtain ⟨hj, S, rfl, v, hv, hn, ht⟩ := h
  exact ⟨hj, S.conjugate, rfl, v, hv, hn.conjugate, ht⟩

end FloerAnalysis

end
