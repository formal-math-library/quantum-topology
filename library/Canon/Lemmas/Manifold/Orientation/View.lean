/-
Looking along a tangent vector of an oriented 3-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Views of the tangent spaces of an oriented 3-manifold

A tangent space of an oriented 3-manifold can be looked at from the tip of a vector in it.  What one
sees is an oriented plane, the quotient by the line of the vector.

## Main definitions

* `Manifold.Orientation.IsPositiveBasis o v`: the tangent vectors `v i` form a positive basis.
* `Manifold.Orientation.IsView o P V`: the linear map `V` to the plane is the view from the tip of
  the tangent vector `P`.

## Main results

* `Manifold.Orientation.IsPositiveBasis.eventually`: vectors that form a positive basis do so
  nearby.
* `Manifold.Orientation.exists_isView`: there are views.
* `Manifold.Orientation.IsView.isPositiveBasis_iff`: the view shows which vectors form a positive
  basis with the one along which one looks.
-/

open scoped Manifold Topology ComplexConjugate
open Set Module

noncomputable section

namespace Manifold

section Linear

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- In a three-dimensional space every non-zero vector is the last vector of a positive basis. -/
theorem exists_basis_apply_two_eq (h : finrank ℝ W = 3) {w : W} (hw : w ≠ 0)
    (o : _root_.Orientation ℝ W (Fin 3)) :
    ∃ c : Basis (Fin 3) ℝ W, c.orientation = o ∧ c 2 = w := by
  obtain ⟨b, hb⟩ := exists_linearIndependent_cons_of_lt_finrank (R := ℝ) (v := ![w])
    (linearIndependent_unique_iff.2 hw) (by lia)
  obtain ⟨a, ha⟩ := exists_linearIndependent_cons_of_lt_finrank hb (by lia)
  let c := basisOfLinearIndependentOfCardEqFinrank ha (by simp [h])
  have hc : c 2 = w := by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  rcases c.orientation_eq_or_eq_neg o with ho | ho
  · exact ⟨c, ho.symm, hc⟩
  · refine ⟨c.unitsSMul (Function.update 1 0 (-1)), ?_, ?_⟩
    · rw [c.orientation_neg_single, ho]
    · simp [Basis.unitsSMul_apply, hc]

/-- The determinant of two vectors with the last vector of a basis is that of their images in the
plane, to which the basis is mapped as `1`, `i` and `0`. -/
theorem det_vecCons_eq (c : Basis (Fin 3) ℝ W) {L : W →ₗ[ℝ] ℂ} (h₀ : L (c 0) = 1)
    (h₁ : L (c 1) = Complex.I) (h₂ : L (c 2) = 0) (a b : W) :
    c.det ![a, b, c 2] = (conj (L a) * L b).im := by
  have hL : ∀ w, L w = ⟨c.repr w 0, c.repr w 1⟩ := fun w => by
    nth_rw 1 [← c.sum_repr w]
    rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, h₀, h₁, h₂]
    apply Complex.ext <;> simp
  rw [Basis.det_apply, Matrix.det_fin_three, hL, hL]
  simp [Basis.toMatrix_apply]
  ring

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ} {o : Orientation I M}

namespace Orientation

/-- The tangent vectors `v i` at a point form a positive basis of the tangent space. -/
def IsPositiveBasis (o : Orientation I M) {x : M} (v : Fin k → TangentSpace I x) : Prop :=
  ∃ (b : Basis (Fin k) ℝ (TangentSpace I x)) (h : k = finrank ℝ E),
    (b.reindex (finCongr h)).orientation = o.toFun x ∧ ⇑b = v

/-- Positive bases have positive determinants with respect to each other. -/
theorem IsPositiveBasis.iff_det_pos {x : M} {b : Basis (Fin k) ℝ (TangentSpace I x)}
    (hb : o.IsPositiveBasis b) {v : Fin k → TangentSpace I x} :
    o.IsPositiveBasis v ↔ 0 < b.det v := by
  obtain ⟨c, h, ho, hc⟩ := hb
  obtain rfl : c = b := DFunLike.coe_injective hc
  subst h
  have hr : ∀ (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (h' : finrank ℝ E = finrank ℝ E),
      b.reindex (finCongr h') = b := fun b h' => by simp
  rw [hr] at ho
  constructor
  · rintro ⟨b, h', hb, rfl⟩
    rw [hr] at hb
    exact (c.orientation_eq_iff_det_pos b).1 (ho.trans hb.symm)
  · intro h
    obtain ⟨hli, hsp⟩ := c.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 h.ne')
    refine ⟨Basis.mk hli hsp.ge, rfl, ?_, Basis.coe_mk hli hsp.ge⟩
    rw [hr, ← ho, eq_comm, c.orientation_eq_iff_det_pos, Basis.coe_mk]
    exact h

/-- **Vectors that form a positive basis do so nearby.** -/
theorem IsPositiveBasis.eventually {X : Type*} [TopologicalSpace X] {s : Set X} {x₀ : X} {p : X → M}
    (hp : ContinuousWithinAt p s x₀) {v : ∀ x, Fin k → TangentSpace I (p x)}
    (hv : ∀ i, ContinuousWithinAt (fun x => (⟨p x, v x i⟩ : TangentBundle I M)) s x₀)
    (h : o.IsPositiveBasis (v x₀)) : ∀ᶠ x in 𝓝[s] x₀, o.IsPositiveBasis (v x) := by
  obtain ⟨b, hk, ho, hb⟩ := h
  have hbp : o.IsPositiveBasis b := ⟨b, hk, ho, rfl⟩
  have hc : ContinuousWithinAt
      (fun x i => (tangentCoordChange I (p x) (p x₀) (p x) (v x i) : E)) s x₀ :=
    continuousWithinAt_pi.2 fun i => (FiberBundle.continuousWithinAt_totalSpace E
      (fun x => (⟨p x, v x i⟩ : TangentBundle I M))).1 (hv i) |>.2
  have hd := (continuous_basis_det (E := E) b).continuousAt.comp_continuousWithinAt hc
  have h0 : (0 : ℝ) < b.det fun i => (tangentCoordChange I (p x₀) (p x₀) (p x₀) (v x₀ i) : E) := by
    have h1 : (fun i => (tangentCoordChange I (p x₀) (p x₀) (p x₀) (v x₀ i) : E)) = v x₀ :=
      funext fun i => tangentCoordChange_self (mem_extChartAt_source _)
    rw [h1, ← hb, b.det_self]
    exact one_pos
  filter_upwards [hp.eventually (o.locally_const (p x₀)), hd.eventually (lt_mem_nhds h0)]
    with x ⟨A, hA, hAo⟩ hx
  have h2 : o.IsPositiveBasis fun i => A (v x i) := hbp.iff_det_pos.2 (by simp only [hA]; exact hx)
  obtain ⟨c, h', hco, hc⟩ := h2
  refine ⟨c.map A.symm, h', ?_, funext fun i => ?_⟩
  · have h3 : (c.map A.symm).reindex (finCongr h') = (c.reindex (finCongr h')).map A.symm :=
      DFunLike.ext _ _ fun i => by simp
    rw [h3, Basis.orientation_map, hco, ← hAo, ← _root_.Orientation.map_symm,
      Equiv.symm_apply_apply]
  · rw [Basis.map_apply, hc]
    exact A.symm_apply_apply _

/-- The linear map `V` shows the tangent space at the point of `P` as it is seen from the tip of the
vector of `P`: this vector is seen as `0`, and two vectors that form a positive basis with it are
seen as `1` and `i`. -/
def IsView (o : Orientation I M) (P : TangentBundle I M) (V : TangentSpace I P.proj →L[ℝ] ℂ) :
    Prop :=
  ∃ a b : TangentSpace I P.proj,
    o.IsPositiveBasis ![a, b, P.2] ∧ V a = 1 ∧ V b = Complex.I ∧ V P.2 = 0

/-- A tangent space of an oriented 3-manifold can be looked at from the tip of any of its
vectors. -/
theorem exists_isView (o : Orientation I M) (hE : finrank ℝ E = 3) {P : TangentBundle I M}
    (h : P.2 ≠ 0) : ∃ V, o.IsView P V := by
  have hT : finrank ℝ (TangentSpace I P.proj) = 3 := hE
  have : FiniteDimensional ℝ (TangentSpace I P.proj) := .of_finrank_pos (by lia)
  have : ContinuousSMul ℝ (TangentSpace I P.proj) := inferInstanceAs (ContinuousSMul ℝ E)
  have : T2Space (TangentSpace I P.proj) := inferInstanceAs (T2Space E)
  obtain ⟨c, ho, hc⟩ := exists_basis_apply_two_eq hT h
    (_root_.Orientation.reindex ℝ _ (finCongr hE) (o.toFun P.proj))
  refine ⟨(c.constr ℝ ![1, Complex.I, 0]).toContinuousLinearMap, c 0, c 1, ⟨c, hE.symm, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [Basis.orientation_reindex, ho, ← finCongr_symm, ← _root_.Orientation.reindex_symm]
    exact Equiv.symm_apply_apply _ _
  · rw [← hc]
    funext i
    fin_cases i <;> rfl
  · simp
  · simp
  · rw [← hc]
    simp

/-- The view from the tip of a vector shows which vectors form a positive basis with it. -/
theorem IsView.isPositiveBasis_iff {P : TangentBundle I M} {V : TangentSpace I P.proj →L[ℝ] ℂ}
    (h : o.IsView P V) (a b : TangentSpace I P.proj) :
    o.IsPositiveBasis ![a, b, P.2] ↔ 0 < (conj (V a) * V b).im := by
  obtain ⟨a₀, b₀, ⟨c, hk, ho, hc⟩, ha₀, hb₀, h₀⟩ := h
  have hc2 : c 2 = P.2 := by rw [hc]; rfl
  rw [IsPositiveBasis.iff_det_pos ⟨c, hk, ho, rfl⟩, ← hc2,
    det_vecCons_eq c (L := V) (by rw [hc]; exact ha₀) (by rw [hc]; exact hb₀)
      (by rw [hc]; exact h₀)]
  rfl

/-- Every point of the plane is seen. -/
theorem IsView.surjective {P : TangentBundle I M} {V : TangentSpace I P.proj →L[ℝ] ℂ}
    (h : o.IsView P V) : Function.Surjective V := fun z => by
  obtain ⟨a, b, -, ha, hb, -⟩ := h
  refine ⟨z.re • a + z.im • b, ?_⟩
  rw [map_add, map_smul, map_smul, ha, hb]
  apply Complex.ext <;> simp

end Orientation

end Manifold

end
