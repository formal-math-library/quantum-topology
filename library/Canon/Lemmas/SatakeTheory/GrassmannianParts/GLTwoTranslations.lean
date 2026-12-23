import Canon.Lemmas.LanglandsSatake.GLTwoCentralPoint
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata

/-!
# The points of the diagonal loops of `GL₂`

A loop of `GL₂` with a diagonal matrix has the class of a translation `t^l`, and finitely many
translations have a point in the part of a level of the affine Grassmannian.  The loops
`[[1, c t⁻¹], [0, 1]]` have different classes.

## Main results

* `SatakeTheory.exists_class_eq_of_diagonal`
* `SatakeTheory.finite_translations`
* `SatakeTheory.class_line_injective`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry LanglandsStatement MatrixRealisation HopfPoint
open HopfAlgebra.GLTwoBorelTorus GLTwoSchubert
open scoped TensorProduct

namespace SatakeTheory

variable (k : Type) [Field k] [IsAlgClosed k]

/-- The loops `[[1, c t⁻¹], [0, 1]]` have different classes. -/
theorem class_line_injective : Function.Injective fun c : k =>
    loopQuotientPoint k (G k) (CommAlgCat.of k k) (line k k c) := by
  intro c c' h
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 h
  have h := congrArg (fun g : LoopGroup k (G k) k => ((loopMatrix k k g).val 0 1).coeff (-1)) hb
  simp only [map_mul, map_inv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
    toLoopGroup_matrix, line, MulEquiv.apply_symm_apply, unipotent] at h
  simp [PowerSeries.coeff_coe] at h
  linear_combination h

/-- The arc of `GL₂` with a diagonal matrix of units. -/
def diagonalArc (u v : (PowerSeries k)ˣ) : ArcGroup k (G k) k :=
  (GLTwo.matrixEquiv (k := k) (K := k) (R := PowerSeries k)).symm
    ⟨!![u, 0; 0, v], !![↑u⁻¹, 0; 0, ↑v⁻¹], by simp [Matrix.one_fin_two],
      by simp [Matrix.one_fin_two]⟩

omit [IsAlgClosed k] in
theorem diagonalArc_matrix (u v : (PowerSeries k)ˣ) :
    (loopMatrix k k (ArcGroup.toLoopGroup k (G k) k (diagonalArc k u v))).val =
      !![HahnSeries.ofPowerSeries ℤ k u, 0; 0, HahnSeries.ofPowerSeries ℤ k v] := by
  refine Matrix.ext fun i j => ?_
  rw [toLoopGroup_matrix]
  have h := congrArg (fun M : (Matrix (Fin 2) (Fin 2) (PowerSeries k))ˣ => M.val i j)
    ((GLTwo.matrixEquiv (k := k) (K := k) (R := PowerSeries k)).apply_symm_apply
      ⟨!![u, 0; 0, v], !![↑u⁻¹, 0; 0, ↑v⁻¹], by simp [Matrix.one_fin_two],
        by simp [Matrix.one_fin_two]⟩)
  refine (congrArg (HahnSeries.ofPowerSeries ℤ k) h).trans ?_
  fin_cases i <;> fin_cases j <;> simp

omit [IsAlgClosed k] in
/-- A Laurent series that is not zero is a power of `t` times a unit of the power series. -/
theorem exists_single_mul_unit {x : LaurentSeries k} (hx : x ≠ 0) :
    ∃ u : (PowerSeries k)ˣ, HahnSeries.single x.order 1 * HahnSeries.ofPowerSeries ℤ k u = x := by
  have h : IsUnit x.powerSeriesPart := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using hx
  exact ⟨h.unit, x.single_order_mul_powerSeriesPart⟩

/-- **A loop of `GL₂` with a diagonal matrix has the class of a translation.** -/
theorem exists_class_eq_of_diagonal {g : LoopGroup k (G k) k}
    (h₁ : (loopMatrix k k g).val 0 1 = 0) (h₂ : (loopMatrix k k g).val 1 0 = 0) :
    ∃ l, loopQuotientPoint k (G k) (CommAlgCat.of k k) ((glTwo k).loopPoint l) =
      loopQuotientPoint k (G k) (CommAlgCat.of k k) g := by
  set A := (loopMatrix k k g).val with hA
  have hdet : A 0 0 * A 1 1 ≠ 0 := by
    have h := ((Matrix.isUnit_iff_isUnit_det A).1 (loopMatrix k k g).isUnit).ne_zero
    rwa [Matrix.det_fin_two, h₁, zero_mul, sub_zero] at h
  obtain ⟨u, hu⟩ := exists_single_mul_unit k (left_ne_zero_of_mul hdet)
  obtain ⟨v, hv⟩ := exists_single_mul_unit k (right_ne_zero_of_mul hdet)
  refine ⟨(AddMonoidHom.mulRight (A 0 0).order).coprod (AddMonoidHom.mulRight (A 1 1).order),
    loopQuotientPoint_ground_eq_iff.2 ⟨diagonalArc k u v, (inv_mul_eq_iff_eq_mul.2 ?_).symm⟩⟩
  have hl (l : ℤ × ℤ →+ ℤ) (i j : Fin 2) : (loopMatrix k k ((glTwo k).loopPoint l)).val i j =
      if i = j then HahnSeries.single (l (e i)) 1 else 0 := by
    rw [GLTwo.matrixEquiv_apply, loopPoint_matrix]
  refine (loopMatrix k k).injective (Units.ext (Matrix.ext fun i j => ?_))
  rw [map_mul, Units.val_mul, diagonalArc_matrix, Matrix.mul_apply, Fin.sum_univ_two, hl, hl, ← hA]
  fin_cases i <;> fin_cases j <;> simp [e, hu, hv, h₁, h₂]

variable [CharZero k] {n : ℕ}

/-- The translations `t^l` have finitely many points in the part of a level. -/
theorem finite_translations :
    ((standard k).levelPoints n (Set.range fun l =>
      loopQuotientPoint k (G k) (CommAlgCat.of k k) ((glTwo k).loopPoint l))).Finite := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  refine (((standard k).finite_setOf_isBounded_loopPoint (N := n) hG (glTwo k)).image fun l =>
    (standard k).loopClosedPoint n ((glTwo k).loopPoint l)).subset ?_
  rintro _ ⟨g, ⟨hg, l, hl⟩, rfl⟩
  have hb := (standard k).isBounded_of_class_eq hG (glTwo k) hl.symm hg
  exact ⟨l, hb, (LanglandsSatake.loopClosedPoint_glTwo_eq_iff k hb hg).2 hl⟩

end SatakeTheory

end
