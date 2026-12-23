/-
The matrix of a further representation over a chart of lattices.
-/
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts
import Canon.Lemmas.SatakeTheory.Realisations.AveragedMatrix
import Canon.Lemmas.SatakeTheory.Realisations.LatticeFrames

/-!
# The matrix of a further representation over a chart

Let `ρ` be a faithful realisation of a group with a normalised integral, `e` the matrix of a
further representation and `g₀` a loop of level `N`. Over the functions of a standard chart of the
ambient of `ρ` there is a matrix of Laurent series whose value at the point of `g₀` is `e(g₀)` and
whose value at the point of a loop `g` of level `N` has its columns in the lattice of `e(g)`.

## Main results

* `SatakeTheory.exists_movedMatrix`.
-/

noncomputable section

universe u

open Matrix LaurentSeries HopfAlgebra AlgebraicGeometry RightComodule LanglandsStatement

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N : ℕ} {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}

/-- The loop `g` gives the point `x` of the chart of the columns `J`. -/
def IsPointOf (J : ∀ j, Fin (d j) → ρ.Slots j N) (g : LoopGroup k H k)
    (x : MvPolynomial (Grassmannian.ProductVariables J) k →ₐ[k] k) : Prop :=
  ρ.IsBounded N g ∧ ∀ j, ρ.window N g j =
    Submodule.span k (Set.range ((Grassmannian.productNormal J k j).map x).row)

/-- The windows of a loop in terms of the columns of its matrices. -/
theorem span_row_eq_of_isPointOf {g : LoopGroup k H k}
    {x : MvPolynomial (Grassmannian.ProductVariables J) k →ₐ[k] k} (hg : IsPointOf ρ J g x)
    (j : Fin ρ.count) :
    Submodule.span k (Set.range
      (((Grassmannian.productNormal J k j).submatrix id ULift.up).map x).row) =
        Submodule.span k (Set.range (truncatedColumn N (ρ.matrix g j))) := by
  have h := congrArg (Submodule.map (LinearMap.funLeft k k (ULift.up : _ → ρ.Slots j N))) (hg.2 j)
  rw [MatrixRealisation.window, Submodule.map_span, Submodule.map_span, ← Set.range_comp,
    ← Set.range_comp] at h
  exact h.symm

/-- Bounded loops have matrices with bounded poles. -/
theorem matrix_mem_degreeGE {g : LoopGroup k H k} (hg : ρ.IsBounded N g) (j : Fin ρ.count)
    (a b : Fin (ρ.size j)) : ρ.matrix g j a b ∈ degreeGE (-N : ℤ) ∧
      pointMatrix (ρ.coeff j) (inversePoint g.val.ofConv) a b ∈ degreeGE (-N : ℤ) :=
  ⟨fun n hn ↦ (hg j a b n hn).1, fun n hn ↦ (hg j a b n hn).2⟩

/-- **The matrix of a further representation over a chart.** -/
theorem exists_movedMatrix {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {m : ℕ}
    {e : Fin m → Fin m → H} (he : FDComod.IsComatrix (k := k) e)
    (hJ : ∀ j, Function.Injective (J j)) {g₀ : LoopGroup k H k} (hg₀ : ρ.IsBounded N g₀) :
    ∃ E : Matrix (Fin m) (Fin m)
        (LaurentSeries (MvPolynomial (Grassmannian.ProductVariables J) k)),
      ∀ x : MvPolynomial (Grassmannian.ProductVariables J) k →ₐ[k] k,
        (IsPointOf ρ J g₀ x → E.map (mapCoeffAlgHom x) = pointMatrix e g₀.val.ofConv) ∧
        ∀ g, IsPointOf ρ J g x → ∀ i b, (pointMatrix e (inversePoint g.val.ofConv) *
          E.map (mapCoeffAlgHom x)) i b ∈ degreeGE 0 := by
  obtain ⟨F, hnat, hone, heq⟩ := exists_equivariantMatrix ρ hμ he
  have hsub (j : Fin ρ.count) : ((Grassmannian.productNormal J k j).submatrix id
      (ULift.up : _ → ρ.Slots j N)).submatrix id (fun a ↦ (J j a).down) = 1 :=
    Grassmannian.productNormal_submatrix hJ j
  choose C hC using fun j ↦ exists_columnFrame (c := ρ.matrix g₀ j)
    (fun a b ↦ (matrix_mem_degreeGE ρ hg₀ j a b).1) (hsub j)
  choose D hD using fun j ↦ exists_rowFrame (c := ρ.matrix g₀ j)
    (pointMatrix_inv_mul (ρ.isComatrix j) g₀.val.ofConv)
    (fun a b ↦ (matrix_mem_degreeGE ρ hg₀ j a b).1)
    (fun a b ↦ (matrix_mem_degreeGE ρ hg₀ j a b).2) (hsub j)
  refine ⟨F _ C D, fun x ↦ ⟨fun hx ↦ ?_, fun g hg ↦ ?_⟩⟩
  · have h := heq (LaurentSeries k) g₀.val.ofConv (fun _ ↦ 1) fun _ ↦ 1
    simp only [Matrix.mul_one, Matrix.one_mul, hone] at h
    rw [← hnat _ _ (mapCoeffAlgHom x), ← h]
    congr 1
    · exact funext fun j ↦ ((hC j x).1 (span_row_eq_of_isPointOf ρ hx j))
    · exact funext fun j ↦ ((hD j x).1 (span_row_eq_of_isPointOf ρ hx j))
  · have hcol (j : Fin ρ.count) := (hC j x).2 (ρ.matrix g j)
      (pointMatrix (ρ.coeff j) (inversePoint g.val.ofConv))
      (pointMatrix_mul_inv (ρ.isComatrix j) g.val.ofConv)
      (pointMatrix_inv_mul (ρ.isComatrix j) g.val.ofConv)
      (fun a b ↦ (matrix_mem_degreeGE ρ hg.1 j a b).1)
      (fun a b ↦ (matrix_mem_degreeGE ρ hg.1 j a b).2) (span_row_eq_of_isPointOf ρ hg j)
    have hrow (j : Fin ρ.count) := (hD j x).2 (ρ.matrix g j)
      (fun a b ↦ (matrix_mem_degreeGE ρ hg.1 j a b).1) (span_row_eq_of_isPointOf ρ hg j)
    choose A hA using fun j a b ↦ mem_degreeGE_zero_iff.1 (hcol j a b)
    choose B hB using fun j a b ↦ mem_degreeGE_zero_iff.1 (hrow j a b)
    have h := heq (LaurentSeries k) g.val.ofConv
      (fun j ↦ pointMatrix (ρ.coeff j) (inversePoint g.val.ofConv) * (C j).map (mapCoeffAlgHom x))
      fun j ↦ (D j).map (mapCoeffAlgHom x) * ρ.matrix g j
    have hC' (j : Fin ρ.count) : pointMatrix (ρ.coeff j) g.val.ofConv *
        (pointMatrix (ρ.coeff j) (inversePoint g.val.ofConv) * (C j).map (mapCoeffAlgHom x)) =
          (C j).map (mapCoeffAlgHom x) := by
      rw [← Matrix.mul_assoc, pointMatrix_mul_inv (ρ.isComatrix j), Matrix.one_mul]
    have hD' (j : Fin ρ.count) : (D j).map (mapCoeffAlgHom x) * ρ.matrix g j *
        pointMatrix (ρ.coeff j) (inversePoint g.val.ofConv) = (D j).map (mapCoeffAlgHom x) := by
      rw [Matrix.mul_assoc]
      exact (congrArg ((D j).map (mapCoeffAlgHom x) * ·)
        (pointMatrix_mul_inv (ρ.isComatrix j) g.val.ofConv)).trans (Matrix.mul_one _)
    simp only [hC', hD', hnat] at h
    have hA' : (fun j ↦ pointMatrix (ρ.coeff j) (inversePoint g.val.ofConv) *
        (C j).map (mapCoeffAlgHom x)) =
          fun j ↦ (Matrix.of (A j)).map (ofPowerSeriesAlgHom k k) :=
      funext fun j ↦ Matrix.ext fun a b ↦ (hA j a b).symm
    have hB' : (fun j ↦ (D j).map (mapCoeffAlgHom x) * ρ.matrix g j) =
        fun j ↦ (Matrix.of (B j)).map (ofPowerSeriesAlgHom k k) :=
      funext fun j ↦ Matrix.ext fun a b ↦ (hB j a b).symm
    rw [h, ← Matrix.mul_assoc, pointMatrix_inv_mul he, Matrix.one_mul, hA', hB', hnat]
    exact fun i b ↦ mem_degreeGE_zero_iff.2 ⟨_, rfl⟩

end SatakeTheory

end
