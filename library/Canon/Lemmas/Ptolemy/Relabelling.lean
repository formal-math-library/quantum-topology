/-
Relabelling the vertices of a tetrahedron multiplies local signs by the sign of the permutation.
-/
import Canon.Lemmas.Ptolemy.SignPairing

/-!
# Relabelled tetrahedra

A point of a tetrahedron is given by its coordinates at the labels `1, 2, 3`. Relabelling the
vertices by `τ` is an affine map of these coordinates, whose determinant is the sign of `τ`, so it
multiplies the local sign of a map into an oriented 3-manifold by the sign of `τ`.

## Main definitions

* `Ptolemy.permuteThrough`: the coordinates after relabelling.

## Main results

* `Ptolemy.hasLocalSign_comp_permuteThrough`: the local sign after relabelling.
-/

noncomputable section

open scoped Manifold

namespace Ptolemy

/-- The linear part of `permuteThrough` in the coordinates at the labels `1, 2, 3`. -/
def permuteMatrix (τ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    if τ.symm i.succ = j.succ then 1 else if τ.symm i.succ = 0 then -1 else 0

theorem det_permuteMatrix : ∀ τ : Equiv.Perm (Fin 4),
    (permuteMatrix τ).det = (Equiv.Perm.sign τ : ℤ) := by
  simp only [Matrix.det_fin_three]
  decide +kernel

/-- The coordinates at the labels `1, 2, 3` after relabelling by `τ`. -/
def permuteThrough (τ : Equiv.Perm (Fin 4)) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => simplexPoint y (τ.symm i.succ)

theorem simplexPoint_permuteThrough (τ : Equiv.Perm (Fin 4)) (y : EuclideanSpace ℝ (Fin 3)) :
    simplexPoint (permuteThrough τ y) = simplexPoint y ∘ τ.symm :=
  simplexPoint_toLp (x := simplexPoint y ∘ τ.symm)
    ((Equiv.sum_comp τ.symm (simplexPoint y)).trans (sum_simplexPoint y))

/-- The linear part of `permuteThrough`. -/
def permuteLinear (τ : Equiv.Perm (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) ((permuteMatrix τ).map (Int.castRingHom ℝ))

theorem permuteThrough_eq (τ : Equiv.Perm (Fin 4)) (y : EuclideanSpace ℝ (Fin 3)) :
    permuteThrough τ y = permuteLinear τ y + permuteThrough τ 0 := by
  ext i
  simp only [permuteThrough, permuteLinear, PiLp.add_apply, Matrix.ofLp_toEuclideanCLM,
    simplexPoint_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.mulVec,
    dotProduct, Matrix.map_apply, permuteMatrix, Matrix.of_apply, eq_intCast]
  ring

theorem det_permuteLinear (τ : Equiv.Perm (Fin 4)) :
    (permuteLinear τ).det = ((Equiv.Perm.sign τ : ℤ) : ℝ) := by
  rw [← det_permuteMatrix, permuteLinear, Matrix.det_toEuclideanCLM, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det]
  rfl

/-- Relabelling fixes the barycentre. -/
theorem permuteThrough_barycentre (τ : Equiv.Perm (Fin 4)) :
    permuteThrough τ (WithLp.toLp 2 fun _ => 1 / 4) = WithLp.toLp 2 fun _ => 1 / 4 := by
  have h : simplexPoint (WithLp.toLp 2 fun _ => 1 / 4) = fun _ => 1 / 4 :=
    simplexPoint_toLp (x := fun _ => 1 / 4) (by norm_num [Fin.sum_univ_four])
  exact simplexPoint_injective (by rw [simplexPoint_permuteThrough, h]; rfl)

/-- Relabelling by `τ` multiplies the local sign by the sign of `τ`. -/
theorem hasLocalSign_comp_permuteThrough {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {f : EuclideanSpace ℝ (Fin 3) → M} {y : EuclideanSpace ℝ (Fin 3)} {s : ℤ}
    (τ : Equiv.Perm (Fin 4)) (h : o.HasLocalSign f (permuteThrough τ y) s) :
    o.HasLocalSign (fun z => f (permuteThrough τ z)) y (Equiv.Perm.sign τ * s) := by
  have hd : (permuteLinear τ).det = ((Equiv.Perm.sign τ : ℤ) : ℝ) := det_permuteLinear τ
  let L := (permuteLinear τ).toContinuousLinearEquivOfDetNeZero
    (by rw [hd]; exact_mod_cast (Equiv.Perm.sign τ).ne_zero)
  have e : LinearMap.det L.toLinearEquiv.toLinearMap = ((Equiv.Perm.sign τ : ℤ) : ℝ) := hd
  rw [permuteThrough_eq] at h
  rw [funext fun z => congrArg f (permuteThrough_eq τ z)]
  refine Manifold.Orientation.HasLocalSign.comp_linear_add L _ ?_ h
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · exact Or.inl ⟨by rw [hs]; rfl, by rw [e, hs]; norm_num⟩
  · exact Or.inr ⟨by rw [hs]; rfl, by rw [e, hs]; norm_num⟩

end Ptolemy

end
