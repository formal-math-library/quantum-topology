import Canon.Lemmas.SeibergWitten.Cylinder.ParallelSymbol
import Canon.Riemannian.FrameFormulas

/-!
# The connection vectors of a frame

In a positively oriented orthonormal frame of an oriented Riemannian three-manifold, the
coefficients of the Levi-Civita connection computed from the brackets of the frame fields are the
official ones, and the connection vector along a frame field has three of them as its components.

## Main results

* `coeff_eq`: the official coefficients by the Koszul formula.
* `spinVector_eq`: the connection vectors.
-/

open scoped Manifold ContDiff
open Bundle Set Manifold

noncomputable section

namespace Published3.Links.SpinVector

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x)}
  {o : Manifold.Orientation I M}

/-- The official coefficients of the Levi-Civita connection in a frame are given by the Koszul
formula. -/
theorem coeff_eq (F : Riemannian.LeviCivitaFrame g o)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ F.vec univ) (i j k : Fin 3) (x : M) :
    F.coeff i j k x = frameLeviCivitaCoeff he i j k x := by
  obtain ⟨⟨htor, hmet⟩, hsmooth, horth, -⟩ := Subtype.property F
  have hd : ∀ m, MDiffAt (T% (F.vec m)) x := fun m ↦ (hsmooth m x).mdifferentiableAt (by simp)
  have ho : ∀ m l y, g.inner y (F.vec m y) (F.vec l y) = if m = l then 1 else 0 :=
    fun m l y ↦ horth y m l
  -- the brackets of the frame fields
  have hb : ∀ i j k, structureFunction he i j k x = F.coeff i j k x - F.coeff j i k x :=
    fun i j k ↦ by
      have h := congrArg (fun v : TangentSpace I x ↦ g.inner x v (F.vec k x))
        (he.coeff_sum_eq (VectorField.mlieBracket I (F.vec i) (F.vec j)) (mem_univ x))
      simp only [map_sum, map_smul, sum_apply, smul_apply, ho, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      rw [structureFunction, ← h, ← (F.conn.torsion_eq_zero_iff).1 htor (hd i) (hd j), map_sub,
        sub_apply]
      rfl
  -- the connection is compatible with the metric
  have ha : ∀ i j k, F.coeff i j k x = -F.coeff i k j x := fun i j k ↦ by
    have h := hmet (F.vec j) (F.vec k) x (F.vec i x) (hd j) (hd k)
    rw [funext (ho j k), mvfderiv_const, g.symm x (F.vec j x)] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  rw [frameLeviCivitaCoeff, hb, hb, hb]
  linarith [ha i j k, ha j k i, ha k i j]

/-- **The connection vectors** of the proofs have the official coefficients of the Levi-Civita
connection as components. -/
theorem spinVector_eq (F : Riemannian.LeviCivitaFrame g o)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ F.vec univ) (i : Fin 3) (x : M) :
    SeibergWitten.Cylinder.spinVector he i x =
      ![F.coeff i 1 2 x, F.coeff i 2 0 x, F.coeff i 0 1 x] := by
  simp only [coeff_eq F he, SeibergWitten.Cylinder.spinVector]

end Published3.Links.SpinVector

end
