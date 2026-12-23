/-
The Hodge star of two-forms and three-forms of a three-manifold in an orthonormal frame.
-/
import Canon.Lemmas.Manifold.HodgeStarFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Two-forms and three-forms under the Hodge star in dimension three

In a positively oriented orthonormal basis `b 0, b 1, b 2` of a three-dimensional oriented inner
product space, `⋆β` of a two-form takes on `b i` the value `β (b (i + 1), b (i + 2))`, and `⋆β` of
a three-form is the number `β (b 0, b 1, b 2)`.

The sums over Mathlib's standard orthonormal basis in the definition collapse by expanding the
volume form as the determinant in the basis `b`.

## Main results

* `Manifold.hodgeStar_two_form_apply_orthonormal_basis`,
  `Manifold.hodgeStar_three_form_apply_orthonormal_basis`.
-/

open Module
open scoped RealInnerProductSpace Manifold ContDiff Bundle

namespace Orientation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ W] in
/-- Expanding one argument of a multilinear value in an orthonormal basis. -/
theorem sum_inner_smul_apply_eq {ι : Type*} [Fintype ι] (s : OrthonormalBasis ι ℝ W)
    (T : W →ₗ[ℝ] V) (p : W) : ∑ j, ⟪p, s j⟫ • T (s j) = T p := by
  conv_rhs => rw [← s.sum_repr' p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_comm]

/-- The contraction of a two-form against two vectors through an orthonormal basis. -/
theorem sum_inner_mul_inner_smul_apply (a : W [⋀^Fin 2]→L[ℝ] V) (p q : W) :
    ∑ j, ∑ k, (⟪p, stdOrthonormalBasis ℝ W j⟫ * ⟪q, stdOrthonormalBasis ℝ W k⟫) •
      a ![stdOrthonormalBasis ℝ W j, stdOrthonormalBasis ℝ W k] = a ![p, q] := by
  let T : W → W →ₗ[ℝ] V := fun x => (a.toContinuousMultilinearMap.toMultilinearMap.toLinearMap
    ![x, 0] 1)
  have hT : ∀ x y, T x y = a ![x, y] := fun x y => by
    show a (Function.update ![x, 0] 1 y) = a ![x, y]
    congr 1
    funext i
    fin_cases i <;> rfl
  let S : W →ₗ[ℝ] V :=
    { toFun := fun x => a ![x, q]
      map_add' := fun x y => a.toAlternatingMap.map_vecCons_add ![q] x y
      map_smul' := fun c x => a.toAlternatingMap.map_vecCons_smul ![q] c x }
  have inner : ∀ x, ∑ k, ⟪q, stdOrthonormalBasis ℝ W k⟫ •
      a ![x, stdOrthonormalBasis ℝ W k] = a ![x, q] := fun x => by
    simpa only [hT] using sum_inner_smul_apply_eq (stdOrthonormalBasis ℝ W) (T x) q
  simp only [mul_smul, ← Finset.smul_sum, inner]
  exact sum_inner_smul_apply_eq (stdOrthonormalBasis ℝ W) S p

/-- The contraction of a three-form against three vectors through an orthonormal basis. -/
theorem sum_inner_mul_inner_mul_inner_smul_apply (a : W [⋀^Fin 3]→L[ℝ] V) (p q r : W) :
    ∑ j, ∑ k, ∑ l, (⟪p, stdOrthonormalBasis ℝ W j⟫ *
        (⟪q, stdOrthonormalBasis ℝ W k⟫ * ⟪r, stdOrthonormalBasis ℝ W l⟫)) •
      a ![stdOrthonormalBasis ℝ W j, stdOrthonormalBasis ℝ W k, stdOrthonormalBasis ℝ W l] =
      a ![p, q, r] := by
  let S : W →ₗ[ℝ] V :=
    { toFun := fun x => a ![x, q, r]
      map_add' := fun x y => a.toAlternatingMap.map_vecCons_add ![q, r] x y
      map_smul' := fun c x => a.toAlternatingMap.map_vecCons_smul ![q, r] c x }
  have inner : ∀ x, ∑ k, ∑ l, (⟪q, stdOrthonormalBasis ℝ W k⟫ *
      ⟪r, stdOrthonormalBasis ℝ W l⟫) •
        a ![x, stdOrthonormalBasis ℝ W k, stdOrthonormalBasis ℝ W l] = a ![x, q, r] := fun x =>
    sum_inner_mul_inner_smul_apply (a.curryLeft x) q r
  simp only [mul_smul] at inner ⊢
  simp only [← Finset.smul_sum] at inner ⊢
  simp only [inner]
  exact sum_inner_smul_apply_eq (stdOrthonormalBasis ℝ W) S p

omit [FiniteDimensional ℝ W] in
/-- The volume form as the determinant of the inner products with an orthonormal basis on which
it is one. -/
theorem volumeFormL_eq_det (o : Orientation ℝ W (Fin n)) {m : ℕ} (h : m = n)
    (b : OrthonormalBasis (Fin m) ℝ W) (hvol : o.volumeFormL h b = 1) (v : Fin m → W) :
    o.volumeFormL h v = Matrix.det (Matrix.of fun i j => ⟪b i, v j⟫) := by
  have h1 := (o.volumeFormL h).toAlternatingMap.eq_smul_basis_det b.toBasis
  have h2 : o.volumeFormL h v = (o.volumeFormL h b) • b.toBasis.det v := by
    refine (DFunLike.congr_fun h1 v).trans ?_
    simp
  rw [h2, hvol, one_smul, Basis.det_apply]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, Matrix.of_apply]

/-- The Hodge star of a two-form in dimension three on a basis vector. -/
theorem hodgeStar_two_form_apply_of_orthonormal (o : Orientation ℝ W (Fin n)) (h : 1 + 2 = n)
    (b : OrthonormalBasis (Fin 3) ℝ W) (hvol : o.volumeFormL h b = 1)
    (a : W [⋀^Fin 2]→L[ℝ] V) (i : Fin 3) :
    o.hodgeStar 1 a ![b i] = a ![b (i + 1), b (i + 2)] := by
  have h1 : o.hodgeStar 1 a = ((2 : ℕ).factorial : ℝ)⁻¹ •
      ∑ f : Fin 2 → Fin (finrank ℝ W),
        ((o.volumeFormL h).iteratedCurryLeft (stdOrthonormalBasis ℝ W ∘ f)).smulRight
          (a (stdOrthonormalBasis ℝ W ∘ f)) := dif_pos h
  set s := stdOrthonormalBasis ℝ W with hs
  have h2 : ∀ x y, o.volumeFormL h ![x, y, b i] =
      ⟪b (i + 1), x⟫ * ⟪b (i + 2), y⟫ - ⟪b (i + 2), x⟫ * ⟪b (i + 1), y⟫ := fun x y => by
    rw [volumeFormL_eq_det o h b hvol, Matrix.det_fin_three]
    fin_cases i <;> simp [b.inner_eq_ite] <;> ring
  rw [h1, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    ← (finTwoArrowEquiv (Fin (finrank ℝ W))).symm.sum_comp, Fintype.sum_prod_type]
  have h3 : ∀ j k : Fin (finrank ℝ W),
      (((o.volumeFormL h).iteratedCurryLeft (s ∘ (finTwoArrowEquiv _).symm (j, k))).smulRight
        (a (s ∘ (finTwoArrowEquiv _).symm (j, k)))) ![b i] =
      (⟪b (i + 1), s j⟫ * ⟪b (i + 2), s k⟫) • a ![s j, s k] -
        (⟪b (i + 2), s j⟫ * ⟪b (i + 1), s k⟫) • a ![s j, s k] := fun j k => by
    have hf : s ∘ (finTwoArrowEquiv _).symm (j, k) = ![s j, s k] := by
      funext t
      fin_cases t <;> rfl
    rw [ContinuousAlternatingMap.smulRight_apply, hf, ← sub_smul]
    exact congrArg (· • a ![s j, s k]) (h2 (s j) (s k))
  simp only [h3, Finset.sum_sub_distrib]
  rw [hs, sum_inner_mul_inner_smul_apply, sum_inner_mul_inner_smul_apply]
  have h4 : a ![b (i + 2), b (i + 1)] = -a ![b (i + 1), b (i + 2)] := by
    have h5 := a.toAlternatingMap.map_swap ![b (i + 1), b (i + 2)] (show (0 : Fin 2) ≠ 1 by decide)
    rw [show ![b (i + 1), b (i + 2)] ∘ Equiv.swap (0 : Fin 2) 1 = ![b (i + 2), b (i + 1)] from
      funext fun t => by fin_cases t <;> rfl] at h5
    exact h5
  rw [h4, Nat.factorial_two, Nat.cast_ofNat, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- The Hodge star of a three-form in dimension three. -/
theorem hodgeStar_three_form_apply_of_orthonormal (o : Orientation ℝ W (Fin n)) (h : 0 + 3 = n)
    (b : OrthonormalBasis (Fin 3) ℝ W) (hvol : o.volumeFormL h b = 1)
    (a : W [⋀^Fin 3]→L[ℝ] V) : o.hodgeStar 0 a ![] = a ![b 0, b 1, b 2] := by
  have h1 : o.hodgeStar 0 a = ((3 : ℕ).factorial : ℝ)⁻¹ •
      ∑ f : Fin 3 → Fin (finrank ℝ W),
        ((o.volumeFormL h).iteratedCurryLeft (stdOrthonormalBasis ℝ W ∘ f)).smulRight
          (a (stdOrthonormalBasis ℝ W ∘ f)) := dif_pos h
  set s := stdOrthonormalBasis ℝ W with hs
  let e : Fin (finrank ℝ W) × Fin (finrank ℝ W) × Fin (finrank ℝ W) ≃
      (Fin 3 → Fin (finrank ℝ W)) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2]
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun t => rfl
      right_inv := fun f => funext fun t => by fin_cases t <;> rfl }
  rw [h1, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, ← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  have h3 : ∀ j k l : Fin (finrank ℝ W),
      (((o.volumeFormL h).iteratedCurryLeft (s ∘ e (j, k, l))).smulRight
        (a (s ∘ e (j, k, l)))) ![] =
      (⟪b 0, s j⟫ * (⟪b 1, s k⟫ * ⟪b 2, s l⟫)) • a ![s j, s k, s l] -
      (⟪b 0, s j⟫ * (⟪b 2, s k⟫ * ⟪b 1, s l⟫)) • a ![s j, s k, s l] -
      (⟪b 1, s j⟫ * (⟪b 0, s k⟫ * ⟪b 2, s l⟫)) • a ![s j, s k, s l] +
      (⟪b 2, s j⟫ * (⟪b 0, s k⟫ * ⟪b 1, s l⟫)) • a ![s j, s k, s l] +
      (⟪b 1, s j⟫ * (⟪b 2, s k⟫ * ⟪b 0, s l⟫)) • a ![s j, s k, s l] -
      (⟪b 2, s j⟫ * (⟪b 1, s k⟫ * ⟪b 0, s l⟫)) • a ![s j, s k, s l] := fun j k l => by
    have hf : s ∘ e (j, k, l) = ![s j, s k, s l] := by
      funext t
      fin_cases t <;> rfl
    have h2 : o.volumeFormL h ![s j, s k, s l] =
        ⟪b 0, s j⟫ * (⟪b 1, s k⟫ * ⟪b 2, s l⟫) - ⟪b 0, s j⟫ * (⟪b 2, s k⟫ * ⟪b 1, s l⟫) -
        ⟪b 1, s j⟫ * (⟪b 0, s k⟫ * ⟪b 2, s l⟫) + ⟪b 2, s j⟫ * (⟪b 0, s k⟫ * ⟪b 1, s l⟫) +
        ⟪b 1, s j⟫ * (⟪b 2, s k⟫ * ⟪b 0, s l⟫) - ⟪b 2, s j⟫ * (⟪b 1, s k⟫ * ⟪b 0, s l⟫) := by
      rw [volumeFormL_eq_det o h b hvol, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val]
      ring
    rw [ContinuousAlternatingMap.smulRight_apply, hf]
    simp only [← sub_smul, ← add_smul]
    exact congrArg (· • a ![s j, s k, s l]) h2
  simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hs]
  simp only [sum_inner_mul_inner_mul_inner_smul_apply]
  have swapL : ∀ x y z : W, a ![y, x, z] = -a ![x, y, z] := fun x y z => by
    have h5 := a.toAlternatingMap.map_swap ![x, y, z] (show (0 : Fin 3) ≠ 1 by decide)
    rw [show ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y, x, z] from
      funext fun t => by fin_cases t <;> rfl] at h5
    exact h5
  have swapR : ∀ x y z : W, a ![x, z, y] = -a ![x, y, z] := fun x y z => by
    have h5 := a.toAlternatingMap.map_swap ![x, y, z] (show (1 : Fin 3) ≠ 2 by decide)
    rw [show ![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2 = ![x, z, y] from
      funext fun t => by fin_cases t <;> rfl] at h5
    exact h5
  rw [swapL (b 0) (b 2) (b 1), swapR (b 1) (b 0) (b 2), swapL (b 1) (b 2) (b 0),
    swapR (b 1) (b 0) (b 2), swapL (b 0) (b 1) (b 2), swapR (b 0) (b 1) (b 2)]
  norm_num [Nat.factorial]
  module

end Orientation

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Orientation I M) (h3 : finrank ℝ E = 3) {x : M}
  (B : Basis (Fin 3) ℝ (TangentSpace I x))
  (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
  (ho : (B.reindex (finCongr h3.symm)).orientation = o.toFun x)

include hB ho in
/-- The volume form is one on a positively oriented orthonormal basis. -/
theorem volumeFormL_orthonormalBasis_eq_one {m : ℕ} (hm : m = finrank ℝ E) (hm' : 3 = m) :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    haveI : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
    haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    (o.toFun x).volumeFormL hm (B ∘ Fin.cast hm'.symm) = 1 := by
  subst hm'
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hon : Orthonormal ℝ B := orthonormal_iff_ite.mpr hB
  have hon' : Orthonormal ℝ (B.reindex (finCongr h3.symm)) := by
    rw [Basis.coe_reindex]
    exact hon.comp _ (finCongr h3.symm).symm.injective
  change (o.toFun x).volumeForm ((B ∘ Fin.cast rfl) ∘ Fin.cast hm.symm) = 1
  rw [(o.toFun x).volumeForm_robust ((B.reindex (finCongr h3.symm)).toOrthonormalBasis hon')
    (by rw [Basis.toBasis_toOrthonormalBasis]; exact ho), Basis.toBasis_toOrthonormalBasis]
  have h1 : ((B ∘ Fin.cast rfl) ∘ Fin.cast hm.symm) = ⇑(B.reindex (finCongr h3.symm)) := by
    funext j
    rw [Basis.reindex_apply]
    rfl
  rw [h1, Basis.det_self]

include hB ho in
/-- On an oriented Riemannian three-manifold the Hodge star of a two-form takes on the vector
`B i` of a positively oriented orthonormal basis the value at `(B (i + 1), B (i + 2))`. -/
theorem hodgeStar_two_form_apply_orthonormal_basis
    (a : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) (i : Fin 3) :
    hodgeStar g o 1 a x ![B i] = a x ![B (i + 1), B (i + 2)] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hon : Orthonormal ℝ B := orthonormal_iff_ite.mpr hB
  have hvol := volumeFormL_orthonormalBasis_eq_one g o h3 B hB ho (m := 1 + 2) h3.symm rfl
  have key := (o.toFun x).hodgeStar_two_form_apply_of_orthonormal h3.symm
    (B.toOrthonormalBasis hon) (by rw [Basis.coe_toOrthonormalBasis]; exact hvol) (a x) i
  simp only [Basis.coe_toOrthonormalBasis] at key
  exact key

include hB ho in
/-- On an oriented Riemannian three-manifold the Hodge star of a three-form is the number that
the form takes on a positively oriented orthonormal basis. -/
theorem hodgeStar_three_form_apply_orthonormal_basis
    (a : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] V) :
    hodgeStar g o 0 a x ![] = a x ![B 0, B 1, B 2] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hon : Orthonormal ℝ B := orthonormal_iff_ite.mpr hB
  have hvol := volumeFormL_orthonormalBasis_eq_one g o h3 B hB ho (m := 0 + 3) h3.symm rfl
  have key := (o.toFun x).hodgeStar_three_form_apply_of_orthonormal h3.symm
    (B.toOrthonormalBasis hon) (by rw [Basis.coe_toOrthonormalBasis]; exact hvol) (a x)
  simp only [Basis.coe_toOrthonormalBasis] at key
  exact key

end Manifold
