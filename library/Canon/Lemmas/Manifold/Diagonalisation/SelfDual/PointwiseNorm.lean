/-
The pointwise norm of a two-form in a frame and in an orthonormal basis.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner

/-!
# The norm of a two-form on a four-manifold

The squares of the values of a two-form on the pairs of vectors of an orthonormal basis add up to
twice the square of the norm of its coefficients in a positive frame, whatever the basis is.

## Main results

* `OrthonormalBasis.sum_sq_apply_eq`: the squares of a functional on two orthonormal bases.
* `Manifold.sum_sq_pair_eq`: the squares of a two-form.
-/

open Module Finset
open scoped Manifold ContDiff Bundle RealInnerProductSpace

noncomputable section

namespace OrthonormalBasis

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι κ : Type*} [Fintype ι]
  [Fintype κ]

/-- The squares of a linear functional add up to the same on any two orthonormal bases. -/
theorem sum_sq_apply_eq (b : OrthonormalBasis ι ℝ W) (e : OrthonormalBasis κ ℝ W)
    (φ : W →ₗ[ℝ] ℝ) : ∑ i, φ (b i) ^ 2 = ∑ j, φ (e j) ^ 2 := by
  set u := ∑ j, φ (e j) • e j with hu
  have hφ : ∀ v, φ v = ⟪u, v⟫ := fun v => by
    conv_lhs => rw [← e.sum_repr' v]
    rw [map_sum, hu, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_smul_left, mul_comm]
  simp only [hφ, sum_sq_inner_left]

end OrthonormalBasis

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The coefficient of a two-form at an increasing pair. -/
theorem pointCoeff_formSingle_pair {x : M} (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x)
    (w : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) {i j : Fin 4} (h : i < j) :
    pointCoeff L (formSingle 2 w x) {i, j} =
      w x ![L (FormCoeff.stdBasis 4 i), L (FormCoeff.stdBasis 4 j)] := by
  have hc : ({i, j} : Finset (Fin 4)).card = 2 := card_pair h.ne
  have he : ![i, j] = ({i, j} : Finset (Fin 4)).orderEmbOfFin hc := by
    refine orderEmbOfFin_unique hc (fun p => ?_) (Fin.strictMono_iff_lt_succ.2 fun p => ?_)
    · fin_cases p <;> simp
    · fin_cases p
      simpa using h
  rw [pointCoeff_apply, FormCoeff.formCoeff_apply hc, congrFun (formSingle_same 2 w) x, ← he,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg (w x) (funext fun p => by fin_cases p <;> rfl)

/-- **The squares of a two-form on an orthonormal basis add up to twice the square of the norm of
its coefficients in a positive frame.** -/
theorem sum_sq_pair_eq {x : M} {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x}
    (hL : IsPosOrthoFrame g o x L) (w : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ (TangentSpace (𝓡 4) x))
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) :
    ∑ k, ∑ l, w x ![b k, b l] ^ 2 =
      2 * ⟪pointCoeff L (formSingle 2 w x), pointCoeff L (formSingle 2 w x)⟫ := by
  obtain ⟨B, hLB, hon, -⟩ := hL
  have hframe : ∑ k, ∑ l, w x ![B k, B l] ^ 2 =
      2 * ⟪pointCoeff L (formSingle 2 w x), pointCoeff L (formSingle 2 w x)⟫ := by
    have hzero : ∀ S : Finset (Fin 4), S.card ≠ 2 → pointCoeff L (formSingle 2 w x) S = 0 :=
      fun S hS => by
        rw [pointCoeff_apply, FormCoeff.formCoeff_apply (k := S.card) rfl,
          congrFun (formSingle_of_ne hS w) x]
        rfl
    have hsix : (univ.filter fun S : Finset (Fin 4) => S.card = 2) =
        {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
    rw [PiLp.inner_apply, ← sum_filter_of_ne (p := fun S : Finset (Fin 4) => S.card = 2)
      (fun S _ hne => not_not.1 fun hS => hne (by simp [hzero S hS])), hsix]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]
    simp only [Real.inner_apply, pointCoeff_formSingle_pair L w (by decide : (0 : Fin 4) < 1),
      pointCoeff_formSingle_pair L w (by decide : (0 : Fin 4) < 2),
      pointCoeff_formSingle_pair L w (by decide : (0 : Fin 4) < 3),
      pointCoeff_formSingle_pair L w (by decide : (1 : Fin 4) < 2),
      pointCoeff_formSingle_pair L w (by decide : (1 : Fin 4) < 3),
      pointCoeff_formSingle_pair L w (by decide : (2 : Fin 4) < 3), hLB]
    have hd : ∀ v, w x ![v, v] = 0 := fun v =>
      (w x).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)
    have ha : ∀ u v, w x ![v, u] = -w x ![u, v] := fun u v => by
      have h := (w x).toAlternatingMap.map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
      rwa [show ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] from
        funext fun t => by fin_cases t <;> rfl] at h
    simp only [Fin.sum_univ_four, hd, ha (B 0) (B 1), ha (B 0) (B 2), ha (B 0) (B 3),
      ha (B 1) (B 2), ha (B 1) (B 3), ha (B 2) (B 3)]
    ring
  rw [← hframe]
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  let e := b.toOrthonormalBasis (orthonormal_iff_ite.2 hb)
  let f := B.toOrthonormalBasis (orthonormal_iff_ite.2 hon)
  have hright : ∀ u, ∑ l, w x ![u, b l] ^ 2 = ∑ l, w x ![u, B l] ^ 2 := fun u => by
    have h := e.sum_sq_apply_eq f ((w x).toAlternatingMap.toMultilinearMap.toLinearMap ![u, 0] 1)
    simp only [e, f, Basis.coe_toOrthonormalBasis, MultilinearMap.toLinearMap_apply] at h
    convert h using 3 <;> exact congrArg (w x) (funext fun t => by fin_cases t <;> rfl)
  have hleft : ∀ v, ∑ k, w x ![b k, v] ^ 2 = ∑ k, w x ![B k, v] ^ 2 := fun v => by
    have h := e.sum_sq_apply_eq f ((w x).toAlternatingMap.toMultilinearMap.toLinearMap ![0, v] 0)
    simp only [e, f, Basis.coe_toOrthonormalBasis, MultilinearMap.toLinearMap_apply] at h
    convert h using 3 <;> exact congrArg (w x) (funext fun t => by fin_cases t <;> rfl)
  rw [sum_congr rfl fun k _ => hright (b k), sum_comm, sum_congr rfl fun l _ => hleft (B l),
    sum_comm]

end Manifold

end
