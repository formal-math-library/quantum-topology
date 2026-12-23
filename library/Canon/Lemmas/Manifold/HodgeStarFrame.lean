/-
The Hodge star of a one-form on an oriented orthonormal frame of a three-manifold.
-/
import Canon.Manifold.HodgeStar
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The Hodge star of a one-form on an oriented orthonormal frame

On an oriented Riemannian three-manifold with a positively oriented orthonormal frame
`e 0, e 1, e 2`, the Hodge star of a one-form `a` is the two-form with
`(⋆a) (e (i + 1), e (i + 2)) = a (e i)`, indices modulo three: `⋆θ⁰ = θ¹ ∧ θ²` for the dual
coframe `θ`, and cyclically.

## Main results

* `Orientation.hodgeStar_one_form_apply_eq_sum_std`: the Hodge star of a one-form as a sum over
  Mathlib's standard orthonormal basis.
* `Orientation.hodgeStar_one_form_apply_of_orthonormal`: its values on orthonormal vectors on
  which the volume form is one.
* `Manifold.hodgeStar_one_form_apply_orthonormal_basis`,
  `Manifold.hodgeStar_one_form_apply_frame`: the same on a manifold, for a positively oriented
  orthonormal basis of a tangent space and for a positively oriented orthonormal global frame.
-/

open Module Set
open scoped RealInnerProductSpace Manifold ContDiff Bundle

namespace Orientation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Hodge star of a one-form `a`: `(⋆a) (v₁, …, vₗ)` is the sum over Mathlib's standard
orthonormal basis `s` of `vol (s j, v₁, …, vₗ) • a (s j)`. -/
theorem hodgeStar_one_form_apply_eq_sum_std (o : Orientation ℝ W (Fin n)) {l : ℕ} (h : l + 1 = n)
    (a : W [⋀^Fin 1]→L[ℝ] V) (v : Fin l → W) :
    o.hodgeStar l a v = ∑ j, o.volumeFormL h (Matrix.vecCons (stdOrthonormalBasis ℝ W j) v) •
      a ![stdOrthonormalBasis ℝ W j] := by
  have h1 : o.hodgeStar l a = ((1 : ℕ).factorial : ℝ)⁻¹ •
      ∑ f : Fin 1 → Fin (finrank ℝ W),
        ((o.volumeFormL h).iteratedCurryLeft (stdOrthonormalBasis ℝ W ∘ f)).smulRight
          (a (stdOrthonormalBasis ℝ W ∘ f)) := dif_pos h
  rw [h1, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    ContinuousAlternatingMap.sum_apply]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (finrank ℝ W))) _ _ fun f => ?_
  rw [ContinuousAlternatingMap.smulRight_apply]
  have h2 : (stdOrthonormalBasis ℝ W ∘ f) = ![stdOrthonormalBasis ℝ W (f 0)] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h2]
  rfl

/-- In an oriented inner product space of dimension three, for orthonormal vectors
`b 0, b 1, b 2` on which the volume form is one, the volume form on `x, b (i + 1), b (i + 2)` is
the inner product of `b i` with `x`, indices modulo three. -/
theorem volumeFormL_apply_of_orthonormal (o : Orientation ℝ W (Fin n)) (h : 2 + 1 = n)
    {b : Fin 3 → W} (hb : Orthonormal ℝ b) (hvol : o.volumeFormL h ![b 0, b 1, b 2] = 1)
    (i : Fin 3) (x : W) : o.volumeFormL h ![x, b (i + 1), b (i + 2)] = ⟪b i, x⟫ := by
  have hl : ∀ x y z : W, o.volumeFormL h ![y, x, z] = -o.volumeFormL h ![x, y, z] := by
    intro x y z
    have hs : o.volumeFormL h (![x, y, z] ∘ Equiv.swap 0 1) = -o.volumeFormL h ![x, y, z] :=
      (o.volumeFormL h).toAlternatingMap.map_swap ![x, y, z] (show (0 : Fin 3) ≠ 1 by decide)
    rw [← hs]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hr : ∀ x y z : W, o.volumeFormL h ![x, z, y] = -o.volumeFormL h ![x, y, z] := by
    intro x y z
    have hs : o.volumeFormL h (![x, y, z] ∘ Equiv.swap 1 2) = -o.volumeFormL h ![x, y, z] :=
      (o.volumeFormL h).toAlternatingMap.map_swap ![x, y, z] (show (1 : Fin 3) ≠ 2 by decide)
    rw [← hs]
    congr 1
    funext j
    fin_cases j <;> rfl
  have h120 : o.volumeFormL h ![b 1, b 2, b 0] = 1 := by
    rw [hl (b 2) (b 1) (b 0), hr (b 2) (b 0) (b 1), hl (b 0) (b 2) (b 1), hr (b 0) (b 1) (b 2),
      hvol]
    norm_num
  have h201 : o.volumeFormL h ![b 2, b 0, b 1] = 1 := by
    rw [hl (b 0) (b 2) (b 1), hr (b 0) (b 1) (b 2), hvol]
    norm_num
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun x => o.volumeFormL h ![x, b (i + 1), b (i + 2)]
      map_add' := fun x y =>
        (o.volumeFormL h).toAlternatingMap.map_vecCons_add ![b (i + 1), b (i + 2)] x y
      map_smul' := fun c x =>
        (o.volumeFormL h).toAlternatingMap.map_vecCons_smul ![b (i + 1), b (i + 2)] c x }
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ :=
    hb.linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_fin, (Fact.out : finrank ℝ W = n), ← h])
  have hL : L = (innerSL ℝ (b i)).toLinearMap := by
    refine LinearMap.ext_on_range hspan fun m => ?_
    change o.volumeFormL h ![b m, b (i + 1), b (i + 2)] = ⟪b i, b m⟫
    rw [orthonormal_iff_ite.mp hb i m]
    fin_cases i <;> fin_cases m
    · simpa using hvol
    · exact (o.volumeFormL h).map_eq_zero_of_eq ![b 1, b 1, b 2] (i := 0) (j := 1) rfl
        (by decide)
    · exact (o.volumeFormL h).map_eq_zero_of_eq ![b 2, b 1, b 2] (i := 0) (j := 2) rfl
        (by decide)
    · exact (o.volumeFormL h).map_eq_zero_of_eq ![b 0, b 2, b 0] (i := 0) (j := 2) rfl
        (by decide)
    · simpa using h120
    · exact (o.volumeFormL h).map_eq_zero_of_eq ![b 2, b 2, b 0] (i := 0) (j := 1) rfl
        (by decide)
    · exact (o.volumeFormL h).map_eq_zero_of_eq ![b 0, b 0, b 1] (i := 0) (j := 1) rfl
        (by decide)
    · exact (o.volumeFormL h).map_eq_zero_of_eq ![b 1, b 0, b 1] (i := 0) (j := 2) rfl
        (by decide)
    · simpa using h201
  exact LinearMap.congr_fun hL x

/-- In an oriented inner product space of dimension three, for orthonormal vectors
`b 0, b 1, b 2` on which the volume form is one, the Hodge star of a one-form `a` takes the
value `a (b i)` on the pair `(b (i + 1), b (i + 2))`, indices modulo three:
`⋆b⁰ = b¹ ∧ b²`, and cyclically. -/
theorem hodgeStar_one_form_apply_of_orthonormal (o : Orientation ℝ W (Fin n)) (h : 2 + 1 = n)
    {b : Fin 3 → W} (hb : Orthonormal ℝ b) (hvol : o.volumeFormL h ![b 0, b 1, b 2] = 1)
    (a : W [⋀^Fin 1]→L[ℝ] V) (i : Fin 3) :
    o.hodgeStar 2 a ![b (i + 1), b (i + 2)] = a ![b i] := by
  let A : W →ₗ[ℝ] V :=
    { toFun := fun x => a ![x]
      map_add' := fun x y => a.toAlternatingMap.map_vecCons_add ![] x y
      map_smul' := fun c x => a.toAlternatingMap.map_vecCons_smul ![] c x }
  rw [o.hodgeStar_one_form_apply_eq_sum_std h]
  calc ∑ j, o.volumeFormL h (Matrix.vecCons (stdOrthonormalBasis ℝ W j)
          ![b (i + 1), b (i + 2)]) • a ![stdOrthonormalBasis ℝ W j]
      = ∑ j, ⟪stdOrthonormalBasis ℝ W j, b i⟫ • A (stdOrthonormalBasis ℝ W j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_comm]
        exact congrArg (· • a ![stdOrthonormalBasis ℝ W j])
          (o.volumeFormL_apply_of_orthonormal h hb hvol i _)
    _ = A (∑ j, ⟪stdOrthonormalBasis ℝ W j, b i⟫ • stdOrthonormalBasis ℝ W j) := by
        rw [_root_.map_sum]
        exact Finset.sum_congr rfl fun j _ => (A.map_smul _ _).symm
    _ = a ![b i] := by
        rw [(stdOrthonormalBasis ℝ W).sum_repr' (b i)]
        rfl

end Orientation

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On an oriented Riemannian three-manifold, for a basis `B 0, B 1, B 2` of a tangent space
which is orthonormal for the metric and positively oriented, the Hodge star of a one-form `a`
takes the value `a (B i)` on the pair `(B (i + 1), B (i + 2))`, indices modulo three:
`⋆θ⁰ = θ¹ ∧ θ²` for the dual basis `θ`, and cyclically. -/
theorem hodgeStar_one_form_apply_orthonormal_basis
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Orientation I M) (h3 : finrank ℝ E = 3) {x : M}
    (B : Basis (Fin 3) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (ho : (B.reindex (finCongr h3.symm)).orientation = o.toFun x)
    (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) (i : Fin 3) :
    hodgeStar g o 2 a x ![B (i + 1), B (i + 2)] = a x ![B i] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hon : Orthonormal ℝ B := orthonormal_iff_ite.mpr hB
  have h : 2 + 1 = finrank ℝ E := h3.symm
  have hon' : Orthonormal ℝ (B.reindex (finCongr h3.symm)) := by
    rw [Basis.coe_reindex]
    exact hon.comp _ (finCongr h3.symm).symm.injective
  have hvol : (o.toFun x).volumeFormL h ![B 0, B 1, B 2] = 1 := by
    change (o.toFun x).volumeForm (![B 0, B 1, B 2] ∘ Fin.cast h.symm) = 1
    rw [(o.toFun x).volumeForm_robust ((B.reindex (finCongr h3.symm)).toOrthonormalBasis hon')
      (by rw [Basis.toBasis_toOrthonormalBasis]; exact ho), Basis.toBasis_toOrthonormalBasis]
    have h1 : (![B 0, B 1, B 2] ∘ Fin.cast h.symm) = ⇑(B.reindex (finCongr h3.symm)) := by
      funext j
      rw [Basis.reindex_apply]
      have h2 : ∀ k : Fin 3, ![B 0, B 1, B 2] k = B k := by
        intro k
        fin_cases k <;> rfl
      exact h2 _
    rw [h1, Basis.det_self]
  exact (o.toFun x).hodgeStar_one_form_apply_of_orthonormal h hon hvol (a x) i

/-- On an oriented Riemannian three-manifold with a global frame `e 0, e 1, e 2` which is
orthonormal for the metric and positively oriented at every point, the Hodge star of a one-form
`a` takes the value `a (e i)` on the pair `(e (i + 1), e (i + 2))`, indices modulo three:
`⋆θ⁰ = θ¹ ∧ θ²` for the dual coframe `θ`, and cyclically. -/
theorem hodgeStar_one_form_apply_frame
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Orientation I M) (h3 : finrank ℝ E = 3) {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex (finCongr h3.symm)).orientation = o.toFun x)
    (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) (x : M) (i : Fin 3) :
    hodgeStar g o 2 a x ![e (i + 1) x, e (i + 2) x] = a x ![e i x] := by
  have hc : ∀ j, he.toBasisAt (mem_univ x) j = e j x :=
    fun j => IsLocalFrameOn.toBasisAt_coe he (mem_univ x) j
  have h := hodgeStar_one_form_apply_orthonormal_basis g o h3 (he.toBasisAt (mem_univ x))
    (fun i j => by rw [hc, hc]; exact hg x i j) (ho x) a i
  rwa [hc, hc, hc] at h

end Manifold
