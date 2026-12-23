import Canon.Lemmas.VonNeumann.TracialAF.Extension
import Canon.Lemmas.VonNeumann.TracialAF.Sector

/-!
# Intertwiners of sectors and their extensions

Let `D` be the data of a Gelfand–Naimark–Segal construction of a tracial state, `B` a
`*`-subalgebra of its algebra and `σ`, `σ'` two sectors of `B`, homomorphisms of `B` into square
matrices over the algebra, with extensions `Φ`, `Φ'` to the von Neumann algebra of `B`
(`TracialData.IsSectorExtension`). A rectangular matrix of operators of the von Neumann algebra
of `D` that intertwines `σ` and `σ'` on `B` intertwines `Φ` and `Φ'` on the von Neumann algebra
of `B`.

## Main statement

* `TracialData.IsSectorExtension.mul_eq_mul`: `T (σ b) = (σ' b) T` for all `b` in `B` implies
  `T (Φ x) = (Φ' x) T` for all `x` in `D.subAlg B`.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder
open Filter Topology VonNeumannAlgebra

universe u

namespace TracialData

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

variable {J J' : Type} [Fintype J] [Fintype J']

/-- **Intertwiners of sectors pass to the von Neumann algebra.** Let `Φ` and `Φ'` be the
continuous extensions, to the von Neumann algebra of `B`, of two homomorphisms `σ` and `σ'` of
`B` into matrices over the algebra of `D`. If a rectangular matrix `T` of operators of the von
Neumann algebra of `D` satisfies `T (σ b) = (σ' b) T` for all `b` in `B`, then
`T (Φ x) = (Φ' x) T` for every `x` in the von Neumann algebra of `B`. -/
theorem IsSectorExtension.mul_eq_mul {B : StarSubalgebra ℂ D.alg}
    {σ : B →⋆ₙₐ[ℂ] Matrix J J D.alg} {σ' : B →⋆ₙₐ[ℂ] Matrix J' J' D.alg}
    {Φ : (D.Space →L[ℂ] D.Space) → Matrix J J (D.Space →L[ℂ] D.Space)}
    {Φ' : (D.Space →L[ℂ] D.Space) → Matrix J' J' (D.Space →L[ℂ] D.Space)}
    (h : IsSectorExtension B σ Φ) (h' : IsSectorExtension B σ' Φ')
    {T : Matrix J' J (D.Space →L[ℂ] D.Space)} (hT : ∀ j k, T j k ∈ D.vnAlg)
    (hint : ∀ b : B, T * (σ b).map D.rep = (σ' b).map D.rep * T)
    {x : D.Space →L[ℂ] D.Space} (hx : x ∈ D.subAlg B) : T * Φ x = Φ' x * T := by
  obtain ⟨b, hbx⟩ := exists_seq_tendsto_vec_of_mem_subAlg hx
  have h1 := h.2 x hx b hbx
  have h2 := h'.2 x hx b hbx
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine D.eq_of_apply_Ω_eq
    (sum_mem fun j _ => mul_mem (hT i j) (subAlg_le_vnAlg B (h.1 x hx j k)))
    (sum_mem fun j _ => mul_mem (subAlg_le_vnAlg B (h'.1 x hx i j)) (hT j k)) ?_
  -- both sides are limits of the same sequence
  have h3 : Tendsto (fun n => ∑ j, T i j (D.vec (σ (b n) j k))) atTop
      (𝓝 ((∑ j, T i j * Φ x j k) D.Ω)) := by
    rw [_root_.sum_apply]
    refine tendsto_finsetSum _ fun j _ => ?_
    rw [mul_apply_eq_comp]
    exact ((T i j).continuous.tendsto _).comp (h1 j k)
  have h4 : Tendsto (fun n => ∑ j, T i j (D.vec (σ (b n) j k))) atTop
      (𝓝 ((∑ j, Φ' x i j * T j k) D.Ω)) := by
    have e : ∀ n, ∑ j, T i j (D.vec (σ (b n) j k)) =
        ∑ j, D.rep (σ' (b n) i j) (T j k D.Ω) := by
      intro n
      have h5 := congrArg (fun y : D.Space →L[ℂ] D.Space => y D.Ω)
        (congrFun (congrFun (hint (b n)) i) k)
      simp only [Matrix.mul_apply, Matrix.map_apply, _root_.sum_apply,
        mul_apply_eq_comp, rep_Ω] at h5
      exact h5
    simp_rw [e]
    rw [_root_.sum_apply]
    refine tendsto_finsetSum _ fun j _ => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n => ‖T j k‖ * ‖D.vec (σ' (b n) i j) - Φ' x i j D.Ω‖) atTop
        (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (h2 i j)).const_mul ‖T j k‖
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    have e2 : D.rep (σ' (b n) i j) (T j k D.Ω) - (Φ' x i j * T j k) D.Ω =
        ((D.rep (σ' (b n) i j) - Φ' x i j) * T j k) D.Ω := by
      rw [sub_mul, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    have h5 := D.norm_mul_apply_Ω_le
      (sub_mem (D.rep_mem_vnAlg (σ' (b n) i j)) (subAlg_le_vnAlg B (h'.1 x hx i j))) (hT j k)
    rw [e2]
    rwa [sub_apply, rep_Ω] at h5
  exact tendsto_nhds_unique h3 h4

end TracialData
