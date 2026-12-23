/-
The action of two-forms on positive spinors: any orthonormal basis, the Hodge star, change of
frame, and a bound.
-/
import Canon.Lemmas.Manifold.HodgeStarFour
import Canon.Lemmas.Manifold.SpincFour.SpinConnection
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.FrameAlgebra
import Canon.Lemmas.Riemannian.FrameContraction
import Canon.SeibergWitten.Four.Equations

/-!
# Two-forms acting on positive spinors

For a spin-c structure `S` the matrix `S.cliffordTwoForm i x β` is computed with any orthonormal
basis, is unchanged by the Hodge star and by projection to self-dual forms, transforms by
conjugation between frames, and its quadratic form is bounded by the values of `β` on pairs of
unit vectors.

## Main results

* `Manifold.SpincStructureFour.cliffordTwoForm_eq_sum`: the formula in an orthonormal basis.
* `Manifold.SpincStructureFour.cliffordTwoForm_selfDualPart`: `ρ(β⁺) = ρ(β)`.
* `Manifold.SpincStructureFour.cliffordTwoForm_mul_coordPlus`: the change of frame.
* `Manifold.SpincStructureFour.norm_dotProduct_cliffordTwoForm_le`: the bound.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Matrix

/-- The quadratic form of a unitary matrix is bounded by the squared norm. -/
theorem norm_dotProduct_mulVec_le_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (v : n → ℂ) :
    ‖star v ⬝ᵥ (U *ᵥ v)‖ ≤ (star v ⬝ᵥ v).re := by
  have hn : ∀ w : n → ℂ, ‖WithLp.toLp 2 w‖ ^ 2 = (star w ⬝ᵥ w).re := fun w => by
    rw [← @inner_self_eq_norm_sq ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hUv : ‖WithLp.toLp 2 (U *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [hn, hn, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  calc ‖star v ⬝ᵥ (U *ᵥ v)‖
      = ‖inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 (U *ᵥ v))‖ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    _ ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (U *ᵥ v)‖ := norm_inner_le_norm _ _
    _ = (star v ⬝ᵥ v).re := by rw [hUv, ← sq, hn]

end Matrix

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} {i j : S.Index} {x : M}
  {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}

/-- The Clifford matrices of an orthonormal basis satisfy the relations. -/
theorem isUnitaryClifford_clifford (hx : x ∈ S.baseSet i)
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) :
    IsUnitaryClifford fun k => S.clifford i x (b k) := fun k l => by
  show (S.clifford i x (b k))ᴴ * S.clifford i x (b l) +
    (S.clifford i x (b l))ᴴ * S.clifford i x (b k) = _
  rw [S.conjTranspose_clifford_mul_add hx, hb]
  split_ifs
  · ext r s; by_cases h : r = s <;> simp [h, Matrix.ofNat_apply]
  · simp

/-- The action of a two-form in any orthonormal basis of the tangent space. -/
theorem cliffordTwoForm_eq_sum (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) :
    S.cliffordTwoForm i x β = (1 / 2 : ℝ) • ∑ k, ∑ l,
      β ![b k, b l] • -((S.clifford i x (b k))ᴴ * S.clifford i x (b l)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  let m := β.toAlternatingMap.toMultilinearMap
  let γ := S.clifford i x
  have hl : ∀ u v, m.toLinearMap ![0, v] 0 u = β ![u, v] := fun u v =>
    congrArg β (funext fun t => by fin_cases t <;> rfl)
  have hr : ∀ u v, m.toLinearMap ![u, 0] 1 v = β ![u, v] := fun u v =>
    congrArg β (funext fun t => by fin_cases t <;> rfl)
  let Br : TangentSpace (𝓡 4) x → TangentSpace (𝓡 4) x →ₗ[ℝ] TangentSpace (𝓡 4) x →ₗ[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ := fun u =>
    LinearMap.mk₂ ℝ (fun v v' => m.toLinearMap ![u, 0] 1 v • -((γ u)ᴴ * γ v'))
      (fun v w v' => by simp only [map_add, add_smul])
      (fun c v v' => by simp only [map_smul, smul_eq_mul, mul_smul])
      (fun v v' w' => by simp only [map_add, Matrix.mul_add, neg_add, smul_add])
      (fun c v v' => by simp only [map_smul, Matrix.mul_smul, ← smul_neg]; rw [smul_comm])
  let Bl : TangentSpace (𝓡 4) x → TangentSpace (𝓡 4) x →ₗ[ℝ] TangentSpace (𝓡 4) x →ₗ[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ := fun v =>
    LinearMap.mk₂ ℝ (fun u u' => m.toLinearMap ![0, v] 0 u • -((γ u')ᴴ * γ v))
      (fun v w v' => by simp only [map_add, add_smul])
      (fun c v v' => by simp only [map_smul, smul_eq_mul, mul_smul])
      (fun v v' w' => by simp only [map_add, conjTranspose_add, Matrix.add_mul, neg_add, smul_add])
      (fun c v v' => by
        simp only [map_smul, conjTranspose_smul, star_trivial, Matrix.smul_mul, ← smul_neg]
        rw [smul_comm])
  let s := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) x)
  let e := b.toOrthonormalBasis (orthonormal_iff_ite.2 hb)
  have he : ∀ k, e k = b k := fun k => by simp [e]
  have key : ∑ k, ∑ l, β ![s k, s l] • -((γ (s k))ᴴ * γ (s l)) =
      ∑ k, ∑ l, β ![e k, e l] • -((γ (e k))ᴴ * γ (e l)) := by
    calc ∑ k, ∑ l, β ![s k, s l] • -((γ (s k))ᴴ * γ (s l))
        = ∑ k, ∑ l, β ![s k, e l] • -((γ (s k))ᴴ * γ (e l)) :=
          Finset.sum_congr rfl fun k _ => by
            simpa only [Br, LinearMap.mk₂_apply, hr] using
              InnerProductSpace.sum_apply₂_orthonormalBasis_eq (Br (s k)) s e
      _ = ∑ k, ∑ l, β ![e k, e l] • -((γ (e k))ᴴ * γ (e l)) := by
          rw [Finset.sum_comm, Finset.sum_comm (f := fun k l =>
            β ![e k, e l] • -((γ (e k))ᴴ * γ (e l)))]
          exact Finset.sum_congr rfl fun l _ => by
            simpa only [Bl, LinearMap.mk₂_apply, hl] using
              InnerProductSpace.sum_apply₂_orthonormalBasis_eq (Bl (e l)) s e
  simp only [he] at key
  rw [← key]
  simp only [cliffordTwoForm, ← Complex.coe_smul]
  push_cast
  rfl

/-- Two products of Clifford matrices of a positively oriented orthonormal basis agree. -/
theorem clifford_pairs_eq (hx : x ∈ S.baseSet i)
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0)
    (ho : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    let γ := fun k => S.clifford i x (b k)
    (γ 0)ᴴ * γ 1 = (γ 2)ᴴ * γ 3 ∧ (γ 0)ᴴ * γ 2 = (γ 3)ᴴ * γ 1 ∧
      (γ 0)ᴴ * γ 3 = (γ 1)ᴴ * γ 2 := by
  intro γ
  have h : IsUnitaryClifford γ := isUnitaryClifford_clifford hx hb
  have h0 : (γ 0)ᴴ * γ 1 * ((γ 2)ᴴ * γ 3) = -1 := by
    rw [← Matrix.mul_assoc]; exact S.clifford_orientation i x hx b hb ho
  have e01 : (γ 0)ᴴ * γ 1 = (γ 2)ᴴ * γ 3 := by
    have h10 : (γ 1)ᴴ * γ 0 * ((γ 0)ᴴ * γ 1) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ 0), h.self_mul_conjTranspose, Matrix.one_mul,
        h.conjTranspose_mul_self]
    have h1 := congrArg ((γ 1)ᴴ * γ 0 * ·) h0
    simp only [← Matrix.mul_assoc ((γ 1)ᴴ * γ 0) ((γ 0)ᴴ * γ 1), h10, Matrix.one_mul,
      Matrix.mul_neg, Matrix.mul_one] at h1
    rw [h1, h.conjTranspose_mul_swap (show (0 : Fin 4) ≠ 1 by decide), neg_neg]
  have e1 : γ 1 = γ 0 * ((γ 2)ᴴ * γ 3) := by
    rw [← e01, ← Matrix.mul_assoc, h.self_mul_conjTranspose, Matrix.one_mul]
  refine ⟨e01, ?_, ?_⟩
  · calc (γ 0)ᴴ * γ 2 = -((γ 2)ᴴ * γ 0) := h.conjTranspose_mul_swap (by decide)
      _ = (γ 2)ᴴ * (γ 3 * (γ 3)ᴴ) * -γ 0 := by
        rw [h.self_mul_conjTranspose, Matrix.mul_one, Matrix.mul_neg]
      _ = (γ 2)ᴴ * γ 3 * -((γ 3)ᴴ * γ 0) := by simp only [Matrix.mul_assoc, Matrix.mul_neg]
      _ = (γ 2)ᴴ * γ 3 * ((γ 0)ᴴ * γ 3) := by
        rw [h.conjTranspose_mul_swap (show (0 : Fin 4) ≠ 3 by decide), neg_neg]
      _ = (γ 3)ᴴ * γ 1 := by
        rw [h.conjTranspose_mul_swap (show (3 : Fin 4) ≠ 2 by decide), e1, ← Matrix.mul_assoc]
        simp only [Matrix.mul_assoc, Matrix.neg_mul]
        rw [← Matrix.mul_assoc (γ 0) ((γ 2)ᴴ), show γ 0 * (γ 2)ᴴ = -(γ 2 * (γ 0)ᴴ) from
          eq_neg_of_add_eq_zero_left ((h.mul_conjTranspose_add 0 2).trans (if_neg (by decide)))]
        simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
  · calc (γ 0)ᴴ * γ 3 = -((γ 3)ᴴ * γ 0) := h.conjTranspose_mul_swap (by decide)
      _ = (γ 3)ᴴ * (γ 2 * (γ 2)ᴴ) * -γ 0 := by
        rw [h.self_mul_conjTranspose, Matrix.mul_one, Matrix.mul_neg]
      _ = (γ 3)ᴴ * γ 2 * -((γ 2)ᴴ * γ 0) := by simp only [Matrix.mul_assoc, Matrix.mul_neg]
      _ = (γ 3)ᴴ * γ 2 * ((γ 0)ᴴ * γ 2) := by
        rw [h.conjTranspose_mul_swap (show (0 : Fin 4) ≠ 2 by decide), neg_neg]
      _ = (γ 1)ᴴ * γ 2 := by
        rw [e1]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The Hodge star does not change the action on positive spinors. -/
theorem cliffordTwoForm_hodgeStar (hx : x ∈ S.baseSet i)
    (β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    S.cliffordTwoForm i x (hodgeStar g o 2 β x) = S.cliffordTwoForm i x (β x) := by
  obtain ⟨B, hB, ho⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ :=
    hodgeStar_two_form_four_values g o finrank_euclideanSpace_fin B hB ho β
  obtain ⟨e1, e2, e3⟩ := clifford_pairs_eq (S := S) hx hB ho
  have h := isUnitaryClifford_clifford (S := S) hx hB
  rw [cliffordTwoForm_eq_sum _ hB, cliffordTwoForm_eq_sum _ hB]
  congr 1
  have self : ∀ (η : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (u : TangentSpace (𝓡 4) x),
      η ![u, u] = 0 := fun η u => η.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
  have sw := fun (k l : Fin 4) (hkl : k ≠ l) => h.conjTranspose_mul_swap hkl
  simp only [Fin.sum_univ_four, self, zero_smul, add_zero, zero_add,
    ContinuousAlternatingMap.apply_pair_swap _ (B 0) (B 1),
    ContinuousAlternatingMap.apply_pair_swap _ (B 0) (B 2),
    ContinuousAlternatingMap.apply_pair_swap _ (B 0) (B 3),
    ContinuousAlternatingMap.apply_pair_swap _ (B 1) (B 2),
    ContinuousAlternatingMap.apply_pair_swap _ (B 3) (B 1),
    ContinuousAlternatingMap.apply_pair_swap _ (B 2) (B 3),
    sw 0 1 (by decide), sw 0 2 (by decide), sw 0 3 (by decide), sw 1 2 (by decide),
    sw 3 1 (by decide), sw 2 3 (by decide), a1, a2, a3, a4, a5, a6, ← e1, ← e2, ← e3]
  module

/-- Only the self-dual part of a two-form acts on positive spinors. -/
theorem cliffordTwoForm_selfDualPart (hx : x ∈ S.baseSet i)
    (β η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    S.cliffordTwoForm i x ((selfDualPart g o β - η) x) =
      S.cliffordTwoForm i x (β x) - S.cliffordTwoForm i x (η x) := by
  obtain ⟨B, hB, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  have h := cliffordTwoForm_hodgeStar (S := S) hx β
  simp only [cliffordTwoForm_eq_sum _ hB] at h ⊢
  simp only [selfDualPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_coe, id_eq,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, sub_smul,
    smul_assoc, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
    smul_sub, smul_add] at h ⊢
  linear_combination (norm := module) (1 / 2 : ℝ) • h

/-- The change of frame. -/
theorem cliffordTwoForm_mul_coordPlus (hi : x ∈ S.baseSet i) (hj : x ∈ S.baseSet j)
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    S.cliffordTwoForm i x β * S.coordPlus i j x = S.coordPlus i j x * S.cliffordTwoForm j x β := by
  have key : ∀ u v, (S.clifford i x u)ᴴ * S.clifford i x v * S.coordPlus i j x =
      S.coordPlus i j x * ((S.clifford j x u)ᴴ * S.clifford j x v) := fun u v => by
    have h2 := S.clifford_coordChange i j x ⟨hi, hj⟩ u
    have h1 : S.coordPlus i j x * (S.clifford j x u)ᴴ =
        (S.clifford i x u)ᴴ * S.coordMinus i j x := by
      have h3 := congrArg (fun T => S.coordPlus i j x * Tᴴ * S.coordMinus i j x) h2
      simp only [conjTranspose_mul] at h3
      rw [← Matrix.mul_assoc (S.coordPlus i j x) (S.coordPlus i j x)ᴴ,
        show S.coordPlus i j x * (S.coordPlus i j x)ᴴ = 1 from
          Matrix.mem_unitaryGroup_iff.1 (S.coordPlus_mem_unitaryGroup i j x ⟨hi, hj⟩),
        Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        show (S.coordMinus i j x)ᴴ * S.coordMinus i j x = 1 from
          Matrix.mem_unitaryGroup_iff'.1 (S.coordMinus_mem_unitaryGroup i j x ⟨hi, hj⟩),
        Matrix.mul_one] at h3
      exact h3.symm
    rw [Matrix.mul_assoc, S.clifford_coordChange i j x ⟨hi, hj⟩ v, ← Matrix.mul_assoc, ← h1,
      Matrix.mul_assoc]
  simp only [cliffordTwoForm, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
    Matrix.neg_mul, Matrix.mul_neg, key]

/-- The quadratic form of `ρ(β)` is bounded by eight times a bound of `β` on unit vectors. -/
theorem norm_dotProduct_cliffordTwoForm_le (hx : x ∈ S.baseSet i)
    {β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} {K : ℝ}
    (hK : ∀ u v, g.inner x u u = 1 → g.inner x v v = 1 → |β ![u, v]| ≤ K) (φ : Fin 2 → ℂ) :
    ‖star φ ⬝ᵥ (S.cliffordTwoForm i x β *ᵥ φ)‖ ≤ 8 * K * (star φ ⬝ᵥ φ).re := by
  obtain ⟨B, hB, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  have h := isUnitaryClifford_clifford (S := S) hx hB
  have hu : ∀ k l, ((S.clifford i x (B k))ᴴ * S.clifford i x (B l))ᴴ *
      ((S.clifford i x (B k))ᴴ * S.clifford i x (B l)) = 1 := fun k l => by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (S.clifford i x (B k)), h.self_mul_conjTranspose k, Matrix.one_mul,
      h.conjTranspose_mul_self l]
  rw [cliffordTwoForm_eq_sum _ hB]
  simp only [smul_mulVec, Matrix.sum_mulVec, neg_mulVec, dotProduct_smul, dotProduct_sum,
    dotProduct_neg, norm_smul, smul_neg]
  calc ‖(1 / 2 : ℝ)‖ * ‖∑ k, ∑ l, -(β ![B k, B l] •
          (star φ ⬝ᵥ (((S.clifford i x (B k))ᴴ * S.clifford i x (B l)) *ᵥ φ)))‖
      ≤ (1 / 2 : ℝ) * ∑ _k : Fin 4, ∑ _l : Fin 4, K * (star φ ⬝ᵥ φ).re := by
        rw [show ‖(1 / 2 : ℝ)‖ = (1 / 2 : ℝ) by norm_num]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))) (by norm_num)
        have hk := hK (B k) (B l) ((hB k k).trans (if_pos rfl)) ((hB l l).trans (if_pos rfl))
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hk (norm_dotProduct_mulVec_le_of_unitary (hu k l) φ) (norm_nonneg _)
          ((abs_nonneg _).trans hk)
    _ = 8 * K * (star φ ⬝ᵥ φ).re := by simp; ring

end Manifold.SpincStructureFour
