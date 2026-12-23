import Canon.Lemmas.MainEquivalence.PrincipalSteps.AttractorCoefficients
import Canon.Lemmas.MainEquivalence.PrincipalSteps.TriangularMatrix
import Canon.Lemmas.MainEquivalence.OpenCell.Minors
import Canon.Lemmas.MainEquivalence.Reduced.WeightMatrix
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.UnitFrame
import Canon.MainEquivalence.Jets

/-!
# Points of the open cell and functions near the zeros of the coordinate

In a representation with a basis of weight vectors the points of a group act on tuples of functions
near the zeros of the coordinate of a curve. Points of the open cell of a cocharacter do not make
the position of a graded subspace to multiples of powers of the coordinate worse.

## Main definition

* `MainEquivalence.vecMulEquiv`: the action.

## Main results

* `MainEquivalence.position_vecMulEquiv`: the points of the open cell.
* `MainEquivalence.map_vecMulEquiv_const_le`: multiples of one power.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open HopfAlgebra.CellDatum (pointMatrix pointMatrix_mul pointMatrix_one)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}
  {χ : Fin n → X}

section Action

variable {B : Type u} [CommRing B] [Algebra k B]

/-- The points of a group act on the tuples of functions. -/
def vecMulEquiv (hc : FDComod.IsComatrix (k := k) c) (g : Points k H B) :
    (Fin n → B) ≃ₗ[k] Fin n → B :=
  (Matrix.toLinearEquivRight'OfInv (M := pointMatrix c g⁻¹) (M' := pointMatrix c g)
    (by rw [← pointMatrix_mul hc, inv_mul_cancel, pointMatrix_one hc])
    (by rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc])).restrictScalars k

/-- Products act one after the other. -/
theorem vecMulEquiv_mul (hc : FDComod.IsComatrix (k := k) c) (g h : Points k H B)
    (v : Fin n → B) : vecMulEquiv hc (g * h) v = vecMulEquiv hc h (vecMulEquiv hc g v) := by
  show Matrix.vecMul v (pointMatrix c (g * h)) =
    Matrix.vecMul (Matrix.vecMul v (pointMatrix c g)) (pointMatrix c h)
  rw [pointMatrix_mul hc, Matrix.vecMul_vecMul]

end Action

/-- Matrices that do not lower the weights keep the multiples. -/
theorem vecMul_mem_multiples {e : ℕ} {a : Fin n → ℤ} {d : Fin n → ℕ}
    (hd : ∀ i j, a i ≤ a j → d j ≤ d i) {Q : Matrix (Fin n) (Fin n) (C.Jets e)}
    (hQ : ∀ i j, a j < a i → Q i j = 0) {v : Fin n → C.Jets e} (hv : v ∈ C.multiples e d) :
    Matrix.vecMul v Q ∈ C.multiples e d := fun j ↦ by
  refine (Finset.dvd_sum fun i _ ↦ ?_ : _ ∣ ∑ i, v i * Q i j)
  rcases lt_or_ge (a j) (a i) with h | h
  · rw [hQ i j h, mul_zero]
    exact dvd_zero _
  · refine dvd_mul_of_dvd_left (dvd_trans ?_ (hv i)) _
    rw [map_pow, map_pow]
    exact pow_dvd_pow _ (hd i j h)

/-- Automorphisms that keep a subspace do not change the position of others to it. -/
theorem position_map {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (θ : E ≃ₗ[K] E)
    {M : Submodule K E} (hM : M.map θ.toLinearMap = M) (Y : Submodule K E) :
    (Disjoint Y M → Disjoint (Y.map θ.toLinearMap) M) ∧
      Module.finrank K (E ⧸ Y.map θ.toLinearMap ⊔ M) = Module.finrank K (E ⧸ Y ⊔ M) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← hM]
    exact h.map_orderIso (Submodule.orderIsoMapComap θ)
  · refine (Submodule.Quotient.equiv _ _ θ ?_).finrank_eq.symm
    rw [Submodule.map_sup]
    exact congrArg _ hM

section Position

variable (hc : FDComod.IsComatrix (k := k) c)
  (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {ν : X →+ ℤ}
  {e : ℕ} {d : Fin n → ℕ} (hd : ∀ i j, ν (χ i) ≤ ν (χ j) → d j ≤ d i)

include hχ hd

/-- Points with limit one for the opposite cocharacter keep the multiples. -/
theorem map_vecMulEquiv_multiples {u : Points k H (C.Jets e)}
    (hu : ∀ a ∈ unipotentIdeal (innerAction φ) (-ν), pointHom u a = 0) :
    (C.multiples e d).map (vecMulEquiv hc u).toLinearMap = C.multiples e d := by
  have h {u : Points k H (C.Jets e)}
      (hu : ∀ a ∈ unipotentIdeal (innerAction φ) (-ν), pointHom u a = 0) :
      (C.multiples e d).map (vecMulEquiv hc u).toLinearMap ≤ C.multiples e d := by
    rintro _ ⟨v, hv, rfl⟩
    refine vecMul_mem_multiples hd (fun i j hij ↦ ?_) hv
    refine ((pointHom_of_attractor hc hχ).2 hu hij.le).trans (if_neg ?_)
    rintro rfl
    exact lt_irrefl _ hij
  refine (h hu).antisymm fun v hv ↦ ⟨_, h (WeightRep.forall_pointHom_inv hu) ⟨v, hv, rfl⟩, ?_⟩
  refine (vecMulEquiv_mul hc u⁻¹ u v).symm.trans ?_
  rw [inv_mul_cancel]
  exact (congrArg (Matrix.vecMul v) (pointMatrix_one hc)).trans (Matrix.vecMul_one v)

/-- Points of the open cell do not make the position of graded subspaces to multiples worse. -/
theorem position_vecMulEquiv {p u : Points k H (C.Jets e)}
    (hp : ∀ a ∈ attractorIdeal (innerAction φ) ν, pointHom p a = 0)
    (hu : ∀ a ∈ unipotentIdeal (innerAction φ) (-ν), pointHom u a = 0)
    {Γ : Submodule k (Fin n → C.Jets e)}
    (hΓ : ∀ v ∈ Γ, ∀ α, (fun i ↦ if ν (χ i) = α then v i else 0) ∈ Γ) :
    (Disjoint Γ (C.multiples e d) →
        Disjoint (Γ.map (vecMulEquiv hc (p * u)).toLinearMap) (C.multiples e d)) ∧
      Module.finrank k (_ ⧸ Γ.map (vecMulEquiv hc (p * u)).toLinearMap ⊔ C.multiples e d) ≤
        Module.finrank k (_ ⧸ Γ ⊔ C.multiples e d) := by
  have := SatakeTheory.CoarseFunctor.finite_quotient_span_s_pow C e
  have e0 : Γ.map (vecMulEquiv hc (p * u)).toLinearMap =
      (Γ.map (vecMulEquiv hc p).toLinearMap).map (vecMulEquiv hc u).toLinearMap := by
    rw [← Submodule.map_comp]
    exact congrArg (Submodule.map · Γ) (LinearMap.ext fun v ↦ vecMulEquiv_mul hc p u v)
  obtain ⟨h5, h6⟩ := position_map (vecMulEquiv hc u) (map_vecMulEquiv_multiples hc hχ hd hu)
    (Γ.map (vecMulEquiv hc p).toLinearMap)
  have h := finrank_quotient_vecMul_le (K := k) (fun i ↦ ν (χ i)) (pointMatrix c p)
    (fun i j hij ↦ (pointHom_of_attractor hc hχ).1 hp hij)
    (.of_mul_eq_one (pointMatrix c p⁻¹) (by
      rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]))
    Γ (C.multiples e d) hΓ (fun v hv α i ↦ ?_) fun v hv ↦ ?_
  · rw [e0, h6]
    exact ⟨fun h7 ↦ h5 (h.1 h7), h.2⟩
  · dsimp only
    split_ifs
    exacts [hv i, dvd_zero _]
  · have := vecMul_mem_multiples hd (Q := .of fun i j ↦ if ν (χ i) = ν (χ j) then
      pointMatrix c p i j else 0) (fun i j hij ↦ if_neg hij.ne') hv
    refine (congrArg (· ∈ C.multiples e d) (funext fun j ↦ ?_)).mp this
    simp [Matrix.vecMul, dotProduct]

end Position

/-- Constant matrices keep the multiples of a power of the coordinate. -/
theorem map_vecMulEquiv_const_le (hc : FDComod.IsComatrix (k := k) c) {e d : ℕ}
    (g : Points k H (C.Jets e)) :
    (C.multiples e fun _ ↦ d).map (vecMulEquiv hc g).toLinearMap ≤ C.multiples e fun _ ↦ d := by
  rintro _ ⟨v, hv, rfl⟩
  exact vecMul_mem_multiples (a := 0) (fun _ _ _ ↦ le_rfl) (fun _ _ h ↦ absurd h (lt_irrefl _)) hv

end MainEquivalence

end
