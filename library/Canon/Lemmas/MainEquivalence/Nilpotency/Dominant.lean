import Canon.Lemmas.MainEquivalence.Nilpotency.Coweight
import Canon.Lemmas.MainEquivalence.Nilpotency.TangentMatrix

/-!
# Weyl representatives and the semisimple part of a tangent vector

Weyl representatives move the semisimple part of a tangent vector within the torus, so its coweight
may be taken dominant.

## Main results

* `HopfAlgebra.WeightRep.mat_w_mul_diagonal`: a Weyl representative reflects diagonal matrices.
* `HopfAlgebra.WeightRep.exists_isDominantCoweight`: dominant coweights.
-/

noncomputable section

universe u v w

open Matrix Multiplicative

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type v}
  {X : Type u} {Y : Type w} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n) {R : Type*} [CommRing R] [Algebra k R]

/-- A Weyl representative has entries only between weights that the reflection exchanges. -/
theorem mat_w_apply_eq_zero (i : ι) {l m : Fin n} (h : V.χ m ≠ D.P.reflection i (V.χ l)) :
    V.mat (D.w i : Points k H R) l m = 0 := by
  suffices hk : V.mat (D.w i : Points k H k) l m = 0 by
    rw [← D.map_w (Algebra.ofId k R) i, map_mat, Matrix.map_apply, hk, map_zero]
  by_contra hne
  have h' := congrArg (fun g => V.mat g l m) (D.w_tor i (AddMonoidAlgebra.of k X))
  simp only [mat_mul, mat_tor, Matrix.mul_diagonal, Matrix.diagonal_mul] at h'
  have hw : V.mat (D.w i : Points k H (AddMonoidAlgebra k X)) l m =
      algebraMap k (AddMonoidAlgebra k X) (V.mat (D.w i : Points k H k) l m) := by
    rw [← D.map_w (Algebra.ofId k (AddMonoidAlgebra k X)) i, map_mat]
    rfl
  simp only [hw, CellDatum.reflect, MonoidHom.comp_apply, AddMonoidAlgebra.of_apply,
    AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single,
    zero_add, add_zero, mul_one, one_mul] at h'
  have h1 := congrArg (fun f => f.coeff) h'
  simp only [AddMonoidAlgebra.coeff_single] at h1
  exact h (((Finsupp.single_eq_single_iff _ _ _ _).1 h1).resolve_right fun h' => hne h'.1).1

/-- A Weyl representative reflects diagonal matrices of the torus. -/
theorem mat_w_mul_diagonal (i : ι) (s : X → R) :
    V.mat (D.w i : Points k H R) * diagonal (fun j ↦ s (V.χ j)) =
      diagonal (fun j ↦ s (D.P.reflection i (V.χ j))) * V.mat (D.w i : Points k H R) := by
  ext l m
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases h : V.χ m = D.P.reflection i (V.χ l)
  · rw [h]
  · rw [V.mat_w_apply_eq_zero i h, mul_zero, mul_zero]

variable {K : Type*} [Field K] [Algebra k K] {v : tangentSpace k H K} {g : Points k H K}
  {s : X →+ K} {N : Matrix (Fin n) (Fin n) K}

/-- A Weyl representative moves the semisimple part of a tangent vector. -/
theorem exists_tangentAdjoint_coreflection (i : ι)
    (hv : V.tangentMat (tangentAdjoint g v) = diagonal (fun i ↦ s (V.χ i)) + N)
    (hN : IsNilpotent N) (hsN : Commute (diagonal fun i ↦ s (V.χ i)) N) :
    ∃ (g' : Points k H K) (N' : Matrix (Fin n) (Fin n) K),
      V.tangentMat (tangentAdjoint g' v) =
        diagonal (fun j ↦ s (D.P.reflection i (V.χ j))) + N' ∧ IsNilpotent N' ∧
          Commute (diagonal fun j ↦ s (D.P.reflection i (V.χ j))) N' := by
  let W : (Matrix (Fin n) (Fin n) K)ˣ := ⟨V.mat (D.w i), V.mat (D.w i)⁻¹, V.mat_mul_inv _,
    V.mat_inv_mul _⟩
  have hd : W.1 * diagonal (fun i ↦ s (V.χ i)) * W⁻¹.1 =
      diagonal fun j ↦ s (D.P.reflection i (V.χ j)) := by
    rw [V.mat_w_mul_diagonal i s, mul_assoc, W.mul_inv, mul_one]
  refine ⟨D.w i * g, W.1 * N * W⁻¹.1, ?_, ?_, ?_⟩
  · rw [tangentAdjoint_mul, LinearMap.comp_apply, V.tangentMat_tangentAdjoint, hv, ← hd,
      ← add_mul, ← mul_add]
    rfl
  · obtain ⟨m, hm⟩ := hN
    exact ⟨m, by rw [Units.conj_pow, hm, mul_zero, zero_mul]⟩
  · rw [← hd]
    have h := hsN.eq
    simp only [commute_iff_eq, mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc N, ← h, mul_assoc]

/-- **Dominance.** A tangent vector over a field that is the sum of a vector `s` of the torus and a
nilpotent one that commutes with it, has a conjugate for which the coweight of `s` is dominant. -/
theorem exists_isDominantCoweight [Finite ι] [D.P.IsReduced] (b : D.P.Base)
    (hv : V.tangentMat (tangentAdjoint g v) = diagonal (fun i ↦ s (V.χ i)) + N)
    (hN : IsNilpotent N) (hsN : Commute (diagonal fun i ↦ s (V.χ i)) N) {ℓ : K →+ ℚ} {l : Y}
    (hl : ∀ x, ℓ (s x) = D.P.toLinearMap x l) (h0 : l ≠ 0) :
    ∃ (g' : Points k H K) (s' : X →+ K) (N' : Matrix (Fin n) (Fin n) K) (l' : Y),
      V.tangentMat (tangentAdjoint g' v) = diagonal (fun i ↦ s' (V.χ i)) + N' ∧ IsNilpotent N' ∧
        Commute (diagonal fun i ↦ s' (V.χ i)) N' ∧ (∀ x, ℓ (s' x) = D.P.toLinearMap x l') ∧
          l' ≠ 0 ∧ b.IsDominantCoweight l' := by
  obtain ⟨w, hw, hdom⟩ := b.exists_isDominantCoweight_apply l
  suffices h : ∃ (g' : Points k H K) (s' : X →+ K) (N' : Matrix (Fin n) (Fin n) K),
      V.tangentMat (tangentAdjoint g' v) = diagonal (fun i ↦ s' (V.χ i)) + N' ∧ IsNilpotent N' ∧
        Commute (diagonal fun i ↦ s' (V.χ i)) N' ∧ ∀ x, ℓ (s' x) = D.P.toLinearMap x (w l) by
    obtain ⟨g', s', N', h1, h2, h3, h4⟩ := h
    exact ⟨g', s', N', w l, h1, h2, h3, h4, by simpa using h0, hdom⟩
  have step (i : ι) {y : Y ≃ₗ[ℤ] Y} {g' : Points k H K} {s' : X →+ K}
      {N' : Matrix (Fin n) (Fin n) K}
      (h1 : V.tangentMat (tangentAdjoint g' v) = diagonal (fun i ↦ s' (V.χ i)) + N')
      (h2 : IsNilpotent N') (h3 : Commute (diagonal fun i ↦ s' (V.χ i)) N')
      (h4 : ∀ x, ℓ (s' x) = D.P.toLinearMap x (y l)) :
      ∃ (g' : Points k H K) (s' : X →+ K) (N' : Matrix (Fin n) (Fin n) K),
        V.tangentMat (tangentAdjoint g' v) = diagonal (fun i ↦ s' (V.χ i)) + N' ∧
          IsNilpotent N' ∧ Commute (diagonal fun i ↦ s' (V.χ i)) N' ∧
            ∀ x, ℓ (s' x) = D.P.toLinearMap x ((D.P.coreflection i * y) l) := by
    obtain ⟨g'', N'', h⟩ := V.exists_tangentAdjoint_coreflection i h1 h2 h3
    refine ⟨g'', s'.comp (D.P.reflection i).toLinearMap.toAddMonoidHom, N'', h.1, h.2.1, h.2.2,
      fun x ↦ (h4 _).trans ?_⟩
    simp [RootPairing.coreflection_apply, RootPairing.reflection_apply, RootPairing.root',
      RootPairing.coroot', mul_comm]
  clear hdom
  induction hw using Subgroup.closure_induction_left with
  | one => exact ⟨g, s, N, hv, hN, hsN, hl⟩
  | mul_left x hx y _ h =>
    obtain ⟨⟨i, -, rfl⟩, g', s', N', h1, h2, h3, h4⟩ := hx, h
    exact step i h1 h2 h3 h4
  | inv_mul_cancel x hx y _ h =>
    obtain ⟨⟨i, -, rfl⟩, g', s', N', h1, h2, h3, h4⟩ := hx, h
    rw [D.P.coreflection_inv]
    exact step i h1 h2 h3 h4

end HopfAlgebra.WeightRep
