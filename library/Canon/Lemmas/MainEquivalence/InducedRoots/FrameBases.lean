import Canon.Lemmas.MainEquivalence.InducedRoots.HyperbolicMaps
import Canon.Lemmas.MainEquivalence.InducedRoots.IdempotentMatrices

/-!
# Bases from frames

## Main results

* `SatakeTheory.IsFrameModulo.isIdempotentElem`: the products of the vectors of a frame are an
  idempotent matrix.
* `SatakeTheory.IsFrameModulo.exists_isDualModulo`: if its image is free, there are dual bases.
-/

open QuadraticMap

namespace SatakeTheory.IsFrameModulo

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}
  {N' K E : Submodule R V} {p : ℕ} {v w : Fin p → V} (h : IsFrameModulo Q N' K E v w)

variable (Q v w) in
/-- The products of the vectors of a frame. -/
def gram : Matrix (Fin p) (Fin p) R :=
  .of fun i j => polar Q (v j) (w i)

include h

theorem gram_mulVec {x : V} (hx : x ∈ E) :
    (gram Q v w).mulVec (fun i => polar Q x (w i)) = fun i => polar Q x (w i) := by
  funext i
  have := h.polar_eq_zero _ (h.sub_sum_mem x hx) i
  rw [polar_sub_left, sub_eq_zero, polar_comm _ (∑ i, _), polar_sum_smul_right] at this
  simp only [this, Matrix.mulVec, dotProduct, gram, Matrix.of_apply, polar_comm Q (w i), mul_comm]

theorem isIdempotentElem : IsIdempotentElem (gram Q v w) :=
  Matrix.ext fun i j => congrFun (h.gram_mulVec (h.mem j)) i

/-- **Dual bases from a frame.** -/
theorem isDualModulo {d : ℕ} {A : Matrix (Fin p) (Fin d) R} {B : Matrix (Fin d) (Fin p) R}
    (hAB : A * B = gram Q v w) (hBA : B * A = 1) :
    IsDualModulo Q N' K E (fun i => ∑ j, A j i • v j) fun i => ∑ j, B i j • w j := by
  have hB (x : V) : (fun i => polar Q x (∑ j, B i j • w j)) =
      B.mulVec fun j => polar Q x (w j) := funext fun i => polar_sum_smul_right _ _ _
  refine isDualModulo_iff.2 ⟨⟨h.le, fun i => sum_mem fun j _ => E.smul_mem _ (h.mem j),
    fun i => sum_mem fun j _ => N'.smul_mem _ (h.mem' j), fun x hx i => ?_, fun x hx => ?_⟩,
    fun i j => ?_⟩
  · exact (congrFun (hB x) i).trans (by simp [Matrix.mulVec, dotProduct, h.polar_eq_zero x hx])
  · have h₁ : ∑ i, polar Q x (∑ j, B i j • w j) • ∑ j, A j i • v j =
        ∑ j, (A.mulVec fun i => polar Q x (∑ j, B i j • w j)) j • v j := by
      simp only [Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    rw [h₁, hB, Matrix.mulVec_mulVec, hAB, h.gram_mulVec hx]
    exact h.sub_sum_mem x hx
  · have h₁ : (fun m => polar Q (∑ l, A l i • v l) (w m)) = (gram Q v w * A).col i := by
      funext m
      rw [polar_comm, polar_sum_smul_right]
      simp [Matrix.mul_apply, gram, polar_comm Q (w m), mul_comm]
    have h₂ : B * (gram Q v w * A) = 1 := by
      rw [← hAB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBA, Matrix.one_mul, hBA]
    refine (congrFun (hB _) j).trans ?_
    rw [h₁]
    exact (congrFun (congrFun h₂ j) i).trans (by simp [Matrix.one_apply, eq_comm])

/-- **Dual bases from a frame**, after a change of the ring. -/
theorem exists_isDualModulo {S : Type*} [CommRing S] {σ : S →+* R} {P : Matrix (Fin p) (Fin p) S}
    (hP : gram Q v w = P.map σ) {g : S} (hg : IsUnit (σ g)) {d : ℕ} {A : Matrix (Fin p) (Fin d) S}
    {B : Matrix (Fin d) (Fin p) S} (hAB : A * B = g • P) (hBA : B * A = g • 1) :
    ∃ v' w' : Fin d → V, IsDualModulo Q N' K E v' w' := by
  obtain ⟨u, hu⟩ := hg
  have hu' : (↑u⁻¹ : R) * σ g = 1 := hu ▸ u.inv_mul
  refine ⟨_, _, h.isDualModulo (A := A.map σ) (B := (↑u⁻¹ : R) • B.map σ) ?_ ?_⟩
  · rw [Matrix.mul_smul, ← Matrix.map_mul, hAB, hP]
    ext i j
    simp [← mul_assoc, hu']
  · rw [Matrix.smul_mul, ← Matrix.map_mul, hBA]
    ext i j
    simp [hu', Matrix.one_apply, apply_ite σ]

end SatakeTheory.IsFrameModulo
