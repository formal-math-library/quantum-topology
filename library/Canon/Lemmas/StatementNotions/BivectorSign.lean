/-
The contraction of a bivector with an alternating form in either slot.
-/
import Canon.QuantumRep.SUn.HitchinConnection

/-!
# The slot in which a bivector is contracted

The contraction of a bivector `G` with an alternating form `B` takes a vector `Y` to `G(B(·, Y))` or
to `G(B(Y, ·))`.  The two differ by the sign of `G`.

## Main results

* `StatementNotions.isContractedBivector_flip_iff`: the contraction.
* `StatementNotions.isBivectorDecomposition_neg`: the coefficients of the negative of a bivector.
-/

open QuantumRep.SUn

noncomputable section

namespace StatementNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)}

/-- The covector `B(Y, ·)` of an alternating form. -/
theorem complexCovector_flip (hB : ∀ v w, B v w = -B w v) (Y : E) :
    complexCovector B.flip Y = -complexCovector B Y := by
  ext X
  change ((B Y X : ℝ) : ℂ) = -((B X Y : ℝ) : ℂ)
  rw [hB Y X, Complex.ofReal_neg]

/-- The contraction of a bivector with `B(Y, ·)` is that of its negative with `B(·, Y)`. -/
theorem isContractedBivector_flip_iff (hB : ∀ v w, B v w = -B w v) {J J' : E → E} :
    IsContractedBivector J J' (complexCovector B.flip) G ↔
      IsContractedBivector J J' (complexCovector B) (-G) := by
  have h : ∀ α Y, (-G) α (complexCovector B Y) = G α (complexCovector B.flip Y) := fun α Y => by
    rw [complexCovector_flip hB, map_neg]
    rfl
  exact ⟨fun H => ⟨fun α β => congrArg Neg.neg (H.symm α β),
      fun α β hα => (congrArg Neg.neg (H.vanish α β hα)).trans neg_zero,
      fun α Y => (h α Y).trans (H.contract α Y)⟩,
    fun H => ⟨fun α β => neg_injective (H.symm α β),
      fun α β hα => neg_eq_zero.1 (H.vanish α β hα),
      fun α Y => (h α Y).symm.trans (H.contract α Y)⟩⟩

/-- The negative of a bivector has the negative coefficients. -/
theorem isBivectorDecomposition_neg {N : ℕ} {covector : E → E →L[ℝ] ℂ} {η : E → E → ℝ}
    {a : Fin N → Fin N → ℂ} {X : Fin N → E} (h : IsBivectorDecomposition (-G) covector η a X) :
    IsBivectorDecomposition G covector η (fun i j => -a i j) X := fun α Z => by
  have h1 := h α Z
  rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_eq_iff_eq_neg] at h1
  simp only [h1, neg_mul, Finset.sum_neg_distrib]

end StatementNotions

end
