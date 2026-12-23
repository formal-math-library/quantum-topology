/-
Braids in the completed tensor powers of the quantum group over series in a square root.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Links3.Braid.Row
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Braiding
import Canon.Published3.Braid.CompletedInvariant

/-!
# Braids in the completed tensor powers of `U_√ℏ`

The universal R-matrix `R` of `U_√ℏ` puts beads on the strands of a braid. In the proofs these beads
lie in the completed tensor powers `Canon.FormalQuantumGroup.RootPower`, and the braid group maps to
the semidirect product of the units of such a power with the permutations of its factors. For a
Cartan datum the powers are the official ones, and the two components of a braid in the semidirect
product are given by its official universal invariant and its permutation.

## Main results

* `Published3.Links.BraidLegs.braidValue_ofWord`: the value of a braid is the official universal
  invariant of a word of the braid, with the components numbered by their lower ends.
* `Published3.Links.BraidLegs.braidLegs_inv_ofWord`: both components of the inverse of a braid in
  the semidirect product.
-/

noncomputable section

namespace Published3.Links.BraidLegs

open PowerSeries Canon.FormalQuantumGroup Bridge.UhFormal
open QuantumGroup (UhB UhSqrt)
open RootRMatrix (isUniversalRMatrix_rMatrixOp)

/-! ### Algebras with permutations -/

section Permutations

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k⟦X⟧ A] {n : ℕ}

/-- A permutation moves an element in one factor. -/
theorem permuteLegs_completedLeg (π : Equiv.Perm (Fin n)) (i : Fin n) (x : A) :
    permuteLegs (k := k) π (completedLeg i x) = completedLeg (π i) x := by
  rw [completedLeg, AlgHom.comp_apply, permuteLegs_toCompletion, completedLeg, AlgHom.comp_apply]
  refine congrArg _ ((permuteFactors_tprod π (Pi.mulSingle i x)).trans (congrArg _ ?_))
  ext l
  simp [Pi.mulSingle_apply, Equiv.symm_apply_eq]

/-- A permutation of a product, after a permutation `τ` of order two. -/
theorem permuteLegs_mul (π : Equiv.Perm (Fin n)) {τ : Equiv.Perm (Fin n)} (hτ : τ * τ = 1)
    (x y : Hadic.completedPower k A n) : permuteLegs (π * τ) (permuteLegs τ x * y) =
      permuteLegs π x * permuteLegs π (permuteLegs τ y) := by
  have h (σ ρ : Equiv.Perm (Fin n)) (z : Hadic.completedPower k A n) :
      permuteLegs (σ * ρ) z = permuteLegs σ (permuteLegs ρ z) :=
    DFunLike.congr_fun (map_mul permuteLegs σ ρ) z
  rw [h, map_mul, map_mul, ← h τ τ, hτ, map_one, AlgHom.one_apply]

end Permutations

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : QuantumGroup.CartanDatum I} {n : ℕ}

/-! ### Legs -/

/-- An element in a factor of the official power lies in the leg with the same number. -/
theorem power_completedLeg (i : Fin n) (x : U k C) :
    power k C n (completedLeg i x) = legHom C i x := by
  change powerHom k C n _ = _
  rw [powerHom, completedLeg, AlgHom.comp_apply, Hadic.completionLift_toCompletion,
    Canon.tensorPowerLift_single]

/-- An element with two legs lies in the legs with the same numbers. -/
theorem power_completedLegs {p q : Fin n} (hpq : p ≠ q)
    (z : Hadic.completedTensor k (U k C) (U k C)) :
    power k C n (completedLegs hpq z) =
      rootPlace C.toOther.a (scaling k C) (pairLeg hpq) (square k C z) := by
  refine LinearMap.congr_fun (Hadic.completedTensor_linearMap_ext k
    (g₁ := (power k C n).toLinearMap ∘ₗ (completedLegs hpq).toLinearMap)
    (g₂ := (rootPlace C.toOther.a (scaling k C) (pairLeg hpq)).toLinearMap ∘ₗ
      (square k C).toLinearMap) fun x y => ?_) z
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply]
  rw [completedLegs_tmul_eq_mul, map_mul, power_completedLeg, power_completedLeg, square_tmul,
    map_mul, rootPlace_legHom, rootPlace_legHom, pairLeg_zero, pairLeg_one]

/-- **The permutations** of the factors are those of the legs. -/
theorem power_permuteLegs (π : Equiv.Perm (Fin n)) (x : Hadic.completedPower k (U k C) n) :
    power k C n (permuteLegs π x) =
      rootPlace C.toOther.a (scaling k C) π.toEmbedding (power k C n x) := by
  have key : (power k C n).toAlgHom.comp (permuteLegs π) =
      (rootPlace C.toOther.a (scaling k C) π.toEmbedding).comp (power k C n).toAlgHom :=
    Hadic.completion_algHom_ext k fun s => DFunLike.congr_fun
      (f := ((power k C n).toAlgHom.comp (permuteLegs π)).comp (Hadic.toCompletion k _))
      (g := ((rootPlace C.toOther.a (scaling k C) π.toEmbedding).comp
        (power k C n).toAlgHom).comp (Hadic.toCompletion k _))
      (PiTensorProduct.algHom_ext fun i => AlgHom.ext fun x => by
        change power k C n (permuteLegs π (completedLeg i x)) =
          rootPlace C.toOther.a (scaling k C) π.toEmbedding (power k C n (completedLeg i x))
        rw [permuteLegs_completedLeg, power_completedLeg, power_completedLeg, rootPlace_legHom]
        rfl) s
  exact DFunLike.congr_fun key x

/-! ### The R-matrix -/

variable [Fintype I] [DecidableEq I] {w : List I} (hC : C.IsFiniteType)
  (h : IsStandardData C.toOther (scaling k C) w)

/-- The R-matrix in two factors is the bead of the legs. -/
theorem map_rMatrix {p q : Fin n} (hpq : p ≠ q) :
    Units.map (((power k C n).toAlgHom.comp (completedLegs hpq)).toMonoidHom)
      (isUniversalRMatrix_rMatrixOp h hC).isUnit.unit = legBead h p q := by
  refine Units.ext ?_
  rw [coe_legBead_of_ne h hpq, ← square_rMatrixOp hC h]
  exact power_completedLegs hpq _

/-- The R-matrix in two factors is the bead of the legs. -/
theorem power_rMatrix {p q : Fin n} (hpq : p ≠ q) :
    power k C n (completedLegs hpq (UhB.rMatrixOp k C (UhSqrt.parameter k) hC w)) =
      (legBead h p q : RootPower C.toOther.a (scaling k C) n) := by
  rw [← map_rMatrix hC h hpq]
  rfl

/-- The inverse R-matrix in two factors is the inverse of the bead of the legs. -/
theorem power_rMatrix_inv {p q : Fin n} (hpq : p ≠ q) :
    power k C n (completedLegs hpq (↑(isUniversalRMatrix_rMatrixOp h hC).isUnit.unit⁻¹ :
      Hadic.completedTensor k (U k C) (U k C))) =
        (↑(legBead h p q)⁻¹ : RootPower C.toOther.a (scaling k C) n) := by
  rw [← map_rMatrix hC h hpq, ← map_inv]
  rfl

/-! ### Braids -/

/-- The value of a crossing. -/
theorem braidValue_letter (a : Fin (n - 1) × Bool) :
    (braidValue h (cond a.2 (Canon.BraidGroup.σ a.1) (Canon.BraidGroup.σ a.1)⁻¹) :
        RootPower C.toOther.a (scaling k C) n) =
      power k C n (permuteLegs (_root_.Braid.BraidGroup.adjSwap n a.1)
        (completedCrossingBeads (isUniversalRMatrix_rMatrixOp h hC) a)) := by
  obtain ⟨i, b⟩ := a
  have hi : Canon.BraidGroup.left i ≠ Canon.BraidGroup.right i := by
    simp [Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.ext_iff]
  cases b
  · have h1 : permuteLegs (_root_.Braid.BraidGroup.adjSwap n i)
        (completedCrossingBeads (isUniversalRMatrix_rMatrixOp h hC) (i, false)) =
          completedLegs hi (↑(isUniversalRMatrix_rMatrixOp h hC).isUnit.unit⁻¹ :
            Hadic.completedTensor k (U k C) (U k C)) :=
      (congrArg _ (completedLegs_comm hi _)).trans (permuteLegs_completedLegs_of_eq _ hi.symm hi
        (Equiv.swap_apply_right _ _) (Equiv.swap_apply_left _ _) _)
    rw [h1, power_rMatrix_inv, ← braidValue_inv_σ]
    rfl
  · have h1 : permuteLegs (_root_.Braid.BraidGroup.adjSwap n i)
        (completedCrossingBeads (isUniversalRMatrix_rMatrixOp h hC) (i, true)) =
          completedLegs hi.symm (UhB.rMatrixOp k C (UhSqrt.parameter k) hC w) :=
      permuteLegs_completedLegs_of_eq _ hi hi.symm (Equiv.swap_apply_left _ _)
        (Equiv.swap_apply_right _ _) _
    rw [h1, power_rMatrix, ← braidValue_σ]
    rfl

/-- The permutation of a braid word is the same in the proofs and in the official library. -/
theorem toPerm_ofWord (v : Braid.Word n) : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord v) =
    _root_.Braid.BraidGroup.toPerm n (_root_.Braid.BraidGroup.mk n (FreeGroup.mk v)) := by
  induction v with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a v ih =>
    rw [← inv_inj, Canon.BraidWord.toPerm_cons, ih, _root_.Braid.BraidGroup.toPerm_mk_cons,
      mul_inv_rev]
    exact congrArg _ (Equiv.swap_inv _ _).symm

/-- **The value of a braid** in the proofs is the official universal invariant of a word of the
braid, for the universal R-matrix. The proofs number the components by their lower ends, the
official invariant by their upper ends. -/
theorem braidValue_ofWord (v : Braid.Word n) :
    (braidValue h (Canon.BraidGroup.ofWord v) : RootPower C.toOther.a (scaling k C) n) =
      power k C n (permuteLegs
        (_root_.Braid.BraidGroup.toPerm n (_root_.Braid.BraidGroup.mk n (FreeGroup.mk v)))⁻¹
        (universalBraidInvariant (isUniversalRMatrix_rMatrixOp h hC) v)) := by
  rw [← toPerm_ofWord]
  induction v with
  | nil => simp [universalBraidInvariant, braidValue_one]
  | cons a v ih =>
    rw [Canon.BraidWord.toPerm_cons, Canon.BraidGroup.ofWord_cons, braidValue_mul, Units.val_mul,
      coe_legPermute, ih, braidValue_letter hC h a, ← power_permuteLegs, ← map_mul]
    exact congrArg _ (permuteLegs_mul _ (Equiv.swap_mul_self _ _) _ _).symm

/-- **The homomorphism from the braid group** in the proofs: the inverse of a braid goes to its
official universal invariant, with the components numbered by their lower ends, and the inverse of
its permutation. -/
theorem braidLegs_inv_ofWord (v : Braid.Word n) :
    ((braidLegs h (Canon.BraidGroup.ofWord v)⁻¹).left : RootPower C.toOther.a (scaling k C) n) =
        power k C n (permuteLegs
          (_root_.Braid.BraidGroup.toPerm n (_root_.Braid.BraidGroup.mk n (FreeGroup.mk v)))⁻¹
          (universalBraidInvariant (isUniversalRMatrix_rMatrixOp h hC) v)) ∧
      (braidLegs h (Canon.BraidGroup.ofWord v)⁻¹).right =
        (_root_.Braid.BraidGroup.toPerm n (_root_.Braid.BraidGroup.mk n (FreeGroup.mk v)))⁻¹ :=
  ⟨braidValue_ofWord hC h v, by rw [braidLegs_right, map_inv, toPerm_ofWord]⟩

end Published3.Links.BraidLegs

end
