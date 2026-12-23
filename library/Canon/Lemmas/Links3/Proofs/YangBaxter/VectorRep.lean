import Canon.BMW.MinusTrace
import Canon.Lemmas.YangBaxter.ColoredJones
import Canon.Lemmas.YangBaxter.VectorRep
import Canon.Published3.YangBaxter.VectorOperator

/-!
# The vector representations in coordinates

The proofs about the quantum invariants of the vector representations of `so_N` and `sp_N` list the
entries of the braiding, the cup and the cap in a braiding datum. The datum is the official Kauffman
braiding in coordinates, with the same kink and loop values, and gives the same enhanced Yang–Baxter
operator.

* `Published3.Links.VectorRep.enhanced_ofDatum`: the enhanced operator of a braiding datum.
* `Published3.Links.VectorRep.ofDatum_vectorDatum`: the datum of a vector representation.
* `Published3.Links.VectorRep.vectorOperator_eq`: its enhanced operator.
-/

open TensorProduct

namespace Published3.Links.VectorRep

section Datum

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] (d : BMW.Datum F F ι)
  {V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis ι F V)

/-- The matrix of the cap is symmetric up to the charge. -/
theorem D_mul_μ (i l : ι) : d.D i l * d.μ l = d.D l i := by
  have h : ∑ k, ∑ j, d.D i k * (d.C k j * d.D l j) =
      ∑ k, d.D i k * if k = l then d.μ k • 1 else 0 :=
    Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, d.charge]
  rw [Finset.sum_comm] at h
  simp only [← mul_assoc, ← Finset.sum_mul, d.snake_DC] at h
  simpa using h.symm

/-- The charge of the Kauffman braiding of a datum. -/
theorem charge_ofDatum : (KauffmanBraiding.ofDatum b d).charge.toLinearMap = d.opμ b := by
  refine b.ext fun l => (KauffmanBraiding.ofDatum b d).eq_of_cap_left fun w => ?_
  have h : d.opμ b (b l) = d.μ l • b l := by
    simp [BMW.Datum.opμ, Matrix.toLin_self, Matrix.diagonal_apply]
  have h' : capOf b d.D ∘ₗ TensorProduct.mk F V V (b l) =
      d.μ l • capOf b d.D ∘ₗ (TensorProduct.mk F V V).flip (b l) := b.ext fun i => by
    change capOf b d.D (b l ⊗ₜ b i) = d.μ l • capOf b d.D (b i ⊗ₜ b l)
    rw [capOf_tmul, capOf_tmul, smul_eq_mul, mul_comm, D_mul_μ]
  rw [LinearEquiv.coe_coe, KauffmanBraiding.cap_charge, h, tmul_smul, map_smul]
  exact LinearMap.congr_fun h' w

end Datum

/-- **The enhanced operator.**  A braiding datum gives the enhanced Yang–Baxter operator of its
Kauffman braiding, for the same sign. -/
theorem enhanced_ofDatum {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (b : Module.Basis ι ℂ V) (d : BMW.Datum ℂ ℂ ι) (s : ℂˣ)
    (hs : (s : ℂ) * s = 1) :
    ∃ t : ℤˣ, signUnit ℂ t = s ∧
      d.enhanced b s hs = (KauffmanBraiding.ofDatum b d).enhanced t := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤˣ, signUnit ℂ t = s := by
    rcases mul_self_eq_one_iff.1 hs with h | h
    · exact ⟨1, Units.ext (by simp [signUnit, h])⟩
    · exact ⟨-1, Units.ext (by simp [signUnit, h])⟩
  refine ⟨t, rfl, YangBaxter.EnhancedYangBaxterOperator.ext' rfl
    (LinearEquiv.toLinearMap_injective ?_) rfl rfl⟩
  exact congrArg (fun f => (signUnit ℂ t : ℂ) • f) (charge_ofDatum d b).symm

section Vector

variable {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ)

/-- **The cap and the cup** of a vector representation have the matrix of the proofs. -/
theorem vectorCupCap_eq (q : K) :
    vectorCupCap ε N q =
      BMW.op₂ (Pi.basisFun K (Fin N)) (YangBaxter.vectorCupCap ε N q) := by
  refine ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N))).ext fun ⟨i, j⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, BMW.op₂_tmul, vectorCupCap, LinearMap.smulRight_apply,
    Pi.basisFun_apply, Pi.basisFun_apply, vectorCap_single, vectorCup, Finset.sum_comm,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (Fin.rev k)]
  · simp [YangBaxter.vectorCupCap, smul_smul, div_eq_inv_mul]
  · intro p _ hp
    simp [YangBaxter.vectorCupCap, hp]
  · simp

/-- **The kink value** of a vector representation. -/
theorem coe_vectorTwist (q : Kˣ) :
    (vectorTwist ε N q : K) = YangBaxter.vectorTwist ε N (q : K) := by
  simp [vectorTwist, signUnit, YangBaxter.vectorTwist]

/-- **The loop value** of a vector representation. -/
theorem vectorLoop_eq (q : Kˣ) :
    YangBaxter.vectorLoop ε N (q : K) = BWMAlgebra.loopValue (vectorTwist ε N q : K) q := by
  rw [coe_vectorTwist]
  exact add_comm _ _

end Vector

variable (ε : ℤˣ) (N : ℕ) (q : ℂ) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N)
  (h' : ε = 1 ∨ Even N)

/-- **The datum of a vector representation** lists the entries of the official braiding, cup and
cap. -/
theorem ofDatum_vectorDatum :
    let D := KauffmanBraiding.ofDatum (Pi.basisFun ℂ (Fin N)) (YangBaxter.vectorDatum ε N q hq hz h)
    let D' := vectorKauffman ε N (Units.mk0 q hq) h'
    D.crossing = D'.crossing ∧ D.cup = D'.cup ∧ D.cap = D'.cap :=
  have hd := YangBaxter.vectorDatum_isVector ε N q hq hz h
  ⟨(vectorCrossing_eq hq h' hd).symm, (vectorCup_eq_cupOf hd).symm, (vectorCap_eq_capOf hd).symm⟩

/-- **The enhanced operator of a vector representation** is the official one. -/
theorem vectorOperator_eq :
    YangBaxter.vectorOperator ε N q hq hz h = vectorOperator ε N (Units.mk0 q hq) h' := by
  refine YangBaxter.EnhancedYangBaxterOperator.ext'
    (ofDatum_vectorDatum ε N q hq hz h h').1 (LinearEquiv.toLinearMap_injective ?_)
    (Units.ext ?_) rfl
  · rw [YangBaxter.vectorOperator_μ]
    refine LinearMap.ext fun v => funext fun i => ?_
    change _ = ((Units.mk0 q hq ^ (-YangBaxter.vectorRho ε N i) : ℂˣ) : ℂ) * v i
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · rw [YangBaxter.vectorOperator_a]
    simp [vectorOperator]

end Published3.Links.VectorRep
