/-
The partial traces of the braiding of an irreducible highest weight module.
-/
import Canon.QuantumInvariant.Knot
import Canon.Lemmas.QuantumInvariant.BraidingHighestWeight
import Canon.Lemmas.QuantumInvariant.LowestWeight
import Canon.Lemmas.QuantumInvariant.TwistedTrace

/-!
# The partial traces of the braiding

On the irreducible module of highest weight `wt` the partial trace over the second factor of
the braiding, twisted by `K_{-2ρ}`, is the scalar `v ^ (wt, wt + 2ρ)`, and that of the inverse
braiding is the inverse scalar: the two are endomorphisms of the module, hence scalars, which are
read off on the lowest and on the highest weight vector.
-/

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- **Negative kink.** In finite type, on the irreducible module of highest weight `wt`
the partial trace of the inverse braiding, twisted by `K_{-2ρ}`, is the scalar
`v ^ (-(wt, wt + 2ρ))`. -/
theorem IsBraiding.partialTrace_inv (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hC : C.IsFiniteType) (wt : I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : IsBraiding C s ρ c) (hdet : IsUnit c.det) (a b : ι) :
    ∑ x, ∑ y, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) y x *
        c⁻¹ (a, x) (b, y) =
      ((s ^ (-IsKnotValue.scaledCasimir C wt) : Kˣ) : K) * (1 : Matrix ι ι K) a b := by
  obtain ⟨⟨z, hz0, -, hzw, hzs⟩, -⟩ := hρ.2 a
  -- the inverse of `c` commutes with everything `c` commutes with
  have hcomm : ∀ T : Matrix (ι × ι) (ι × ι) K, c * T = T * c → c⁻¹ * T = T * c⁻¹ := by
    intro T hT
    calc c⁻¹ * T = c⁻¹ * (T * c) * c⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv c hdet, Matrix.mul_one]
      _ = T * c⁻¹ := by
          rw [← hT, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul c hdet, Matrix.one_mul]
  -- the values of the inverse braiding on the vectors `z ⊗ y`
  have hM : ∀ (ν : I → ℤ) (y : ι → K), IsWeightVector C s ρ ν y →
      c⁻¹.mulVec (fun p => z p.1 * y p.2) =
        ((s ^ (-C.scaledWeightForm ν wt) : Kˣ) : K) • fun p : ι × ι => y p.1 * z p.2 := by
    intro ν y hy
    have h4 := congrArg c⁻¹.mulVec (hc.2.2.2 ν wt y z hy hzw hzs)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul c hdet, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h4
    rw [h4, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_smul]
  -- the exponent
  have hexp : -C.scaledWeightForm wt wt + -(C.index * C.form C.twoRho wt) =
      -IsKnotValue.scaledCasimir C wt := by
    rw [IsKnotValue.scaledCasimir, C.scaledWeightForm_add_right, ← hC.toWeight_twoRho,
      C.scaledWeightForm_comm wt (C.toWeight C.twoRho), C.scaledWeightForm_toWeight_left]
    ring
  rw [twistedTrace_eq_smul_one hq hρ hC (fun i => hcomm _ (hc.1 i)) (fun i => hcomm _ (hc.2.1 i))
    (fun γ => hcomm _ (hc.2.2.1 γ)) (fun ν => ((s ^ (-C.scaledWeightForm ν wt) : Kˣ) : K)) hz0 hzw
    hM a b, ← Units.val_mul, ← zpow_add, hexp]

/-- **Positive kink.** On the irreducible module of highest weight `wt` the partial trace
of the braiding, twisted by `K_{-2ρ}`, is the scalar `v ^ (wt, wt + 2ρ)`. -/
theorem partialTrace_braiding (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (wt : I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) (w₀ : List I)
    (hw₀ : C.IsLongestWord w₀) (a b : ι) :
    ∑ x, ∑ y, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) y x *
        braiding C s ρ ρ w₀ (a, x) (b, y) =
      ((s ^ IsKnotValue.scaledCasimir C wt : Kˣ) : K) * (1 : Matrix ι ι K) a b := by
  have : Nonempty ι := ⟨a⟩
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  obtain ⟨μ, z, hz0, hz, hzF, hcas⟩ := exists_isWeightVector_forall_F_mulVec_eq_zero hq hρ hw₀
  have hbr := isBraiding_braiding C s hq ρ (fun _ => wt) hρ w₀ hw₀
  rw [twistedTrace_eq_smul_one hq hρ hC hbr.1 hbr.2.1 hbr.2.2.1
    (fun ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K)) hz0 hz
    (fun ν y hy => braiding_mulVec_of_forall_F_eq_zero C s hq ρ (fun _ => wt) hρ w₀ hw₀ μ ν z y
      hz hy hzF) a b,
    ← Units.val_mul, ← zpow_add, ← hcas, sub_eq_add_neg]

end QuantumGroup
