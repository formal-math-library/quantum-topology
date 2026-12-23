/-
A torus with factorizable small quantum group at a root of `q` of twice the order.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.TorusBraiding
import Canon.Lemmas.StatementNotions.SmallHopf.TorusFactorizable

/-!
# Factorizability and the root of `q`

The R-matrix of the data `D` depends on the bicharacter `q^B` only, and so does the factorizability
of the small quantum group with it.  In particular it does not force the root `v` of `q` that `D`
uses to have `ℓ`-th power one.

## Main result

* `Supplements.SmallHopf.exists_isFactorizable_torus`: a torus with `q^B (x, y) = q ^ (x y)`.
-/

open TensorProduct QuantumGroup ChainFactorization ShortProofs
open StatementNotions StatementNotions.SmallHopf

noncomputable section

namespace Supplements.SmallHopf

/-- For a torus with the form `(x, y) ↦ x y` the small quantum group is factorizable at a root of
unity of odd order. -/
theorem exists_isFactorizable_torus {q : ℂˣ} (hq : Odd (orderOf q))
    {D : RibbonDatum (ReductiveDatum.torus ℤ) ℂ q} (hD : ∀ x y, D.bicharacter x y = q ^ (x * y)) :
    ∃ R : SmallHopf (ReductiveDatum.torus ℤ) q ⊗[ℂ] SmallHopf (ReductiveDatum.torus ℤ) q,
      (∀ V W : FreeLusztigRep (ReductiveDatum.torus ℤ) ℂ q,
        Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
          (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) ∧
        Hopf.IsFactorizable ℂ R := by
  let D' : RibbonDatum (ReductiveDatum.torus ℤ) ℂ q :=
    { denom := 1
      denom_ne_zero := one_ne_zero
      form := AddMonoidHom.mul
      form_symm := mul_comm
      form_root := fun _ i => i.elim0
      qRoot := q
      qRoot_zpow := zpow_one _
      parity := 0
      parity_root := fun i => i.elim0 }
  obtain ⟨R, hR, hF⟩ := (exists_isFactorizable_iff_of_isEmpty (D := D') hq.pos
    (pow_orderOf_eq_one q)).2 fun x hx => by
      have h1 : q ^ (x * 1) * q ^ (1 * x) = 1 := hx 1
      rw [← zpow_add, ← orderOf_dvd_iff_zpow_eq_one, mul_one, one_mul, ← two_mul] at h1
      obtain ⟨z, hz⟩ := (show IsCoprime (orderOf q : ℤ) 2 from
        Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_right.2 hq)).dvd_of_dvd_mul_left h1
      exact ⟨z, by rw [hz, nsmul_eq_mul]⟩
  refine ⟨R, fun V W => (hR V W).trans ?_, hF⟩
  have h (x y : ℤ) : D'.bicharacter x y = D.bicharacter x y := (hD x y).symm
  rw [rMatrix, rMatrix]
  simp only [h]

end Supplements.SmallHopf
