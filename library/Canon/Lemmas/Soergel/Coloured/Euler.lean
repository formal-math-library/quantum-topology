import Canon.Lemmas.Soergel.BlockBimodule.EulerPerm
import Canon.Lemmas.Soergel.Coloured.Free
import Canon.Lemmas.Soergel.Coloured.Markov
import Canon.Lemmas.StatementNotions.WebsterWilliamson.EulerCharacteristic

/-!
# The Euler characteristic of a coloured complex

The Euler characteristic of the Rouquier complex of a cable tensored with the block bimodule of
its ends is the sum, over the permutations `π` that keep every strand in its block, of `q^{ℓ(π)}`
times the Euler characteristic of the braid of the cable followed by the positive braid of `π`
(`Soergel.eulerCharacteristic_colouredComplex`).
-/

noncomputable section

open LaurentPolynomial

namespace Soergel

open Braid BimoduleComplex Garside.Perm

/-- The Euler characteristics in two normalisations differ by a power of `a`. -/
theorem eulerCharacteristic_eq_C_T_mul {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)
    (w w' : ℤ) :
    eulerCharacteristic M w = HahnSeries.C (T (w' - w)) * eulerCharacteristic M w' := by
  have hcoeff : ∀ m, eulerCoeff M w m = T (w' - w) * eulerCoeff M w' m := fun m => by
    unfold eulerCoeff
    refine Eq.trans ?_ ((AddMonoidHom.mulLeft (T (w' - w))).map_finsum_of_injective
      (fun x y h => (isUnit_T _).mul_left_cancel h) _).symm
    refine finsum_congr fun x => ?_
    rw [AddMonoidHom.coe_mulLeft, mul_smul_comm, ← T_add]
    congr 2
    ring
  have hsupp : Function.support (eulerCoeff M w) = Function.support (eulerCoeff M w') := by
    ext m
    rw [Function.mem_support, Function.mem_support, hcoeff, Ne, Ne,
      (isUnit_T (w' - w)).mul_right_eq_zero]
  by_cases hb : BddBelow (Function.support (eulerCoeff M w'))
  · rw [eulerCharacteristic, eulerCharacteristic, dif_pos (hsupp ▸ hb), dif_pos hb]
    apply HahnSeries.ext
    funext m
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_ofSuppBddBelow,
      HahnSeries.coeff_ofSuppBddBelow, smul_eq_mul, hcoeff]
  · rw [eulerCharacteristic, eulerCharacteristic, dif_neg (hsupp ▸ hb), dif_neg hb, mul_zero]

variable (K : Type) [Field K]

/-- The Euler characteristic of the Rouquier complex of a braid is that of the braid. -/
theorem eulerCharacteristic_rouquierBraid {N : ℕ} (β : BraidGroup N) (w : ℤ) :
    eulerCharacteristic (rouquierBraid K N β) w =
      HahnSeries.C (T (Multiplicative.toAdd (BraidGroup.exponentSum N β) - w)) *
        braidEuler ⟨N, β⟩ := by
  rw [eulerCharacteristic_eq_C_T_mul _ w (Multiplicative.toAdd (BraidGroup.exponentSum N β)),
    ← WebsterWilliamson.fieldEuler_eq_braidEuler K, WebsterWilliamson.fieldEuler,
    eulerCharacteristic_eq_of_htpyEquiv
      (htpyEquiv_rouquierBraid_of_mk_eq (exists_mk_eq β).choose_spec)]

/-- **The Euler characteristic of `F(β) ⊗ R ⊗_{R^P} R`** is the sum over the permutations that
keep the colours. -/
theorem eulerCharacteristic_rouquierBraid_tensor_blockBimodule {N : ℕ} {ι : Type*}
    [DecidableEq ι] {c : Fin N → ι} (hc : HasIntervalFibres c) (β : BraidGroup N) (w : ℤ) :
    eulerCharacteristic ((rouquierBraid K N β).tensor (blockBimodule K c)) w =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin N) => ∀ y, c (π y) = c y),
        qPow (invCount π) *
          (HahnSeries.C (T (Multiplicative.toAdd
              (BraidGroup.exponentSum N (β * Hecke.positivePermBraid π)) - w)) *
            braidEuler ⟨N, β * Hecke.positivePermBraid π⟩) := by
  simp only [← eulerCharacteristic_rouquierBraid K]
  have hF : (rouquierBraid K N β).HasBoundedModel := HasBoundedModel.rouquierEH _
  rw [hF.eulerCharacteristic_tensor_comm (hasBoundedModel_blockBimodule hc),
    eulerCharacteristic_blockBimodule_tensor hc hF,
    ← sum_map_blockWords hc fun ℓ b => qPow ℓ * eulerCharacteristic (rouquierBraid K N (β * b)) w]
  refine congrArg List.sum (List.map_congr_left fun x _ => congrArg (qPow _ * ·) ?_)
  rw [positiveWordEH, (HasBoundedModel.rouquierEH (K := K) _).eulerCharacteristic_tensor_comm hF]
  exact eulerCharacteristic_eq_of_htpyEquiv
    (((HtpyEquiv.refl _).tensor (htpyEquiv_rouquierBraid_mk K N _).symm).trans
      (htpyEquiv_rouquierBraid_mul K N _ _).symm) w

variable {n : ℕ} {s : Fin n → ℕ} {N : ℕ} (hN : ∑ a, s a = N)

/-- **The Euler characteristic of a coloured complex** is the sum over the permutations inside
the blocks at its end. -/
theorem eulerCharacteristic_colouredComplex (u : List (Fin (n - 1) × Bool)) (w : ℤ) :
    eulerCharacteristic (colouredComplex K s hN u) w =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
          ∀ y, cableEndBlock s hN u (π y) = cableEndBlock s hN u y),
        qPow (invCount π) *
          (HahnSeries.C (T (Multiplicative.toAdd (BraidGroup.exponentSum N
              (cableBraid s hN u (Equiv.refl _) * Hecke.positivePermBraid π)) - w)) *
            braidEuler ⟨N, cableBraid s hN u (Equiv.refl _) * Hecke.positivePermBraid π⟩) :=
  eulerCharacteristic_rouquierBraid_tensor_blockBimodule K (hasIntervalFibres_cableBlock _ _) _ w

/-- For a word that gives every slot back the size of its cable these are the blocks of the
cable. -/
theorem eulerCharacteristic_colouredComplex_of_closed {u : List (Fin (n - 1) × Bool)}
    (hclosed : ∀ a, s (strandPerm u a) = s a) (w : ℤ) :
    eulerCharacteristic (colouredComplex K s hN u) w =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin N) => ∀ y,
          ((cableSlot s hN (Equiv.refl _)).symm (π y)).1 =
            ((cableSlot s hN (Equiv.refl _)).symm y).1),
        qPow (invCount π) *
          (HahnSeries.C (T (Multiplicative.toAdd (BraidGroup.exponentSum N
              (cableBraid s hN u (Equiv.refl _) * Hecke.positivePermBraid π)) - w)) *
            braidEuler ⟨N, cableBraid s hN u (Equiv.refl _) * Hecke.positivePermBraid π⟩) := by
  have h : cableEndBlock s hN u = cableBlock s hN :=
    funext fun x => congrFun (cableBlock_congr (comp_slotsAfter_symm hclosed) _ _) x
  rw [eulerCharacteristic_colouredComplex K hN u w]
  simp only [h]
  rfl

end Soergel
