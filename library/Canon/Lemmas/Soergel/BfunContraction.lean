import Canon.Lemmas.Soergel.Symmetrizer.Invertible
import Canon.Lemmas.Soergel.Minimal

/-!
# Contractions that are linear over the symmetric polynomials

The Soergel bimodule `B_i = R ⊗_{R^s} R (1)` of a crossing is induced from the ring `R^s` of
the polynomials that are symmetric in the two variables of the crossing. Hence `B_i ⊗ X` is
contractible as soon as `X` is contractible as a complex of `(R^s, R)`-bimodules. This file
proves this criterion for the explicit model `Bfun i j X` of `B ⊗ X`
(`Soergel.BimoduleComplex.contractible_Bfun_of_symmetric_contraction`) and for the tensor
product itself (`Soergel.contractible_soergel_tensor_of_symmetric_contraction`): the
contracting homotopy of `X` has to commute with the right actions of all variables and with the
left actions of the variables other than `x_i`, `x_j`, of `x_i + x_j` and of `x_i x_j`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

/-- A complex `X` with a contracting homotopy which commutes with the right actions of the
variables and with the left actions of the variables other than `x_i` and `x_j`, of
`x_i + x_j` and of `x_i x_j`: then the model `Bfun i j X` of `(R ⊗_{R^s} R)(1) ⊗ X`, for the
transposition `s` of `i` and `j`, is contractible. -/
theorem contractible_Bfun_of_symmetric_contraction {i j : Fin n} (hij : i ≠ j)
    {X : BimoduleComplex k n} (h : X.carrier →ₗ[k] X.carrier)
    (hmem : ∀ a b m, m ∈ X.piece a b → h m ∈ X.piece a (b - 1))
    (hxr : ∀ p m, h (X.xr p m) = X.xr p (h m))
    (hxl : ∀ p, p ≠ i → p ≠ j → ∀ m, h (X.xl p m) = X.xl p (h m))
    (hsum : ∀ m, h (X.xl i m) + h (X.xl j m) = X.xl i (h m) + X.xl j (h m))
    (hprod : ∀ m, h (X.xl i (X.xl j m)) = X.xl i (X.xl j (h m)))
    (hd : ∀ m, X.d (h m) + h (X.d m) = m) :
    Contractible (Bfun i j X) := by
  have hH : IsBimodHom (Bfun i j X) (Bfun i j X) 0 (-1) (Bfun.map i j h) :=
    { xl := fun p u => by
        refine Bfun.ext ?_ ?_
        · rw [Bfun.fst_map, Bfun.fst_xl, Bfun.fst_xl, Bfun.fst_map, Bfun.snd_map]
          simp only [map_add, map_smul, map_sub, map_neg, hprod]
          by_cases hpi : p = i
          · subst hpi
            rw [eps_left hij, one_smul, one_smul]
            abel
          · by_cases hpj : p = j
            · subst hpj
              rw [eps_right hij]
              linear_combination (norm := module) hsum (Bfun.fst u)
            · rw [eps_of_ne hpi hpj, zero_smul, zero_smul, add_zero, add_zero]
              exact hxl p hpi hpj _
        · rw [Bfun.snd_map, Bfun.snd_xl, Bfun.snd_xl, Bfun.fst_map, Bfun.snd_map]
          simp only [map_add, map_smul]
          by_cases hpi : p = i
          · subst hpi
            rw [eps_left hij, one_smul, one_smul]
            linear_combination (norm := module) hsum (Bfun.snd u)
          · by_cases hpj : p = j
            · subst hpj
              rw [eps_right hij]
              module
            · rw [eps_of_ne hpi hpj, zero_smul, zero_smul, add_zero, add_zero]
              exact hxl p hpi hpj _
      xr := fun p u => Bfun.ext (hxr p _) (hxr p _)
      mem := fun a b u hu => by
        have h1 := hmem _ _ _ hu.1
        have h2 := hmem _ _ _ hu.2
        rw [add_zero, ← sub_eq_add_neg]
        exact ⟨h1, h2⟩ }
  refine ⟨Bfun.map i j h, hH.congr_deg rfl (by norm_num), fun u => ?_⟩
  rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
  exact (Bfun.ext (hd _) (hd _)).symm

end BimoduleComplex

/-- A complex `X` with a contracting homotopy which commutes with the right actions of the
variables and with the left actions of the polynomials that are symmetric in the two variables
of the crossing `i`: then `B_i ⊗ X` is contractible. -/
theorem contractible_soergel_tensor_of_symmetric_contraction (i : Fin (n - 1))
    {X : BimoduleComplex k n} (h : X.carrier →ₗ[k] X.carrier)
    (hmem : ∀ a b m, m ∈ X.piece a b → h m ∈ X.piece a (b - 1))
    (hxr : ∀ p m, h (X.xr p m) = X.xr p (h m))
    (hxl : ∀ p, p ≠ lo n i → p ≠ hi n i → ∀ m, h (X.xl p m) = X.xl p (h m))
    (hsum : ∀ m, h (X.xl (lo n i) m) + h (X.xl (hi n i) m) =
      X.xl (lo n i) (h m) + X.xl (hi n i) (h m))
    (hprod : ∀ m, h (X.xl (lo n i) (X.xl (hi n i) m)) = X.xl (lo n i) (X.xl (hi n i) (h m)))
    (hd : ∀ m, X.d (h m) + h (X.d m) = m) :
    Contractible ((soergel k n i).tensor X) :=
  Contractible.of_htpyEquiv (htpyEquiv_Bfun_soergel_tensor i X)
    (contractible_Bfun_of_symmetric_contraction (lo_ne_hi (n := n) (i := i)) h hmem hxr hxl hsum
      hprod hd)

end Soergel
