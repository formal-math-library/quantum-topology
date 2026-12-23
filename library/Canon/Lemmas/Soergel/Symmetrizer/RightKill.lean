import Canon.Lemmas.Soergel.ExtendSoergel
import Canon.Lemmas.Soergel.TensorTwist
import Canon.Lemmas.Soergel.Symmetrizer.BfunAdjunction
import Canon.Lemmas.Soergel.Symmetrizer.ExtendTwist
import Canon.Lemmas.Soergel.Symmetrizer.Tower
import Canon.Lemmas.Soergel.Symmetrizer.WordAction

/-!
# Killing on the right from killing on the left

A symmetrizer `K_n` is constructed so that it kills the bimodules `B_i` of the crossings on the
left: `B_i ⊗ K_n` is contractible. This file shows that it then kills them on the right as well,
by a formal argument that uses only the way `K_n` is put together.

Call a complex of graded bimodules *cellular* when it is obtained from the regular bimodule `R`
and from complexes `B_i ⊗ W`, with `W` arbitrary, by twisted direct sums, grading shifts and
homotopy equivalences (`Soergel.BimoduleComplex.IsCellular`). If `M` is cellular, then
`M ⊗ B_i` is obtained in the same way from complexes `B_j ⊗ W` alone, since
`R ⊗ B_i ≅ B_i ⊗ R` and `(B_j ⊗ W) ⊗ B_i ≅ B_j ⊗ (W ⊗ B_i)`. By the adjunction for `B_j ⊗ -`,
every chain map from `B_j ⊗ W` to a complex `N` with `B_j ⊗ N` contractible is null-homotopic;
hence so is every chain map from `M ⊗ B_i` to a complex `N` killed on the left by all `B_j`
(`IsCellular.nullHom_tensor_soergel`). If `M` itself is killed on the left, so is `M ⊗ B_i`, and
the identity of `M ⊗ B_i` is null-homotopic (`IsCellular.contractible_tensor_soergel`).

The complexes of a tower of symmetrizers are cellular (`KTower.isCellular`): the class is closed
under adding a variable (`IsCellular.extend`) and under the action of braid words
(`IsCellular.rouquierEH_tensor`), and `K (n + 1)` is a twisted direct sum of two complexes
`F(w) ⊗ (K n)[y]`. So `K n ⊗ B_i` is contractible (`KTower.contractible_tensor_soergel`) and
`K n` absorbs crossings on the right (`KTower.htpyEquiv_tensor_positiveEH`,
`KTower.htpyEquiv_tensor_negativeEH`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A cellular complex of graded bimodules: one obtained from the regular bimodule `R` and from
complexes `B_i ⊗ W`, in the model `Bfun lo hi W` and with `W` arbitrary, by twisted direct sums,
grading shifts and homotopy equivalences. -/
inductive IsCellular : BimoduleComplex k n → Prop
  | regular : IsCellular (regular k n)
  | cell (i : Fin (n - 1)) (W : BimoduleComplex k n) : IsCellular (Bfun (lo n i) (hi n i) W)
  | twist {A B : BimoduleComplex k n} (φ : TwistMap A B) :
      IsCellular A → IsCellular B → IsCellular (twist A B φ)
  | shift {A : BimoduleComplex k n} (a b : ℤ) : IsCellular A → IsCellular (A.shift a b)
  | of_htpyEquiv {A A' : BimoduleComplex k n} : HtpyEquiv A A' → IsCellular A → IsCellular A'

namespace IsCellular

variable {M : BimoduleComplex k n}

/-- Adding a variable to a cellular complex gives a cellular complex. -/
theorem extend (h : IsCellular M) : IsCellular M.extend := by
  induction h with
  | regular => exact of_htpyEquiv (htpyEquiv_extend_regular k n).symm regular
  | cell i W =>
    exact of_htpyEquiv (HtpyEquiv.extend_Bfun (lo n i) (hi n i) W).symm
      (cell ⟨i.val, by omega⟩ W.extend)
  | twist φ _ _ ihA ihB =>
    exact of_htpyEquiv (HtpyEquiv.extend_twist φ).symm (twist φ.extend ihA ihB)
  | shift a b _ ih => exact of_htpyEquiv (HtpyEquiv.extend_shift _ a b).symm (shift a b ih)
  | of_htpyEquiv e _ ih => exact of_htpyEquiv e.extend ih

/-- The model of `F(σ_i) ⊗ M` is cellular when `M` is. -/
theorem Fp (i : Fin (n - 1)) (h : IsCellular M) : IsCellular (Fp (lo n i) (hi n i) M) :=
  twist _ (cell i M) (shift (-1) 1 h)

/-- The model of `F(σ_i⁻¹) ⊗ M` is cellular when `M` is. -/
theorem Fm (i : Fin (n - 1)) (h : IsCellular M) : IsCellular (Fm (lo n i) (hi n i) M) :=
  twist _ (shift 1 (-1) h) (cell i M)

/-- The action of a braid word on a cellular complex gives a cellular complex. -/
theorem wordTensor (w : List (Fin (n - 1) × Bool)) (h : IsCellular M) :
    IsCellular (wordTensor w M) := by
  induction w with
  | nil => exact h
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    cases e
    · exact of_htpyEquiv (negativeEH_tensor k n i _).symm (Fm i ih)
    · exact of_htpyEquiv (positiveEH_tensor k n i _).symm (Fp i ih)

/-- The tensor product of the Rouquier complex of a braid word with a cellular complex is
cellular. -/
theorem rouquierEH_tensor (w : List (Fin (n - 1) × Bool)) (h : IsCellular M) :
    IsCellular ((rouquierEH k n w).tensor M) :=
  of_htpyEquiv (htpyEquiv_wordTensor M w) (h.wordTensor w)

/-- Every chain map from `M ⊗ B_i`, with `M` cellular, to a complex killed on the left by the
bimodules of all crossings is null-homotopic. -/
theorem nullHom_tensor_soergel (h : IsCellular M) {N : BimoduleComplex k n}
    (hN : ∀ j : Fin (n - 1), Contractible ((soergel k n j).tensor N)) (i : Fin (n - 1))
    (a b : ℤ) : NullHom (M.tensor (soergel k n i)) N a b := by
  have hB : ∀ j : Fin (n - 1), Contractible (Bfun (lo n j) (hi n j) N) := fun j =>
    Contractible.of_htpyEquiv (htpyEquiv_Bfun_soergel_tensor j N).symm (hN j)
  induction h generalizing a b with
  | regular =>
    have e : HtpyEquiv (Bfun (lo n i) (hi n i) (Soergel.regular k n))
        ((Soergel.regular k n).tensor (soergel k n i)) :=
      ((htpyEquiv_Bfun_soergel_tensor i (Soergel.regular k n)).trans
        (HtpyEquiv.rightUnit _)).trans (HtpyEquiv.leftUnit _).symm
    exact ((hB i).nullHom_Bfun_left (lo_ne_hi n i) _ a b).of_htpyEquiv_left e
  | cell j W =>
    have e : HtpyEquiv (Bfun (lo n j) (hi n j) (W.tensor (soergel k n i)))
        ((Bfun (lo n j) (hi n j) W).tensor (soergel k n i)) :=
      ((htpyEquiv_Bfun_soergel_tensor j _).trans (HtpyEquiv.assoc _ _ _).symm).trans
        ((htpyEquiv_Bfun_soergel_tensor j W).symm.tensor (HtpyEquiv.refl _))
    exact ((hB j).nullHom_Bfun_left (lo_ne_hi n j) _ a b).of_htpyEquiv_left e
  | twist φ _ _ ihA ihB => exact NullHom.twist_tensor_left φ (ihA a b) (ihB a b)
  | shift a' b' _ ih =>
    exact (NullHom.shift_left_iff.2 (ih _ _)).of_htpyEquiv_left
      (HtpyEquiv.symm ⟨HtpyData.shiftTensor _ _ a' b'⟩)
  | of_htpyEquiv e _ ih => exact (ih a b).of_htpyEquiv_left (e.tensor (HtpyEquiv.refl _))

/-- **Killing on the right from killing on the left.** A cellular complex killed on the left by
the bimodules of all crossings is killed by them on the right. -/
theorem contractible_tensor_soergel (h : IsCellular M)
    (hM : ∀ j : Fin (n - 1), Contractible ((soergel k n j).tensor M)) (i : Fin (n - 1)) :
    Contractible (M.tensor (soergel k n i)) :=
  Contractible.of_nullHom (h.nullHom_tensor_soergel
    (fun j => Contractible.of_htpyEquiv (HtpyEquiv.assoc _ _ _) ((hM j).tensorRight _)) i 0 0)

end IsCellular

end BimoduleComplex

open BimoduleComplex Symmetrizer

namespace KTower

variable {k : Type} [CommRing k] (T : KTower k)

/-- The symmetrizers of a tower are cellular. -/
theorem isCellular (n : ℕ) : IsCellular (T.K n) := by
  induction n with
  | zero => exact .of_htpyEquiv T.zero.symm .regular
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact .of_htpyEquiv T.one.symm .regular
    · obtain ⟨φ, e⟩ := T.grow n hn
      exact .of_htpyEquiv e.symm (.twist φ
        (.shift 0 (-1) (.shift 2 0 (ih.extend.rouquierEH_tensor _)))
        (ih.extend.rouquierEH_tensor _))

/-- A symmetrizer kills the bimodules of all crossings on the right: `K_n ⊗ B_i` is
contractible. -/
theorem contractible_tensor_soergel (n : ℕ) (i : Fin (n - 1)) :
    Contractible ((T.K n).tensor (soergel k n i)) :=
  (T.isCellular n).contractible_tensor_soergel (T.kill n) i

/-- A symmetrizer absorbs positive crossings on the right: `K_n ⊗ F(σ_i) ≃ K_n(1)[-1]`. -/
theorem htpyEquiv_tensor_positiveEH (n : ℕ) (i : Fin (n - 1)) :
    HtpyEquiv ((T.K n).tensor (positiveEH k n i)) ((T.K n).shift (-1) 1) :=
  htpyEquiv_tensor_positiveEH_of_contractible _ i (T.contractible_tensor_soergel n i)

/-- A symmetrizer absorbs negative crossings on the right: `K_n ⊗ F(σ_i⁻¹) ≃ K_n(-1)[1]`. -/
theorem htpyEquiv_tensor_negativeEH (n : ℕ) (i : Fin (n - 1)) :
    HtpyEquiv ((T.K n).tensor (negativeEH k n i)) ((T.K n).shift 1 (-1)) :=
  htpyEquiv_tensor_negativeEH_of_contractible _ i (T.contractible_tensor_soergel n i)

end KTower

end Soergel
