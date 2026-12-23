import Canon.Lemmas.Soergel.Symmetrizer.Interface
import Canon.Lemmas.Soergel.Symmetrizer.Invertible

/-!
# Towers of symmetrizers

`Soergel.KTower k` is the output of the inductive construction of Hogancamp's complexes `K_n`:
for every `n` a complex `K n` of graded bimodules over `n` variables such that

* `K 0` and `K 1` are the regular bimodules, up to homotopy equivalence;
* `K n` kills the bimodules `B_i` of all crossings on the left: `B_i ⊗ K n` is contractible;
* for `n ≥ 1`, `K (n + 1)` is the mapping cone of a chain map `q (Y ⊗ (K n)[y]) → X ⊗ (K n)[y]`,
  where `X` is the Rouquier complex of `σ_0 σ_1 ⋯ σ_{n-1}` on `n + 1` strands, `Y` that of the
  word of inverse letters and `q` the shift of the internal degree by two;
* every `K n` is free as a right module;
* for `n ≥ 1`, every chain map `K n → K n` of negative homological degree is null-homotopic.

The existence of a tower is `Soergel.nonempty_kTower` (in `Symmetrizer/Existence.lean`). The
absorption of crossings on the left follows from the killing property
(`KTower.htpyEquiv_positiveEH_tensor`, `KTower.htpyEquiv_negativeEH_tensor`).
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer

/-- A tower of symmetrizers: complexes `K n` of graded bimodules over `n` variables, starting
with the regular bimodules for `n = 0, 1`, each killing on the left the bimodules `B_i` of all
crossings, each free as a right module, without chain maps `K n → K n` of negative homological
degree up to homotopy for `n ≥ 1`, and with `K (n + 1)` the mapping cone of a chain map
`q (Y ⊗ (K n)[y]) → X ⊗ (K n)[y]` for `n ≥ 1`, where `X` is the Rouquier complex of the word
`σ_0 σ_1 ⋯ σ_{n-1}` on `n + 1` strands, `Y` that of the word of inverse letters and `q` the shift
of the internal degree by two. -/
structure KTower (k : Type) [CommRing k] where
  /-- The symmetrizer on `n` strands. -/
  K : (n : ℕ) → BimoduleComplex k n
  zero : HtpyEquiv (K 0) (regular k 0)
  one : HtpyEquiv (K 1) (regular k 1)
  kill : ∀ n (i : Fin (n - 1)), Contractible ((soergel k n i).tensor (K n))
  grow : ∀ n, 1 ≤ n →
    IsCone (K (n + 1))
      (((rouquierEH k (n + 1) (rising (n + 1) 0 n false)).tensor (K n).extend).shift 2 0)
      ((rouquierEH k (n + 1) (rising (n + 1) 0 n true)).tensor (K n).extend)
  rightFree : ∀ n, (K n).RightFree
  selfExt : ∀ n, 1 ≤ n → ∀ a b : ℤ, b < 0 → NullHom (K n) (K n) a b

namespace KTower

variable {k : Type} [CommRing k] (T : KTower k)

/-- A symmetrizer absorbs positive crossings on the left: `F(σ_i) ⊗ K_n ≃ K_n(1)[-1]`. -/
theorem htpyEquiv_positiveEH_tensor (n : ℕ) (i : Fin (n - 1)) :
    HtpyEquiv ((positiveEH k n i).tensor (T.K n)) ((T.K n).shift (-1) 1) :=
  htpyEquiv_positiveEH_tensor_of_contractible i (T.kill n i)

/-- A symmetrizer absorbs negative crossings on the left: `F(σ_i⁻¹) ⊗ K_n ≃ K_n(-1)[1]`. -/
theorem htpyEquiv_negativeEH_tensor (n : ℕ) (i : Fin (n - 1)) :
    HtpyEquiv ((negativeEH k n i).tensor (T.K n)) ((T.K n).shift 1 (-1)) :=
  htpyEquiv_negativeEH_tensor_of_contractible i (T.kill n i)

end KTower

end Soergel
