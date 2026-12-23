import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.Lemmas.StableHomotopy.SmashProduct.EquivariantDiagonal
import Canon.Lemmas.StableHomotopy.SmashProduct.SmashMap

/-!
# The smash product of naive equivariant spectra

The smash product of two naive `G`-spectra `X` and `A` is the homotopy colimit of the spectra
`S^{-m} ∧ (X ∧ A_m)` (Freed–Hopkins §6.1.2): the smash products with the spaces `A_m` are those of
a spectrum with a space, and the desuspension is the `m`-fold loop spectrum.

## Main definitions

* `GSpectrum.smashProduct X A`: the smash product.
-/

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace GSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (X A : GSpectrum.{0} G)

/-- The smash product `X ∧ A_m` of a naive `G`-spectrum with a space of another one, with the
diagonal action. -/
def smashLevel (m : ℕ) : GSpectrum.{0} G :=
  X.smashPair (A.space m) {A.base m}
    { toFun := fun g => ⟨A.act m g, A.act m g⁻¹,
        fun x => by rw [← A.act_mul, inv_mul_cancel, A.act_one],
        fun x => by rw [← A.act_mul, mul_inv_cancel, A.act_one]⟩
      map_one' := Equiv.ext (A.act_one m)
      map_mul' := fun g h => Equiv.ext (A.act_mul m g h) }
    (A.continuous_act m) (by rintro g _ rfl; exact A.act_base m g) (A.base m)

/-- The map `X ∧ A_m → Ω (X ∧ A_{m+1})` given by the structure map of `A`. -/
def smashLevelMap (m : ℕ) : X.smashLevel A m ⟶ (X.smashLevel A (m + 1)).loop :=
  Hom.mk (X := X.smashLevel A m) (Y := (X.smashLevel A (m + 1)).loop)
    (X.toSequentialSpectrum.smashLoop (A.structMap m) (A.toSequentialSpectrum.structMap_collar m))
    fun _ g => Quot.ind fun r => Path.ext (funext fun t =>
      congrArg (Quot.mk _) (Prod.ext rfl (A.act_structMap m g t r.2).symm))

/-- The smash product `X ∧ A` of two naive `G`-spectra, with the diagonal action: the homotopy
colimit of the desuspensions `S^{-m} ∧ (X ∧ A_m)`, formed as `m`-fold loop spectra. Its `n`-th space
is the space of `n`-fold loops in `X_n ∧ A_n`. -/
def smashProduct : GSpectrum.{0} G :=
  diagonal (fun m => loop^[m] (X.smashLevel A m)) fun m => iterateLoopMap m (X.smashLevelMap A m)

end GSpectrum
