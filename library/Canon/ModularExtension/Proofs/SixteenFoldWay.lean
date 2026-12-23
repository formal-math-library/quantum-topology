import Canon.Bridge.Proofs.ModularExtension
import Canon.ModularExtension.Statements
import Canon.Other.Proofs.Category.ModularExtension.Proofs

/-!
# The sixteen-fold way: proof

Every super-modular category has a unitary minimal modular extension, built inside its Drinfeld
centre, and so exactly sixteen of them.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **The sixteen-fold way** (Rowell–Wang, Conjecture 7.1).  Every super-modular category has
exactly sixteen unitary minimal modular extensions up to equivalence of extensions.

Route: the source states this as a conjecture.  It cites Lan, Kong and Wen for the count once there
is one extension: `Canon.card_unitaryMext_of_exists_proved`, by the central charge.  Departure from
the later proof of existence by Johnson-Freyd and Reutter, who show that an obstruction in the
classification of fusion 2-categories vanishes: here the Drinfeld centre has an odd simple object
that is self-dual up to the fermion (`Canon.IsSuperModular.nonempty_oddAmbient`), and it gives an
extension (`Canon.OddAmbient.exists_unitaryExtension`).  So there are sixteen
(`Canon.card_unitaryMext_proved`), and the count is carried over by
`TensorCat.IsSuperModular.toOtherSuperModular` and
`TensorCat.natCard_mext_eq_natCard_unitaryMext`. -/
theorem card_mext_eq_sixteen_proved {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B]
    [DaggerCategory B] [IsUnitaryBraidedFusion B] (θ : 𝟭 B ≅ 𝟭 B) (hB : IsSuperModular B θ) :
    Nat.card (Mext B) = 16 := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := B)
  obtain ⟨R⟩ := IsMultitensor.rigid (k := ℂ) (C := B)
  let _ : RigidCategory B :=
    { toRightRigidCategory := inferInstance, toLeftRigidCategory := R.toLeftRigidCategory }
  have : MonoidalPreadditive B := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ B := IsMultitensor.monoidalLinear
  let _ := toOtherRibbonCategory θ hB.isRibbon
  rw [natCard_mext_eq_natCard_unitaryMext B]
  exact Canon.card_unitaryMext_proved hB.toOtherSuperModular

end TensorCat
