/-
Objects of the centralizer of the central functor of the algebra of a boson that centralize
the second lift of a fermion.
-/
import Canon.Lemmas.TensorCat.FreeMod.Boson
import Canon.Lemmas.TensorCat.FreeMod.CentralizerMinimal

/-!
# Modules over the algebra of a boson: the centralizer of a fermion

Let `C` be a braided fusion category over `ℂ` and `A` a commutative algebra on the direct sum
`𝟙 ⊕ X` of the unit object and a boson `X` of order two (`TensorCat.IsBosonSum`).  Let
`K'` be the centralizer, in the Drinfeld centre of the category of retracts of free
`A`-modules, of the image of the central functor `TensorCat.ProjMod.central A`, and let
`G : B ⥤ C` be a monoidal functor from a fusion category whose values centralize `A`, so that
the second central functor `TensorCat.ProjMod.centralRev G hG` takes its values in `K'`.

* `TensorCat.IsBosonSum.exists_iso_centralRev_of_centralize`: let `ψ` be an object of `B` with
  `ψ ⊗ ψ ≅ 𝟙`, and suppose that the free module on every simple object of `C` that centralizes
  `G ψ` and `X` is the free module on a value of `G`, and that the free module functor is full
  and faithful on the values of `G`.  Then every object of `K'` that centralizes the second
  lift of `G ψ` is isomorphic to a value of the second central functor.

This is `TensorCat.ProjMod.exists_iso_centralRev_of_centralize` for the boson `X`, whose free
module is the free module on the unit object (`TensorCat.IsBosonSum.freeIso`); the double
braidings of `G ψ` and of `X` with the simple objects are scalars since both are invertible.
-/

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj

universe v₁ v u₁ u

namespace TensorCat

namespace IsBosonSum

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {A : C} [MonObj A] [IsCommMonObj A] {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X}
  {φ : X ⊗ X ≅ 𝟙_ C}
  {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [IsFusion ℂ B]

/-- **Objects of the centralizer that centralize a fermion, for the algebra of a boson.**  Let
`A` be a commutative algebra on `𝟙 ⊕ X` in a braided fusion category `C`, let `G : B ⥤ C` be an
additive monoidal functor from a fusion category whose values centralize `A` and on whose
values the free module functor is full and faithful, and let `ψ` be an object of `B` with
`ψ ⊗ ψ ≅ 𝟙`.  Suppose that the free module on every simple object of `C` that centralizes
`G ψ` and `X` is isomorphic to the free module on a value of `G`.  Then every object of the
centralizer of the image of the central functor that centralizes the second lift of `G ψ` is
isomorphic to a value of the second central functor. -/
theorem exists_iso_centralRev_of_centralize (h : IsBosonSum A r p q φ) (G : B ⥤ C)
    [G.Monoidal] [G.Additive] (hG : ∀ c, Centralize (G.obj c) A)
    [(G ⋙ ProjMod.free A).Full] [(G ⋙ ProjMod.free A).Faithful]
    {ψ : B} (eψ : ψ ⊗ ψ ≅ 𝟙_ B)
    (hdec : ∀ S : C, Simple S → Centralize (G.obj ψ) S → Centralize X S →
      ∃ c : B, Nonempty ((ProjMod.free A).obj S ≅ (ProjMod.free A).obj (G.obj c)))
    {Z : DrinfeldCenter (ProjMod A)} (hZ : centralizer (ProjMod.central A).essImage Z)
    (hZψ : Centralize Z ((ProjMod.centralRev G hG).obj ψ)) :
    ∃ c : B, Nonempty (Z ≅ (ProjMod.centralRev G hG).obj c) := by
  have hbi : Limits.HasFiniteBiproducts B := IsLocallyFinite.hasFiniteBiproducts ℂ B
  have hic : IsIdempotentComplete B := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := ℂ) (C := B)
    exact Idempotents.isIdempotentComplete_of_abelian B
  have hX : IsInvertible X := (exists_exactPairing_isIso_iff X).2 ⟨X, ⟨φ⟩, ⟨φ⟩⟩
  let eG : G.obj ψ ⊗ G.obj ψ ≅ 𝟙_ C :=
    Functor.Monoidal.μIso G ψ ψ ≪≫ G.mapIso eψ ≪≫ (Functor.Monoidal.εIso G).symm
  have hGψ : IsInvertible (G.obj ψ) := (exists_exactPairing_isIso_iff _).2 ⟨_, ⟨eG⟩, ⟨eG⟩⟩
  exact ProjMod.exists_iso_centralRev_of_centralize (k := ℂ) G hG eψ
    ((toKaroubi (FreeMod A)).mapIso h.freeIso.symm)
    (fun S hS => hGψ.exists_doubleBraiding_eq_smul ℂ S hS)
    (fun S hS => hX.exists_doubleBraiding_eq_smul ℂ S hS) hdec hZ hZψ

end IsBosonSum

end TensorCat
