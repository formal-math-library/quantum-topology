/-
The exterior tensor product of p-DG modules with one module fixed.
-/
import Canon.Lemmas.PDG.Box.Derived
import Canon.Published3.PDG.DerivedBox

/-!
# Exterior tensor products with a fixed p-DG module

The official exterior tensor product `M ⊠ N` of p-DG modules is a functor of both modules, on the
modules themselves (`Published3.PDG.box`), on the homotopy categories (`Published3.PDG.homotopyBox`)
and on the derived categories (`Published3.PDG.derivedBox`). The proofs use the functors with one of
the two modules fixed.

## Main results

* `Published3.Links.PDG.boxMap_eq`: the exterior tensor products of morphisms agree.
* `Published3.Links.PDG.boxLeft_eq`: `M ↦ M ⊠ N` on p-DG modules.
* `Published3.Links.PDG.homotopyBoxRight_eq`: `N ↦ M ⊠ N` on the homotopy categories.
* `Published3.Links.PDG.nonempty_derivedBoxRight_iso`: `N ↦ M ⊠ N` on the derived categories.
-/

open CategoryTheory

namespace Published3.Links.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {A B : _root_.PDG.Alg k p δ}

/-- The exterior tensor products `f ⊠ g` of two morphisms of p-DG modules agree. -/
theorem boxMap_eq {M M' : _root_.PDG.Mod A} {N N' : _root_.PDG.Mod B} (f : M ⟶ M') (g : N ⟶ N') :
    _root_.PDG.Mod.boxMap f g = Published3.PDG.boxMap f g :=
  rfl

/-- The functor `M ↦ M ⊠ N` is the exterior tensor product of p-DG modules with the second module
fixed. -/
theorem boxLeft_eq (N : _root_.PDG.Mod B) :
    _root_.PDG.Mod.boxLeft (A := A) N = (Published3.PDG.box A B).flip.obj N :=
  rfl

/-- On the homotopy categories, the functor `N ↦ M ⊠ N` is the exterior tensor product with the
first module fixed. -/
theorem homotopyBoxRight_eq (M : _root_.PDG.Mod A) :
    _root_.PDG.Mod.homotopyBoxRight (B := B) M =
      (Published3.PDG.homotopyBox A B).obj ((_root_.PDG.toHomotopy A).obj M) :=
  rfl

/-- On the derived categories, the functor `N ↦ M ⊠ N` is isomorphic to the exterior tensor product
with the first module fixed. -/
theorem nonempty_derivedBoxRight_iso (M : _root_.PDG.Mod A) :
    Nonempty (_root_.PDG.Mod.derivedBoxRight (B := B) M ≅
      (Published3.PDG.derivedBox A B).obj (_root_.PDG.toDerived M)) := by
  let F := _root_.PDG.Mod.homotopyBoxRight (B := B) M ⋙
    _root_.PDG.derivedQ (_root_.PDG.Alg.tensor A B)
  let W := _root_.PDG.quasiIso B
  have h₁ : Localization.Lifting W.Q W F (_root_.PDG.Mod.derivedBoxRight (B := B) M) :=
    Localization.liftingLift _ (_root_.PDG.Mod.homotopyBoxRight_inverts M) _
  have h₂ : Localization.Lifting W.Q W F
      ((Published3.PDG.derivedBox A B).obj (_root_.PDG.toDerived M)) :=
    Localization.Lifting₂.liftingLift₂ _ Published3.PDG.isInvertedBy_homotopyBox
      (_root_.PDG.quasiIso A).Q W.Q ((_root_.PDG.toHomotopy A).obj M)
  exact ⟨Localization.liftNatIso W.Q W F F _ _ (Iso.refl F)⟩

end Published3.Links.PDG
