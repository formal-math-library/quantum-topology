import Canon.Lemmas.PDG.Derived.Triangle
import Canon.Lemmas.PDG.Box.Cone

/-!
# External products on derived categories

The external product with a fixed module gives functors of derived categories
(`PDG.Mod.derivedBoxRight`, `PDG.Mod.derivedBoxLeft`). So the external product of modules
isomorphic in the derived categories is the same up to isomorphism
(`PDG.nonempty_toDerived_box_iso`).
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

namespace Mod

/-- The external product with `M`, on the homotopy categories. -/
def homotopyBoxRight (M : Mod A) : HomotopyCategory B ⥤ HomotopyCategory (Alg.tensor A B) :=
  CategoryTheory.Quotient.lift _ (boxRight M ⋙ toHomotopy (Alg.tensor A B))
    fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (homotopic_boxRight h)

/-- The external product with `N`, on the homotopy categories. -/
def homotopyBoxLeft (N : Mod B) : HomotopyCategory A ⥤ HomotopyCategory (Alg.tensor A B) :=
  CategoryTheory.Quotient.lift _ (boxLeft N ⋙ toHomotopy (Alg.tensor A B))
    fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (homotopic_boxLeft h)

/-- Localisation after the external product with `M` inverts quasi-isomorphisms. -/
theorem homotopyBoxRight_inverts (M : Mod A) :
    (quasiIso B).IsInvertedBy (homotopyBoxRight (B := B) M ⋙ derivedQ (Alg.tensor A B)) := by
  rintro X Y φ ⟨f, hf, rfl⟩
  exact Localization.inverts (derivedQ (Alg.tensor A B)) (quasiIso (Alg.tensor A B))
    ((homotopyBoxRight M).map ((toHomotopy B).map f))
    ⟨(boxRight M).map f, isQuasiIso_boxRight hf, rfl⟩

/-- Localisation after the external product with `N` inverts quasi-isomorphisms. -/
theorem homotopyBoxLeft_inverts (N : Mod B) :
    (quasiIso A).IsInvertedBy (homotopyBoxLeft (A := A) N ⋙ derivedQ (Alg.tensor A B)) := by
  rintro X Y φ ⟨f, hf, rfl⟩
  exact Localization.inverts (derivedQ (Alg.tensor A B)) (quasiIso (Alg.tensor A B))
    ((homotopyBoxLeft N).map ((toHomotopy A).map f))
    ⟨(boxLeft N).map f, isQuasiIso_boxLeft hf, rfl⟩

/-- The external product with `M`, on the derived categories. -/
def derivedBoxRight (M : Mod A) : DerivedCategory B ⥤ DerivedCategory (Alg.tensor A B) :=
  Localization.lift (homotopyBoxRight M ⋙ derivedQ (Alg.tensor A B))
    (homotopyBoxRight_inverts M) (derivedQ B)

/-- The external product with `N`, on the derived categories. -/
def derivedBoxLeft (N : Mod B) : DerivedCategory A ⥤ DerivedCategory (Alg.tensor A B) :=
  Localization.lift (homotopyBoxLeft N ⋙ derivedQ (Alg.tensor A B))
    (homotopyBoxLeft_inverts N) (derivedQ A)

/-- The image of a module under the derived external product with `M`. -/
def derivedBoxRightIso (M : Mod A) (N : Mod B) :
    (derivedBoxRight M).obj (toDerived N) ≅ toDerived (box M N) :=
  (Localization.fac (homotopyBoxRight M ⋙ derivedQ (Alg.tensor A B))
    (homotopyBoxRight_inverts M) (derivedQ B)).app ((toHomotopy B).obj N)

/-- The image of a module under the derived external product with `N`. -/
def derivedBoxLeftIso (M : Mod A) (N : Mod B) :
    (derivedBoxLeft N).obj (toDerived M) ≅ toDerived (box M N) :=
  (Localization.fac (homotopyBoxLeft N ⋙ derivedQ (Alg.tensor A B))
    (homotopyBoxLeft_inverts N) (derivedQ A)).app ((toHomotopy A).obj M)

end Mod

/-- External products of modules isomorphic in the derived categories are isomorphic there. -/
theorem nonempty_toDerived_box_iso {M M' : Mod A} {N N' : Mod B}
    (e : toDerived M ≅ toDerived M') (e' : toDerived N ≅ toDerived N') :
    Nonempty (toDerived (Mod.box M N) ≅ toDerived (Mod.box M' N')) :=
  ⟨(Mod.derivedBoxLeftIso M N).symm ≪≫ (Mod.derivedBoxLeft N).mapIso e ≪≫
    Mod.derivedBoxLeftIso M' N ≪≫ (Mod.derivedBoxRightIso M' N).symm ≪≫
    (Mod.derivedBoxRight M').mapIso e' ≪≫ Mod.derivedBoxRightIso M' N'⟩

end PDG
