import Canon.Algebra.PDG.Induction
import Canon.Lemmas.PDG.DerivedTwistedRestriction

/-!
# The induction along a morphism as a derived tensor product

Over a field the induction along a morphism `φ : B → A` of p-DG algebras is `A ⊗_B P(-)` for a bar
resolution `P` (`PDG.isInduction_iff_exists_barResolution`).
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- **The induction is the derived tensor product with `A`**: the functor `A ⊗_B P(-)`, where `P` is
a bar resolution, with natural quasi-isomorphisms `ε : P(N) → N` from modules with property (P). -/
theorem isInduction_iff_exists_barResolution (φ : AlgHom B A)
    (F : DerivedCategory B ⥤ DerivedCategory A) :
    IsInduction φ F ↔ ∃ (P : DerivedCategory B ⥤ HomotopyCategory B)
      (ε : (quasiIso B).Q ⋙ P ⟶ 𝟭 (HomotopyCategory B)),
      ((∀ N, (P.obj N).as.HasPropertyP) ∧ ∀ N, quasiIso B (ε.app N)) ∧
        Nonempty (F ≅ P ⋙ inductionTensorHomotopy φ ⋙ (quasiIso A).Q) := by
  have key {P : DerivedCategory B ⥤ HomotopyCategory B}
      (ε : (quasiIso B).Q ⋙ P ⟶ 𝟭 (HomotopyCategory B)) (hP : ∀ N, (P.obj N).as.HasPropertyP)
      (hε : ∀ N, quasiIso B (ε.app N)) := exists_isLeftDerivedFunctor_iff_nonempty_iso
    (quasiIso B).Q ε hε (fun N => (hP N).isCofibrant.leftOrthogonal)
      (inductionTensorHomotopy φ ⋙ (quasiIso A).Q) F
  constructor
  · intro h
    obtain ⟨P, ε, hP, hε⟩ := exists_barResolution B
    exact ⟨P, ε, ⟨hP, hε⟩, (key ε hP hε).1 h⟩
  · rintro ⟨P, ε, ⟨hP, hε⟩, e⟩
    exact (key ε hP hε).2 e

end PDG
