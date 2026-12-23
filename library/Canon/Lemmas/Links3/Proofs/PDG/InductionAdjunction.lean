import Canon.Lemmas.PDG.InductionAdjunction
import Canon.Published3.PDG.InductionAdjunction

/-!
# Induction and restriction of p-DG modules

The adjunction of induction and restriction, and its bijection `f ↦ (n ↦ f (1 ⊗ n))` between
morphisms, are those of `Published3.PDG.inductionAdjunction`.
-/

open CategoryTheory

universe u

namespace Published3.Links.InductionAdjunction

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {A B : PDG.Alg k p δ} (φ : PDG.AlgHom B A)

/-- The two adjunctions are equal. -/
theorem inductionAdjunction_eq :
    PDG.AlgHom.inductionAdjunction φ = Published3.PDG.inductionAdjunction φ :=
  rfl

/-- The bijection between the morphisms `A ⊗_B N → M` and the morphisms from `N` to the restriction
of `M` is that of the adjunction. -/
theorem indHomEquiv_eq_homEquiv (N : PDG.Mod B) (M : PDG.Mod A) :
    PDG.AlgHom.indHomEquiv φ N M = (Published3.PDG.inductionAdjunction φ).homEquiv N M := by
  rw [← inductionAdjunction_eq, PDG.AlgHom.inductionAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

end Published3.Links.InductionAdjunction
