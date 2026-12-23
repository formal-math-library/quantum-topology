import Canon.MatrixFactorization.Equivariant.Category

/-!
# Equal potentials

A factorization of a potential is one of every potential that takes the same values.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F F' : S.Point → ℂ}

namespace EquivariantFactorization

/-- The same data as a factorization of an equal potential. -/
def ofPotentialEqObj (h : ∀ z, F z = F' z) (X : MixedFactorization S F) :
    MixedFactorization S F' where
  carrier := X.carrier
  rep := X.rep
  rational := X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep := X.sign_rep
  diff := X.diff
  homogeneous := X.homogeneous
  filtered := X.filtered
  total_total m hm := by rw [← funext h]; exact X.total_total m hm

/-- The identification of factorizations of equal potentials, as a functor. -/
def ofPotentialEq (h : ∀ z, F z = F' z) :
    MixedFactorization S F ⥤ MixedFactorization S F' where
  obj := ofPotentialEqObj h
  map f := ⟨f.field, f.homogeneous, f.comm⟩

theorem homotopic_ofPotentialEq (h : ∀ z, F z = F' z) {X Y : MixedFactorization S F}
    {f g : X ⟶ Y} (e : homotopic f g) :
    homotopic ((ofPotentialEq h).map f) ((ofPotentialEq h).map g) :=
  e

end EquivariantFactorization

/-- The identification for equal potentials, on the homotopy categories. -/
def EquivariantHomotopyCategory.ofPotentialEq (h : ∀ z, F z = F' z) :
    LargeHomotopyCategory S F (split := false) ⥤ LargeHomotopyCategory S F' (split := false) :=
  CategoryTheory.Quotient.lift _
    (EquivariantFactorization.ofPotentialEq h ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ e => CategoryTheory.Quotient.sound _
      (EquivariantFactorization.homotopic_ofPotentialEq h e)

end MatrixFactorization
