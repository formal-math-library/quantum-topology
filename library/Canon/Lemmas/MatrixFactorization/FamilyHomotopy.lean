import Canon.Lemmas.MatrixFactorization.SplitTransfer

/-!
# Homotopy equivalences between families of objects with matrix differentials

A finite family of objects of a preadditive category with a degree for every member and a
matrix `D` of maps between the members is the data of a complex whose terms are the sums of the
members of each degree.  This file packages the matrices `F`, `G`, `H`, `H'` of a homotopy
equivalence between two such families, with the identities `D F = F D'`, `D' G = G D`,
`F G = 1 + D H + H D` and `G F = 1 + D' H' + H' D'`, which are the hypotheses of
`MatrixFactorization.Splitting.Model.nonempty_homotopyEquiv`.  The matrices of the differentials
may be changed by signs at the members of the families, and the degrees by a common shift.

## Main definitions

* `MatrixFactorization.FamilyHtpy`: the matrices of a homotopy equivalence between two
  families with matrix differentials.

## Main results

* `MatrixFactorization.FamilyHtpy.gauge`: change of the differentials by signs at the members.
* `MatrixFactorization.Splitting.Model.nonempty_homotopyEquiv_of_familyHtpy`: a homotopy
  equivalence between the models of two split complexes gives a homotopy equivalence of the
  complexes.
-/

open CategoryTheory

universe v u

namespace MatrixFactorization

variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] {T K : Type} [Fintype T] [Fintype K]

/-- The matrices of a homotopy equivalence between two finite families `a`, `a'` of objects with
degrees and with matrices `D`, `D'` of maps between their members: matrices `F`, `G` of degree
`0` and `H`, `H'` of degree `-1` with `D F = F D'`, `D' G = G D`, `F G = 1 + D H + H D` and
`G F = 1 + D' H' + H' D'`. -/
structure FamilyHtpy (a : T → 𝒜) (deg : T → ℤ) (D : ∀ t t', a t ⟶ a t') (a' : K → 𝒜)
    (deg' : K → ℤ) (D' : ∀ k k', a' k ⟶ a' k') where
  /-- the matrix of the map from the first family to the second -/
  F : ∀ t k, a t ⟶ a' k
  /-- the matrix of the map from the second family to the first -/
  G : ∀ k t, a' k ⟶ a t
  /-- the matrix of the homotopy on the first family -/
  H : ∀ t t', a t ⟶ a t'
  /-- the matrix of the homotopy on the second family -/
  H' : ∀ k k', a' k ⟶ a' k'
  hF : ∀ t k, deg' k ≠ deg t + 0 → F t k = 0
  hG : ∀ k t, deg t ≠ deg' k + 0 → G k t = 0
  hH : ∀ t t', deg t' ≠ deg t + -1 → H t t' = 0
  hH' : ∀ k k', deg' k' ≠ deg' k + -1 → H' k k' = 0
  hFd : ∀ t k, ∑ t', D t t' ≫ F t' k = ∑ k', F t k' ≫ D' k' k
  hGd : ∀ k t, ∑ k', D' k k' ≫ G k' t = ∑ t', G k t' ≫ D t' t
  hFG : ∀ t t', ∑ k, F t k ≫ G k t' =
    familyDelta a t t' + ∑ t'', D t t'' ≫ H t'' t' + ∑ t'', H t t'' ≫ D t'' t'
  hGF : ∀ k k', ∑ t, G k t ≫ F t k' =
    familyDelta a' k k' + ∑ k'', D' k k'' ≫ H' k'' k' + ∑ k'', H' k k'' ≫ D' k'' k'

/-- The composite of two maps multiplied by signs. -/
theorem units_smul_comp_units_smul {X Y Z : 𝒜} (u v : ℤˣ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (u • f) ≫ (v • g) = (u * v) • (f ≫ g) := by
  rw [Units.smul_def, Units.smul_def, Units.smul_def, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul, Units.val_mul]

omit [Fintype T] in
/-- The product of the signs at two members of a family does not change the identity matrix. -/
theorem units_smul_familyDelta (a : T → 𝒜) (ε : T → ℤˣ) (t t' : T) :
    (ε t * ε t') • familyDelta a t t' = familyDelta a t t' := by
  by_cases h : t = t'
  · subst h
    rw [Int.units_mul_self, one_smul]
  · rw [familyDelta_of_ne _ h, smul_zero]

namespace FamilyHtpy

variable {a : T → 𝒜} {deg : T → ℤ} {D : ∀ t t', a t ⟶ a t'} {a' : K → 𝒜} {deg' : K → ℤ}
  {D' : ∀ k k', a' k ⟶ a' k'}

/-- The signs between two members of a family, through a third member, multiply. -/
private theorem mul_mul_mul {S₁ S₂ S₃ : Type} (ε₁ : S₁ → ℤˣ) (ε₂ : S₂ → ℤˣ) (ε₃ : S₃ → ℤˣ)
    (s₁ : S₁) (s₂ : S₂) (s₃ : S₃) : ε₁ s₁ * ε₂ s₂ * (ε₂ s₂ * ε₃ s₃) = ε₁ s₁ * ε₃ s₃ := by
  rw [mul_assoc, ← mul_assoc (ε₂ s₂), Int.units_mul_self, one_mul]

/-- **Change of signs.**  The matrices of a homotopy equivalence between two families give such
matrices for the differentials multiplied by the products of signs at the members of the
families. -/
def gauge (X : FamilyHtpy a deg D a' deg' D') (ε : T → ℤˣ) (ε' : K → ℤˣ) :
    FamilyHtpy a deg (fun t t' => (ε t * ε t') • D t t') a' deg'
      (fun k k' => (ε' k * ε' k') • D' k k') where
  F t k := (ε t * ε' k) • X.F t k
  G k t := (ε' k * ε t) • X.G k t
  H t t' := (ε t * ε t') • X.H t t'
  H' k k' := (ε' k * ε' k') • X.H' k k'
  hF t k h := by rw [X.hF t k h, smul_zero]
  hG k t h := by rw [X.hG k t h, smul_zero]
  hH t t' h := by rw [X.hH t t' h, smul_zero]
  hH' k k' h := by rw [X.hH' k k' h, smul_zero]
  hFd t k := by
    simp only [units_smul_comp_units_smul, mul_mul_mul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, X.hFd]
  hGd k t := by
    simp only [units_smul_comp_units_smul, mul_mul_mul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, X.hGd]
  hFG t t' := by
    simp only [units_smul_comp_units_smul, mul_mul_mul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, X.hFG, smul_add, smul_add,
      units_smul_familyDelta]
  hGF k k' := by
    simp only [units_smul_comp_units_smul, mul_mul_mul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, X.hGF, smul_add, smul_add,
      units_smul_familyDelta]

/-- The matrices of a homotopy equivalence for other matrices of the differentials, equal to
the given ones, and other degrees, which differ from the given ones by a common shift. -/
def congr (X : FamilyHtpy a deg D a' deg' D') {deg₂ : T → ℤ} {deg₂' : K → ℤ}
    {D₂ : ∀ t t', a t ⟶ a t'} {D₂' : ∀ k k', a' k ⟶ a' k'} (c : ℤ)
    (hdeg : ∀ t, deg₂ t = deg t + c) (hdeg' : ∀ k, deg₂' k = deg' k + c)
    (hD : ∀ t t', D₂ t t' = D t t') (hD' : ∀ k k', D₂' k k' = D' k k') :
    FamilyHtpy a deg₂ D₂ a' deg₂' D₂' where
  F := X.F
  G := X.G
  H := X.H
  H' := X.H'
  hF t k h := X.hF t k fun h' => h (by rw [hdeg, hdeg', h']; ring)
  hG k t h := X.hG k t fun h' => h (by rw [hdeg, hdeg', h']; ring)
  hH t t' h := X.hH t t' fun h' => h (by rw [hdeg, hdeg, h']; ring)
  hH' k k' h := X.hH' k k' fun h' => h (by rw [hdeg', hdeg', h']; ring)
  hFd t k := by simp only [hD, hD', X.hFd]
  hGd k t := by simp only [hD, hD', X.hGd]
  hFG t t' := by simp only [hD, X.hFG]
  hGF k k' := by simp only [hD', X.hGF]

end FamilyHtpy

/-- **Transfer of a homotopy equivalence through models.**  The matrices of a homotopy
equivalence between the models of two split complexes, through an additive functor, give a
homotopy equivalence between the complexes. -/
theorem Splitting.Model.nonempty_homotopyEquiv_of_familyHtpy {C : Type u} [Category.{v} C]
    [Preadditive C] {X Y : CochainComplex C ℤ} {S : Splitting X T} {S' : Splitting Y K}
    {Φ : 𝒜 ⥤ C} [Φ.Additive] (m : S.Model Φ) (m' : S'.Model Φ)
    (h : FamilyHtpy m.obj S.deg m.D m'.obj S'.deg m'.D) : Nonempty (HomotopyEquiv X Y) :=
  m.nonempty_homotopyEquiv m' h.F h.G h.H h.H' h.hF h.hG h.hH h.hH' h.hFd h.hGd h.hFG h.hGF

end MatrixFactorization
