import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.CrossingCube
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.HexagonNaturality

/-!
# The braid relation up to homotopy

For neighbouring positions `i` and `j = i + 1` and every complex `X` the complexes
`F(σ_i) F(σ_j) F(σ_i) ⊗ X` and `F(σ_j) F(σ_i) F(σ_j) ⊗ X` are homotopy equivalent: in the two
cubes the copies of `B_i` and `B_j` in the first corners cancel against the middle corners, and
what remains is the same.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ} {i j : Fin (n - 1)}
  (X : CochainComplex (GradedBimodule k n) ℤ) (h : Adjacent i j)

theorem secHom_map_mul (M : GradedBimodule k n) (a : Fin (n - 1)) :
    secHom M a ≫ soergelTensorMap a (soergelMul M a) ≫ tensorShiftHom M a (-1) = 𝟙 _ := by
  rw [secHom, Category.assoc, reassoc_of% insertHom_map_mul M a]
  rfl

theorem secHom_mul (M : GradedBimodule k n) (a : Fin (n - 1)) :
    secHom M a ≫ soergelMul (M.soergelTensor a) a = 𝟙 _ := by
  rw [secHom, Category.assoc, insertHom_mul]

/-- The hexagon map, term by term. -/
def hexChain : tensorComplex i (tensorComplex j (tensorComplex i X)) ⟶
    tensorComplex j (tensorComplex i (tensorComplex j X)) where
  f l := hexHom h (X.X l)
  comm' a b _ := (hexHom_naturality h (X.d a b)).symm

/-- The reverse hexagon map, term by term. -/
def hexChain' : tensorComplex j (tensorComplex i (tensorComplex j X)) ⟶
    tensorComplex i (tensorComplex j (tensorComplex i X)) where
  f l := hexHom' h (X.X l)
  comm' a b _ := (hexHom'_naturality h (X.d a b)).symm

/-- The map onto the copy of `B_i`, term by term. -/
def backChain : shiftComplex (tensorComplex i (tensorComplex i X)) (-1) ⟶
    tensorComplex i (tensorComplex j (tensorComplex i X)) where
  f l := backHom h (X.X l)
  comm' a b _ := (backHom_naturality h (X.d a b)).symm

/-- The map onto the copy of `B_j`, term by term. -/
def backChain' : shiftComplex (tensorComplex j (tensorComplex j X)) (-1) ⟶
    tensorComplex j (tensorComplex i (tensorComplex j X)) where
  f l := backHom' h (X.X l)
  comm' a b _ := (backHom'_naturality h (X.d a b)).symm

/-- The inclusion of `B_a` in the middle corner, term by term. -/
def secChain (a : Fin (n - 1)) : shiftComplex (shiftComplex (tensorComplex a X) (-1)) (-1) ⟶
    shiftComplex (tensorComplex a (tensorComplex a X)) (-1) :=
  shiftHom ((tensorShiftChain a X (-1)).inv ≫ insertChain a X)

theorem secChain_m₁ (a b : Fin (n - 1)) :
    secChain X a ≫ (crossingSide X a b).m₁ = 𝟙 _ := by
  ext l : 1
  exact (shiftMap_comp _ _ _).symm.trans
    ((congrArg (shiftMap · (-1)) (secHom_map_mul (X.X l) a)).trans rfl)

theorem secChain_m₃ (a b : Fin (n - 1)) :
    secChain X a ≫ (crossingSide X a b).m₃ = 𝟙 _ := by
  ext l : 1
  exact (shiftMap_comp _ _ _).symm.trans
    ((congrArg (shiftMap · (-1)) (secHom_mul (X.X l) a)).trans rfl)

/-- The copy of `B_i` splits off the middle corner of the cube of `σ_i σ_j σ_i`. -/
def braidSplitting : (crossingSide X i j).Splitting where
  back := backChain X h
  sec := secChain X i
  sec_m₁ := secChain_m₁ X i j
  sec_m₃ := secChain_m₃ X i j
  sec_back := by
    ext l : 1
    exact secHom_backHom h (X.X l)
  split := by
    ext l : 1
    exact backHom_split h (X.X l)

/-- The copy of `B_j` splits off the middle corner of the cube of `σ_j σ_i σ_j`. -/
def braidSplitting' : (crossingSide X j i).Splitting where
  back := backChain' X h
  sec := secChain X j
  sec_m₁ := secChain_m₁ X j i
  sec_m₃ := secChain_m₃ X j i
  sec_back := by
    ext l : 1
    exact secHom_backHom' h (X.X l)
  split := by
    ext l : 1
    exact backHom'_split h (X.X l)

theorem hexChain_comp : hexChain X h ≫ hexChain' X h +
    (crossingSide X i j).aM ≫ backChain X h = 𝟙 _ := by
  ext l : 1
  exact hexHom_comp_hexHom' h (X.X l)

theorem hexChain'_comp : hexChain' X h ≫ hexChain X h +
    (crossingSide X j i).aM ≫ backChain' X h = 𝟙 _ := by
  ext l : 1
  exact hexHom'_comp_hexHom h (X.X l)

theorem backChain_hexChain : backChain X h ≫ hexChain X h = 0 := by
  ext l : 1
  exact backHom_comp_hexHom h (X.X l)

theorem backChain'_hexChain' : backChain' X h ≫ hexChain' X h = 0 := by
  ext l : 1
  exact backHom'_comp_hexHom' h (X.X l)

theorem hexChain_aV : hexChain X h ≫ (crossingSide X j i).aV =
    hexChain X h ≫ hexChain' X h ≫ (crossingSide X i j).aU := by
  ext l : 1
  exact hexHom_mul h (X.X l)

theorem hexChain_aU : hexChain X h ≫ (crossingSide X j i).aU =
    hexChain X h ≫ hexChain' X h ≫ (crossingSide X i j).aV := by
  ext l : 1
  exact hexHom_dropLast h (X.X l)

theorem hexChain'_aV : hexChain' X h ≫ (crossingSide X i j).aV =
    hexChain' X h ≫ hexChain X h ≫ (crossingSide X j i).aU := by
  ext l : 1
  exact hexHom'_mul h (X.X l)

theorem hexChain'_aU : hexChain' X h ≫ (crossingSide X i j).aU =
    hexChain' X h ≫ hexChain X h ≫ (crossingSide X j i).aV := by
  ext l : 1
  exact hexHom'_dropLast h (X.X l)

section

variable {C : Type*} [Category C] [Preadditive C] {P Q R S : C}

/-- Two composites that differ from identities by idempotents. -/
theorem comp_sub_eq {ψ : P ⟶ Q} {φ : Q ⟶ P} {m : P ⟶ R} {e : R ⟶ P} (h : ψ ≫ φ + m ≫ e = 𝟙 P)
    (f : P ⟶ S) : ψ ≫ φ ≫ f = f - m ≫ e ≫ f := by
  rw [eq_sub_iff_add_eq, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, h,
    Category.id_comp]

theorem comp_idempotent_eq_zero {ψ : P ⟶ Q} {φ : Q ⟶ P} {m : P ⟶ R} {e : R ⟶ P} {m' : Q ⟶ S}
    {e' : S ⟶ Q} (h : ψ ≫ φ + m ≫ e = 𝟙 P) (h' : φ ≫ ψ + m' ≫ e' = 𝟙 Q) (h₀ : e ≫ ψ = 0) :
    ψ ≫ m' ≫ e' = 0 := by
  rw [eq_sub_of_add_eq' h', Preadditive.comp_sub, Category.comp_id, comp_sub_eq h, h₀,
    Limits.comp_zero, sub_zero, sub_self]

end

/-- The hexagon map between the two cubes. -/
def braidTransfer : Transfer (c := crossingCorners X i j) (D := crossingSide X i j)
    (D' := crossingSide X j i) (braidSplitting X h) (braidSplitting' X h) where
  map := hexChain X h
  map_aV := (hexChain_aV X h).trans (comp_sub_eq (hexChain_comp X h) _)
  map_aU := (hexChain_aU X h).trans (comp_sub_eq (hexChain_comp X h) _)
  map_aM_back := comp_idempotent_eq_zero (hexChain_comp X h) (hexChain'_comp X h)
    (backChain_hexChain X h)

/-- The reverse hexagon map between the two cubes. -/
def braidTransfer' : Transfer (c := crossingCorners X j i) (D := crossingSide X j i)
    (D' := crossingSide X i j) (braidSplitting' X h) (braidSplitting X h) where
  map := hexChain' X h
  map_aV := (hexChain'_aV X h).trans (comp_sub_eq (hexChain'_comp X h) _)
  map_aU := (hexChain'_aU X h).trans (comp_sub_eq (hexChain'_comp X h) _)
  map_aM_back := comp_idempotent_eq_zero (hexChain'_comp X h) (hexChain_comp X h)
    (backChain'_hexChain' X h)

/-- `F(σ_i) F(σ_j) F(σ_i) ⊗ X ≃ F(σ_j) F(σ_i) F(σ_j) ⊗ X` for `j = i + 1`. -/
def braidRelationEquiv :
    HomotopyEquiv
      (tensorPositiveCrossing i (tensorPositiveCrossing j (tensorPositiveCrossing i X)))
      (tensorPositiveCrossing j (tensorPositiveCrossing i (tensorPositiveCrossing j X))) :=
  ((tripleCrossingEquiv X i j).trans
    (Transfer.equiv (c := crossingCorners X i j) (D := crossingSide X i j)
      (D' := crossingSide X j i) (braidTransfer X h) (braidTransfer' X h)
      (((hexChain_comp X h).symm.trans (add_comm _ _)))
      (((hexChain'_comp X h).symm.trans (add_comm _ _))))).trans
    (tripleCrossingEquiv X j i).symm

end Canon.Lemmas.LinkHomology
