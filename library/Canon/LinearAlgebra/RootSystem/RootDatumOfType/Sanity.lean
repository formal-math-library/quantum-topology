import Canon.LinearAlgebra.RootSystem.RootDatumOfType
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for root data of the type of a Cartan matrix

* Examples: the root data of `SL₂` and of `PGL₂` on the lattices `ℤ`, `ℤ`; for every matrix with
  distinct columns, and so for every generalised Cartan matrix on a finite index set, the root
  datum on `ℤ^I` and its dual whose simple coroots are the coordinates and whose simple roots are
  the columns of the matrix; the cases `A₂` (`SL₃`) and `B₂`.
* Properties: the two lattices have the same rank; an element of `X` that pairs to an even number
  with all of `Y` is twice an element of `X`; the pairing separates the simple roots and the
  simple coroots of distinct indices; exchanging the two lattices gives a root datum of the type
  of the transposed matrix; for the type `B₂` the pairing of the first simple coroot with the
  second simple root is `-2`, not `-1`.
* Values: on the lattices `ℤ`, `ℤ` a root datum of type `A₁` has a simple root and a simple
  coroot whose absolute values multiply to `2`; there is none on the zero lattices.
* The rational forms on the weight lattices: for `SL₂` the form `x y / 2`, with `⟨α, α⟩ = 2` and
  `⟨ρ, ρ⟩ = 1/2`, and for `SL₃` the form `xᵀ C⁻¹ y` with `C⁻¹ = (1/3) [[2, 1], [1, 2]]`; each
  pairs a simple root with a weight as the simple coroot does.
* For a generalised Cartan matrix the root data of type `C` are those of the older structure
  `Matrix.RootDatum`.
-/

namespace Matrix.RootDatumOfType.Sanity

open Module

/-! ### Properties -/

section Properties

/-- The lattices `X` and `Y` of a root datum have the same rank. -/
theorem finrank_eq :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
      [Module.Free ℤ Y] [Module.Finite ℤ Y] (C : Matrix I I ℤ) (_ : C.RootDatumOfType X Y),
      finrank ℤ X = finrank ℤ Y := by
  intro I X Y _ _ _ _ _ _ C D
  have := D.isPerfPair
  exact (Module.finrank_of_isPerfPair D.pairing).symm

/-- The pairing identifies `X` with the dual of `Y`: an element of `X` whose pairings with the
elements of `Y` are all even is twice an element of `X`. -/
theorem exists_eq_two_smul_of_forall_even :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
      [Module.Free ℤ Y] [Module.Finite ℤ Y] (C : Matrix I I ℤ) (D : C.RootDatumOfType X Y)
      (x : X), (∀ y, (2 : ℤ) ∣ D.pairing y x) → ∃ x', x = (2 : ℤ) • x' := by
  intro I X Y _ _ _ _ _ _ C D x hx
  have := D.isPerfPair
  let f : Y →+ ℤ :=
    { toFun := fun y => D.pairing y x / 2
      map_zero' := by simp
      map_add' := fun y y' => by
        simp only [map_add, LinearMap.add_apply]
        exact Int.add_ediv_of_dvd_left (hx y) }
  obtain ⟨x', hx'⟩ := (LinearMap.IsPerfPair.bijective_right D.pairing).2 f.toIntLinearMap
  refine ⟨x', (LinearMap.IsPerfPair.bijective_right D.pairing).1 (LinearMap.ext fun y => ?_)⟩
  have h : D.pairing y x' = D.pairing y x / 2 := congrArg (fun g : Y →ₗ[ℤ] ℤ => g y) hx'
  rw [LinearMap.flip_apply, LinearMap.flip_apply, map_smul, smul_eq_mul, h]
  exact (Int.mul_ediv_cancel' (hx y)).symm

/-- The pairing separates the simple coroots: distinct indices have simple coroots that differ
as functionals on `X`. -/
theorem eq_of_pairing_coroot_eq :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
      [Module.Free ℤ Y] [Module.Finite ℤ Y] (C : Matrix I I ℤ) (D : C.RootDatumOfType X Y)
      (i j : I), (∀ x, D.pairing (D.coroot i) x = D.pairing (D.coroot j) x) → i = j := by
  intro I X Y _ _ _ _ _ _ C D i j h
  have := D.isPerfPair
  exact D.injective_coroot
    ((LinearMap.IsPerfPair.bijective_left D.pairing).1 (LinearMap.ext h))

/-- The pairing separates the simple roots: distinct indices have simple roots that differ as
functionals on `Y`. -/
theorem eq_of_pairing_root_eq :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
      [Module.Free ℤ Y] [Module.Finite ℤ Y] (C : Matrix I I ℤ) (D : C.RootDatumOfType X Y)
      (i j : I), (∀ y, D.pairing y (D.root i) = D.pairing y (D.root j)) → i = j := by
  intro I X Y _ _ _ _ _ _ C D i j h
  have := D.isPerfPair
  exact D.injective_root
    ((LinearMap.IsPerfPair.bijective_right D.pairing).1 (LinearMap.ext h))

/-- Exchanging the lattices `X` and `Y`, and the simple roots with the simple coroots, turns a
root datum of type `C` into one of the type of the transposed matrix. -/
theorem exists_dual :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
      [Module.Free ℤ Y] [Module.Finite ℤ Y] (C : Matrix I I ℤ) (D : C.RootDatumOfType X Y),
      ∃ D' : Cᵀ.RootDatumOfType Y X, (∀ i, D'.root i = D.coroot i) ∧
        (∀ i, D'.coroot i = D.root i) ∧ ∀ x y, D'.pairing x y = D.pairing y x := by
  intro I X Y _ _ _ _ _ _ C D
  exact ⟨{  pairing := D.pairing.flip
            isPerfPair := D.isPerfPair.flip
            root := D.coroot
            coroot := D.root
            injective_root := D.injective_coroot
            injective_coroot := D.injective_root
            pairing_coroot_root := fun i j => D.pairing_coroot_root j i },
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- For the Cartan matrix of type `B₂`, which is not symmetric, the pairing of the first simple
coroot with the second simple root is the entry `-2` in the first row. -/
theorem pairing_coroot_zero_root_one_of_b2 :
    ∀ (X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
      [Module.Free ℤ Y] [Module.Finite ℤ Y]
      (D : (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).RootDatumOfType X Y),
      D.pairing (D.coroot 0) (D.root 1) = -2 := by
  intro X Y _ _ _ _ _ _ D
  rw [D.pairing_coroot_root]
  rfl

/-- If the lattice `X` is zero then the matrix is zero. -/
theorem eq_zero_of_subsingleton {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {C : Matrix I I ℤ} (D : C.RootDatumOfType X Y) [Subsingleton X] (i j : I) : C i j = 0 := by
  rw [← D.pairing_coroot_root, Subsingleton.elim (D.root j) 0, map_zero]

end Properties

/-! ### The lattices `ℤ`, `ℤ` -/

section RankOne

/-- A bilinear pairing of `ℤ` with itself is a multiple of the product. -/
theorem pairing_int (p : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ) (y x : ℤ) : p y x = y * x * p 1 1 := by
  have hy : y = y • (1 : ℤ) := by rw [smul_eq_mul, mul_one]
  have hx : x = x • (1 : ℤ) := by rw [smul_eq_mul, mul_one]
  calc p y x = p (y • (1 : ℤ)) (x • (1 : ℤ)) := by rw [← hy, ← hx]
    _ = x • y • p 1 1 := by rw [map_smul, map_smul, LinearMap.smul_apply]
    _ = y * x * p 1 1 := by rw [smul_eq_mul, smul_eq_mul]; ring

/-- The product of integers is a perfect pairing of `ℤ` with itself. -/
theorem isPerfPair_mul : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left :=
    ⟨fun a b h => by simpa using congrArg (fun f : ℤ →ₗ[ℤ] ℤ => f 1) h,
      fun f => ⟨f 1, LinearMap.ext fun x => by
        have h : f (x • (1 : ℤ)) = x * f 1 := by rw [map_smul, smul_eq_mul]
        rw [smul_eq_mul, mul_one] at h
        rw [LinearMap.mul_apply', h, mul_comm]⟩⟩
  bijective_right :=
    ⟨fun a b h => by simpa using congrArg (fun f : ℤ →ₗ[ℤ] ℤ => f 1) h,
      fun f => ⟨f 1, LinearMap.ext fun x => by
        have h : f (x • (1 : ℤ)) = x * f 1 := by rw [map_smul, smul_eq_mul]
        rw [smul_eq_mul, mul_one] at h
        rw [LinearMap.flip_apply, LinearMap.mul_apply', h]⟩⟩

/-- The root datum of `SL₂`: the lattices are `ℤ` and `ℤ` with the product as pairing, the simple
root is `2` and the simple coroot is `1`. -/
def sl2 : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatumOfType ℤ ℤ where
  pairing := LinearMap.mul ℤ ℤ
  isPerfPair := isPerfPair_mul
  root _ := 2
  coroot _ := 1
  injective_root _ _ _ := Subsingleton.elim _ _
  injective_coroot _ _ _ := Subsingleton.elim _ _
  pairing_coroot_root i j := by
    fin_cases i
    fin_cases j
    simp

/-- The root datum of `PGL₂`: the lattices are `ℤ` and `ℤ` with the product as pairing, the
simple root is `1` and the simple coroot is `2`. -/
def pgl2 : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatumOfType ℤ ℤ where
  pairing := LinearMap.mul ℤ ℤ
  isPerfPair := isPerfPair_mul
  root _ := 1
  coroot _ := 2
  injective_root _ _ _ := Subsingleton.elim _ _
  injective_coroot _ _ _ := Subsingleton.elim _ _
  pairing_coroot_root i j := by
    fin_cases i
    fin_cases j
    simp

/-- A perfect pairing of `ℤ` with itself is the product or its negative. -/
theorem natAbs_pairing_one_one (p : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ) [p.IsPerfPair] : (p 1 1).natAbs = 1 := by
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_left p).2 LinearMap.id
  have h := congrArg (fun f : ℤ →ₗ[ℤ] ℤ => f 1) hy
  simp only [LinearMap.id_coe, id_eq] at h
  rw [pairing_int, mul_one] at h
  exact Int.natAbs_of_isUnit (IsUnit.of_mul_eq_one y (by rw [mul_comm]; exact h))

/-- On the lattices `ℤ`, `ℤ`, the absolute values of the simple root and of the simple coroot of
a root datum of type `A₁` multiply to `2`: the datum is that of `SL₂` or of `PGL₂`, up to
signs. -/
theorem natAbs_root_mul_natAbs_coroot :
    ∀ D : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatumOfType ℤ ℤ,
      (D.root 0).natAbs * (D.coroot 0).natAbs = 2 := by
  intro D
  have := D.isPerfPair
  have h := D.pairing_coroot_root 0 0
  rw [pairing_int] at h
  have h2 := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_pairing_one_one, mul_one] at h2
  rw [mul_comm, h2]
  rfl

/-- On the lattices `ℤ`, `ℤ`, the simple root of a root datum of type `A₁` is not its simple
coroot. -/
theorem root_ne_coroot (D : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatumOfType ℤ ℤ) :
    D.root 0 ≠ D.coroot 0 := by
  intro h
  have h2 := natAbs_root_mul_natAbs_coroot D
  rw [h] at h2
  have h3 : (D.coroot 0).natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) ⟨_, h2.symm⟩
  interval_cases (D.coroot 0).natAbs <;> omega

/-- The zero lattices carry no root datum of type `A₁`. -/
theorem isEmpty_zero_lattice :
    IsEmpty ((!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatumOfType (Fin 0 → ℤ) (Fin 0 → ℤ)) :=
  ⟨fun D => by
    have h := eq_zero_of_subsingleton D 0 0
    simp at h⟩

end RankOne

/-! ### The root datum on `ℤ^I` and its dual -/

section Coordinates

variable {I : Type*} [Finite I]

/-- The root datum of type `C` on `ℤ^I` and its dual, for a matrix `C` with distinct columns:
the pairing is the evaluation, the simple coroot `αᵢ^∨` is the `i`-th coordinate, and the simple
root `αⱼ` is the column `j` of `C`. -/
def ofInjectiveCol (C : Matrix I I ℤ) (hC : Function.Injective C.col) :
    C.RootDatumOfType (I → ℤ) (Dual ℤ (I → ℤ)) where
  pairing := LinearMap.id
  isPerfPair := LinearMap.IsPerfPair.id
  root := C.col
  coroot i := LinearMap.proj i
  injective_root := hC
  injective_coroot i j h := by
    classical
    have h1 := congrArg (fun f : Dual ℤ (I → ℤ) => f (Pi.single i 1)) h
    simp only [LinearMap.proj_apply, Pi.single_eq_same] at h1
    by_contra hij
    rw [Pi.single_eq_of_ne (Ne.symm hij)] at h1
    exact one_ne_zero h1
  pairing_coroot_root _ _ := rfl

omit [Finite I] in
/-- The columns of a generalised Cartan matrix are distinct. -/
theorem injective_col_of_isGeneralizedCartan {C : Matrix I I ℤ} (hC : C.IsGeneralizedCartan) :
    Function.Injective C.col := by
  intro j j' h
  by_contra hjj
  have h1 : C j j = C j j' := congrFun h j
  have h2 := hC.nonpos j j' hjj
  rw [← h1, hC.diag] at h2
  omega

/-- Every generalised Cartan matrix on a finite index set has a root datum. -/
theorem nonempty_of_isGeneralizedCartan {C : Matrix I I ℤ} (hC : C.IsGeneralizedCartan) :
    Nonempty (C.RootDatumOfType (I → ℤ) (Dual ℤ (I → ℤ))) :=
  ⟨ofInjectiveCol C (injective_col_of_isGeneralizedCartan hC)⟩

/-- The root datum of `SL₃`: the lattice `X` is `ℤ²`, the lattice `Y` is its dual, the simple
coroots are the coordinates and the simple roots are the columns of the Cartan matrix of type
`A₂`. -/
def sl3 : (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).RootDatumOfType (Fin 2 → ℤ)
    (Dual ℤ (Fin 2 → ℤ)) :=
  ofInjectiveCol _ fun j j' h => by
    have h0 := congrFun h 0
    fin_cases j <;> fin_cases j' <;> simp_all [Matrix.col]

theorem sl3_root_zero : sl3.root 0 = ![2, -1] := by
  funext i
  fin_cases i <;> rfl

theorem sl3_pairing_coroot_zero_root_one : sl3.pairing (sl3.coroot 0) (sl3.root 1) = -1 :=
  rfl

/-- A root datum of type `B₂`, on `ℤ²` and its dual. -/
def b2 : (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).RootDatumOfType (Fin 2 → ℤ)
    (Dual ℤ (Fin 2 → ℤ)) :=
  ofInjectiveCol _ fun j j' h => by
    have h0 := congrFun h 0
    fin_cases j <;> fin_cases j' <;> simp_all [Matrix.col]

theorem b2_pairing_coroot_one_root_zero : b2.pairing (b2.coroot 1) (b2.root 0) = -1 :=
  rfl

end Coordinates

/-! ### The rational forms on the weight lattices of `SL₂` and `SL₃` -/

section Forms

/-- The rational form `⟨x, y⟩ = x y / 2` on the weight lattice `ℤ` of `SL₂`. -/
def sl2Form (x y : ℤ) : ℚ :=
  x * y / 2

/-- The form `x y / 2` pairs the simple root of `SL₂` with a weight as the simple coroot does. -/
theorem sl2Form_root (x : ℤ) : sl2Form (sl2.root 0) x = sl2.pairing (sl2.coroot 0) x := by
  simp [sl2Form, sl2]

/-- Value: for the form `x y / 2`, the simple root `α` of `SL₂` has `⟨α, α⟩ = 2`. -/
theorem sl2Form_root_root : sl2Form (sl2.root 0) (sl2.root 0) = 2 := by
  simp [sl2Form, sl2]

/-- Value: for the form `x y / 2`, the half `ρ` of the simple root of `SL₂` has
`⟨ρ, ρ⟩ = 1/2`. -/
theorem sl2Form_rho_rho (ρ : ℤ) (hρ : 2 * ρ = sl2.root 0) : sl2Form ρ ρ = 1 / 2 := by
  have h : ρ = 1 := by
    have h2 : sl2.root 0 = 2 := rfl
    omega
  subst h
  simp [sl2Form]

/-- The form `x y / 2` is the only rational bilinear form on the weight lattice of `SL₂` that
pairs the simple root with a weight as the simple coroot does. -/
theorem eq_sl2Form (b : ℤ →+ ℤ →+ ℚ) (h : ∀ x, b (sl2.root 0) x = sl2.pairing (sl2.coroot 0) x)
    (x y : ℤ) : b x y = sl2Form x y := by
  have h1 : b (sl2.root 0) y = y := by
    rw [h]
    simp [sl2]
  have h2 : b (sl2.root 0) y = 2 * b 1 y := by
    have : (sl2.root 0 : ℤ) = 1 + 1 := rfl
    rw [this, map_add, AddMonoidHom.add_apply]
    ring
  have h3 : b x y = x * b 1 y := by
    have hx : x = x • (1 : ℤ) := by simp
    conv_lhs => rw [hx]
    rw [map_zsmul, AddMonoidHom.smul_apply]
    simp
  have h4 : b 1 y = y / 2 := by linarith
  rw [h3, h4, sl2Form]
  ring

/-- The rational form `⟨x, y⟩ = xᵀ C⁻¹ y` on the weight lattice `ℤ²` of `SL₃`, where `C` is the
Cartan matrix of type `A₂`. -/
noncomputable def sl3Form (x y : Fin 2 → ℤ) : ℚ :=
  (fun i => (x i : ℚ)) ⬝ᵥ ((!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ *ᵥ fun i => (y i : ℚ))

/-- The inverse of the Cartan matrix of type `A₂` is `(1/3) [[2, 1], [1, 2]]`. -/
theorem inv_cartan_a2 :
    (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ = (1 / 3 : ℚ) • !![2, 1; 1, 2] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The form `xᵀ C⁻¹ y` in coordinates. -/
theorem sl3Form_apply (x y : Fin 2 → ℤ) :
    sl3Form x y = (2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1) / 3 := by
  rw [sl3Form, inv_cartan_a2]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- The form `xᵀ C⁻¹ y` pairs a simple root of `SL₃` with a weight as the simple coroot does. -/
theorem sl3Form_root (i : Fin 2) (x : Fin 2 → ℤ) :
    sl3Form (sl3.root i) x = sl3.pairing (sl3.coroot i) x := by
  rw [sl3Form_apply]
  fin_cases i
  · simp [sl3, ofInjectiveCol, Matrix.col]
    ring
  · simp [sl3, ofInjectiveCol, Matrix.col]
    ring

/-- Value: the form `xᵀ C⁻¹ y` on the simple roots of `SL₃` is the Cartan matrix of type
`A₂`. -/
theorem sl3Form_root_root (i j : Fin 2) :
    sl3Form (sl3.root i) (sl3.root j) = (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  rw [sl3Form_root, sl3.pairing_coroot_root]

end Forms

/-! ### The older structure -/

section Older

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] {C : Matrix I I ℤ}

/-- For a generalised Cartan matrix `C`, the root data of type `C` on `X` and `Y` are the root
data `Matrix.RootDatum C X Y`, which record in addition that `C` is a generalised Cartan matrix
and that `X` and `Y` are finitely generated and free. -/
def equivRootDatum (hC : C.IsGeneralizedCartan) : C.RootDatumOfType X Y ≃ C.RootDatum X Y where
  toFun D :=
    { isGeneralizedCartan := hC
      free_X := inferInstance
      finite_X := inferInstance
      free_Y := inferInstance
      finite_Y := inferInstance
      pairing := D.pairing
      isPerfPair := D.isPerfPair
      simpleRoot := D.root
      simpleCoroot := D.coroot
      injective_simpleRoot := D.injective_root
      injective_simpleCoroot := D.injective_coroot
      pairing_simpleCoroot_simpleRoot := D.pairing_coroot_root }
  invFun D :=
    { pairing := D.pairing
      isPerfPair := D.isPerfPair
      root := D.simpleRoot
      coroot := D.simpleCoroot
      injective_root := D.injective_simpleRoot
      injective_coroot := D.injective_simpleCoroot
      pairing_coroot_root := D.pairing_simpleCoroot_simpleRoot }
  left_inv _ := rfl
  right_inv _ := rfl

end Older

end Matrix.RootDatumOfType.Sanity
