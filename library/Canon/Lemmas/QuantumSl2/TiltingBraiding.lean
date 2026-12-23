/-
The R-matrix braiding of quantum `sl₂` commutes with the divided powers on tilting modules.
-/
import Canon.QuantumSl2.Lusztig
import Canon.QuantumSl2.FundamentalQuotient
import Canon.Lemmas.QuantumSl2.Fundamental

/-!
# The braiding of tilting modules commutes with the divided powers

The R-matrix braiding `X ⊗ Y → Y ⊗ X` of two weight modules of quantum `sl₂` commutes with `E`,
`F` and `K`.  When `X` and `Y` carry divided powers and are tilting, that is, retracts of finite
direct sums of tensor powers of the fundamental module `V` by morphisms that commute with the
divided powers, the braiding commutes with the divided powers of the tensor products as well
(`QuantumSl2.IsTilting.braidingMatrix_mul_tensorDiv`): this holds for `V ⊗ V` by inspection,
passes to the tensor powers of `V` by the two hexagon identities, and to retracts by naturality.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {s : kˣ}

namespace LusztigModule

/-- The matrix of a finite sum of morphisms of weight modules with divided powers. -/
theorem sum_val_val {q : kˣ} {X Y : LusztigModule q} {ι : Type*} (S : Finset ι)
    (f : ι → (X ⟶ Y)) : (∑ x ∈ S, f x).1.1 = ∑ x ∈ S, (f x).1.1 :=
  map_sum (⟨⟨fun g => g.1.1, rfl⟩, fun _ _ => rfl⟩ : (X ⟶ Y) →+ Matrix Y.obj.ι X.obj.ι k) f S

/-- If the braidings of `X` with `Y` and with `Z` commute with the divided powers, so does the
braiding of `X` with `Y ⊗ Z`: the first hexagon identity. -/
theorem braidingMatrix_mul_tensorDiv_tensor_right {X Y Z : LusztigModule (s ^ 2)}
    (hX : IsRestricted X.obj) (hY : IsRestricted Y.obj) (hZ : IsRestricted Z.obj)
    (hXY : ∀ r, braidingMatrix X.obj Y.obj * tensorDivE X Y r =
        tensorDivE Y X r * braidingMatrix X.obj Y.obj ∧
      braidingMatrix X.obj Y.obj * tensorDivF X Y r =
        tensorDivF Y X r * braidingMatrix X.obj Y.obj)
    (hXZ : ∀ r, braidingMatrix X.obj Z.obj * tensorDivE X Z r =
        tensorDivE Z X r * braidingMatrix X.obj Z.obj ∧
      braidingMatrix X.obj Z.obj * tensorDivF X Z r =
        tensorDivF Z X r * braidingMatrix X.obj Z.obj) (r : ℕ) :
    braidingMatrix X.obj (Y ⊗ Z).obj * tensorDivE X (Y ⊗ Z) r =
        tensorDivE (Y ⊗ Z) X r * braidingMatrix X.obj (Y ⊗ Z).obj ∧
      braidingMatrix X.obj (Y ⊗ Z).obj * tensorDivF X (Y ⊗ Z) r =
        tensorDivF (Y ⊗ Z) X r * braidingMatrix X.obj (Y ⊗ Z).obj := by
  let bY : X ⊗ Y ⟶ Y ⊗ X :=
    ⟨⟨braidingMatrix X.obj Y.obj, braidingMatrix_mem X.obj Y.obj hX hY⟩, hXY⟩
  let bZ : X ⊗ Z ⟶ Z ⊗ X :=
    ⟨⟨braidingMatrix X.obj Z.obj, braidingMatrix_mem X.obj Z.obj hX hZ⟩, hXZ⟩
  let m : X ⊗ (Y ⊗ Z) ⟶ (Y ⊗ Z) ⊗ X :=
    (α_ X Y Z).inv ≫ bY ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ bZ ≫ (α_ Y Z X).inv
  have hm : m.1.1 = braidingMatrix X.obj (Y ⊗ Z).obj := by
    have hex := braidingMatrix_hexagon_forward X.obj Y.obj Z.obj hX
    have e1 : (WeightModuleB.associator Y.obj Z.obj X.obj).inv.1 *
        (WeightModuleB.associator Y.obj Z.obj X.obj).hom.1 = 1 :=
      congrArg Subtype.val (WeightModuleB.associator Y.obj Z.obj X.obj).hom_inv_id
    have e2 : (WeightModuleB.associator X.obj Y.obj Z.obj).hom.1 *
        (WeightModuleB.associator X.obj Y.obj Z.obj).inv.1 = 1 :=
      congrArg Subtype.val (WeightModuleB.associator X.obj Y.obj Z.obj).inv_hom_id
    change ((((WeightModuleB.associator Y.obj Z.obj X.obj).inv.1 *
      ((1 : Matrix Y.obj.ι Y.obj.ι k) ⊗ₖ braidingMatrix X.obj Z.obj)) *
        (WeightModuleB.associator Y.obj X.obj Z.obj).hom.1) *
          (braidingMatrix X.obj Y.obj ⊗ₖ (1 : Matrix Z.obj.ι Z.obj.ι k))) *
            (WeightModuleB.associator X.obj Y.obj Z.obj).inv.1 = _
    calc _ = (WeightModuleB.associator Y.obj Z.obj X.obj).inv.1 *
          ((((1 : Matrix Y.obj.ι Y.obj.ι k) ⊗ₖ braidingMatrix X.obj Z.obj *
            (WeightModuleB.associator Y.obj X.obj Z.obj).hom.1) *
              braidingMatrix X.obj Y.obj ⊗ₖ (1 : Matrix Z.obj.ι Z.obj.ι k)) *
                (WeightModuleB.associator X.obj Y.obj Z.obj).inv.1) := by
          simp only [Matrix.mul_assoc]
      _ = (WeightModuleB.associator Y.obj Z.obj X.obj).inv.1 *
          (((WeightModuleB.associator Y.obj Z.obj X.obj).hom.1 *
            braidingMatrix X.obj (WeightModuleB.tensorObj Y.obj Z.obj) *
              (WeightModuleB.associator X.obj Y.obj Z.obj).hom.1) *
                (WeightModuleB.associator X.obj Y.obj Z.obj).inv.1) := by rw [hex]
      _ = braidingMatrix X.obj (WeightModuleB.tensorObj Y.obj Z.obj) := by
          rw [Matrix.mul_assoc _ _ (WeightModuleB.associator X.obj Y.obj Z.obj).inv.1, e2,
            Matrix.mul_one, ← Matrix.mul_assoc, e1, Matrix.one_mul]
  exact hm ▸ m.2 r

/-- If the braidings of `X` and of `Y` with `Z` commute with the divided powers, so does the
braiding of `X ⊗ Y` with `Z`: the second hexagon identity. -/
theorem braidingMatrix_mul_tensorDiv_tensor_left {X Y Z : LusztigModule (s ^ 2)}
    (hX : IsRestricted X.obj) (hY : IsRestricted Y.obj) (hZ : IsRestricted Z.obj)
    (hXZ : ∀ r, braidingMatrix X.obj Z.obj * tensorDivE X Z r =
        tensorDivE Z X r * braidingMatrix X.obj Z.obj ∧
      braidingMatrix X.obj Z.obj * tensorDivF X Z r =
        tensorDivF Z X r * braidingMatrix X.obj Z.obj)
    (hYZ : ∀ r, braidingMatrix Y.obj Z.obj * tensorDivE Y Z r =
        tensorDivE Z Y r * braidingMatrix Y.obj Z.obj ∧
      braidingMatrix Y.obj Z.obj * tensorDivF Y Z r =
        tensorDivF Z Y r * braidingMatrix Y.obj Z.obj) (r : ℕ) :
    braidingMatrix (X ⊗ Y).obj Z.obj * tensorDivE (X ⊗ Y) Z r =
        tensorDivE Z (X ⊗ Y) r * braidingMatrix (X ⊗ Y).obj Z.obj ∧
      braidingMatrix (X ⊗ Y).obj Z.obj * tensorDivF (X ⊗ Y) Z r =
        tensorDivF Z (X ⊗ Y) r * braidingMatrix (X ⊗ Y).obj Z.obj := by
  let bX : X ⊗ Z ⟶ Z ⊗ X :=
    ⟨⟨braidingMatrix X.obj Z.obj, braidingMatrix_mem X.obj Z.obj hX hZ⟩, hXZ⟩
  let bY : Y ⊗ Z ⟶ Z ⊗ Y :=
    ⟨⟨braidingMatrix Y.obj Z.obj, braidingMatrix_mem Y.obj Z.obj hY hZ⟩, hYZ⟩
  let m : (X ⊗ Y) ⊗ Z ⟶ Z ⊗ (X ⊗ Y) :=
    (α_ X Y Z).hom ≫ X ◁ bY ≫ (α_ X Z Y).inv ≫ bX ▷ Y ≫ (α_ Z X Y).hom
  have hm : m.1.1 = braidingMatrix (X ⊗ Y).obj Z.obj := by
    have hex := braidingMatrix_hexagon_reverse X.obj Y.obj Z.obj hZ
    have e1 : (WeightModuleB.associator Z.obj X.obj Y.obj).hom.1 *
        (WeightModuleB.associator Z.obj X.obj Y.obj).inv.1 = 1 :=
      congrArg Subtype.val (WeightModuleB.associator Z.obj X.obj Y.obj).inv_hom_id
    have e2 : (WeightModuleB.associator X.obj Y.obj Z.obj).inv.1 *
        (WeightModuleB.associator X.obj Y.obj Z.obj).hom.1 = 1 :=
      congrArg Subtype.val (WeightModuleB.associator X.obj Y.obj Z.obj).hom_inv_id
    change ((((WeightModuleB.associator Z.obj X.obj Y.obj).hom.1 *
      (braidingMatrix X.obj Z.obj ⊗ₖ (1 : Matrix Y.obj.ι Y.obj.ι k))) *
        (WeightModuleB.associator X.obj Z.obj Y.obj).inv.1) *
          ((1 : Matrix X.obj.ι X.obj.ι k) ⊗ₖ braidingMatrix Y.obj Z.obj)) *
            (WeightModuleB.associator X.obj Y.obj Z.obj).hom.1 = _
    calc _ = (WeightModuleB.associator Z.obj X.obj Y.obj).hom.1 *
          (((braidingMatrix X.obj Z.obj ⊗ₖ (1 : Matrix Y.obj.ι Y.obj.ι k) *
            (WeightModuleB.associator X.obj Z.obj Y.obj).inv.1) *
              (1 : Matrix X.obj.ι X.obj.ι k) ⊗ₖ braidingMatrix Y.obj Z.obj) *
                (WeightModuleB.associator X.obj Y.obj Z.obj).hom.1) := by
          simp only [Matrix.mul_assoc]
      _ = (WeightModuleB.associator Z.obj X.obj Y.obj).hom.1 *
          ((((WeightModuleB.associator Z.obj X.obj Y.obj).inv.1 *
            braidingMatrix (WeightModuleB.tensorObj X.obj Y.obj) Z.obj) *
              (WeightModuleB.associator X.obj Y.obj Z.obj).inv.1) *
                (WeightModuleB.associator X.obj Y.obj Z.obj).hom.1) := by rw [hex]
      _ = braidingMatrix (WeightModuleB.tensorObj X.obj Y.obj) Z.obj := by
          rw [Matrix.mul_assoc _ _ (WeightModuleB.associator X.obj Y.obj Z.obj).hom.1, e2,
            Matrix.mul_one, ← Matrix.mul_assoc, e1, Matrix.one_mul]
  exact hm ▸ m.2 r

/-- The braiding of a module with the unit module commutes with the divided powers: it is a
composite of unit constraints. -/
theorem braidingMatrix_mul_tensorDiv_unit_right (X : LusztigModule (s ^ 2))
    (hX : IsFundamentalSummand (s ^ 2) X.obj) (r : ℕ) :
    braidingMatrix X.obj (𝟙_ (LusztigModule (s ^ 2))).obj *
          tensorDivE X (𝟙_ (LusztigModule (s ^ 2))) r =
        tensorDivE (𝟙_ (LusztigModule (s ^ 2))) X r *
          braidingMatrix X.obj (𝟙_ (LusztigModule (s ^ 2))).obj ∧
      braidingMatrix X.obj (𝟙_ (LusztigModule (s ^ 2))).obj *
          tensorDivF X (𝟙_ (LusztigModule (s ^ 2))) r =
        tensorDivF (𝟙_ (LusztigModule (s ^ 2))) X r *
          braidingMatrix X.obj (𝟙_ (LusztigModule (s ^ 2))).obj := by
  let m : X ⊗ 𝟙_ (LusztigModule (s ^ 2)) ⟶ 𝟙_ (LusztigModule (s ^ 2)) ⊗ X :=
    (ρ_ X).hom ≫ (λ_ X).inv
  have h := braiding_tensorUnit_right (⟨X.obj, hX⟩ : FundamentalCat (s ^ 2))
  have hm : m.1.1 = braidingMatrix X.obj (𝟙_ (LusztigModule (s ^ 2))).obj :=
    (congrArg (fun f => f.hom.1) h).symm
  exact hm ▸ m.2 r

/-- The braiding of the unit module with a module commutes with the divided powers: it is a
composite of unit constraints. -/
theorem braidingMatrix_mul_tensorDiv_unit_left (X : LusztigModule (s ^ 2))
    (hX : IsFundamentalSummand (s ^ 2) X.obj) (r : ℕ) :
    braidingMatrix (𝟙_ (LusztigModule (s ^ 2))).obj X.obj *
          tensorDivE (𝟙_ (LusztigModule (s ^ 2))) X r =
        tensorDivE X (𝟙_ (LusztigModule (s ^ 2))) r *
          braidingMatrix (𝟙_ (LusztigModule (s ^ 2))).obj X.obj ∧
      braidingMatrix (𝟙_ (LusztigModule (s ^ 2))).obj X.obj *
          tensorDivF (𝟙_ (LusztigModule (s ^ 2))) X r =
        tensorDivF X (𝟙_ (LusztigModule (s ^ 2))) r *
          braidingMatrix (𝟙_ (LusztigModule (s ^ 2))).obj X.obj := by
  let m : 𝟙_ (LusztigModule (s ^ 2)) ⊗ X ⟶ X ⊗ 𝟙_ (LusztigModule (s ^ 2)) :=
    (λ_ X).hom ≫ (ρ_ X).inv
  have h := braiding_tensorUnit_left (⟨X.obj, hX⟩ : FundamentalCat (s ^ 2))
  have hm : m.1.1 = braidingMatrix (𝟙_ (LusztigModule (s ^ 2))).obj X.obj :=
    (congrArg (fun f => f.hom.1) h).symm
  exact hm ▸ m.2 r

end LusztigModule

section Truncated

variable {m n : Type*} [DecidableEq m] [DecidableEq n]

/-- The coproduct formula for the divided powers of `E` on a tensor product of two modules on
which the divided powers of order at least `2` vanish: only the orders `0`, `1`, `2` survive. -/
theorem sum_antidiagonal_kronecker_mul_pow [Fintype n] (c : k) (d : ℕ → Matrix m m k)
    (d' : ℕ → Matrix n n k) (K : Matrix n n k) (h0 : d 0 = 1) (h0' : d' 0 = 1)
    (h2 : ∀ r, 2 ≤ r → d r = 0) (h2' : ∀ r, 2 ≤ r → d' r = 0) (r : ℕ) :
    ∑ p ∈ Finset.antidiagonal r, c ^ (p.1 * p.2) • (d p.1 ⊗ₖ (d' p.2 * K ^ p.1)) =
      if r = 0 then 1 else if r = 1 then (1 : Matrix m m k) ⊗ₖ d' 1 + d 1 ⊗ₖ K
      else if r = 2 then c • (d 1 ⊗ₖ (d' 1 * K)) else 0 := by
  match r with
  | 0 =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [h0, h0']
  | 1 =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [h0, h0']
  | 2 =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [h0, h0', h2 2 le_rfl, h2' 2 le_rfl]
  | r + 3 =>
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' : p.1 + p.2 = r + 3 := Finset.mem_antidiagonal.mp hp
    by_cases h1 : 2 ≤ p.1
    · rw [h2 p.1 h1, Matrix.zero_kronecker, smul_zero]
    · rw [h2' p.2 (by omega), Matrix.zero_mul, Matrix.kronecker_zero, smul_zero]

/-- The coproduct formula for the divided powers of `F` on a tensor product of two modules on
which the divided powers of order at least `2` vanish: only the orders `0`, `1`, `2` survive. -/
theorem sum_antidiagonal_mul_pow_kronecker [Fintype m] (c : k) (d : ℕ → Matrix m m k)
    (d' : ℕ → Matrix n n k) (K : Matrix m m k) (h0 : d 0 = 1) (h0' : d' 0 = 1)
    (h2 : ∀ r, 2 ≤ r → d r = 0) (h2' : ∀ r, 2 ≤ r → d' r = 0) (r : ℕ) :
    ∑ p ∈ Finset.antidiagonal r, c ^ (p.1 * p.2) • ((d p.1 * K ^ p.2) ⊗ₖ d' p.2) =
      if r = 0 then 1 else if r = 1 then K ⊗ₖ d' 1 + d 1 ⊗ₖ (1 : Matrix n n k)
      else if r = 2 then c • ((d 1 * K) ⊗ₖ d' 1) else 0 := by
  match r with
  | 0 =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [h0, h0']
  | 1 =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [h0, h0']
  | 2 =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [h0, h0', h2 2 le_rfl, h2' 2 le_rfl]
  | r + 3 =>
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' : p.1 + p.2 = r + 3 := Finset.mem_antidiagonal.mp hp
    by_cases h1 : 2 ≤ p.1
    · rw [h2 p.1 h1, Matrix.zero_mul, Matrix.zero_kronecker, smul_zero]
    · rw [h2' p.2 (by omega), Matrix.kronecker_zero, smul_zero]

end Truncated

section Std

variable (s : kˣ)

/-- The braiding of the fundamental module `V` with itself commutes with `E ⊗ E K` on
`V ⊗ V`, which carries `v₁ ⊗ v₁` to `q⁻¹ v₀ ⊗ v₀` and kills the other basis vectors. -/
theorem braidingMatrix_stdModule_mul_E_kronecker :
    braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) *
        ((stdModule (s ^ 2)).E ⊗ₖ ((stdModule (s ^ 2)).E * (stdModule (s ^ 2)).K)) =
      ((stdModule (s ^ 2)).E ⊗ₖ ((stdModule (s ^ 2)).E * (stdModule (s ^ 2)).K)) *
        braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) := by
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
    braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2))
  let E2 : Matrix (Fin 2) (Fin 2) k := !![0, 1; 0, 0]
  let K2 : Matrix (Fin 2) (Fin 2) k :=
    Matrix.diagonal fun i => (((s ^ 2) ^ ((![1, -1] : Fin 2 → ℤ) i) : kˣ) : k)
  have hB : ∀ i j a b : Fin 2, B (i, j) (a, b) =
      if i = b ∧ j = a then (if i = j then (s : k) else ((s⁻¹ : kˣ) : k))
      else if i = 1 ∧ j = 0 ∧ a = 1 ∧ b = 0 then ((s⁻¹ : kˣ) : k) * lam (s ^ 2) else 0 :=
    braidingMatrix_stdModule_apply s
  have hD : ∀ i j a b : Fin 2, (E2 ⊗ₖ (E2 * K2)) (i, j) (a, b) =
      if i = 0 ∧ j = 0 ∧ a = 1 ∧ b = 1 then (((s ^ 2) ^ (-1 : ℤ) : kˣ) : k) else 0 := by
    intro i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [E2, K2, Matrix.vecMul_diagonal]
  change B * (E2 ⊗ₖ (E2 * K2)) = (E2 ⊗ₖ (E2 * K2)) * B
  ext ⟨i, j⟩ ⟨a, b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hB, hD]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [mul_comm]

/-- The braiding of the fundamental module `V` with itself commutes with `F K⁻¹ ⊗ F` on
`V ⊗ V`, which carries `v₀ ⊗ v₀` to `q⁻¹ v₁ ⊗ v₁` and kills the other basis vectors. -/
theorem braidingMatrix_stdModule_mul_F_kronecker :
    braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) *
        (((stdModule (s ^ 2)).F * (stdModule (s ^ 2)).Kinv) ⊗ₖ (stdModule (s ^ 2)).F) =
      (((stdModule (s ^ 2)).F * (stdModule (s ^ 2)).Kinv) ⊗ₖ (stdModule (s ^ 2)).F) *
        braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) := by
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
    braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2))
  let F2 : Matrix (Fin 2) (Fin 2) k := !![0, 0; 1, 0]
  let K2 : Matrix (Fin 2) (Fin 2) k :=
    Matrix.diagonal fun i => (((s ^ 2) ^ (-(![1, -1] : Fin 2 → ℤ) i) : kˣ) : k)
  have hB : ∀ i j a b : Fin 2, B (i, j) (a, b) =
      if i = b ∧ j = a then (if i = j then (s : k) else ((s⁻¹ : kˣ) : k))
      else if i = 1 ∧ j = 0 ∧ a = 1 ∧ b = 0 then ((s⁻¹ : kˣ) : k) * lam (s ^ 2) else 0 :=
    braidingMatrix_stdModule_apply s
  have hD : ∀ i j a b : Fin 2, ((F2 * K2) ⊗ₖ F2) (i, j) (a, b) =
      if i = 1 ∧ j = 1 ∧ a = 0 ∧ b = 0 then (((s ^ 2) ^ (-1 : ℤ) : kˣ) : k) else 0 := by
    intro i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [F2, K2, Matrix.vecMul_diagonal]
  change B * ((F2 * K2) ⊗ₖ F2) = ((F2 * K2) ⊗ₖ F2) * B
  ext ⟨i, j⟩ ⟨a, b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hB, hD]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [mul_comm]

/-- The braiding of the fundamental module with itself commutes with the divided powers of
`V ⊗ V`. -/
theorem braidingMatrix_mul_tensorDiv_std (r : ℕ) :
    braidingMatrix (LusztigModule.std (s ^ 2)).obj (LusztigModule.std (s ^ 2)).obj *
          LusztigModule.tensorDivE (LusztigModule.std (s ^ 2)) (LusztigModule.std (s ^ 2)) r =
        LusztigModule.tensorDivE (LusztigModule.std (s ^ 2)) (LusztigModule.std (s ^ 2)) r *
          braidingMatrix (LusztigModule.std (s ^ 2)).obj (LusztigModule.std (s ^ 2)).obj ∧
      braidingMatrix (LusztigModule.std (s ^ 2)).obj (LusztigModule.std (s ^ 2)).obj *
          LusztigModule.tensorDivF (LusztigModule.std (s ^ 2)) (LusztigModule.std (s ^ 2)) r =
        LusztigModule.tensorDivF (LusztigModule.std (s ^ 2)) (LusztigModule.std (s ^ 2)) r *
          braidingMatrix (LusztigModule.std (s ^ 2)).obj (LusztigModule.std (s ^ 2)).obj := by
  have hres : IsRestricted (stdModule (s ^ 2)) := isFundamentalSummand_stdModule.isRestricted
  have hmem := braidingMatrix_mem (stdModule (s ^ 2)) (stdModule (s ^ 2)) hres hres
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
    braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2))
  let E2 : Matrix (Fin 2) (Fin 2) k := (stdModule (s ^ 2)).E
  let F2 : Matrix (Fin 2) (Fin 2) k := (stdModule (s ^ 2)).F
  let K2 : Matrix (Fin 2) (Fin 2) k := (stdModule (s ^ 2)).K
  let K2' : Matrix (Fin 2) (Fin 2) k := (stdModule (s ^ 2)).Kinv
  let dE : ℕ → Matrix (Fin 2) (Fin 2) k := fun r => if r = 0 then 1 else if r = 1 then E2 else 0
  let dF : ℕ → Matrix (Fin 2) (Fin 2) k := fun r => if r = 0 then 1 else if r = 1 then F2 else 0
  have hdE2 : ∀ r, 2 ≤ r → dE r = 0 := fun r hr => by
    change (if r = 0 then 1 else if r = 1 then E2 else 0) = 0
    rw [if_neg (by omega), if_neg (by omega)]
  have hdF2 : ∀ r, 2 ≤ r → dF r = 0 := fun r hr => by
    change (if r = 0 then 1 else if r = 1 then F2 else 0) = 0
    rw [if_neg (by omega), if_neg (by omega)]
  have hE : ∀ r, (∑ p ∈ Finset.antidiagonal r, ((s ^ 2 : kˣ) : k) ^ (p.1 * p.2) •
      (dE p.1 ⊗ₖ (dE p.2 * K2 ^ p.1))) =
      if r = 0 then 1 else if r = 1 then (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ E2 + E2 ⊗ₖ K2
      else if r = 2 then ((s ^ 2 : kˣ) : k) • (E2 ⊗ₖ (E2 * K2)) else 0 :=
    sum_antidiagonal_kronecker_mul_pow _ dE dE K2 rfl rfl hdE2 hdE2
  have hF : ∀ r, (∑ p ∈ Finset.antidiagonal r, ((s ^ 2 : kˣ) : k) ^ (p.1 * p.2) •
      ((dF p.1 * K2' ^ p.2) ⊗ₖ dF p.2)) =
      if r = 0 then 1 else if r = 1 then K2' ⊗ₖ F2 + F2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)
      else if r = 2 then ((s ^ 2 : kˣ) : k) • ((F2 * K2') ⊗ₖ F2) else 0 :=
    sum_antidiagonal_mul_pow_kronecker _ dF dF K2' rfl rfl hdF2 hdF2
  have hBE : B * (E2 ⊗ₖ K2 + (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ E2) =
      (E2 ⊗ₖ K2 + (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ E2) * B := hmem.1
  have hBF : B * (F2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) + K2' ⊗ₖ F2) =
      (F2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) + K2' ⊗ₖ F2) * B := hmem.2.1
  have hBE2 : B * (E2 ⊗ₖ (E2 * K2)) = (E2 ⊗ₖ (E2 * K2)) * B :=
    braidingMatrix_stdModule_mul_E_kronecker s
  have hBF2 : B * ((F2 * K2') ⊗ₖ F2) = ((F2 * K2') ⊗ₖ F2) * B :=
    braidingMatrix_stdModule_mul_F_kronecker s
  constructor
  · change B * (∑ p ∈ Finset.antidiagonal r, ((s ^ 2 : kˣ) : k) ^ (p.1 * p.2) •
      (dE p.1 ⊗ₖ (dE p.2 * K2 ^ p.1))) = (∑ p ∈ Finset.antidiagonal r,
        ((s ^ 2 : kˣ) : k) ^ (p.1 * p.2) • (dE p.1 ⊗ₖ (dE p.2 * K2 ^ p.1))) * B
    rw [hE r]
    split_ifs
    · rw [Matrix.mul_one, Matrix.one_mul]
    · rw [add_comm, hBE]
    · rw [Matrix.mul_smul, Matrix.smul_mul, hBE2]
    · rw [Matrix.mul_zero, Matrix.zero_mul]
  · change B * (∑ p ∈ Finset.antidiagonal r, ((s ^ 2 : kˣ) : k) ^ (p.1 * p.2) •
      ((dF p.1 * K2' ^ p.2) ⊗ₖ dF p.2)) = (∑ p ∈ Finset.antidiagonal r,
        ((s ^ 2 : kˣ) : k) ^ (p.1 * p.2) • ((dF p.1 * K2' ^ p.2) ⊗ₖ dF p.2)) * B
    rw [hF r]
    split_ifs
    · rw [Matrix.mul_one, Matrix.one_mul]
    · rw [add_comm, hBF]
    · rw [Matrix.mul_smul, Matrix.smul_mul, hBF2]
    · rw [Matrix.mul_zero, Matrix.zero_mul]

end Std

/-- The tensor powers of the fundamental module are tilting. -/
theorem isTilting_tensorPow (q : kˣ) (a : ℕ) :
    IsTilting q (BraidRep.tensorPow (LusztigModule.std q) a) := by
  induction a with
  | zero => exact isTilting_unit
  | succ a ih => exact isTilting_std.tensor ih

/-- The braiding of the fundamental module with its tensor powers commutes with the divided
powers. -/
theorem braidingMatrix_mul_tensorDiv_std_tensorPow (s : kˣ) (b r : ℕ) :
    braidingMatrix (LusztigModule.std (s ^ 2)).obj
          (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b).obj *
          LusztigModule.tensorDivE (LusztigModule.std (s ^ 2))
            (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b) r =
        LusztigModule.tensorDivE (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b)
            (LusztigModule.std (s ^ 2)) r *
          braidingMatrix (LusztigModule.std (s ^ 2)).obj
            (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b).obj ∧
      braidingMatrix (LusztigModule.std (s ^ 2)).obj
          (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b).obj *
          LusztigModule.tensorDivF (LusztigModule.std (s ^ 2))
            (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b) r =
        LusztigModule.tensorDivF (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b)
            (LusztigModule.std (s ^ 2)) r *
          braidingMatrix (LusztigModule.std (s ^ 2)).obj
            (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b).obj := by
  induction b generalizing r with
  | zero =>
    exact LusztigModule.braidingMatrix_mul_tensorDiv_unit_right (LusztigModule.std (s ^ 2))
      isTilting_std.isFundamentalSummand r
  | succ b ih =>
    exact LusztigModule.braidingMatrix_mul_tensorDiv_tensor_right
      (X := LusztigModule.std (s ^ 2)) (Y := LusztigModule.std (s ^ 2))
      (Z := BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b)
      isTilting_std.isFundamentalSummand.isRestricted
      isTilting_std.isFundamentalSummand.isRestricted
      (isTilting_tensorPow (s ^ 2) b).isFundamentalSummand.isRestricted
      (braidingMatrix_mul_tensorDiv_std s) ih r

/-- The braiding of two tensor powers of the fundamental module commutes with the divided
powers. -/
theorem braidingMatrix_mul_tensorDiv_tensorPow (s : kˣ) (a b r : ℕ) :
    braidingMatrix (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) a).obj
          (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b).obj *
          LusztigModule.tensorDivE (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) a)
            (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b) r =
        LusztigModule.tensorDivE (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b)
            (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) a) r *
          braidingMatrix (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) a).obj
            (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b).obj ∧
      braidingMatrix (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) a).obj
          (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b).obj *
          LusztigModule.tensorDivF (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) a)
            (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b) r =
        LusztigModule.tensorDivF (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b)
            (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) a) r *
          braidingMatrix (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) a).obj
            (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b).obj := by
  have hb : IsFundamentalSummand (s ^ 2) (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b).obj :=
    (isTilting_tensorPow (s ^ 2) b).isFundamentalSummand
  induction a generalizing r with
  | zero =>
    exact LusztigModule.braidingMatrix_mul_tensorDiv_unit_left
      (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b) hb r
  | succ a ih =>
    exact LusztigModule.braidingMatrix_mul_tensorDiv_tensor_left
      (X := LusztigModule.std (s ^ 2)) (Y := BraidRep.tensorPow (LusztigModule.std (s ^ 2)) a)
      (Z := BraidRep.tensorPow (LusztigModule.std (s ^ 2)) b)
      isTilting_std.isFundamentalSummand.isRestricted
      (isTilting_tensorPow (s ^ 2) a).isFundamentalSummand.isRestricted hb.isRestricted
      (braidingMatrix_mul_tensorDiv_std_tensorPow s b) ih r

/-- **The braiding of tilting modules commutes with the divided powers.** For two tilting
modules `X`, `Y` of quantum `sl₂` at `q = s ^ 2`, the matrix of the R-matrix braiding
`X ⊗ Y → Y ⊗ X` of the underlying weight modules intertwines the divided powers `E^(r)`, `F^(r)`
of `X ⊗ Y` with those of `Y ⊗ X`. -/
theorem IsTilting.braidingMatrix_mul_tensorDiv {X Y : LusztigModule (s ^ 2)}
    (hX : IsTilting (s ^ 2) X) (hY : IsTilting (s ^ 2) Y) (r : ℕ) :
    braidingMatrix X.obj Y.obj * LusztigModule.tensorDivE X Y r =
        LusztigModule.tensorDivE Y X r * braidingMatrix X.obj Y.obj ∧
      braidingMatrix X.obj Y.obj * LusztigModule.tensorDivF X Y r =
        LusztigModule.tensorDivF Y X r * braidingMatrix X.obj Y.obj := by
  obtain ⟨J, _, a, i, p, h⟩ := hX
  obtain ⟨J', _, a', i', p', h'⟩ := hY
  have hsum : ∑ x : J × J', (i x.1 ⊗ₘ i' x.2) ≫ (p x.1 ⊗ₘ p' x.2) = 𝟙 (X ⊗ Y) := by
    rw [Fintype.sum_prod_type]
    simp only [tensorHom_comp_tensorHom, ← tensor_sum, ← sum_tensor, h, h']
    exact id_tensorHom_id X Y
  have hsum1 : ∑ x : J × J', ((p x.1).1.1 ⊗ₖ (p' x.2).1.1) * ((i x.1).1.1 ⊗ₖ (i' x.2).1.1) =
      (1 : Matrix (X.obj.ι × Y.obj.ι) (X.obj.ι × Y.obj.ι) k) := by
    have h2 := congrArg (fun f => f.1.1) hsum
    rwa [LusztigModule.sum_val_val] at h2
  have hnat : ∀ x : J × J', ((p' x.2).1.1 ⊗ₖ (p x.1).1.1) *
      braidingMatrix (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) (a x.1)).obj
        (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) (a' x.2)).obj =
      braidingMatrix X.obj Y.obj * ((p x.1).1.1 ⊗ₖ (p' x.2).1.1) := fun x =>
    braidingMatrix_natural (p x.1).1 (p' x.2).1
  have key : braidingMatrix X.obj Y.obj = ∑ x : J × J', ((p' x.2).1.1 ⊗ₖ (p x.1).1.1) *
      (braidingMatrix (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) (a x.1)).obj
        (BraidRep.tensorPow (LusztigModule.std (s ^ 2)) (a' x.2)).obj *
          ((i x.1).1.1 ⊗ₖ (i' x.2).1.1)) := by
    calc braidingMatrix X.obj Y.obj = braidingMatrix X.obj Y.obj *
          ∑ x : J × J', ((p x.1).1.1 ⊗ₖ (p' x.2).1.1) * ((i x.1).1.1 ⊗ₖ (i' x.2).1.1) := by
          rw [hsum1, Matrix.mul_one]
      _ = _ := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Matrix.mul_assoc, ← hnat, Matrix.mul_assoc]
  rw [key]
  constructor
  · rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, LusztigModule.kronecker_mul_tensorDivE,
      ← Matrix.mul_assoc _ _ ((i x.1).1.1 ⊗ₖ (i' x.2).1.1),
      (braidingMatrix_mul_tensorDiv_tensorPow s (a x.1) (a' x.2) r).1, Matrix.mul_assoc,
      ← Matrix.mul_assoc, LusztigModule.kronecker_mul_tensorDivE, Matrix.mul_assoc]
  · rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, LusztigModule.kronecker_mul_tensorDivF,
      ← Matrix.mul_assoc _ _ ((i x.1).1.1 ⊗ₖ (i' x.2).1.1),
      (braidingMatrix_mul_tensorDiv_tensorPow s (a x.1) (a' x.2) r).2, Matrix.mul_assoc,
      ← Matrix.mul_assoc, LusztigModule.kronecker_mul_tensorDivF, Matrix.mul_assoc]

/-- The braiding of tilting modules commutes with the divided powers of `E`. -/
theorem IsTilting.braidingMatrix_mul_tensorDivE {X Y : LusztigModule (s ^ 2)}
    (hX : IsTilting (s ^ 2) X) (hY : IsTilting (s ^ 2) Y) (r : ℕ) :
    braidingMatrix X.obj Y.obj * LusztigModule.tensorDivE X Y r =
      LusztigModule.tensorDivE Y X r * braidingMatrix X.obj Y.obj :=
  (hX.braidingMatrix_mul_tensorDiv hY r).1

/-- The braiding of tilting modules commutes with the divided powers of `F`. -/
theorem IsTilting.braidingMatrix_mul_tensorDivF {X Y : LusztigModule (s ^ 2)}
    (hX : IsTilting (s ^ 2) X) (hY : IsTilting (s ^ 2) Y) (r : ℕ) :
    braidingMatrix X.obj Y.obj * LusztigModule.tensorDivF X Y r =
      LusztigModule.tensorDivF Y X r * braidingMatrix X.obj Y.obj :=
  (hX.braidingMatrix_mul_tensorDiv hY r).2

end QuantumSl2
