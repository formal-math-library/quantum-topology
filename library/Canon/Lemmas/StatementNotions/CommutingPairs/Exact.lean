import Canon.Lemmas.StatementNotions.CommutingPairs.LieForms

/-!
# Invariant functions on pairs are exact up to their restriction to a Borel subalgebra

Let `a`, `b` be invariant elements of a Lie algebra with coefficients in `Q`, and let `ρ`, `σ` be
commuting representations. An invariant linear form of a product of powers of `ρ a` and `σ b` is
exact, if it vanishes on the subalgebra `B`.

## Main results

* `StatementNotions.CommutingPairs.IsDifferential.exists_eq`
-/

open TensorProduct

noncomputable section

namespace StatementNotions.CommutingPairs

open TriangularBasis

/-- In an algebra with an odd derivation, even closed elements can be replaced in products by others
whose difference is exact. -/
theorem exists_sub_eq {A : Type*} [Ring A] {ε : A →+* A} {D : A →+ A}
    (hD : ∀ u v, D (u * v) = D u * v + ε u * D v) {x x' y y' p q : A} (hx : D x = 0)
    (hx' : D x' = 0) (hy : D y = 0) (hy' : D y' = 0) (ex : ε x = x) (ex' : ε x' = x')
    (ey : ε y = y) (ey' : ε y' = y') (hp : x - x' = D p) (hq : y - y' = D q) (k l : ℕ) :
    ∃ u, x ^ k * y ^ l - x' ^ k * y' ^ l = D u := by
  let N : Submonoid (A × A) :=
    { carrier := {z | D z.1 = 0 ∧ D z.2 = 0 ∧ ε z.1 = z.1 ∧ ε z.2 = z.2 ∧ ∃ u, z.1 - z.2 = D u}
      one_mem' := by
        have h : D 1 = 0 := by simpa using hD 1 1
        exact ⟨h, h, map_one ε, map_one ε, 0, by simp⟩
      mul_mem' := by
        rintro z w ⟨h₁, h₂, h₃, h₄, u, hu⟩ ⟨h₁', h₂', h₃', h₄', v, hv⟩
        refine ⟨?_, ?_, ?_, ?_, u * w.1 + z.2 * v, ?_⟩
        · simp [hD, h₁, h₁']
        · simp [hD, h₂, h₂']
        · simp [h₃, h₃']
        · simp [h₄, h₄']
        · simp [hD, h₂, h₁', h₄, ← hu, ← hv, sub_mul, mul_sub] }
  exact (N.mul_mem (N.pow_mem (x := (x, x')) ⟨hx, hx', ex, ex', p, hp⟩ k)
    (N.pow_mem (x := (y, y')) ⟨hy, hy', ey, ey', q, hq⟩ l)).2.2.2.2

variable {K L Q : Type*} [Field K] [LieRing L] [LieAlgebra K L] [CommRing Q] [Algebra K Q] {n : ℕ}
  {U : Type*} [Ring U] [Algebra K U]

section Power

variable {A : Type*} [Ring A] [Algebra K A]

theorem map₂_mul (X Y : A ⊗[K] U) :
    TensorProduct.map₂ (LinearMap.mul K A) (LinearMap.mul K U) X Y = X * Y :=
  LinearMap.congr_fun₂ (g := LinearMap.mul K (A ⊗[K] U)) (by ext; simp) X Y

theorem coordinate_tmul_mul (φ : Module.Dual K U) (u : A) (m : U) (R : A ⊗[K] U) :
    coordinate φ (u ⊗ₜ m * R) = u * coordinate (φ ∘ₗ LinearMap.mulLeft K m) R := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | add R R' h h' => simp only [mul_add, map_add, h, h']
  | tmul v m' => simp

/-- A linear form kills the products with a power of an element of `B` with coefficients, if it does
so for products of elements of `B`. -/
theorem coordinate_pow_mul_eq_zero (T : TriangularBasis K L n) {X : A ⊗[K] L}
    (hX : ∀ i, coordinate (T.ξ i) X = 0) (ρ : L →ₗ[K] U) (R : A ⊗[K] U) {k : ℕ}
    {φ : Module.Dual K U} (h : ∀ x : Fin k → L, (∀ i j, T.ξ i (x j) = 0) →
      coordinate (φ ∘ₗ LinearMap.mulLeft K (List.ofFn (ρ ∘ x)).prod) R = 0) :
    coordinate φ (ρ.lTensor A X ^ k * R) = 0 := by
  induction k generalizing φ with
  | zero => simpa using h Fin.elim0 fun _ j ↦ j.elim0
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    refine T.map_eq_zero hX (coordinate φ ∘ₗ LinearMap.mulRight K (ρ.lTensor A X ^ k * R) ∘ₗ
      ρ.lTensor A) fun u x hx ↦ ?_
    refine (coordinate_tmul_mul φ u (ρ x) _).trans ?_
    rw [ih fun z hz ↦ ?_, mul_zero]
    have h' := h (Fin.cons x z) fun i j ↦ by
      induction j using Fin.cases with
      | zero => exact hx i
      | succ j => exact hz i j
    rwa [List.ofFn_succ, List.prod_cons, LinearMap.mulLeft_mul] at h'

end Power

variable {T : TriangularBasis K L n} {d : Fin n → Derivation K Q Q} {a b : Q ⊗[K] L}
  {D : Forms K Q n →ₗ[K] Forms K Q n}

/-- Powers of invariant elements are exact up to their restriction to `B`. -/
theorem IsDifferential.exists_eq [CharZero K] (hD : IsDifferential T d a b D)
    (ha : ∀ i, (d i : Q →ₗ[K] Q).rTensor L a + (LieAlgebra.ad K L (T.f i)).lTensor Q a = 0)
    (hb : ∀ i, (d i : Q →ₗ[K] Q).rTensor L b + (LieAlgebra.ad K L (T.f i)).lTensor Q b = 0)
    {ρ σ : L →ₗ[K] U} (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hσ : ∀ x y, σ ⁅x, y⁆ = σ x * σ y - σ y * σ x) (hρσ : ∀ x y, ρ x * σ y = σ y * ρ x)
    {φ : U →ₗ[K] K}
    (hφ : ∀ i u, φ ((ρ (T.f i) + σ (T.f i)) * u) = φ (u * (ρ (T.f i) + σ (T.f i))))
    {k l : ℕ} (h0 : ∀ x : Fin k → L, ∀ y : Fin l → L, (∀ i j, T.ξ i (x j) = 0) →
      (∀ i j, T.ξ i (y j) = 0) → φ ((List.ofFn (ρ ∘ x)).prod * (List.ofFn (σ ∘ y)).prod) = 0) :
    ∃ u, D u = 1 ⊗ₜ TensorProduct.rid K Q
      (φ.lTensor Q (ρ.lTensor Q a ^ k * σ.lTensor Q b ^ l)) := by
  let w (g : Fin n) : U := ρ (T.f g) + σ (T.f g)
  let θ (g : Fin n) : Module.End K U := LinearMap.mulLeft K (w g) - LinearMap.mulRight K (w g)
  let E := CommutingPairs.twist D (oddVar K Q 0) θ
  let ε := Algebra.TensorProduct.map (parity K Q n) (AlgHom.id K U)
  have hE (X Y : Forms K Q n ⊗[K] U) : E (X * Y) = E X * Y + ε X * E Y := by
    simp only [← map₂_mul]
    exact twist_map₂ (θ := θ) (θ' := θ) (θ'' := θ) hD.map_mul (oddVar_mul 0)
      (fun g x y ↦ by simp [θ, mul_sub, mul_assoc]) X Y
  have eρ (X : Forms K Q n ⊗[K] L) : E (ρ.lTensor _ X) = ρ.lTensor _ (T.twist D X) :=
    (lTensor_twist D _ (fun g x ↦ by
      simp [θ, w, hρ, hρσ, add_mul, mul_add]) X).symm
  have eσ (X : Forms K Q n ⊗[K] L) : E (σ.lTensor _ X) = σ.lTensor _ (T.twist D X) :=
    (lTensor_twist D _ (fun g x ↦ by
      simp [θ, w, hσ, hρσ, add_mul, mul_add]) X).symm
  have eφ (X : Forms K Q n ⊗[K] U) : coordinate φ (E X) = D (coordinate φ X) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y h h' => simp only [_root_.map_add, h, h']
    | tmul u m => simp [E, θ, w, hφ]
  let c : Q →ₐ[K] Forms K Q n := Algebra.TensorProduct.includeRight
  let C := Algebra.TensorProduct.map c (AlgHom.id K U)
  have hC (τ : L →ₗ[K] U) (x : Q ⊗[K] L) :
      C (τ.lTensor Q x) = τ.lTensor _ ((coeff K Q n).rTensor L x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y h h' => simp only [_root_.map_add, h, h']
    | tmul q x => simp [C, c]
  have hε (τ : L →ₗ[K] U) (X : Forms K Q n ⊗[K] L) :
      ε (τ.lTensor _ X) = τ.lTensor _ ((parity K Q n).toLinearMap.rTensor L X) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y h h' => simp only [_root_.map_add, h, h']
    | tmul u x => simp [ε]
  obtain ⟨u, hu⟩ := exists_sub_eq (ε := ε.toRingHom) (D := E.toAddMonoidHom) hE
    (x := C (ρ.lTensor Q a)) (x' := ρ.lTensor _ (T.borelPart D 2 a)) (y := C (σ.lTensor Q b))
    (y' := σ.lTensor _ (T.borelPart D 1 b)) (p := ρ.lTensor _ (T.koszul Q 2))
    (q := σ.lTensor _ (T.koszul Q 1))
    ((congrArg E (hC _ _)).trans ((eρ _).trans (by rw [twist_coeff hD ha, _root_.map_zero])))
    ((eρ _).trans (by rw [twist_borelPart hD.map_two hD ha, _root_.map_zero]))
    ((congrArg E (hC _ _)).trans ((eσ _).trans (by rw [twist_coeff hD hb, _root_.map_zero])))
    ((eσ _).trans (by rw [twist_borelPart hD.map_one hD hb, _root_.map_zero]))
    ((congrArg ε (hC _ _)).trans ((hε _ _).trans (by rw [parity_coeff, hC])))
    ((hε _ _).trans (by rw [parity_borelPart hD.map_two]))
    ((congrArg ε (hC _ _)).trans ((hε _ _).trans (by rw [parity_coeff, hC])))
    ((hε _ _).trans (by rw [parity_borelPart hD.map_one]))
    (by
      refine Eq.trans ?_ (eρ _).symm
      rw [hC, ← map_sub, borelPart, sub_sub_cancel])
    (by
      refine Eq.trans ?_ (eσ _).symm
      rw [hC, ← map_sub, borelPart, sub_sub_cancel]) k l
  have h₁ : coordinate φ (ρ.lTensor _ (T.borelPart D 2 a) ^ k *
      σ.lTensor _ (T.borelPart D 1 b) ^ l) = 0 := by
    refine coordinate_pow_mul_eq_zero T (coordinate_borelPart hD.map_two) ρ _ fun x hx ↦ ?_
    rw [← mul_one (σ.lTensor _ (T.borelPart D 1 b) ^ l)]
    refine coordinate_pow_mul_eq_zero T (coordinate_borelPart hD.map_one) σ _ fun y hy ↦ ?_
    simp [Algebra.TensorProduct.one_def, h0 x y hx hy]
  refine ⟨coordinate φ u, ((eφ u).symm.trans (congrArg (coordinate φ) hu.symm)).trans ?_⟩
  rw [map_sub, h₁, sub_zero, ← map_pow C, ← map_pow C, ← _root_.map_mul C]
  exact coordinate_coeff φ _

end StatementNotions.CommutingPairs
