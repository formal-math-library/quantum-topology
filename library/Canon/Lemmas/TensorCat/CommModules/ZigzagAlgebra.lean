/-
The algebras of the zigzag equations for the self-duality of the modules over a commutative
algebra.
-/
import Canon.Lemmas.TensorCat.CommModules.Relative

/-!
# The algebras of the zigzag equations

Let `R` be a commutative algebra over a commutative ring `k`. The category of `R`-modules is
its own dual among the module categories of commutative algebras: the evaluation and the
coevaluation are the `R`-modules again, `R` being an algebra over `R ⊗ R` through the
multiplication. This file holds the commutative algebra of the two zigzag equations.

* `DiagAlg k R`: the ring `R` as an algebra over `R ⊗ R` through `a ⊗ b ↦ a * b`;
* `IdCoevAlg k R`: the ring `R ⊗ R` as an algebra over `R` through the first factor and over
  `R ⊗ (R ⊗ R)` through `a ⊗ (b ⊗ c) ↦ a ⊗ b * c` (`mulRightPair`);
* `EvIdAlg k R`: the ring `R ⊗ R` as an algebra over `R` through the second factor and over
  `R ⊗ (R ⊗ R)` through `a ⊗ (b ⊗ c) ↦ a * b ⊗ c` (`mulLeftPair`);
* `zigzagEquiv k R : IdCoevAlg k R ⊗[R ⊗ (R ⊗ R)] EvIdAlg k R ≃ₐ[k] R` and
  `zigzagEquiv' k R : EvIdAlg k R ⊗[R ⊗ (R ⊗ R)] IdCoevAlg k R ≃ₐ[k] R`, both given by the
  multiplication of all four factors, with the inverse `r ↦ (r ⊗ 1) ⊗ (1 ⊗ 1)`.
-/

open TensorProduct

universe w

namespace TensorCat.CommModules

section Maps

variable (k : Type w) [CommRing k] (R : Type w) [CommRing R] [Algebra k R]

/-- The homomorphism `R ⊗ (R ⊗ R) → R ⊗ R`, `a ⊗ (b ⊗ c) ↦ a ⊗ b * c`. -/
noncomputable def mulRightPair : R ⊗[k] (R ⊗[k] R) →ₐ[k] R ⊗[k] R :=
  Algebra.TensorProduct.map (AlgHom.id k R) (Algebra.TensorProduct.lmul' k)

/-- The homomorphism `R ⊗ (R ⊗ R) → R ⊗ R`, `a ⊗ (b ⊗ c) ↦ a * b ⊗ c`. -/
noncomputable def mulLeftPair : R ⊗[k] (R ⊗[k] R) →ₐ[k] R ⊗[k] R :=
  (Algebra.TensorProduct.map (Algebra.TensorProduct.lmul' k) (AlgHom.id k R)).comp
    (Algebra.TensorProduct.assoc k k k R R R).symm.toAlgHom

variable {R}

/-- The homomorphism `mulRightPair` sends `a ⊗ (b ⊗ c)` to `a ⊗ b * c`. -/
@[simp]
theorem mulRightPair_tmul (a b c : R) :
    mulRightPair k R (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = a ⊗ₜ[k] (b * c) :=
  rfl

/-- The homomorphism `mulLeftPair` sends `a ⊗ (b ⊗ c)` to `a * b ⊗ c`. -/
@[simp]
theorem mulLeftPair_tmul (a b c : R) :
    mulLeftPair k R (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (a * b) ⊗ₜ[k] c :=
  rfl

/-- Multiplying all three factors of `R ⊗ (R ⊗ R)` may be done through either pair. -/
theorem lmul'_mulRightPair (w : R ⊗[k] (R ⊗[k] R)) :
    Algebra.TensorProduct.lmul' k (mulRightPair k R w) =
      Algebra.TensorProduct.lmul' k (mulLeftPair k R w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | tmul b c =>
      rw [mulRightPair_tmul, mulLeftPair_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, mul_assoc]
    | add x y hx hy => rw [tmul_add, map_add, map_add, map_add, map_add, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Maps

section Synonyms

variable (k : Type w) [CommRing k] (R : Type w) [CommRing R] [Algebra k R]

/-- The ring `R`, as an algebra over `R ⊗ R` through the multiplication `a ⊗ b ↦ a * b`. -/
@[nolint unusedArguments]
def DiagAlg (k : Type w) [CommRing k] (R : Type w) [CommRing R] [Algebra k R] : Type w :=
  R

/-- The synonym `DiagAlg k R` carries the commutative ring structure of `R`. -/
noncomputable instance : CommRing (DiagAlg k R) :=
  inferInstanceAs (CommRing R)

/-- The synonym `DiagAlg k R` carries the `k`-algebra structure of `R`. -/
noncomputable instance : Algebra k (DiagAlg k R) :=
  inferInstanceAs (Algebra k R)

/-- The ring `R` as an algebra over `R ⊗ R` through the multiplication `a ⊗ b ↦ a * b`. -/
noncomputable instance : Algebra (R ⊗[k] R) (DiagAlg k R) :=
  (Algebra.TensorProduct.lmul' k : R ⊗[k] R →ₐ[k] R).toRingHom.toAlgebra

/-- The actions of `k` and of `R ⊗ R` on `DiagAlg k R` form a scalar tower. -/
instance : IsScalarTower k (R ⊗[k] R) (DiagAlg k R) :=
  IsScalarTower.of_algebraMap_eq fun c =>
    ((Algebra.TensorProduct.lmul' k : R ⊗[k] R →ₐ[k] R).commutes c).symm

/-- If `R` is finite as a module over `k`, then so is `DiagAlg k R`. -/
instance [Module.Finite k R] : Module.Finite k (DiagAlg k R) :=
  inferInstanceAs (Module.Finite k R)

/-- The structure map of `DiagAlg k R` over `R ⊗ R` is the multiplication. -/
theorem algebraMap_diagAlg_tmul (a b : R) :
    algebraMap (R ⊗[k] R) (DiagAlg k R) (a ⊗ₜ[k] b) = (a * b : R) :=
  rfl

/-- The ring `R ⊗ R`, as an algebra over `R` through the first factor and over
`R ⊗ (R ⊗ R)` through `a ⊗ (b ⊗ c) ↦ a ⊗ b * c`. -/
def IdCoevAlg (k : Type w) [CommRing k] (R : Type w) [CommRing R] [Algebra k R] : Type w :=
  R ⊗[k] R

/-- The synonym `IdCoevAlg k R` carries the commutative ring structure of `R ⊗ R`. -/
noncomputable instance : CommRing (IdCoevAlg k R) :=
  inferInstanceAs (CommRing (R ⊗[k] R))

/-- The synonym `IdCoevAlg k R` carries the `k`-algebra structure of `R ⊗ R`. -/
noncomputable instance : Algebra k (IdCoevAlg k R) :=
  inferInstanceAs (Algebra k (R ⊗[k] R))

/-- The ring `R ⊗ R` as an algebra over `R` through the first factor. -/
noncomputable instance : Algebra R (IdCoevAlg k R) :=
  inferInstanceAs (Algebra R (R ⊗[k] R))

/-- The actions of `k` and of `R` on `IdCoevAlg k R` form a scalar tower. -/
instance : IsScalarTower k R (IdCoevAlg k R) :=
  inferInstanceAs (IsScalarTower k R (R ⊗[k] R))

/-- The ring `R ⊗ R` as an algebra over `R ⊗ (R ⊗ R)` through `a ⊗ (b ⊗ c) ↦ a ⊗ b * c`. -/
noncomputable instance : Algebra (R ⊗[k] (R ⊗[k] R)) (IdCoevAlg k R) :=
  (mulRightPair k R).toRingHom.toAlgebra

/-- The actions of `k` and of `R ⊗ (R ⊗ R)` on `IdCoevAlg k R` form a scalar tower. -/
instance : IsScalarTower k (R ⊗[k] (R ⊗[k] R)) (IdCoevAlg k R) :=
  ⟨fun c w x => by
    obtain ⟨y, rfl⟩ : ∃ y : R ⊗[k] R, y = x := ⟨x, rfl⟩
    change mulRightPair k R (c • w) * y = c • (mulRightPair k R w * y)
    rw [map_smul, smul_mul_assoc]⟩

/-- If `R` is finite as a module over `k`, then so is `IdCoevAlg k R`. -/
instance [Module.Finite k R] : Module.Finite k (IdCoevAlg k R) :=
  inferInstanceAs (Module.Finite k (R ⊗[k] R))

/-- The structure map of `IdCoevAlg k R` over `R` is the inclusion of the first factor. -/
theorem algebraMap_idCoevAlg (r : R) :
    algebraMap R (IdCoevAlg k R) r = (r ⊗ₜ[k] (1 : R) : R ⊗[k] R) :=
  rfl

/-- The structure map of `IdCoevAlg k R` over `R ⊗ (R ⊗ R)` multiplies the last two
factors. -/
theorem algebraMap_idCoevAlg_tmul (a b c : R) :
    algebraMap (R ⊗[k] (R ⊗[k] R)) (IdCoevAlg k R) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      (a ⊗ₜ[k] (b * c) : R ⊗[k] R) :=
  rfl

/-- The ring `R ⊗ R`, as an algebra over `R` through the second factor and over
`R ⊗ (R ⊗ R)` through `a ⊗ (b ⊗ c) ↦ a * b ⊗ c`. -/
def EvIdAlg (k : Type w) [CommRing k] (R : Type w) [CommRing R] [Algebra k R] : Type w :=
  R ⊗[k] R

/-- The synonym `EvIdAlg k R` carries the commutative ring structure of `R ⊗ R`. -/
noncomputable instance : CommRing (EvIdAlg k R) :=
  inferInstanceAs (CommRing (R ⊗[k] R))

/-- The synonym `EvIdAlg k R` carries the `k`-algebra structure of `R ⊗ R`. -/
noncomputable instance : Algebra k (EvIdAlg k R) :=
  inferInstanceAs (Algebra k (R ⊗[k] R))

/-- The ring `R ⊗ R` as an algebra over `R` through the second factor. -/
noncomputable instance : Algebra R (EvIdAlg k R) :=
  (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).toRingHom.toAlgebra

/-- The actions of `k` and of `R` on `EvIdAlg k R` form a scalar tower. -/
instance : IsScalarTower k R (EvIdAlg k R) :=
  IsScalarTower.of_algebraMap_eq fun c =>
    ((Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).commutes c).symm

/-- The ring `R ⊗ R` as an algebra over `R ⊗ (R ⊗ R)` through `a ⊗ (b ⊗ c) ↦ a * b ⊗ c`. -/
noncomputable instance : Algebra (R ⊗[k] (R ⊗[k] R)) (EvIdAlg k R) :=
  (mulLeftPair k R).toRingHom.toAlgebra

/-- The actions of `k` and of `R ⊗ (R ⊗ R)` on `EvIdAlg k R` form a scalar tower. -/
instance : IsScalarTower k (R ⊗[k] (R ⊗[k] R)) (EvIdAlg k R) :=
  ⟨fun c w x => by
    obtain ⟨y, rfl⟩ : ∃ y : R ⊗[k] R, y = x := ⟨x, rfl⟩
    change mulLeftPair k R (c • w) * y = c • (mulLeftPair k R w * y)
    rw [map_smul, smul_mul_assoc]⟩

/-- If `R` is finite as a module over `k`, then so is `EvIdAlg k R`. -/
instance [Module.Finite k R] : Module.Finite k (EvIdAlg k R) :=
  inferInstanceAs (Module.Finite k (R ⊗[k] R))

/-- The structure map of `EvIdAlg k R` over `R` is the inclusion of the second factor. -/
theorem algebraMap_evIdAlg (r : R) :
    algebraMap R (EvIdAlg k R) r = ((1 : R) ⊗ₜ[k] r : R ⊗[k] R) :=
  rfl

/-- The structure map of `EvIdAlg k R` over `R ⊗ (R ⊗ R)` multiplies the first two
factors. -/
theorem algebraMap_evIdAlg_tmul (a b c : R) :
    algebraMap (R ⊗[k] (R ⊗[k] R)) (EvIdAlg k R) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      ((a * b) ⊗ₜ[k] c : R ⊗[k] R) :=
  rfl

variable {R}

/-- The pure tensor `a ⊗ b` as an element of `IdCoevAlg k R`. -/
def IdCoevAlg.tmul (a b : R) : IdCoevAlg k R :=
  a ⊗ₜ[k] b

/-- The pure tensor `a ⊗ b` as an element of `EvIdAlg k R`. -/
def EvIdAlg.tmul (a b : R) : EvIdAlg k R :=
  a ⊗ₜ[k] b

variable {k}

/-- Induction on the elements of `IdCoevAlg k R`. -/
theorem IdCoevAlg.induction {P : IdCoevAlg k R → Prop} (x : IdCoevAlg k R) (zero : P 0)
    (tmul : ∀ a b : R, P (IdCoevAlg.tmul k a b)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  TensorProduct.induction_on (motive := P) x zero tmul add

/-- Induction on the elements of `EvIdAlg k R`. -/
theorem EvIdAlg.induction {P : EvIdAlg k R → Prop} (x : EvIdAlg k R) (zero : P 0)
    (tmul : ∀ a b : R, P (EvIdAlg.tmul k a b)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  TensorProduct.induction_on (motive := P) x zero tmul add

variable (k)

/-- Pure tensors of `IdCoevAlg k R` are multiplied factor by factor. -/
theorem IdCoevAlg.tmul_mul_tmul (a b a' b' : R) :
    IdCoevAlg.tmul k a b * IdCoevAlg.tmul k a' b' = IdCoevAlg.tmul k (a * a') (b * b') :=
  Algebra.TensorProduct.tmul_mul_tmul a a' b b'

/-- Pure tensors of `EvIdAlg k R` are multiplied factor by factor. -/
theorem EvIdAlg.tmul_mul_tmul (a b a' b' : R) :
    EvIdAlg.tmul k a b * EvIdAlg.tmul k a' b' = EvIdAlg.tmul k (a * a') (b * b') :=
  Algebra.TensorProduct.tmul_mul_tmul a a' b b'

/-- The unit of `IdCoevAlg k R` is the pure tensor `1 ⊗ 1`. -/
theorem IdCoevAlg.one_def : (1 : IdCoevAlg k R) = IdCoevAlg.tmul k 1 1 :=
  rfl

/-- The pure tensor `0 ⊗ b` of `IdCoevAlg k R` is zero. -/
theorem IdCoevAlg.zero_tmul (b : R) : IdCoevAlg.tmul k (0 : R) b = 0 :=
  TensorProduct.zero_tmul _ _

/-- The pure tensors of `IdCoevAlg k R` are additive in the first factor. -/
theorem IdCoevAlg.add_tmul (a a' b : R) :
    IdCoevAlg.tmul k (a + a') b = IdCoevAlg.tmul k a b + IdCoevAlg.tmul k a' b :=
  TensorProduct.add_tmul _ _ _

/-- The unit of `EvIdAlg k R` is the pure tensor `1 ⊗ 1`. -/
theorem EvIdAlg.one_def : (1 : EvIdAlg k R) = EvIdAlg.tmul k 1 1 :=
  rfl

/-- The structure map of `IdCoevAlg k R` over `R` is the inclusion of the first factor. -/
theorem IdCoevAlg.algebraMap_apply (r : R) :
    algebraMap R (IdCoevAlg k R) r = IdCoevAlg.tmul k r 1 :=
  rfl

/-- The structure map of `EvIdAlg k R` over `R` is the inclusion of the second factor. -/
theorem EvIdAlg.algebraMap_apply (r : R) :
    algebraMap R (EvIdAlg k R) r = EvIdAlg.tmul k 1 r :=
  rfl

/-- The structure map of `IdCoevAlg k R` over `R ⊗ (R ⊗ R)` multiplies the last two
factors. -/
theorem IdCoevAlg.algebraMap_tmul (a b c : R) :
    algebraMap (R ⊗[k] (R ⊗[k] R)) (IdCoevAlg k R) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      IdCoevAlg.tmul k a (b * c) :=
  rfl

/-- The structure map of `EvIdAlg k R` over `R ⊗ (R ⊗ R)` multiplies the first two
factors. -/
theorem EvIdAlg.algebraMap_tmul (a b c : R) :
    algebraMap (R ⊗[k] (R ⊗[k] R)) (EvIdAlg k R) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      EvIdAlg.tmul k (a * b) c :=
  rfl

end Synonyms

section Zigzag

variable (k : Type w) [CommRing k] (R : Type w) [CommRing R] [Algebra k R]

/-- The multiplication `IdCoevAlg k R → R`, `a ⊗ b ↦ a * b`. -/
noncomputable def IdCoevAlg.mul : IdCoevAlg k R →ₐ[k] R :=
  Algebra.TensorProduct.lmul' k

/-- The multiplication `EvIdAlg k R → R`, `a ⊗ b ↦ a * b`. -/
noncomputable def EvIdAlg.mul : EvIdAlg k R →ₐ[k] R :=
  Algebra.TensorProduct.lmul' k

variable {R}

/-- The multiplication `IdCoevAlg.mul` sends the pure tensor `a ⊗ b` to `a * b`. -/
@[simp]
theorem IdCoevAlg.mul_tmul (a b : R) : IdCoevAlg.mul k R (IdCoevAlg.tmul k a b) = a * b :=
  rfl

/-- The multiplication `EvIdAlg.mul` sends the pure tensor `a ⊗ b` to `a * b`. -/
@[simp]
theorem EvIdAlg.mul_tmul (a b : R) : EvIdAlg.mul k R (EvIdAlg.tmul k a b) = a * b :=
  rfl

/-- The two multiplications agree on the scalars of `R ⊗ (R ⊗ R)`. -/
theorem IdCoevAlg.mul_algebraMap (w : R ⊗[k] (R ⊗[k] R)) :
    IdCoevAlg.mul k R (algebraMap (R ⊗[k] (R ⊗[k] R)) (IdCoevAlg k R) w) =
      EvIdAlg.mul k R (algebraMap (R ⊗[k] (R ⊗[k] R)) (EvIdAlg k R) w) :=
  lmul'_mulRightPair k w

variable (R)

/-- The homomorphism `(R ⊗ R) ⊗[R ⊗ (R ⊗ R)] (R ⊗ R) → R` that multiplies the four factors. -/
noncomputable def zigzagHom : IdCoevAlg k R ⊗[R ⊗[k] (R ⊗[k] R)] EvIdAlg k R →ₐ[k] R :=
  liftOfBalanced (IdCoevAlg.mul k R) (EvIdAlg.mul k R) (fun _ _ => Commute.all _ _)
    (IdCoevAlg.mul_algebraMap k)

/-- The homomorphism `R → (R ⊗ R) ⊗[R ⊗ (R ⊗ R)] (R ⊗ R)`, `r ↦ (r ⊗ 1) ⊗ (1 ⊗ 1)`. -/
noncomputable def zigzagInv : R →ₐ[k] IdCoevAlg k R ⊗[R ⊗[k] (R ⊗[k] R)] EvIdAlg k R :=
  (Algebra.TensorProduct.includeLeft :
      IdCoevAlg k R →ₐ[k] IdCoevAlg k R ⊗[R ⊗[k] (R ⊗[k] R)] EvIdAlg k R).comp
    (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R)

variable {R}

/-- The homomorphism `zigzagHom` sends a pure tensor `x ⊗ y` to the product of the images of `x` and
of `y` under the two multiplications. -/
theorem zigzagHom_tmul (x : IdCoevAlg k R) (y : EvIdAlg k R) :
    zigzagHom k R (x ⊗ₜ[R ⊗[k] (R ⊗[k] R)] y) = IdCoevAlg.mul k R x * EvIdAlg.mul k R y :=
  rfl

/-- The homomorphism `zigzagInv` sends `r` to `(r ⊗ 1) ⊗ 1`. -/
theorem zigzagInv_apply (r : R) :
    zigzagInv k R r = IdCoevAlg.tmul k r 1 ⊗ₜ[R ⊗[k] (R ⊗[k] R)] (1 : EvIdAlg k R) :=
  rfl

/-- A pure tensor of `R ⊗ R` passes unchanged across the tensor product over
`R ⊗ (R ⊗ R)`. -/
theorem tmul_mul_tmul_eq (x : IdCoevAlg k R) (y : EvIdAlg k R) (b b' : R) :
    x ⊗ₜ[R ⊗[k] (R ⊗[k] R)] (EvIdAlg.tmul k b b' * y) =
      (IdCoevAlg.tmul k b b' * x) ⊗ₜ[R ⊗[k] (R ⊗[k] R)] y := by
  have h := TensorProduct.smul_tmul (R := R ⊗[k] (R ⊗[k] R)) (b ⊗ₜ[k] ((1 : R) ⊗ₜ[k] b')) x y
  rw [Algebra.smul_def, Algebra.smul_def, IdCoevAlg.algebraMap_tmul, EvIdAlg.algebraMap_tmul,
    one_mul, mul_one] at h
  exact h.symm

/-- A pure tensor `a ⊗ a'` of the first factor becomes `a * a' ⊗ 1` in the second factor. -/
theorem tmul_mul_tmul_eq' (x : IdCoevAlg k R) (y : EvIdAlg k R) (a a' : R) :
    (IdCoevAlg.tmul k a a' * x) ⊗ₜ[R ⊗[k] (R ⊗[k] R)] y =
      x ⊗ₜ[R ⊗[k] (R ⊗[k] R)] (EvIdAlg.tmul k (a * a') 1 * y) := by
  have h := TensorProduct.smul_tmul (R := R ⊗[k] (R ⊗[k] R)) (a ⊗ₜ[k] (a' ⊗ₜ[k] (1 : R))) x y
  rw [Algebra.smul_def, Algebra.smul_def, IdCoevAlg.algebraMap_tmul, EvIdAlg.algebraMap_tmul,
    mul_one] at h
  exact h

/-- In `(R ⊗ R) ⊗[R ⊗ (R ⊗ R)] (R ⊗ R)` every pure tensor is `(r ⊗ 1) ⊗ (1 ⊗ 1)`, with `r`
the product of its four factors. -/
theorem tmul_eq_tmul_one (x : IdCoevAlg k R) (y : EvIdAlg k R) :
    x ⊗ₜ[R ⊗[k] (R ⊗[k] R)] y =
      IdCoevAlg.tmul k (IdCoevAlg.mul k R x * EvIdAlg.mul k R y) 1 ⊗ₜ[R ⊗[k] (R ⊗[k] R)]
        (1 : EvIdAlg k R) := by
  induction y using EvIdAlg.induction with
  | zero => rw [tmul_zero, map_zero, mul_zero, IdCoevAlg.zero_tmul, zero_tmul]
  | tmul b b' =>
    induction x using IdCoevAlg.induction with
    | zero => rw [zero_tmul, map_zero, zero_mul, IdCoevAlg.zero_tmul, zero_tmul]
    | tmul a a' =>
      have h₁ := tmul_mul_tmul_eq k (IdCoevAlg.tmul k a a') (1 : EvIdAlg k R) b b'
      have h₂ := tmul_mul_tmul_eq' k (1 : IdCoevAlg k R) (1 : EvIdAlg k R) (b * a) (b' * a')
      have h₃ := tmul_mul_tmul_eq k (1 : IdCoevAlg k R) (1 : EvIdAlg k R) (b * a * (b' * a')) 1
      simp only [mul_one] at h₁ h₂ h₃
      rw [IdCoevAlg.tmul_mul_tmul] at h₁
      rw [h₁, h₂, h₃, IdCoevAlg.mul_tmul, EvIdAlg.mul_tmul, mul_mul_mul_comm b a b' a',
        mul_comm (b * b') (a * a')]
    | add x x' hx hx' =>
      rw [add_tmul, hx, hx', map_add, add_mul, IdCoevAlg.add_tmul, add_tmul]
  | add y y' hy hy' =>
    rw [tmul_add, hy, hy', map_add, mul_add, IdCoevAlg.add_tmul, add_tmul]

variable (R)

/-- The zigzag isomorphism `(R ⊗ R) ⊗[R ⊗ (R ⊗ R)] (R ⊗ R) ≃ R` of `k`-algebras: the
multiplication of the four factors, where `R ⊗ (R ⊗ R)` acts on the first `R ⊗ R` through
`a ⊗ (b ⊗ c) ↦ a ⊗ b * c` and on the second through `a ⊗ (b ⊗ c) ↦ a * b ⊗ c`. -/
noncomputable def zigzagEquiv : IdCoevAlg k R ⊗[R ⊗[k] (R ⊗[k] R)] EvIdAlg k R ≃ₐ[k] R :=
  AlgEquiv.ofAlgHom (zigzagHom k R) (zigzagInv k R)
    (AlgHom.ext fun r => by
      change zigzagHom k R (zigzagInv k R r) = r
      rw [zigzagInv_apply, zigzagHom_tmul, IdCoevAlg.mul_tmul, map_one, mul_one, mul_one])
    (AlgHom.ext fun t => by
      change zigzagInv k R (zigzagHom k R t) = t
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul x y => rw [zigzagHom_tmul, zigzagInv_apply, ← tmul_eq_tmul_one]
      | add t t' ht ht' => rw [map_add, map_add, ht, ht'])

variable {R}

/-- The isomorphism `zigzagEquiv` sends a pure tensor `x ⊗ y` to the product of the images of `x`
and of `y` under the two multiplications. -/
@[simp]
theorem zigzagEquiv_tmul (x : IdCoevAlg k R) (y : EvIdAlg k R) :
    zigzagEquiv k R (x ⊗ₜ[R ⊗[k] (R ⊗[k] R)] y) = IdCoevAlg.mul k R x * EvIdAlg.mul k R y :=
  rfl

/-- The inverse of `zigzagEquiv` sends `r` to `(r ⊗ 1) ⊗ 1`. -/
theorem zigzagEquiv_symm_apply (r : R) :
    (zigzagEquiv k R).symm r =
      IdCoevAlg.tmul k r 1 ⊗ₜ[R ⊗[k] (R ⊗[k] R)] (1 : EvIdAlg k R) :=
  rfl

/-- The zigzag isomorphism is the identity on the scalars of `R` acting through the first
factor `R ⊗ R`, that is through `r ↦ r ⊗ 1`. -/
theorem zigzagEquiv_algebraMap_tmul_one (r : R) :
    zigzagEquiv k R
        (algebraMap R (IdCoevAlg k R) r ⊗ₜ[R ⊗[k] (R ⊗[k] R)] (1 : EvIdAlg k R)) = r := by
  rw [zigzagEquiv_tmul, IdCoevAlg.algebraMap_apply, IdCoevAlg.mul_tmul, map_one, mul_one,
    mul_one]

/-- The zigzag isomorphism is the identity on the scalars of `R` acting through the second
factor `R ⊗ R`, that is through `r ↦ 1 ⊗ r`. -/
theorem zigzagEquiv_one_tmul_algebraMap (r : R) :
    zigzagEquiv k R
        ((1 : IdCoevAlg k R) ⊗ₜ[R ⊗[k] (R ⊗[k] R)] algebraMap R (EvIdAlg k R) r) = r := by
  rw [zigzagEquiv_tmul, EvIdAlg.algebraMap_apply, EvIdAlg.mul_tmul, map_one, one_mul,
    one_mul]

variable (R)

/-- The zigzag isomorphism with the two factors exchanged:
`(R ⊗ R) ⊗[R ⊗ (R ⊗ R)] (R ⊗ R) ≃ R`, where `R ⊗ (R ⊗ R)` acts on the first `R ⊗ R` through
`a ⊗ (b ⊗ c) ↦ a * b ⊗ c` and on the second through `a ⊗ (b ⊗ c) ↦ a ⊗ b * c`. -/
noncomputable def zigzagEquiv' : EvIdAlg k R ⊗[R ⊗[k] (R ⊗[k] R)] IdCoevAlg k R ≃ₐ[k] R :=
  ((Algebra.TensorProduct.comm (R ⊗[k] (R ⊗[k] R)) (EvIdAlg k R)
    (IdCoevAlg k R)).restrictScalars k).trans (zigzagEquiv k R)

variable {R}

/-- The isomorphism `zigzagEquiv'` sends a pure tensor `y ⊗ x` to the product of the images of `y`
and of `x` under the two multiplications. -/
@[simp]
theorem zigzagEquiv'_tmul (y : EvIdAlg k R) (x : IdCoevAlg k R) :
    zigzagEquiv' k R (y ⊗ₜ[R ⊗[k] (R ⊗[k] R)] x) = EvIdAlg.mul k R y * IdCoevAlg.mul k R x :=
  mul_comm _ _

/-- The exchanged zigzag isomorphism is the identity on the scalars of `R` acting through
the first factor `R ⊗ R`, that is through `r ↦ 1 ⊗ r`. -/
theorem zigzagEquiv'_algebraMap_tmul_one (r : R) :
    zigzagEquiv' k R
        (algebraMap R (EvIdAlg k R) r ⊗ₜ[R ⊗[k] (R ⊗[k] R)] (1 : IdCoevAlg k R)) = r := by
  rw [zigzagEquiv'_tmul, EvIdAlg.algebraMap_apply, EvIdAlg.mul_tmul, map_one, one_mul,
    mul_one]

/-- The exchanged zigzag isomorphism is the identity on the scalars of `R` acting through
the second factor `R ⊗ R`, that is through `r ↦ r ⊗ 1`. -/
theorem zigzagEquiv'_one_tmul_algebraMap (r : R) :
    zigzagEquiv' k R
        ((1 : EvIdAlg k R) ⊗ₜ[R ⊗[k] (R ⊗[k] R)] algebraMap R (IdCoevAlg k R) r) = r := by
  rw [zigzagEquiv'_tmul, IdCoevAlg.algebraMap_apply, IdCoevAlg.mul_tmul, map_one, one_mul,
    mul_one]

end Zigzag

section External

variable (k : Type w) [CommRing k] (R : Type w) [CommRing R] [Algebra k R]

/-- The algebra `R ⊗ R` of `id ⊠ coev` is the tensor product of the algebra `R` of the
identity and the algebra `R` of the coevaluation. -/
noncomputable def idCoevEquiv : R ⊗[k] DiagAlg k R ≃ₐ[k] IdCoevAlg k R :=
  AlgEquiv.refl

/-- The algebra `R ⊗ R` of `ev ⊠ id` is the tensor product of the algebra `R` of the
evaluation and the algebra `R` of the identity. -/
noncomputable def evIdEquiv : DiagAlg k R ⊗[k] R ≃ₐ[k] EvIdAlg k R :=
  AlgEquiv.refl

variable {R}

/-- The triple products `R ⊗ (R ⊗ R)` and `(R ⊗ R) ⊗ R` are identified by the associativity
isomorphism. -/
theorem assoc_tmul_tmul (a b c : R) :
    (AlgEquiv.refl : R ⊗[k] (R ⊗[k] R) ≃ₐ[k] R ⊗[k] (R ⊗[k] R))
        (a ⊗ₜ[k] (AlgEquiv.refl : R ⊗[k] R ≃ₐ[k] R ⊗[k] R) (b ⊗ₜ[k] c)) =
      Algebra.TensorProduct.assoc k k k R R R
        ((AlgEquiv.refl : R ⊗[k] R ≃ₐ[k] R ⊗[k] R) (a ⊗ₜ[k] b) ⊗ₜ[k] c) :=
  rfl

/-- `R` acts on the algebra of `id ⊠ coev` through the identity factor. -/
theorem algebraMap_idCoevAlg_rid (s : R) (c : k) :
    algebraMap R (IdCoevAlg k R) (Algebra.TensorProduct.rid k k R (s ⊗ₜ[k] c)) =
      idCoevEquiv k R (s ⊗ₜ[k] algebraMap k (DiagAlg k R) c) := by
  change ((c • s) ⊗ₜ[k] (1 : R) : R ⊗[k] R) = s ⊗ₜ[k] (algebraMap k R c)
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- `R ⊗ (R ⊗ R)` acts on the algebra of `id ⊠ coev` through the identity factor and the
multiplication of the coevaluation. -/
theorem algebraMap_idCoevAlg_tmul' (s : R) (p : R ⊗[k] R) :
    algebraMap (R ⊗[k] (R ⊗[k] R)) (IdCoevAlg k R)
        ((AlgEquiv.refl : R ⊗[k] (R ⊗[k] R) ≃ₐ[k] R ⊗[k] (R ⊗[k] R)) (s ⊗ₜ[k] p)) =
      idCoevEquiv k R (s ⊗ₜ[k] algebraMap (R ⊗[k] R) (DiagAlg k R) p) :=
  rfl

/-- `R ⊗ (R ⊗ R)` acts on the algebra of `ev ⊠ id` through the multiplication of the
evaluation and the identity factor. -/
theorem algebraMap_evIdAlg_assoc (p : R ⊗[k] R) (s : R) :
    algebraMap (R ⊗[k] (R ⊗[k] R)) (EvIdAlg k R)
        (Algebra.TensorProduct.assoc k k k R R R (p ⊗ₜ[k] s)) =
      evIdEquiv k R (algebraMap (R ⊗[k] R) (DiagAlg k R) p ⊗ₜ[k] s) := by
  change mulLeftPair k R (Algebra.TensorProduct.assoc k k k R R R (p ⊗ₜ[k] s)) = _
  rw [mulLeftPair, AlgHom.comp_apply]
  change Algebra.TensorProduct.map (Algebra.TensorProduct.lmul' k) (AlgHom.id k R)
    ((Algebra.TensorProduct.assoc k k k R R R).symm
      (Algebra.TensorProduct.assoc k k k R R R (p ⊗ₜ[k] s))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- `R` acts on the algebra of `ev ⊠ id` through the identity factor. -/
theorem algebraMap_evIdAlg_lid (c : k) (s : R) :
    algebraMap R (EvIdAlg k R) (Algebra.TensorProduct.lid k R (c ⊗ₜ[k] s)) =
      evIdEquiv k R (algebraMap k (DiagAlg k R) c ⊗ₜ[k] s) := by
  change ((1 : R) ⊗ₜ[k] (c • s) : R ⊗[k] R) = (algebraMap k R c) ⊗ₜ[k] s
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end External

end TensorCat.CommModules
