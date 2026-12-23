import Canon.Other.Proofs.Braid.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Iwahori-Hecke algebras of type A

`Canon.HeckeAlgebra a b n` is the Iwahori-Hecke algebra on `n` strands over a commutative ring
`R`: its generators `T i` satisfy the braid relations and the quadratic relation
`T i * T i = a • T i + b • 1`. The usual one-parameter forms are `HeckeAlgebra (q - 1) q n`
(eigenvalues `q` and `-1`) and `HeckeAlgebra z 1 n` (`T - T⁻¹ = z`).

We define the universal property `lift`, the standard inclusions of the tower, the inductive
limit of the tower and, for the parameters `(q - 1, q)` with `1 + q` a unit, the standard
idempotent generators.
-/

namespace Canon

variable {R : Type*} [CommRing R]

namespace HeckeAlgebra

/-- The defining relations on the free algebra: the quadratic relation, commutation of distant
generators and the braid relation of neighbouring generators. -/
inductive Rel (a b : R) (n : ℕ) :
    FreeAlgebra R (Fin (n - 1)) → FreeAlgebra R (Fin (n - 1)) → Prop
  | quadratic (i : Fin (n - 1)) :
      Rel a b n (FreeAlgebra.ι R i * FreeAlgebra.ι R i) (a • FreeAlgebra.ι R i + b • 1)
  | comm (i j : Fin (n - 1)) (h : i.val + 1 < j.val) :
      Rel a b n (FreeAlgebra.ι R i * FreeAlgebra.ι R j) (FreeAlgebra.ι R j * FreeAlgebra.ι R i)
  | braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
      Rel a b n (FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i)
        (FreeAlgebra.ι R j * FreeAlgebra.ι R i * FreeAlgebra.ι R j)

end HeckeAlgebra

/-- The Iwahori-Hecke algebra of type A on `n` strands with quadratic relation
`T i * T i = a • T i + b • 1`, presented by the generators `T i`, `i : Fin (n - 1)`, and the
braid relations.



-/
abbrev HeckeAlgebra (a b : R) (n : ℕ) : Type _ :=
  RingQuot (HeckeAlgebra.Rel a b n)

namespace HeckeAlgebra

variable (a b : R) (n : ℕ)

/-- The quotient map from the free algebra. -/
noncomputable def mk : FreeAlgebra R (Fin (n - 1)) →ₐ[R] HeckeAlgebra a b n :=
  RingQuot.mkAlgHom R _

/-- The generator attached to the elementary braid crossing strands `i + 1` and `i + 2`.

-/
noncomputable def T (i : Fin (n - 1)) : HeckeAlgebra a b n :=
  mk a b n (FreeAlgebra.ι R i)

variable {a b n}

/-- The quadratic relation of a generator. -/
theorem T_mul_self (i : Fin (n - 1)) :
    T a b n i * T a b n i = a • T a b n i + b • 1 := by
  simpa [T, mk] using RingQuot.mkAlgHom_rel R (Rel.quadratic (a := a) (b := b) i)

/-- Generators of distant indices commute. -/
theorem T_comm {i j : Fin (n - 1)} (h : i.val + 1 < j.val) :
    T a b n i * T a b n j = T a b n j * T a b n i := by
  simpa [T, mk] using RingQuot.mkAlgHom_rel R (Rel.comm (a := a) (b := b) i j h)

/-- Neighbouring generators satisfy the braid relation. -/
theorem T_braid {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    T a b n i * T a b n j * T a b n i = T a b n j * T a b n i * T a b n j := by
  simpa [T, mk] using RingQuot.mkAlgHom_rel R (Rel.braid (a := a) (b := b) i j h)

variable {A : Type*} [Ring A] [Algebra R A]

/-- The universal property: elements satisfying the relations define an algebra map. -/
noncomputable def lift (f : Fin (n - 1) → A) (quad : ∀ i, f i * f i = a • f i + b • 1)
    (comm : ∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i)
    (braid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    HeckeAlgebra a b n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, fun _ _ h ↦ by
    cases h with
    | quadratic i => simp [quad]
    | comm i j h => simp [comm i j h]
    | braid i j h => simp [braid i j h]⟩

/-- The lifted map sends each generator to its prescribed image. -/
@[simp]
theorem lift_T (f : Fin (n - 1) → A) (quad comm braid) (i : Fin (n - 1)) :
    lift (a := a) (b := b) f quad comm braid (T a b n i) = f i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply f i)

/-- Algebra maps out of the Hecke algebra agree when they agree on the generators. -/
@[ext 1200]
theorem algHom_ext {f g : HeckeAlgebra a b n →ₐ[R] A}
    (h : ∀ i, f (T a b n i) = g (T a b n i)) : f = g := by
  refine RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext fun i ↦ ?_))
  exact h i

/-- The standard inclusion of the algebra on `m` strands into the one on `n ≥ m` strands, sending
each generator to the generator with the same index.

-/
noncomputable def ofLE {m n : ℕ} (h : m ≤ n) :
    HeckeAlgebra a b m →ₐ[R] HeckeAlgebra a b n :=
  lift (fun i ↦ T a b n (i.castLE (Nat.sub_le_sub_right h 1))) (fun _ ↦ T_mul_self _)
    (fun _ _ hij ↦ T_comm hij) (fun _ _ hij ↦ T_braid hij)

/-- The inclusion keeps the index of each generator. -/
@[simp]
theorem ofLE_T {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    ofLE h (T a b m i) = T a b n (i.castLE (Nat.sub_le_sub_right h 1)) :=
  lift_T _ _ _ _ i

variable (a b)

noncomputable instance directedSystem : DirectedSystem (HeckeAlgebra a b)
    fun _ _ h ↦ ofLE (a := a) (b := b) h where
  map_self _ := DFunLike.congr_fun (show ofLE le_rfl = AlgHom.id R _ by ext i; simp)
  map_map _ _ _ hij hjk := DFunLike.congr_fun
    (show (ofLE hjk).comp (ofLE hij) = ofLE (hij.trans hjk) by ext i; simp)

/-- The inductive limit of the tower of Hecke algebras along the standard inclusions.

-/
abbrev Limit : Type _ :=
  DirectLimit (HeckeAlgebra a b) fun _ _ h ↦ ofLE (a := a) (b := b) h

noncomputable instance : Semiring (Limit a b) := inferInstance

noncomputable instance : Algebra R (Limit a b) := inferInstance

/-- The canonical map from the algebra on `n` strands to the inductive limit, through which that
algebra is regarded as part of the limit.

-/
noncomputable def toLimit (n : ℕ) : HeckeAlgebra a b n →ₐ[R] Limit a b where
  toFun x := ⟦⟨n, x⟩⟧
  map_one' := (DirectLimit.one_def n).symm
  map_mul' _ _ := (DirectLimit.mul_def n _ _).symm
  map_zero' := (DirectLimit.zero_def n).symm
  map_add' _ _ := (DirectLimit.add_def n _ _).symm
  commutes' r := (DirectLimit.algebraMap_def n r).symm

variable {a b}

/-- The maps to the limit are compatible with the inclusions. -/
@[simp]
theorem toLimit_ofLE {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebra a b m) :
    toLimit a b n (ofLE h x) = toLimit a b m x :=
  (DirectLimit.eq_of_le ⟨m, x⟩ n h).symm

/-- A generator as a unit, when `b` is one: its inverse is `b⁻¹ • (T i - a)`. -/
noncomputable def unitT (hb : IsUnit b) (i : Fin (n - 1)) : (HeckeAlgebra a b n)ˣ where
  val := T a b n i
  inv := (↑hb.unit⁻¹ : R) • (T a b n i - a • 1)
  val_inv := by
    rw [mul_smul_comm, mul_sub, T_mul_self, mul_smul_comm, mul_one, add_sub_cancel_left,
      smul_smul, IsUnit.val_inv_mul, one_smul]
  inv_val := by
    rw [smul_mul_assoc, sub_mul, T_mul_self, smul_mul_assoc, one_mul, add_sub_cancel_left,
      smul_smul, IsUnit.val_inv_mul, one_smul]

/-- The canonical homomorphism from the braid group to the units of the Hecke algebra, sending
each Artin generator to the Hecke generator with the same index; it exists when `b` is a unit.


-/
noncomputable def ofBraid (hb : IsUnit b) : BraidGroup n →* (HeckeAlgebra a b n)ˣ :=
  BraidGroup.lift (unitT hb) (fun _ _ h ↦ Units.ext (T_comm (by omega)))
    (fun _ _ h ↦ Units.ext (T_braid h))

/-- An elementary braid goes to the generator with its index. -/
@[simp]
theorem ofBraid_σ (hb : IsUnit b) (i : Fin (n - 1)) :
    (ofBraid (a := a) hb (BraidGroup.σ i) : HeckeAlgebra a b n) = T a b n i := by
  simp [ofBraid, unitT]

/-- The standard idempotent generator `e i = (q - T i) / (1 + q)` for the parameters
`(q - 1, q)`: the eigenprojection of `T i` for the eigenvalue `-1`, so `T i = q - (1 + q) e i`.



-/
noncomputable def idempotent {q : R} (hq : IsUnit (1 + q)) {n : ℕ} (i : Fin (n - 1)) :
    HeckeAlgebra (q - 1) q n :=
  (↑hq.unit⁻¹ : R) • (q • 1 - T (q - 1) q n i)

end HeckeAlgebra

end Canon
