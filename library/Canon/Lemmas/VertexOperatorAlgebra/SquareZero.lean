/-
Balanced bilinear maps among the trivial and the regular module of the algebra `ℂ[x, y]/(x, y)²`.
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Canon.Lemmas.VertexOperatorAlgebra.ConstantField

/-!
# Couplings over the algebra `ℂ[x, y]/(x, y)²`

The commutative algebra `R = ℂ[x, y]/(x, y)²`, the trivial square-zero extension of `ℂ` by `ℂ²`,
has the trivial module `ℂ` (on which `x` and `y` act by zero) and the regular module `R`. The
number of linearly independent balanced bilinear maps among them depends on which of the three
modules is the target: from `ℂ × ℂ` to `R` there are two (the values lie in the socle `ℂ x + ℂ y`),
from `R × ℂ` or `ℂ × R` to `ℂ` there is one.

* `VertexOperatorAlgebra.SquareZero`: the algebra.
* `VertexOperatorAlgebra.SquareZero.trivialRep`, `VertexOperatorAlgebra.SquareZero.regularRep`:
  the two representations.
* `VertexOperatorAlgebra.SquareZero.finrank_balanced_trivial_trivial_regular`,
  `VertexOperatorAlgebra.SquareZero.finrank_balanced_regular_trivial_trivial`,
  `VertexOperatorAlgebra.SquareZero.finrank_balanced_trivial_regular_trivial`,
  `VertexOperatorAlgebra.SquareZero.finrank_balanced_trivial_trivial_trivial`: the dimensions
  `2`, `1`, `1` and `1` of the spaces of balanced bilinear maps.
-/

/-- A trivial square-zero extension of finite modules is a finite module. -/
instance TrivSqZeroExt.instModuleFinite {S R M : Type*} [Semiring S] [AddCommMonoid R]
    [AddCommMonoid M] [Module S R] [Module S M] [Module.Finite S R] [Module.Finite S M] :
    Module.Finite S (TrivSqZeroExt R M) :=
  inferInstanceAs (Module.Finite S (R × M))

open VertexOperator

noncomputable section

namespace VertexOperatorAlgebra

/-- The algebra `ℂ[x, y]/(x, y)²`, as the trivial square-zero extension of `ℂ` by `ℂ²`. -/
abbrev SquareZero : Type :=
  TrivSqZeroExt ℂ (ℂ × ℂ)

namespace SquareZero

/-- The trivial representation of `ℂ[x, y]/(x, y)²` on `ℂ`: an element acts by its scalar
part. -/
def trivialRep : SquareZero →ₐ[ℂ] Module.End ℂ ℂ :=
  (scalarRep ℂ).comp (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ))

/-- The regular representation of `ℂ[x, y]/(x, y)²` on itself. -/
def regularRep : SquareZero →ₐ[ℂ] Module.End ℂ SquareZero :=
  Algebra.lmul ℂ SquareZero

/-- In the trivial representation, an element of `ℂ[x, y]/(x, y)²` acts on `ℂ` as the multiplication
by its scalar part. -/
theorem trivialRep_apply (a : SquareZero) (x : ℂ) : trivialRep a x = a.fst * x :=
  rfl

/-- In the regular representation, an element `a` of `ℂ[x, y]/(x, y)²` acts as the multiplication by
`a`. -/
theorem regularRep_apply (a x : SquareZero) : regularRep a x = a * x :=
  rfl

/-- The product of `a` with an element `m` of the square-zero ideal is the multiple of `m` by the
scalar part of `a`. -/
private theorem mul_inr (a : SquareZero) (m : ℂ × ℂ) :
    a * TrivSqZeroExt.inr m = TrivSqZeroExt.inr (a.fst • m) :=
  TrivSqZeroExt.ext (by simp) (by simp)

/-- The bilinear map `(x, y) ↦ x y m` from `ℂ × ℂ` to the socle of `ℂ[x, y]/(x, y)²`. -/
private def socleMap (m : ℂ × ℂ) : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] SquareZero :=
  (LinearMap.mul ℂ ℂ).compr₂ (LinearMap.toSpanSingleton ℂ SquareZero (TrivSqZeroExt.inr m))

/-- The map `socleMap m` sends `(x, y)` to the multiple of `m` by `x * y`. -/
private theorem socleMap_apply (m : ℂ × ℂ) (x y : ℂ) :
    socleMap m x y = (x * y) • (TrivSqZeroExt.inr m : SquareZero) :=
  rfl

/-- The map `socleMap m` is balanced for the trivial, the trivial and the regular representation. -/
private theorem socleMap_mem (m : ℂ × ℂ) :
    socleMap m ∈ ofCommAlgebra.balanced trivialRep trivialRep regularRep :=
  ⟨fun a x y => by
    rw [trivialRep_apply, regularRep_apply, socleMap_apply, socleMap_apply, mul_smul_comm,
      mul_inr, ← TrivSqZeroExt.inr_smul, ← TrivSqZeroExt.inr_smul, smul_smul]
    congr 2
    ring, fun a x y => by
    rw [trivialRep_apply, regularRep_apply, socleMap_apply, socleMap_apply, mul_smul_comm,
      mul_inr, ← TrivSqZeroExt.inr_smul, ← TrivSqZeroExt.inr_smul, smul_smul]
    congr 2
    ring⟩

/-- A balanced bilinear map from `ℂ × ℂ` to `ℂ[x, y]/(x, y)²` takes its values in the socle. -/
private theorem fst_apply_one_one {B : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] SquareZero}
    (hB : B ∈ ofCommAlgebra.balanced trivialRep trivialRep regularRep) : (B 1 1).fst = 0 := by
  have h := hB.1 (TrivSqZeroExt.inr (1, 0)) 1 1
  rw [trivialRep_apply, regularRep_apply, TrivSqZeroExt.fst_inr, zero_mul, map_zero,
    LinearMap.zero_apply] at h
  have h2 := congrArg (fun z : SquareZero => z.snd.1) h
  simpa using h2.symm

/-- Between the trivial module, the trivial module and the regular module of `ℂ[x, y]/(x, y)²`
there are two linearly independent balanced bilinear maps. -/
theorem finrank_balanced_trivial_trivial_regular :
    Module.finrank ℂ (ofCommAlgebra.balanced trivialRep trivialRep regularRep) = 2 := by
  let e : ofCommAlgebra.balanced trivialRep trivialRep regularRep ≃ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun B => (B.1 1 1).snd
      map_add' := fun B B' => rfl
      map_smul' := fun c B => rfl
      invFun := fun m => ⟨socleMap m, socleMap_mem m⟩
      left_inv := fun B => Subtype.ext (LinearMap.ext_ring (LinearMap.ext_ring (by
        change (1 * 1 : ℂ) • (TrivSqZeroExt.inr (B.1 1 1).snd : SquareZero) = B.1 1 1
        rw [mul_one, one_smul]
        exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_inr, fst_apply_one_one B.2])
          (TrivSqZeroExt.snd_inr _ _))))
      right_inv := fun m => by
        change ((1 * 1 : ℂ) • (TrivSqZeroExt.inr m : SquareZero)).snd = m
        rw [mul_one, one_smul, TrivSqZeroExt.snd_inr] }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The bilinear map `(r, y) ↦ (scalar part of r) y` from `ℂ[x, y]/(x, y)² × ℂ` to `ℂ`. -/
private def augLeft : SquareZero →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ ℂ).comp (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ)).toLinearMap

/-- The map `augLeft` sends `(r, y)` to the scalar part of `r` times `y`. -/
private theorem augLeft_apply (r : SquareZero) (y : ℂ) : augLeft r y = r.fst * y :=
  rfl

/-- Between the regular module, the trivial module and the trivial module of `ℂ[x, y]/(x, y)²`
there is one linearly independent balanced bilinear map. -/
theorem finrank_balanced_regular_trivial_trivial :
    Module.finrank ℂ (ofCommAlgebra.balanced regularRep trivialRep trivialRep) = 1 := by
  let e : ofCommAlgebra.balanced regularRep trivialRep trivialRep ≃ₗ[ℂ] ℂ :=
    { toFun := fun B => B.1 1 1
      map_add' := fun B B' => rfl
      map_smul' := fun c B => rfl
      invFun := fun c => ⟨c • augLeft, fun a r y => by
        simp only [LinearMap.smul_apply, augLeft_apply, regularRep_apply, trivialRep_apply,
          TrivSqZeroExt.fst_mul, smul_eq_mul]
        ring, fun a r y => by
        simp only [LinearMap.smul_apply, augLeft_apply, trivialRep_apply, smul_eq_mul]
        ring⟩
      left_inv := fun B => Subtype.ext (by
        ext r : 1
        refine LinearMap.ext_ring ?_
        have h := B.2.1 r 1 1
        rw [regularRep_apply, mul_one, trivialRep_apply] at h
        change (B.1 1 1) • (r.fst * 1) = B.1 r 1
        rw [h, smul_eq_mul]
        ring)
      right_inv := fun c => by
        change c • ((1 : SquareZero).fst * 1) = c
        rw [TrivSqZeroExt.fst_one, mul_one, smul_eq_mul, mul_one] }
  rw [e.finrank_eq, Module.finrank_self]

/-- The bilinear map `(x, r) ↦ x (scalar part of r)` from `ℂ × ℂ[x, y]/(x, y)²` to `ℂ`. -/
private def augRight : ℂ →ₗ[ℂ] SquareZero →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ ℂ).compl₂ (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ)).toLinearMap

/-- The map `augRight` sends `(x, r)` to `x` times the scalar part of `r`. -/
private theorem augRight_apply (x : ℂ) (r : SquareZero) : augRight x r = x * r.fst :=
  rfl

/-- Between the trivial module, the regular module and the trivial module of `ℂ[x, y]/(x, y)²`
there is one linearly independent balanced bilinear map. -/
theorem finrank_balanced_trivial_regular_trivial :
    Module.finrank ℂ (ofCommAlgebra.balanced trivialRep regularRep trivialRep) = 1 := by
  let e : ofCommAlgebra.balanced trivialRep regularRep trivialRep ≃ₗ[ℂ] ℂ :=
    { toFun := fun B => B.1 1 1
      map_add' := fun B B' => rfl
      map_smul' := fun c B => rfl
      invFun := fun c => ⟨c • augRight, fun a x r => by
        simp only [LinearMap.smul_apply, augRight_apply, trivialRep_apply, smul_eq_mul]
        ring, fun a x r => by
        simp only [LinearMap.smul_apply, augRight_apply, regularRep_apply, trivialRep_apply,
          TrivSqZeroExt.fst_mul, smul_eq_mul]
        ring⟩
      left_inv := fun B => Subtype.ext (by
        refine LinearMap.ext_ring ?_
        ext r : 1
        have h := B.2.2 r 1 1
        rw [regularRep_apply, mul_one, trivialRep_apply] at h
        change (B.1 1 1) • (1 * r.fst) = B.1 1 r
        rw [h, smul_eq_mul]
        ring)
      right_inv := fun c => by
        change c • (1 * (1 : SquareZero).fst) = c
        rw [TrivSqZeroExt.fst_one, mul_one, smul_eq_mul, mul_one] }
  rw [e.finrank_eq, Module.finrank_self]

/-- Among three copies of the trivial module of `ℂ[x, y]/(x, y)²` every bilinear map is balanced:
there is one linearly independent one. -/
theorem finrank_balanced_trivial_trivial_trivial :
    Module.finrank ℂ (ofCommAlgebra.balanced trivialRep trivialRep trivialRep) = 1 := by
  have h : ofCommAlgebra.balanced trivialRep trivialRep trivialRep = ⊤ :=
    eq_top_iff.2 fun B _ => ⟨fun a x y => by
      rw [trivialRep_apply, trivialRep_apply, ← smul_eq_mul, map_smul, LinearMap.smul_apply,
        smul_eq_mul], fun a x y => by
      rw [trivialRep_apply, trivialRep_apply, ← smul_eq_mul, map_smul, smul_eq_mul]⟩
  rw [h, finrank_top, Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_self]

end SquareZero

end VertexOperatorAlgebra
