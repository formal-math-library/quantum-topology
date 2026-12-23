import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Unramified.Basic

/-!
# Blocks of an algebra from a ring of central elements

Let `A` be a commutative ring that acts on an algebra `U` over `Z`, and `R` a `Z`-algebra such that
`R ⊗ A` is the product of the rings `R' c`.  Then `R ⊗ U` is the product of the blocks
`R' c ⊗[A] U`, and these inherit the properties of `R ⊗ U` and of `Z → R`.

## Main results

* `StatementNotions.GenusOne.blockMap`, `StatementNotions.GenusOne.blockUnit`: the projection to a block
  and its central idempotent.
* `StatementNotions.GenusOne.blockMap_eq_zero_iff`: the kernel of the projection.
* `StatementNotions.GenusOne.exists_form_of_block`: blocks of symmetric algebras are symmetric.
* `StatementNotions.GenusOne.essentiallyUnramified_block`: the rings `R' c` over `A`.
-/

open TensorProduct

namespace StatementNotions.GenusOne

/-- **Blocks of symmetric algebras** are symmetric. -/
theorem exists_form_of_block {R F B : Type*} [CommRing R] [Ring F] [Algebra R F] [Ring B]
    [Algebra R B] {e : F} (he : ∀ a, e * a = a * e) (he' : e * e = e) {p : F →ₐ[R] B}
    (hp : Function.Surjective p) (hpe : ∀ a, p a = 0 ↔ e * a = 0) {α : F →ₗ[R] R}
    (hα : ∀ a b, α (a * b) = α (b * a)) (hα' : ∀ f : F →ₗ[R] R, ∃! c, ∀ b, f b = α (b * c)) :
    ∃ β : B →ₗ[R] R, (∀ a b, β (a * b) = β (b * a)) ∧
      ∀ f : B →ₗ[R] R, ∃! c, ∀ b, f b = β (b * c) := by
  have h1 (a : F) : e * Function.surjInv hp (p a) = e * a := by
    rw [← sub_eq_zero, ← mul_sub, ← hpe, map_sub, Function.surjInv_eq hp, sub_self]
  let β : B →ₗ[R] R :=
    { toFun := fun x => α (e * Function.surjInv hp x)
      map_add' := hp.forall₂.2 fun a b => by rw [← map_add, h1, h1, h1, mul_add, map_add]
      map_smul' := fun r => hp.forall.2 fun a => by
        rw [← map_smul, h1, h1, mul_smul_comm, map_smul, RingHom.id_apply] }
  have hβ (a : F) : β (p a) = α (e * a) := congrArg α (h1 a)
  have h3 : p e = 1 := by
    rw [← sub_eq_zero, ← map_one p, ← map_sub, hpe, mul_sub, he', mul_one, sub_self]
  refine ⟨β, hp.forall₂.2 fun a b => ?_, fun f => ?_⟩
  · rw [← map_mul, ← map_mul, hβ, hβ, ← mul_assoc, hα, ← mul_assoc, ← he b, mul_assoc]
  · obtain ⟨c, hc, hc'⟩ := hα' (f.comp p.toLinearMap)
    refine ⟨p c, hp.forall.2 fun b => ?_, hp.forall.2 fun d hd => ?_⟩
    · rw [← map_mul, hβ, ← mul_assoc, ← hc (e * b)]
      simp [h3]
    · rw [← hc' (e * d) fun b => ?_, map_mul, h3, one_mul]
      rw [← mul_assoc, ← he b, mul_assoc, ← hβ, map_mul, ← hd]
      rfl

variable {Z A R U κ : Type*} [CommRing Z] [CommRing A] [Algebra Z A] [CommRing R] [Algebra Z R]
  [Ring U] [Algebra Z U] [Algebra A U] [IsScalarTower Z A U]

section scalarMap

variable (Z A R U) in
/-- The central scalars of an extended algebra. -/
def scalarMap : R ⊗[Z] A →ₐ[R] R ⊗[Z] U :=
  Algebra.TensorProduct.map (AlgHom.id R R) (IsScalarTower.toAlgHom Z A U)

theorem scalarMap_mul_comm (x : R ⊗[Z] A) (y : R ⊗[Z] U) :
    scalarMap Z A R U x * y = y * scalarMap Z A R U x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' h h' => rw [map_add, add_mul, mul_add, h, h']
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' h h' => rw [add_mul, mul_add, h, h']
    | tmul r' u =>
      change (r ⊗ₜ algebraMap A U a) * (r' ⊗ₜ u) = (r' ⊗ₜ u) * (r ⊗ₜ algebraMap A U a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm,
        Algebra.commutes]

variable {R' : κ → Type*} [∀ c, CommRing (R' c)] [∀ c, Algebra R (R' c)]
  (Φ : R ⊗[Z] A ≃ₐ[R] Π c, R' c) [DecidableEq κ]

variable (U) in
/-- The central idempotent of a block. -/
def blockUnit (c : κ) : R ⊗[Z] U := scalarMap Z A R U (Φ.symm (Pi.single c 1))

theorem blockUnit_mul_comm (c : κ) (a : R ⊗[Z] U) :
    blockUnit U Φ c * a = a * blockUnit U Φ c := scalarMap_mul_comm _ _

theorem sum_blockUnit [Fintype κ] : ∑ c, blockUnit U Φ c = 1 := by
  simp only [blockUnit]
  rw [← map_sum, ← map_sum, show ∑ c, (Pi.single c 1 : Π c, R' c) = 1 from
    Finset.univ_sum_single 1, map_one, map_one]

theorem blockUnit_mul (c c' : κ) : blockUnit U Φ c * blockUnit U Φ c' =
    open Classical in if c = c' then blockUnit U Φ c else 0 := by
  simp only [blockUnit]
  rw [← map_mul, ← map_mul]
  split_ifs with h
  · rw [h, ← Pi.single_mul, mul_one]
  · rw [show (Pi.single c 1 * Pi.single c' 1 : Π c, R' c) = 0 from funext fun d => ?_, map_zero,
      map_zero]
    obtain rfl | hd := eq_or_ne d c
    · rw [Pi.mul_apply, Pi.single_eq_of_ne h, mul_zero, Pi.zero_apply]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne hd, zero_mul, Pi.zero_apply]

end scalarMap

variable {R' : κ → Type*} [∀ c, CommRing (R' c)] [∀ c, Algebra A (R' c)] [∀ c, Algebra R (R' c)]
  [∀ c, Algebra Z (R' c)] [∀ c, IsScalarTower Z A (R' c)] [∀ c, IsScalarTower Z R (R' c)]

variable (Z A R U R') in
/-- The projection to a block. -/
def blockMap (c : κ) : R ⊗[Z] U →ₐ[R] R' c ⊗[A] U :=
  Algebra.TensorProduct.lift (Algebra.ofId R (R' c ⊗[A] U))
    ((Algebra.TensorProduct.includeRight : U →ₐ[A] R' c ⊗[A] U).restrictScalars Z)
    fun r _ => Algebra.commutes r _

theorem blockMap_tmul (c : κ) (r : R) (u : U) :
    blockMap Z A R U R' c (r ⊗ₜ u) = algebraMap R (R' c) r ⊗ₜ u :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans <|
    (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])

variable {Φ : R ⊗[Z] A ≃ₐ[R] Π c, R' c} (hΦ : ∀ a c, Φ (1 ⊗ₜ a) c = algebraMap A (R' c) a)

include hΦ

theorem blockMap_scalarMap (c : κ) (x : R ⊗[Z] A) :
    blockMap Z A R U R' c (scalarMap Z A R U x) = Φ x c ⊗ₜ 1 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' h h' => rw [map_add, map_add, map_add, h, h', Pi.add_apply, add_tmul]
  | tmul r a =>
    change blockMap Z A R U R' c (r ⊗ₜ algebraMap A U a) = _
    rw [blockMap_tmul, Algebra.algebraMap_eq_smul_one (R := A), ← smul_tmul,
      show r ⊗ₜ[Z] a = r • 1 ⊗ₜ[Z] a by rw [smul_tmul', smul_eq_mul, mul_one], map_smul,
      Pi.smul_apply, hΦ, Algebra.smul_def, Algebra.smul_def, mul_comm]

variable [DecidableEq κ]

/-- Each block is a retract of the algebra. -/
theorem exists_blockSection (c : κ) :
    ∃ j : R' c ⊗[A] U →ₗ[R] R ⊗[Z] U, (∀ b, blockMap Z A R U R' c (j b) = b) ∧
      ∀ a, j (blockMap Z A R U R' c a) = blockUnit U Φ c * a := by
  have hs (a : A) (r : R' c) :
      Φ.symm (Pi.single c (a • r)) = Φ.symm (Pi.single c r) * 1 ⊗ₜ a := by
    refine Φ.injective (funext fun d => ?_)
    rw [Φ.apply_symm_apply, map_mul, Φ.apply_symm_apply, Pi.mul_apply, hΦ]
    obtain rfl | hd := eq_or_ne d c
    · rw [Pi.single_eq_same, Pi.single_eq_same, Algebra.smul_def, mul_comm]
    · rw [Pi.single_eq_of_ne hd, Pi.single_eq_of_ne hd, zero_mul]
  let σ (r : R' c) : R ⊗[Z] U := scalarMap Z A R U (Φ.symm (Pi.single c r))
  have hσ (r r' : R' c) : σ (r + r') = σ r + σ r' := by
    simp only [σ, Pi.single_add, map_add]
  have hσ' (r : R) (r' : R' c) : σ (r • r') = r • σ r' := by
    simp only [σ]
    rw [show (Pi.single c (r • r') : Π c, R' c) = r • Pi.single c r' from
      Pi.single_smul c r r', map_smul, map_smul]
  let j : R' c ⊗[A] U →+ R ⊗[Z] U := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun r => AddMonoidHom.mk' (fun u => σ r * 1 ⊗ₜ u) fun u u' => by
      rw [tmul_add, mul_add]) fun r r' => AddMonoidHom.ext fun u => by
        simp [hσ, add_mul]) fun a r u => by
    change σ (a • r) * 1 ⊗ₜ u = σ r * 1 ⊗ₜ (a • u)
    simp only [σ, hs, map_mul, mul_assoc]
    congr 1
    change (1 ⊗ₜ algebraMap A U a) * _ = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def]
  have hj (r : R' c) (u : U) : j (r ⊗ₜ u) = σ r * 1 ⊗ₜ u := rfl
  refine ⟨{ j with map_smul' := fun r b => ?_ }, fun b => ?_, fun a => ?_⟩
  · change j (r • b) = r • j b
    induction b using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add b b' h h' => rw [smul_add, map_add, map_add, smul_add, h, h']
    | tmul r' u => rw [smul_tmul', hj, hj, hσ', smul_mul_assoc]
  · change blockMap Z A R U R' c (j b) = b
    induction b using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add b b' h h' => rw [map_add, map_add, h, h']
    | tmul r' u =>
      rw [hj, map_mul, blockMap_tmul, map_one, blockMap_scalarMap hΦ, Φ.apply_symm_apply,
        Pi.single_eq_same, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · change j (blockMap Z A R U R' c a) = _
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, mul_zero]
    | add b b' h h' => rw [map_add, map_add, h, h', mul_add]
    | tmul r u =>
      rw [blockMap_tmul, hj, Algebra.algebraMap_eq_smul_one, hσ', smul_mul_assoc]
      simp only [σ]
      rw [← mul_smul_comm, smul_tmul', smul_eq_mul, mul_one, blockUnit]

theorem blockMap_surjective (c : κ) : Function.Surjective (blockMap Z A R U R' c) := by
  obtain ⟨j, hj, -⟩ := exists_blockSection (U := U) hΦ c
  exact fun b => ⟨j b, hj b⟩

/-- **The kernel of the projection to a block.** -/
theorem blockMap_eq_zero_iff (c : κ) (a : R ⊗[Z] U) :
    blockMap Z A R U R' c a = 0 ↔ blockUnit U Φ c * a = 0 := by
  obtain ⟨j, hj, hj'⟩ := exists_blockSection (U := U) hΦ c
  rw [← hj', ← map_zero j]
  exact (Function.LeftInverse.injective hj).eq_iff.symm

theorem finite_block [Module.Finite R (R ⊗[Z] U)] (c : κ) : Module.Finite R (R' c ⊗[A] U) :=
  .of_surjective (blockMap Z A R U R' c).toLinearMap (blockMap_surjective hΦ c)

theorem projective_block [Module.Projective R (R ⊗[Z] U)] (c : κ) :
    Module.Projective R (R' c ⊗[A] U) := by
  obtain ⟨j, hj, -⟩ := exists_blockSection (U := U) hΦ c
  exact .of_split j (blockMap Z A R U R' c).toLinearMap (LinearMap.ext hj)

/-- **The centre of a block** is flat and unramified over `A`, if `R` is so over `Z`. -/
theorem essentiallyUnramified_block [Module.Flat Z R] [Algebra.FormallyUnramified Z R]
    [Algebra.EssFiniteType Z R] (c : κ) : Module.Flat A (R' c) ∧
      Algebra.FormallyUnramified A (R' c) ∧ Algebra.EssFiniteType A (R' c) := by
  let q : A ⊗[Z] R →ₐ[A] R' c := Algebra.TensorProduct.lift (Algebra.ofId A (R' c))
    (IsScalarTower.toAlgHom Z R (R' c)) fun _ _ => Commute.all _ _
  have hq (x : R ⊗[Z] A) : q (Algebra.TensorProduct.comm Z R A x) = Φ x c := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' h h' => rw [map_add, map_add, map_add, h, h', Pi.add_apply]
    | tmul r a =>
      rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.lift_tmul,
        show r ⊗ₜ[Z] a = r • 1 ⊗ₜ[Z] a by rw [smul_tmul', smul_eq_mul, mul_one], map_smul,
        Pi.smul_apply, hΦ, Algebra.smul_def, mul_comm]
      rfl
  let i : R' c →ₗ[A] A ⊗[Z] R :=
    { toFun := fun r => Algebra.TensorProduct.comm Z R A (Φ.symm (Pi.single c r))
      map_add' := fun r r' => by rw [Pi.single_add, map_add, map_add]
      map_smul' := fun a r => by
        rw [RingHom.id_apply, Algebra.smul_def,
          Algebra.smul_def a (Algebra.TensorProduct.comm _ _ _ _),
          show algebraMap A (A ⊗[Z] R) a = Algebra.TensorProduct.comm Z R A (1 ⊗ₜ a) from rfl,
          ← map_mul]
        congr 1
        refine Φ.injective (funext fun d => ?_)
        rw [Φ.apply_symm_apply, map_mul, Φ.apply_symm_apply, Pi.mul_apply, hΦ]
        obtain rfl | hd := eq_or_ne d c
        · rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hd, Pi.single_eq_of_ne hd, mul_zero] }
  have hi (r : R' c) : q (i r) = r := by
    change q (Algebra.TensorProduct.comm Z R A _) = r
    rw [hq, Φ.apply_symm_apply, Pi.single_eq_same]
  have hq' : Function.Surjective q := fun r => ⟨i r, hi r⟩
  exact ⟨.of_retract i q.toLinearMap (LinearMap.ext hi), .of_surjective q hq',
    .of_surjective q hq'⟩

end StatementNotions.GenusOne
