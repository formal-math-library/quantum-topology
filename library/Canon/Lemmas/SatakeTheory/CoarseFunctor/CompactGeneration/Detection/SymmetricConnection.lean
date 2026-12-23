import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodConnection
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The symmetric algebra of a flat connection

A Lie–Rinehart ring that acts on a module by a flat connection acts on its symmetric algebra by
derivations.  The homogeneous parts are stable.

## Main definitions and results

* `SymmetricAlgebra.exists_derivation`: derivations out of a symmetric algebra.
* `SymmetricAlgebra.lie_mul`: the action is by derivations.
* `SymmetricAlgebra.parts`: the homogeneous parts of an element, as a polynomial.
* `SymmetricAlgebra.part_lie`: they are horizontal.
-/

universe u v w

open ClassicalLanglands

namespace SymmetricAlgebra

variable {A : Type u} [CommRing A] {P : Type v} [AddCommGroup P] [Module A P]

/-- Ring maps out of a symmetric algebra are given by ring maps of the coefficients and semilinear
maps of the module. -/
theorem exists_ringHom {R : Type w} [CommRing R] (f : A →+* R) (g : P →+ R)
    (h : ∀ a p, g (a • p) = f a * g p) :
    ∃ F : SymmetricAlgebra A P →+* R, (∀ a, F (algebraMap A _ a) = f a) ∧
      ∀ p, F (ι A P p) = g p := by
  let := f.toAlgebra
  let g' : P →ₗ[A] R :=
    { g with map_smul' := fun a p ↦ (h a p).trans (Algebra.smul_def a (g p)).symm }
  exact ⟨(lift g').toRingHom, (lift g').commutes, lift_ι_apply g'⟩

/-- **Derivations of a symmetric algebra** are given by derivations of the coefficients and maps of
the module that satisfy the Leibniz rule. -/
theorem exists_derivation {M : Type w} [AddCommGroup M] [Module (SymmetricAlgebra A P) M]
    (d : A →+ M) (hd : ∀ a b, d (a * b) = algebraMap A (SymmetricAlgebra A P) a • d b +
      algebraMap A (SymmetricAlgebra A P) b • d a) (δ : P →+ M)
    (hδ : ∀ a p, δ (a • p) = algebraMap A (SymmetricAlgebra A P) a • δ p + ι A P p • d a) :
    ∃ D : SymmetricAlgebra A P →+ M, (∀ f g, D (f * g) = f • D g + g • D f) ∧
      (∀ a, D (algebraMap A _ a) = d a) ∧ ∀ p, D (ι A P p) = δ p := by
  let : Module (SymmetricAlgebra A P)ᵐᵒᵖ M :=
    Module.compHom M ((RingHom.id (SymmetricAlgebra A P)).fromOpposite mul_comm)
  have : IsCentralScalar (SymmetricAlgebra A P) M := ⟨fun _ _ ↦ rfl⟩
  have h1 : d 1 = 0 := by simpa using hd 1 1
  obtain ⟨F, hF, hF'⟩ := exists_ringHom (P := P) (R := TrivSqZeroExt (SymmetricAlgebra A P) M)
    { toFun := fun a ↦ .inl (algebraMap A _ a) + .inr (d a)
      map_one' := by simp [h1]
      map_mul' := fun a b ↦ by ext <;> simp [hd]
      map_zero' := by simp
      map_add' := fun a b ↦ by ext <;> simp }
    (AddMonoidHom.mk' (fun p ↦ .inl (ι A P p) + .inr (δ p)) fun p q ↦ by ext <;> simp)
    fun a p ↦ by
      simp only [AddMonoidHom.mk'_apply, map_smul, hδ, Algebra.smul_def a (ι A P p)]
      ext <;> simp
  have hfst : ∀ f, (F f).fst = f := fun f ↦ by
    induction f using SymmetricAlgebra.induction with
    | algebraMap a => simp [hF]
    | ι p => simp [hF']
    | mul f g hf hg => rw [map_mul, TrivSqZeroExt.fst_mul, hf, hg]
    | add f g hf hg => rw [map_add, TrivSqZeroExt.fst_add, hf, hg]
  refine ⟨(TrivSqZeroExt.sndHom _ M).toAddMonoidHom.comp F.toAddMonoidHom, fun f g ↦ ?_,
    fun a ↦ ?_, fun p ↦ ?_⟩
  · show (F (f * g)).snd = f • (F g).snd + g • (F f).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    rfl
  · show (F _).snd = _
    simp [hF]
  · show (F _).snd = _
    simp [hF']

/-- Derivations of a symmetric algebra that agree on the coefficients and the module are equal. -/
theorem eq_of_leibniz {M : Type w} [AddCommGroup M] [Module (SymmetricAlgebra A P) M]
    {D D' : SymmetricAlgebra A P → M} (hadd : ∀ f g, D (f + g) = D f + D g)
    (hadd' : ∀ f g, D' (f + g) = D' f + D' g) (hmul : ∀ f g, D (f * g) = f • D g + g • D f)
    (hmul' : ∀ f g, D' (f * g) = f • D' g + g • D' f)
    (h : ∀ a, D (algebraMap A _ a) = D' (algebraMap A _ a))
    (h' : ∀ p, D (ι A P p) = D' (ι A P p)) (f : SymmetricAlgebra A P) : D f = D' f := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap a => exact h a
  | ι p => exact h' p
  | mul f g hf hg => rw [hmul, hmul', hf, hg]
  | add f g hf hg => rw [hadd, hadd', hf, hg]

section Connection

variable {L : Type w} [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRingModule L P] [IsFlatConnection A L P]

/-- Each element of a Lie–Rinehart ring acting on a module acts on the symmetric algebra by a
derivation. -/
theorem exists_lieDerivation (x : L) :
    ∃ D : SymmetricAlgebra A P →+ SymmetricAlgebra A P, (∀ f g, D (f * g) = f • D g + g • D f) ∧
      (∀ a, D (algebraMap A _ a) = algebraMap A _ ⁅x, a⁆) ∧ ∀ p, D (ι A P p) = ι A P ⁅x, p⁆ :=
  exists_derivation
    (AddMonoidHom.mk' (fun a ↦ algebraMap A _ ⁅x, a⁆) fun a b ↦ by rw [lie_add, map_add])
    (fun a b ↦ by
      simp only [AddMonoidHom.mk'_apply, LieRinehartRing.leibniz_mul_right, smul_eq_mul, map_add,
        map_mul]
      ring)
    (AddMonoidHom.mk' (fun p ↦ ι A P ⁅x, p⁆) fun p q ↦ by rw [lie_add, map_add]) fun a p ↦ by
      simp only [AddMonoidHom.mk'_apply, IsFlatConnection.lie_smul, map_add, map_smul, smul_eq_mul,
        Algebra.smul_def]
      ring

variable (P) in
/-- The derivation of the symmetric algebra given by an element of a Lie–Rinehart ring. -/
noncomputable def lieDerivation (x : L) : SymmetricAlgebra A P →+ SymmetricAlgebra A P :=
  (exists_lieDerivation x).choose

theorem lieDerivation_mul (x : L) (f g : SymmetricAlgebra A P) :
    lieDerivation P x (f * g) = f • lieDerivation P x g + g • lieDerivation P x f :=
  (exists_lieDerivation x).choose_spec.1 f g

theorem lieDerivation_algebraMap (x : L) (a : A) :
    lieDerivation P x (algebraMap A (SymmetricAlgebra A P) a) = algebraMap A _ ⁅x, a⁆ :=
  (exists_lieDerivation x).choose_spec.2.1 a

theorem lieDerivation_ι (x : L) (p : P) : lieDerivation P x (ι A P p) = ι A P ⁅x, p⁆ :=
  (exists_lieDerivation x).choose_spec.2.2 p

/-- A Lie–Rinehart ring acting on a module acts on the symmetric algebra by derivations. -/
noncomputable abbrev lieRingModule : LieRingModule L (SymmetricAlgebra A P) where
  bracket x f := lieDerivation P x f
  add_lie x y f := by
    refine eq_of_leibniz (D := lieDerivation P (x + y))
      (D' := fun f ↦ lieDerivation P x f + lieDerivation P y f) (map_add _)
      (fun f g ↦ by simp only [map_add]; abel) (lieDerivation_mul _)
      (fun f g ↦ by simp only [lieDerivation_mul, smul_add]; abel)
      (fun a ↦ by simp only [lieDerivation_algebraMap, add_lie, map_add])
      (fun p ↦ by simp only [lieDerivation_ι, add_lie, map_add]) f
  lie_add x := map_add (lieDerivation P x)
  leibniz_lie x y f := by
    refine sub_eq_iff_eq_add.1 (eq_of_leibniz (D' := lieDerivation P ⁅x, y⁆)
      (D := fun f ↦ lieDerivation P x (lieDerivation P y f) -
        lieDerivation P y (lieDerivation P x f))
      (fun f g ↦ by simp only [map_add]; abel) (map_add _)
      (fun f g ↦ by
        simp only [lieDerivation_mul, map_add, smul_eq_mul]
        ring) (lieDerivation_mul _)
      (fun a ↦ by simp only [lieDerivation_algebraMap, lie_lie, map_sub])
      (fun p ↦ by simp only [lieDerivation_ι, lie_lie, map_sub]) f)

attribute [local instance] lieRingModule

variable (x : L) (f g : SymmetricAlgebra A P) (a : A) (p : P)

/-- The Leibniz rule. -/
theorem lie_mul : ⁅x, f * g⁆ = f * ⁅x, g⁆ + g * ⁅x, f⁆ :=
  lieDerivation_mul x f g

@[simp]
theorem lie_algebraMap : ⁅x, algebraMap A (SymmetricAlgebra A P) a⁆ = algebraMap A _ ⁅x, a⁆ :=
  lieDerivation_algebraMap x a

@[simp]
theorem lie_ι : ⁅x, ι A P p⁆ = ι A P ⁅x, p⁆ :=
  lieDerivation_ι x p

/-- **The symmetric algebra of a flat connection is a flat connection.** -/
instance : IsFlatConnection A L (SymmetricAlgebra A P) where
  smul_lie a x f := by
    refine eq_of_leibniz (D := lieDerivation P (a • x)) (D' := fun f ↦ a • lieDerivation P x f)
      (map_add _) (fun f g ↦ by rw [map_add, smul_add]) (lieDerivation_mul _)
      (fun f g ↦ by
        simp only [lieDerivation_mul, smul_eq_mul, smul_add, mul_smul_comm])
      (fun b ↦ by
        rw [lieDerivation_algebraMap, lieDerivation_algebraMap, LieRinehartRing.lie_smul_eq_mul,
          map_mul, Algebra.smul_def])
      (fun p ↦ by rw [lieDerivation_ι, lieDerivation_ι, IsFlatConnection.smul_lie, map_smul]) f
  lie_smul x a f := by
    rw [Algebra.smul_def, lie_mul, lie_algebraMap, Algebra.smul_def, Algebra.smul_def, add_comm,
      mul_comm f]

end Connection

attribute [local instance] lieRingModule

section Degree

open Polynomial

variable (A P) in
/-- The homogeneous parts of an element of a symmetric algebra, as the coefficients of a
polynomial. -/
noncomputable def parts : SymmetricAlgebra A P →ₐ[A] (SymmetricAlgebra A P)[X] :=
  lift (LinearMap.mulLeft A X ∘ₗ (IsScalarTower.toAlgHom A (SymmetricAlgebra A P)
    (SymmetricAlgebra A P)[X]).toLinearMap ∘ₗ ι A P)

@[simp]
theorem parts_ι (p : P) : parts A P (ι A P p) = X * C (ι A P p) :=
  lift_ι_apply _ p

variable (A P) in
/-- The homogeneous part of an element of a symmetric algebra. -/
noncomputable def part (j : ℕ) : SymmetricAlgebra A P →ₗ[A] SymmetricAlgebra A P :=
  (lcoeff (SymmetricAlgebra A P) j).restrictScalars A ∘ₗ (parts A P).toLinearMap

theorem part_apply (j : ℕ) (f : SymmetricAlgebra A P) : part A P j f = (parts A P f).coeff j :=
  rfl

/-- An element is the sum of its homogeneous parts. -/
theorem sum_part (f : SymmetricAlgebra A P) : (parts A P f).eval 1 = f := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A (SymmetricAlgebra A P),
      algebraMap_eq, eval_C]
  | ι p => simp
  | mul f g hf hg => rw [map_mul, eval_mul, hf, hg]
  | add f g hf hg => rw [map_add, eval_add, hf, hg]

theorem part_mul (j : ℕ) (f g : SymmetricAlgebra A P) :
    part A P j (f * g) = ∑ i ∈ Finset.antidiagonal j, part A P i.1 f * part A P i.2 g := by
  rw [part_apply, map_mul, coeff_mul]
  rfl

theorem part_algebraMap (j : ℕ) (a : A) :
    part A P j (algebraMap A _ a) = if j = 0 then algebraMap A _ a else 0 := by
  rw [part_apply, AlgHom.commutes, IsScalarTower.algebraMap_apply A (SymmetricAlgebra A P),
    algebraMap_eq, coeff_C]

theorem part_ι (j : ℕ) (p : P) : part A P j (ι A P p) = if j = 1 then ι A P p else 0 := by
  rw [part_apply, parts_ι, coeff_mul_C, coeff_X, ite_mul, one_mul, zero_mul]
  simp only [eq_comm]

variable {L : Type w} [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRingModule L P] [IsFlatConnection A L P]

/-- The homogeneous parts are horizontal. -/
theorem part_lie (j : ℕ) (x : L) (f : SymmetricAlgebra A P) :
    part A P j ⁅x, f⁆ = ⁅x, part A P j f⁆ := by
  induction f using SymmetricAlgebra.induction generalizing j with
  | algebraMap a => rw [lie_algebraMap, part_algebraMap, part_algebraMap]; split_ifs <;> simp
  | ι p => rw [lie_ι, part_ι, part_ι]; split_ifs <;> simp
  | mul f g hf hg =>
    rw [lie_mul, mul_comm g, map_add, part_mul, part_mul, part_mul, lie_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf, hg, lie_mul, mul_comm (part A P i.2 g)]
  | add f g hf hg => rw [lie_add, map_add, map_add, hf, hg, lie_add]

end Degree

end SymmetricAlgebra
