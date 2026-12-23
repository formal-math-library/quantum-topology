import Canon.Lemmas.Subfactor.TensorPower
import Canon.Lemmas.Subfactor.GradedInclusion
import Canon.Lemmas.Subfactor.UnitBimodule
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Tensor powers over the scalars

For the subalgebra `⊥` of scalars of a complex algebra `M`, the tensor power `M ⊗_ℂ ⋯ ⊗_ℂ M` of
`Subfactor.TensorPowerSucc` is the tensor product over `ℂ`: the relations between neighbouring
factors hold already there.

The irreducible sub-bimodules of these tensor powers are lines when `M` has elements that right
multiplication maps to their multiples: the file classifies them for the scalars on both sides,
and for the scalars on the left and `M` on the right when two such elements have sum `1`.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-- Multiplying one factor of a pure tensor by a scalar. -/
theorem FreePower.tprod_update_smul (k : ℕ) (m : Fin (k + 1) → M) (j : Fin (k + 1)) (c : ℂ) :
    FreePower.tprod k (Function.update m j (c • m j)) = c • FreePower.tprod k m := by
  rw [FreePower.tprod, MultilinearMap.map_update_smul, Function.update_eq_self]
  rfl

/-- A pure tensor with a factor `0` vanishes. -/
theorem FreePower.tprod_eq_zero (k : ℕ) (m : Fin (k + 1) → M) (j : Fin (k + 1)) (h : m j = 0) :
    FreePower.tprod k m = 0 := by
  have h1 : PiTensorProduct.tprod ℂ m = 0 := MultilinearMap.map_coord_zero _ j h
  exact h1

/-- The form `x ⊗ y ↦ x.1 * y.2` on the tensor product of two copies of `ℂ × ℂ`. -/
noncomputable def FreePower.fstMulSnd : FreePower (ℂ × ℂ) 1 →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
    (fun i => if i = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ))

/-- The value of the form on a pure tensor. -/
theorem FreePower.fstMulSnd_tprod (m : Fin 2 → ℂ × ℂ) :
    FreePower.fstMulSnd (FreePower.tprod 1 m) = (m 0).1 * (m 1).2 :=
  (PiTensorProduct.lift.tprod m).trans (by simp [Fin.prod_univ_two])

/-- Over the scalars there is nothing to divide out. -/
theorem balancing_bot (k : ℕ) : balancing (⊥ : Subalgebra ℂ M) k = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨m, i, ⟨n, hn⟩, rfl⟩
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hn
  have h1 : m i.castSucc * algebraMap ℂ M c = c • m i.castSucc := by
    rw [← Algebra.commutes, Algebra.smul_def]
  have h2 : algebraMap ℂ M c * m i.succ = c • m i.succ := by
    rw [Algebra.smul_def]
  rw [h1, h2, FreePower.tprod_update_smul, FreePower.tprod_update_smul, sub_self]

namespace TensorPowerSucc

/-- Over the scalars, different tensors have different classes. -/
theorem mk_bot_injective (k : ℕ) :
    Function.Injective (TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) k) := by
  intro x y h
  have h1 : x - y ∈ balancing (⊥ : Subalgebra ℂ M) k := (Submodule.Quotient.eq _).1 h
  rw [balancing_bot] at h1
  exact sub_eq_zero.1 h1

/-- The tensor power over the scalars, as a complex vector space, is the tensor product over
`ℂ`. -/
noncomputable def botEquiv (k : ℕ) :
    FreePower M k ≃ₗ[ℂ] TensorPowerSucc (⊥ : Subalgebra ℂ M) k :=
  LinearEquiv.ofBijective ((TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) k).restrictScalars ℂ)
    ⟨mk_bot_injective k, mk_surjective ⊥ k⟩

end TensorPowerSucc

/-- The dimension of the tensor product of `k + 1` copies of a finite-dimensional algebra. -/
theorem FreePower.finrank_eq [Module.Finite ℂ M] (k : ℕ) :
    Module.finrank ℂ (FreePower M k) = Module.finrank ℂ M ^ (k + 1) := by
  have h := Module.finrank_eq_card_basis
    (Basis.piTensorProduct fun _ : Fin (k + 1) => Module.finBasis ℂ M)
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin] at h
  exact h

/-- The dimension of the tensor power over the scalars of a finite-dimensional algebra. -/
theorem TensorPowerSucc.finrank_bot [Module.Finite ℂ M] (k : ℕ) :
    Module.finrank ℂ (TensorPowerSucc (⊥ : Subalgebra ℂ M) k) = Module.finrank ℂ M ^ (k + 1) := by
  rw [← (TensorPowerSucc.botEquiv (M := M) k).finrank_eq, FreePower.finrank_eq]

/-! ### Modules on which a ring acts by scalars -/

section ScalarAction

variable {E : Type*} [Ring E] [Algebra ℂ E] {X : Type*} [AddCommGroup X] [Module ℂ X] [Module E X]
  [IsScalarTower ℂ E X] {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [Module E Y]
  [IsScalarTower ℂ E Y]

/-- A complex vector space spanned by one nonzero vector is a copy of `ℂ`. -/
noncomputable def lineEquiv (x : X) (hx : ∀ x' : X, ∃ c : ℂ, x' = c • x) (hx0 : x ≠ 0) :
    ℂ ≃ₗ[ℂ] X :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ X x)
    ⟨fun a b hab => by
      have h1 : (a - b) • x = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.2 hab
      exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hx0),
    fun x' => (hx x').imp fun c hc => hc.symm⟩

/-- The copy of `ℂ` sends `c` to `c • x`. -/
theorem lineEquiv_apply (x : X) (hx : ∀ x' : X, ∃ c : ℂ, x' = c • x) (hx0 : x ≠ 0) (c : ℂ) :
    lineEquiv x hx hx0 c = c • x :=
  rfl

/-- Two lines on which a ring acts through the same scalars are isomorphic as modules, by an
isomorphism that matches the generators. -/
theorem exists_linearEquiv_of_smul_eq (x : X) (y : Y) (hx : ∀ x' : X, ∃ c : ℂ, x' = c • x)
    (hy : ∀ y' : Y, ∃ c : ℂ, y' = c • y) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h : ∀ ε : E, ∃ c : ℂ, ε • x = c • x ∧ ε • y = c • y) : ∃ f : X ≃ₗ[E] Y, f x = y := by
  have h1 : (lineEquiv x hx hx0).symm x = 1 := by
    rw [LinearEquiv.symm_apply_eq, lineEquiv_apply, one_smul]
  have h2 : ((lineEquiv x hx hx0).symm.trans (lineEquiv y hy hy0)) x = y := by
    rw [LinearEquiv.trans_apply, h1, lineEquiv_apply, one_smul]
  refine ⟨{ (lineEquiv x hx hx0).symm.trans (lineEquiv y hy hy0) with
    map_smul' := fun ε x' => ?_ }, h2⟩
  obtain ⟨d, rfl⟩ := hx x'
  obtain ⟨c, hcx, hcy⟩ := h ε
  change ((lineEquiv x hx hx0).symm.trans (lineEquiv y hy hy0)) (ε • d • x) =
    ε • ((lineEquiv x hx hx0).symm.trans (lineEquiv y hy hy0)) (d • x)
  rw [smul_algebra_smul_comm, hcx, map_smul, map_smul, map_smul, h2, smul_algebra_smul_comm d ε y,
    hcy]

/-- Between two lines on which a ring acts through the same scalars, the module maps form a
space of dimension one. -/
theorem finrank_linearMap_eq_one_of_smul_eq (x : X) (y : Y) (hx : ∀ x' : X, ∃ c : ℂ, x' = c • x)
    (hy : ∀ y' : Y, ∃ c : ℂ, y' = c • y) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h : ∀ ε : E, ∃ c : ℂ, ε • x = c • x ∧ ε • y = c • y) :
    Module.finrank ℂ (X →ₗ[E] Y) = 1 := by
  obtain ⟨f, hf⟩ := exists_linearEquiv_of_smul_eq x y hx hy hx0 hy0 h
  refine ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ (X →ₗ[E] Y) f.toLinearMap)
    ⟨fun a b hab => ?_, fun g => ?_⟩).finrank_eq).symm.trans (CommSemiring.finrank_self ℂ)
  · have h1 := congrArg (fun g : X →ₗ[E] Y => g x) hab
    simp only [LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      hf] at h1
    have h2 : (a - b) • y = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.2 h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hy0)
  · obtain ⟨c, hc⟩ := hy (g x)
    refine ⟨c, LinearMap.ext fun x' => ?_⟩
    obtain ⟨d, rfl⟩ := hx x'
    simp only [LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, LinearEquiv.coe_coe]
    have h1 : f (d • x) = d • f x := f.toLinearMap.map_smul_of_tower d x
    have h2 : g (d • x) = d • g x := g.map_smul_of_tower d x
    rw [h1, h2, hf, hc, smul_comm]

end ScalarAction

/-! ### Lines in the tensor powers over the scalars -/

section Line

variable {M : Type u} [Ring M] [Algebra ℂ M]

namespace TensorPowerSucc

/-- If right multiplication by the elements of `Q` acts on two vectors of tensor powers over the
scalars through the same scalars, then so does the whole enveloping algebra of the scalars and
`Q`. -/
theorem exists_smul_eq_smul_pair (Q : Subalgebra ℂ M) {k l : ℕ}
    (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) k) (y' : TensorPowerSucc (⊥ : Subalgebra ℂ M) l)
    (h : ∀ m ∈ Q, ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y ∧ ((1 : M) ⊗ₜ[ℂ] op m) • y' = c • y')
    (ε : ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) : ∃ c : ℂ, ε • y = c • y ∧ ε • y' = c • y' := by
  induction ε using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · rw [zero_smul (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) y, zero_smul]
    · rw [zero_smul (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) y', zero_smul]
  | tmul a b =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 ha
    obtain ⟨c, hc, hc'⟩ := h (unop b : Q) (unop b).2
    have key : ∀ {j : ℕ} (z : TensorPowerSucc (⊥ : Subalgebra ℂ M) j),
        ((⟨algebraMap ℂ M r, ha⟩ : (⊥ : Subalgebra ℂ M)) ⊗ₜ[ℂ] b :
          ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) • z =
        r • (((1 : M) ⊗ₜ[ℂ] op ((unop b : Q) : M)) • z) := by
      intro j z
      have h1 : ((⟨algebraMap ℂ M r, ha⟩ : (⊥ : Subalgebra ℂ M)) ⊗ₜ[ℂ] b :
          ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) • z =
          ((algebraMap ℂ M r) ⊗ₜ[ℂ] op ((unop b : Q) : M)) • z := rfl
      rw [h1, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', smul_assoc]
    refine ⟨r * c, ?_, ?_⟩
    · rw [key, hc, smul_smul]
    · rw [key, hc', smul_smul]
  | add ε₁ ε₂ h₁ h₂ =>
    obtain ⟨c₁, h₁, h₁'⟩ := h₁
    obtain ⟨c₂, h₂, h₂'⟩ := h₂
    refine ⟨c₁ + c₂, ?_, ?_⟩
    · rw [add_smul ε₁ ε₂ y, h₁, h₂, add_smul]
    · rw [add_smul ε₁ ε₂ y', h₁', h₂', add_smul]

/-- The complex line spanned by a vector `y` of a tensor power over the scalars, on which right
multiplication by `Q` acts by scalars: a sub-bimodule, with the scalars on the left and `Q` on
the right. -/
noncomputable def line (Q : Subalgebra ℂ M) {k : ℕ} (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) k)
    (hy : ∀ m ∈ Q, ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y) :
    Submodule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc (⊥ : Subalgebra ℂ M) k) where
  carrier := {x | ∃ c : ℂ, x = c • y}
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, (add_smul c d y).symm⟩
  zero_mem' := ⟨0, (zero_smul ℂ y).symm⟩
  smul_mem' := by
    rintro ε _ ⟨c, rfl⟩
    obtain ⟨d, hd, -⟩ := exists_smul_eq_smul_pair Q y y
      (fun m hm => (hy m hm).imp fun c hc => ⟨hc, hc⟩) ε
    exact ⟨c * d, by rw [smul_algebra_smul_comm, hd, smul_smul]⟩

/-- The elements of the line are the multiples of its generator. -/
theorem mem_line_iff (Q : Subalgebra ℂ M) {k : ℕ} (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) k)
    (hy : ∀ m ∈ Q, ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y)
    (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) k) : x ∈ line Q y hy ↔ ∃ c : ℂ, x = c • y :=
  Iff.rfl

/-- The generator lies in the line. -/
theorem self_mem_line (Q : Subalgebra ℂ M) {k : ℕ} (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) k)
    (hy : ∀ m ∈ Q, ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y) : y ∈ line Q y hy :=
  ⟨1, (one_smul ℂ y).symm⟩

/-- A sub-bimodule that contains a nonzero vector of a line contains the line. -/
theorem line_le_of_mem (Q : Subalgebra ℂ M) {k : ℕ} (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) k)
    (hy : ∀ m ∈ Q, ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y)
    (T : Submodule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc (⊥ : Subalgebra ℂ M) k))
    {c : ℂ} (hc : c ≠ 0) (h : c • y ∈ T) : line Q y hy ≤ T := by
  rintro _ ⟨d, rfl⟩
  have h1 : (d * c⁻¹) • c • y ∈ T := T.smul_of_tower_mem (d * c⁻¹) h
  rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one] at h1

/-- The line spanned by a nonzero vector is an irreducible bimodule. -/
theorem isSimpleModule_line (Q : Subalgebra ℂ M) {k : ℕ}
    (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) k)
    (hy : ∀ m ∈ Q, ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y) (hy0 : y ≠ 0) :
    IsSimpleModule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (line Q y hy) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => hy0 ?_, fun T hT => ?_⟩
  · have h1 := self_mem_line Q y hy
    rwa [h, Submodule.mem_bot] at h1
  · by_contra hne
    obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff T).1 hne
    obtain ⟨c, rfl⟩ := hT.le hxT
    have hc : c ≠ 0 := by
      rintro rfl
      exact hx0 (zero_smul ℂ y)
    exact hT.not_ge (line_le_of_mem Q y hy T hc hxT)

/-- An irreducible sub-bimodule that contains a nonzero vector on which right multiplication
acts by scalars is the line of this vector. -/
theorem eq_line_of_isSimpleModule (Q : Subalgebra ℂ M) {k : ℕ}
    (S : Submodule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc (⊥ : Subalgebra ℂ M) k))
    (hS : IsSimpleModule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) S)
    (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) k)
    (hy : ∀ m ∈ Q, ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y) (hy0 : y ≠ 0) (hyS : y ∈ S) :
    S = line Q y hy := by
  have hatom := isSimpleModule_iff_isAtom.1 hS
  have h1 : line Q y hy ≤ S := by
    rintro _ ⟨d, rfl⟩
    exact S.smul_of_tower_mem d hyS
  rcases hatom.le_iff.1 h1 with h2 | h2
  · exact (hy0 ((Submodule.mem_bot _).1 (h2 ▸ self_mem_line Q y hy))).elim
  · exact h2.symm

/-- Two lines on which right multiplication acts through the same scalars are isomorphic
bimodules. -/
theorem nonempty_linearEquiv_line (Q : Subalgebra ℂ M) {k l : ℕ}
    (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) k) (y' : TensorPowerSucc (⊥ : Subalgebra ℂ M) l)
    (h : ∀ m ∈ Q, ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y ∧ ((1 : M) ⊗ₜ[ℂ] op m) • y' = c • y')
    (hy0 : y ≠ 0) (hy0' : y' ≠ 0) :
    Nonempty (line Q y (fun m hm => (h m hm).imp fun _ hc => hc.1) ≃ₗ[
      ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ]
        line Q y' (fun m hm => (h m hm).imp fun _ hc => hc.2)) := by
  obtain ⟨f, -⟩ := exists_linearEquiv_of_smul_eq
    (E := ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ)
    (⟨y, self_mem_line Q y _⟩ : line Q y (fun m hm => (h m hm).imp fun _ hc => hc.1))
    (⟨y', self_mem_line Q y' _⟩ : line Q y' (fun m hm => (h m hm).imp fun _ hc => hc.2))
    (fun x' => by
      obtain ⟨c, hc⟩ := x'.2
      exact ⟨c, Subtype.ext hc⟩)
    (fun x' => by
      obtain ⟨c, hc⟩ := x'.2
      exact ⟨c, Subtype.ext hc⟩)
    (fun h0 => hy0 (congrArg Subtype.val h0))
    (fun h0 => hy0' (congrArg Subtype.val h0))
    (fun ε => by
      obtain ⟨c, hc, hc'⟩ := exists_smul_eq_smul_pair Q y y' h ε
      exact ⟨c, Subtype.ext hc, Subtype.ext hc'⟩)
  exact ⟨f⟩

/-- Two lines are not isomorphic when right multiplication by some element fixes the generator
of the first one and kills the generator of the second one. -/
theorem not_nonempty_linearEquiv_line (Q : Subalgebra ℂ M) {k l : ℕ}
    (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) k) (y' : TensorPowerSucc (⊥ : Subalgebra ℂ M) l)
    (hy : ∀ m ∈ Q, ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y)
    (hy' : ∀ m ∈ Q, ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y' = c • y') (hy0 : y ≠ 0) {m : M}
    (hm : m ∈ Q) (h1 : ((1 : M) ⊗ₜ[ℂ] op m) • y = y) (h2 : ((1 : M) ⊗ₜ[ℂ] op m) • y' = 0) :
    ¬ Nonempty (line Q y hy ≃ₗ[↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ] line Q y' hy') := by
  rintro ⟨f⟩
  have h3 : (((1 : (⊥ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (⟨m, hm⟩ : Q) :
      ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) • (⟨y, self_mem_line Q y hy⟩ : line Q y hy)) =
      ⟨y, self_mem_line Q y hy⟩ := Subtype.ext h1
  obtain ⟨c, hc⟩ := (f ⟨y, self_mem_line Q y hy⟩).2
  have h4 : (((1 : (⊥ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (⟨m, hm⟩ : Q) :
      ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) • f ⟨y, self_mem_line Q y hy⟩) = 0 := by
    refine Subtype.ext ?_
    change ((1 : M) ⊗ₜ[ℂ] op m) • ((f ⟨y, self_mem_line Q y hy⟩ : line Q y' hy') :
      TensorPowerSucc (⊥ : Subalgebra ℂ M) l) = 0
    rw [hc, smul_algebra_smul_comm, h2, smul_zero]
  have h5 : f ⟨y, self_mem_line Q y hy⟩ = 0 := by
    rw [← h3, map_smul, h4]
  exact hy0 (congrArg Subtype.val (f.injective (h5.trans (map_zero f).symm)))

/-! ### Irreducible bimodules over the scalars -/

/-- Right multiplication by a scalar of `M` acts as this scalar on all tensor powers. -/
theorem exists_smul_eq_smul_pair_bot {k l : ℕ} (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) k)
    (y' : TensorPowerSucc (⊥ : Subalgebra ℂ M) l) (m : M) (hm : m ∈ (⊥ : Subalgebra ℂ M)) :
    ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y ∧ ((1 : M) ⊗ₜ[ℂ] op m) • y' = c • y' := by
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hm
  have key : ∀ {j : ℕ} (z : TensorPowerSucc (⊥ : Subalgebra ℂ M) j),
      ((1 : M) ⊗ₜ[ℂ] op (algebraMap ℂ M c)) • z = c • z := by
    intro j z
    rw [Algebra.algebraMap_eq_smul_one, op_smul, TensorProduct.tmul_smul, smul_assoc]
    exact congrArg (c • ·) (one_smul (M ⊗[ℂ] Mᵐᵒᵖ) z)
  exact ⟨c, key y, key y'⟩

/-- The sub-bimodule generated by `1` over the scalars on both sides consists of the multiples of
the class of `1`. -/
theorem mem_span_mk_one_bot_iff (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) :
    x ∈ Submodule.span (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1} ↔
      ∃ c : ℂ, x = c • TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1 := by
  rw [mem_span_mk_one_iff]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 h
    refine ⟨c, (zeroEquiv (⊥ : Subalgebra ℂ M)).injective ?_⟩
    rw [map_smul, zeroEquiv_mk_one, ← hc, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨c, rfl⟩
    rw [map_smul, zeroEquiv_mk_one, ← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ c

/-- In a nontrivial algebra the class of `1` in the tensor power with one factor is not zero. -/
theorem mk_zero_one_ne_zero [Nontrivial M] (N : Subalgebra ℂ M) : TensorPowerSucc.mk N 0 1 ≠ 0 := by
  intro h
  have h1 := zeroEquiv_mk_one N
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Over the scalars on both sides, every irreducible sub-bimodule of a tensor power is
isomorphic to the bimodule generated by `1`. -/
theorem nonempty_linearEquiv_span_mk_one_bot [Nontrivial M] {k : ℕ}
    (S : Submodule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) k))
    (hS : IsSimpleModule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ) S) :
    Nonempty (S ≃ₗ[↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ]
      Submodule.span (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1}) := by
  have hatom := isSimpleModule_iff_isAtom.1 hS
  obtain ⟨y, hyS, hy0⟩ := (Submodule.ne_bot_iff S).1 hatom.1
  have hy : ∀ m ∈ (⊥ : Subalgebra ℂ M), ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • y = c • y :=
    fun m hm => (exists_smul_eq_smul_pair_bot y y m hm).imp fun _ hc => hc.1
  have hSy := eq_line_of_isSimpleModule ⊥ S hS y hy hy0 hyS
  obtain ⟨f, -⟩ := exists_linearEquiv_of_smul_eq
    (E := ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
    (⟨y, hyS⟩ : S)
    (⟨TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1, Submodule.subset_span rfl⟩ :
      Submodule.span (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1})
    (fun x' => by
      have h1 : (x' : TensorPowerSucc (⊥ : Subalgebra ℂ M) k) ∈ line ⊥ y hy := hSy ▸ x'.2
      obtain ⟨c, hc⟩ := h1
      exact ⟨c, Subtype.ext hc⟩)
    (fun x' => by
      obtain ⟨c, hc⟩ := (mem_span_mk_one_bot_iff _).1 x'.2
      exact ⟨c, Subtype.ext hc⟩)
    (fun h0 => hy0 (congrArg Subtype.val h0))
    (fun h0 => mk_zero_one_ne_zero ⊥ (congrArg Subtype.val h0))
    (fun ε => by
      obtain ⟨c, hc, hc'⟩ := exists_smul_eq_smul_pair ⊥ y
        (TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1)
        (exists_smul_eq_smul_pair_bot y _) ε
      exact ⟨c, Subtype.ext hc, Subtype.ext hc'⟩)
  exact ⟨f⟩

/-- The bimodule generated by `1` over the scalars on both sides is irreducible. -/
theorem isSimpleModule_span_mk_one_bot [Nontrivial M] :
    IsSimpleModule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
      (Submodule.span (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1}) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => mk_zero_one_ne_zero (⊥ : Subalgebra ℂ M) ?_, fun T hT => ?_⟩
  · have h1 : TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1 ∈
        Submodule.span (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
          {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1} := Submodule.subset_span rfl
    rwa [h, Submodule.mem_bot] at h1
  · by_contra hne
    obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff T).1 hne
    obtain ⟨c, rfl⟩ := (mem_span_mk_one_bot_iff x).1 (hT.le hxT)
    have hc : c ≠ 0 := by
      rintro rfl
      exact hx0 (zero_smul ℂ _)
    refine hT.not_ge (Submodule.span_le.2 ?_)
    rintro _ rfl
    have h1 : c⁻¹ • c • TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1 ∈ T :=
      T.smul_of_tower_mem c⁻¹ hxT
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1

/-! ### Lines given by elements of the algebra -/

/-- If right multiplication maps `e` to its multiples, then it acts by scalars on `e` seen in
the tensor power with one factor. -/
theorem exists_smul_incl_eq (e : M) (h : ∀ m : M, ∃ c : ℂ, e * m = c • e) (m : M) :
    ∃ c : ℂ, ((1 : M) ⊗ₜ[ℂ] op m) • incl (⊥ : Subalgebra ℂ M) 0 e =
      c • incl (⊥ : Subalgebra ℂ M) 0 e := by
  obtain ⟨c, hc⟩ := h m
  exact ⟨c, by rw [← incl_zero_mul_mul, one_mul, hc, map_smul]⟩

/-- The line of an element `e` of `M` that right multiplication maps to its multiples: the
multiples of `e` in the tensor power with one factor, a bimodule with the scalars on the left and
`M` on the right. -/
noncomputable abbrev lineOf (e : M) (h : ∀ m : M, ∃ c : ℂ, e * m = c • e) :
    Submodule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) :=
  line ⊤ (incl (⊥ : Subalgebra ℂ M) 0 e) (fun m _ => exists_smul_incl_eq e h m)

/-- The element `e` lies in its line. -/
theorem incl_mem_lineOf (e : M) (h : ∀ m : M, ∃ c : ℂ, e * m = c • e) :
    incl (⊥ : Subalgebra ℂ M) 0 e ∈ lineOf e h :=
  self_mem_line ⊤ _ _

/-- The line of a nonzero element is an irreducible bimodule. -/
theorem isSimpleModule_lineOf (e : M) (h : ∀ m : M, ∃ c : ℂ, e * m = c • e) (he : e ≠ 0) :
    IsSimpleModule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (lineOf e h) :=
  isSimpleModule_line ⊤ _ _ fun h0 => he (incl_zero_injective (h0.trans (map_zero _).symm))

/-- An irreducible sub-bimodule, over the scalars on the left and `M` on the right, that right
multiplication by `e` does not kill is isomorphic to the line of `e`, when right multiplication
maps `e` to its multiples. -/
theorem nonempty_linearEquiv_line_incl (e : M) (h : ∀ m : M, ∃ c : ℂ, e * m = c • e) (he : e ≠ 0)
    {k : ℕ}
    (S : Submodule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) k))
    (hS : IsSimpleModule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S)
    {x : TensorPowerSucc (⊥ : Subalgebra ℂ M) k} (hxS : x ∈ S)
    (hx : ((1 : M) ⊗ₜ[ℂ] op e) • x ≠ 0) :
    Nonempty (S ≃ₗ[↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      lineOf e h) := by
  have hpair : ∀ m ∈ (⊤ : Subalgebra ℂ M), ∃ c : ℂ,
      ((1 : M) ⊗ₜ[ℂ] op m) • (((1 : M) ⊗ₜ[ℂ] op e) • x) = c • (((1 : M) ⊗ₜ[ℂ] op e) • x) ∧
      ((1 : M) ⊗ₜ[ℂ] op m) • incl (⊥ : Subalgebra ℂ M) 0 e =
        c • incl (⊥ : Subalgebra ℂ M) 0 e := by
    intro m _
    obtain ⟨c, hc⟩ := h m
    refine ⟨c, ?_, by rw [← incl_zero_mul_mul, one_mul, hc, map_smul]⟩
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul, hc, op_smul,
      TensorProduct.tmul_smul, smul_assoc]
  have hyS : ((1 : M) ⊗ₜ[ℂ] op e) • x ∈ S :=
    tmul_smul_mem ⊥ ⊥ ⊤ S (Subalgebra.one_mem _) Algebra.mem_top hxS
  have hSy := eq_line_of_isSimpleModule ⊤ S hS _
    (fun m hm => (hpair m hm).imp fun _ hc => hc.1) hx hyS
  have hincl : incl (⊥ : Subalgebra ℂ M) 0 e ≠ 0 := fun h0 =>
    he (incl_zero_injective (h0.trans (map_zero _).symm))
  obtain ⟨f⟩ := nonempty_linearEquiv_line ⊤ _ _ hpair hx hincl
  rw [hSy]
  exact ⟨f⟩

/-- For two elements `e₁` and `e₂` with sum `1` that right multiplication maps to their
multiples, every irreducible sub-bimodule, over the scalars on the left and `M` on the right,
of a tensor power over the scalars is isomorphic to the line of `e₁` or to the line of `e₂`. -/
theorem nonempty_linearEquiv_line_incl_or (e₁ e₂ : M) (h₁ : ∀ m : M, ∃ c : ℂ, e₁ * m = c • e₁)
    (h₂ : ∀ m : M, ∃ c : ℂ, e₂ * m = c • e₂) (hsum : e₁ + e₂ = 1) (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    {k : ℕ}
    (S : Submodule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) k))
    (hS : IsSimpleModule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S) :
    Nonempty (S ≃ₗ[↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
        lineOf e₁ h₁) ∨
      Nonempty (S ≃ₗ[↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
        lineOf e₂ h₂) := by
  have hatom := isSimpleModule_iff_isAtom.1 hS
  obtain ⟨x, hxS, hx0⟩ := (Submodule.ne_bot_iff S).1 hatom.1
  have h3 : ((1 : M) ⊗ₜ[ℂ] op e₁) • x + ((1 : M) ⊗ₜ[ℂ] op e₂) • x = x := by
    rw [← add_smul, ← TensorProduct.tmul_add, ← op_add, hsum, op_one]
    exact one_smul (M ⊗[ℂ] Mᵐᵒᵖ) x
  by_cases h4 : ((1 : M) ⊗ₜ[ℂ] op e₁) • x = 0
  · right
    refine nonempty_linearEquiv_line_incl e₂ h₂ he₂ S hS hxS fun h5 => hx0 ?_
    rw [← h3, h4, h5, add_zero]
  · left
    exact nonempty_linearEquiv_line_incl e₁ h₁ he₁ S hS hxS h4

/-- The lines of two elements `e` and `e'` with `e * e = e` and `e' * e = 0` are not isomorphic
bimodules. -/
theorem not_nonempty_linearEquiv_line_incl (e e' : M) (h : ∀ m : M, ∃ c : ℂ, e * m = c • e)
    (h' : ∀ m : M, ∃ c : ℂ, e' * m = c • e') (he : e ≠ 0) (hee : e * e = e) (he'e : e' * e = 0) :
    ¬ Nonempty (lineOf e h ≃ₗ[
      ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      lineOf e' h') := by
  refine not_nonempty_linearEquiv_line ⊤ _ _ _ _ (fun h0 => he (incl_zero_injective
    (h0.trans (map_zero _).symm))) (Algebra.mem_top (x := e)) ?_ ?_
  · rw [← incl_zero_mul_mul, one_mul, hee]
  · rw [← incl_zero_mul_mul, one_mul, he'e, map_zero]

end TensorPowerSucc

end Line

end Subfactor
