import Canon.Lemmas.Subfactor.ScalarInclusion
import Canon.Lemmas.LinearAlgebra.FinrankLinearMap
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The scalars in an algebra with matrix units

Let `M` be a complex algebra with a system of matrix units `E i j`, such as a matrix algebra, and
suppose that the corner `E i₀ i₀ * M * E i₀ i₀` consists of the multiples of `E i₀ i₀`. The file
classifies the irreducible sub-bimodules of the tensor powers of `M` over the subalgebra `⊥` of
scalars, for the four choices of the algebras on the two sides.

* With the scalars on the left and `M` on the right, the sub-bimodules are the right
  `M`-submodules; the irreducible ones are all isomorphic to the right ideal of `E i₀ i₀`, the
  row bimodule. The space of maps of bimodules over the scalars from the row bimodule to the
  bimodule of the scalars has dimension the number of indices.
* With `M` on the left and the scalars on the right, the irreducible ones are all isomorphic to
  the left ideal of `E i₀ i₀`, the column bimodule.
* With `M` on both sides, the irreducible ones are all isomorphic to `M`. The space of maps of
  bimodules, with `M` on the left and the scalars on the right, from `M` to the column bimodule
  has dimension the number of indices.

The case of the scalars on both sides is in `Canon.Lemmas.Subfactor.ScalarInclusion`.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

namespace TensorPowerSucc

section RightAction

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-- Over the scalars on the left, every element of the enveloping algebra acts on the tensor
powers as right multiplication by one element of the algebra on the right. -/
theorem exists_smul_eq_tmul_op (Q : Subalgebra ℂ M)
    (ε : ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) :
    ∃ m ∈ Q, ∀ {k : ℕ} (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) k),
      ε • x = ((1 : M) ⊗ₜ[ℂ] op m) • x := by
  induction ε using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, Q.zero_mem, fun {k} x => ?_⟩
    rw [zero_smul (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) x, op_zero, TensorProduct.tmul_zero]
    exact (zero_smul (M ⊗[ℂ] Mᵐᵒᵖ) x).symm
  | tmul a b =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 ha
    refine ⟨r • ((unop b : Q) : M), Q.smul_mem (unop b).2 r, fun {k} x => ?_⟩
    have h1 : ((⟨algebraMap ℂ M r, ha⟩ : (⊥ : Subalgebra ℂ M)) ⊗ₜ[ℂ] b :
        ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) • x =
        ((algebraMap ℂ M r) ⊗ₜ[ℂ] op ((unop b : Q) : M)) • x := rfl
    rw [h1, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', op_smul,
      TensorProduct.tmul_smul]
  | add ε₁ ε₂ h₁ h₂ =>
    obtain ⟨m₁, hm₁, h₁⟩ := h₁
    obtain ⟨m₂, hm₂, h₂⟩ := h₂
    refine ⟨m₁ + m₂, Q.add_mem hm₁ hm₂, fun {k} x => ?_⟩
    rw [add_smul ε₁ ε₂ x, h₁, h₂, op_add, TensorProduct.tmul_add, add_smul]

/-- Right multiplication by a product is right multiplication by the first factor, followed by
right multiplication by the second one. -/
theorem tmul_op_mul_smul {N : Subalgebra ℂ M} {k : ℕ} (a b : M) (x : TensorPowerSucc N k) :
    ((1 : M) ⊗ₜ[ℂ] op (a * b)) • x = ((1 : M) ⊗ₜ[ℂ] op b) • ((1 : M) ⊗ₜ[ℂ] op a) • x := by
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul]

/-- The right ideal `e M` of an element `e`, as a sub-bimodule of `M` with the scalars on the
left and `M` on the right: the sub-bimodule that `e` generates. -/
noncomputable def rightIdealOf (e : M) :
    Submodule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) :=
  Submodule.span (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
    {incl (⊥ : Subalgebra ℂ M) 0 e}

/-- The right ideal of `e` consists of the products `e * m`. -/
theorem mem_rightIdealOf_iff (e : M) (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) :
    x ∈ rightIdealOf e ↔ ∃ m : M, x = incl (⊥ : Subalgebra ℂ M) 0 (e * m) := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain rfl := hx
      exact ⟨1, by rw [mul_one]⟩
    | zero => exact ⟨0, by rw [mul_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨m', rfl⟩ := hy
      exact ⟨m + m', by rw [mul_add, map_add]⟩
    | smul ε x _ hx =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨m', -, h⟩ := exists_smul_eq_tmul_op ⊤ ε
      refine ⟨m * m', ?_⟩
      rw [h (k := 0), ← incl_zero_mul_mul, one_mul, mul_assoc]
  · rintro ⟨m, rfl⟩
    have h := tmul_smul_mem ⊥ ⊥ ⊤ (rightIdealOf e) (Subalgebra.one_mem _)
      (Algebra.mem_top (x := m)) (Submodule.subset_span rfl)
    rwa [← incl_zero_mul_mul, one_mul] at h

end RightAction

end TensorPowerSucc

/-! ### Modules on which a ring acts by scalars -/

section ScalarAction

variable {E : Type*} [Ring E] [Algebra ℂ E] {X : Type*} [AddCommGroup X] [Module ℂ X] [Module E X]
  [IsScalarTower ℂ E X] {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [Module E Y]
  [IsScalarTower ℂ E Y]

/-- If a ring acts on two complex vector spaces through the same scalars, then the module maps
between them are the complex linear maps: the two spaces of maps have the same dimension. -/
theorem finrank_linearMap_eq_of_smul_eq
    (h : ∀ (ε : E) (x : X) (y : Y), ∃ c : ℂ, ε • x = c • x ∧ ε • y = c • y) :
    Module.finrank ℂ (X →ₗ[E] Y) = Module.finrank ℂ (X →ₗ[ℂ] Y) := by
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    ({ toFun := fun g => g.restrictScalars ℂ
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (X →ₗ[E] Y) →ₗ[ℂ] (X →ₗ[ℂ] Y))
    ⟨fun g g' hgg => ?_, fun g => ?_⟩)
  · ext x
    exact congrArg (fun φ : X →ₗ[ℂ] Y => φ x) hgg
  · refine ⟨{ toFun := g, map_add' := g.map_add, map_smul' := fun ε x => ?_ }, ?_⟩
    · obtain ⟨c, hc, hc'⟩ := h ε x (g x)
      simp only [RingHom.id_apply]
      rw [hc, hc', map_smul]
    · ext x
      rfl

end ScalarAction

/-! ### Algebras with matrix units -/

namespace TensorPowerSucc

section MatrixUnits

variable {M : Type u} [Ring M] [Algebra ℂ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → ι → M) (i₀ : ι)

/-- In an algebra with matrix units `E i j` whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, every product `E i₀ i₀ * m` is a combination of the units `E i₀ j` of the row `i₀`. -/
theorem exists_mul_eq_sum_smul
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (m : M) :
    ∃ c : ι → ℂ, (∀ j, E i₀ i₀ * m * E j i₀ = c j • E i₀ i₀) ∧
      E i₀ i₀ * m = ∑ j, c j • E i₀ j := by
  choose c hc using fun j => hcorner (m * E j i₀)
  have h1 : ∀ j, E i₀ i₀ * m * E j i₀ = c j • E i₀ i₀ := fun j => by
    have h2 : E j i₀ * E i₀ i₀ = E j i₀ := by rw [hmul, if_pos rfl]
    rw [← hc j, mul_assoc (E i₀ i₀) (m * E j i₀), mul_assoc m, h2, mul_assoc]
  refine ⟨c, h1, ?_⟩
  calc E i₀ i₀ * m = E i₀ i₀ * m * ∑ j, E j j := by rw [hsum, mul_one]
    _ = ∑ j, E i₀ i₀ * m * E j j := Finset.mul_sum _ _ _
    _ = ∑ j, c j • E i₀ j := Finset.sum_congr rfl fun j _ => by
        have h2 : E j j = E j i₀ * E i₀ j := by rw [hmul, if_pos rfl]
        rw [h2, ← mul_assoc, h1, smul_mul_assoc, hmul, if_pos rfl]

/-- In an algebra with matrix units whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, the right ideal of `E i₀ i₀` is an irreducible bimodule, with the scalars on the left
and the algebra on the right. -/
theorem isSimpleModule_rightIdealOf
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0) :
    IsSimpleModule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (rightIdealOf (E i₀ i₀)) := by
  have he : incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀) ≠ 0 := fun h0 =>
    hne (incl_zero_injective (h0.trans (map_zero _).symm))
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => he ?_, fun T hT => ?_⟩
  · have h1 : incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀) ∈ rightIdealOf (E i₀ i₀) :=
      Submodule.subset_span rfl
    rwa [h, Submodule.mem_bot] at h1
  · by_contra hne'
    obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff T).1 hne'
    obtain ⟨m, rfl⟩ := (mem_rightIdealOf_iff _ x).1 (hT.le hxT)
    obtain ⟨c, hc, hm⟩ := exists_mul_eq_sum_smul E i₀ hmul hsum hcorner m
    have hj : ∃ j, c j ≠ 0 := by
      by_contra hall
      have hall' : ∀ j, c j = 0 := fun j => by_contra fun h => hall ⟨j, h⟩
      refine hx0 ?_
      rw [hm, Finset.sum_eq_zero (fun j _ => by rw [hall' j, zero_smul]), map_zero]
    obtain ⟨j, hj⟩ := hj
    have h1 : E i₀ i₀ * m * ((c j)⁻¹ • E j i₀) = E i₀ i₀ := by
      rw [mul_smul_comm, hc, smul_smul, inv_mul_cancel₀ hj, one_smul]
    have h2 := tmul_smul_mem ⊥ ⊥ ⊤ T (Subalgebra.one_mem _)
      (Algebra.mem_top (x := (c j)⁻¹ • E j i₀)) hxT
    rw [← incl_zero_mul_mul, one_mul, h1] at h2
    refine hT.not_ge (Submodule.span_le.2 ?_)
    rintro _ rfl
    exact h2

/-- In an algebra with matrix units whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, every irreducible sub-bimodule of a tensor power over the scalars, with the scalars on
the left and the algebra on the right, is isomorphic to the right ideal of `E i₀ i₀`. -/
theorem nonempty_linearEquiv_rightIdealOf
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0)
    {k : ℕ}
    (S : Submodule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) k))
    (hS : IsSimpleModule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S) :
    Nonempty (S ≃ₗ[↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      rightIdealOf (E i₀ i₀)) := by
  have hatom := isSimpleModule_iff_isAtom.1 hS
  obtain ⟨x, hxS, hx0⟩ := (Submodule.ne_bot_iff S).1 hatom.1
  have hj : ∃ j, ((1 : M) ⊗ₜ[ℂ] op (E j i₀)) • x ≠ 0 := by
    by_contra hall
    have hall' : ∀ j, ((1 : M) ⊗ₜ[ℂ] op (E j i₀)) • x = 0 := fun j =>
      by_contra fun h => hall ⟨j, h⟩
    refine hx0 ?_
    have h1 : ((1 : M) ⊗ₜ[ℂ] op (∑ j, E j j)) • x = x := by
      rw [hsum, op_one]
      exact one_smul (M ⊗[ℂ] Mᵐᵒᵖ) x
    rw [← h1, Finset.op_sum, TensorProduct.tmul_sum, Finset.sum_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h2 : E j j = E j i₀ * E i₀ j := by rw [hmul, if_pos rfl]
    rw [h2, tmul_op_mul_smul, hall' j, smul_zero]
  obtain ⟨j, hy0⟩ := hj
  have hyS : ((1 : M) ⊗ₜ[ℂ] op (E j i₀)) • x ∈ S :=
    tmul_smul_mem ⊥ ⊥ ⊤ S (Subalgebra.one_mem _) Algebra.mem_top hxS
  have hye : ((1 : M) ⊗ₜ[ℂ] op (E i₀ i₀)) • ((1 : M) ⊗ₜ[ℂ] op (E j i₀)) • x =
      ((1 : M) ⊗ₜ[ℂ] op (E j i₀)) • x := by
    rw [← tmul_op_mul_smul, hmul, if_pos rfl]
  generalize ((1 : M) ⊗ₜ[ℂ] op (E j i₀)) • x = y at hy0 hyS hye
  let f : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0 →ₗ[↥(⊥ : Subalgebra ℂ M) ⊗[ℂ]
      (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] TensorPowerSucc (⊥ : Subalgebra ℂ M) k :=
    { toFun := fun x' => ((1 : M) ⊗ₜ[ℂ] op (zeroEquiv ⊥ x')) • y
      map_add' := fun a b => by rw [map_add, op_add, TensorProduct.tmul_add, add_smul]
      map_smul' := fun ε x' => by
        obtain ⟨m, -, hm⟩ := exists_smul_eq_tmul_op ⊤ ε
        simp only [RingHom.id_apply]
        rw [hm (k := 0) x', hm (k := k), zeroEquiv_tmul_smul, one_mul, tmul_op_mul_smul] }
  have hf : ∀ x' ∈ rightIdealOf (E i₀ i₀), f x' ∈ S := fun x' _ =>
    tmul_smul_mem ⊥ ⊥ ⊤ S (Subalgebra.one_mem _) Algebra.mem_top hyS
  have hfe : f (incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀)) = y := by
    change ((1 : M) ⊗ₜ[ℂ] op (zeroEquiv ⊥ (incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀)))) • y = y
    rw [← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply, hye]
  have hg : f.restrict hf ≠ 0 := fun h0 => hy0 (by
    have h1 := congrArg (fun g : rightIdealOf (E i₀ i₀) →ₗ[↥(⊥ : Subalgebra ℂ M) ⊗[ℂ]
        (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] S =>
      ((g ⟨incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀), Submodule.subset_span rfl⟩ : S) :
        TensorPowerSucc (⊥ : Subalgebra ℂ M) k)) h0
    exact hfe.symm.trans h1)
  have hR := isSimpleModule_rightIdealOf E i₀ hmul hsum hcorner hne
  have hbij : Function.Bijective (f.restrict hf) :=
    @LinearMap.bijective_of_ne_zero _ _ _ _ _ _ _ _ hR hS (f.restrict hf) hg
  exact ⟨(LinearEquiv.ofBijective (f.restrict hf) hbij).symm⟩

/-- In an algebra with matrix units `E i j` whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, the maps of bimodules over the scalars from the right ideal of `E i₀ i₀` to the
bimodule of the scalars form a space whose dimension is the number of indices. -/
theorem finrank_linearMap_rightIdealOf
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0)
    (X : Submodule (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) 0))
    (hX : ∀ x, x ∈ X ↔ x ∈ rightIdealOf (E i₀ i₀)) :
    Module.finrank ℂ (X →ₗ[↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ]
      Submodule.span (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1}) = Fintype.card ι := by
  have hM : Nontrivial M := nontrivial_of_ne _ _ hne
  -- the bimodule maps are the complex linear maps
  have h1 := finrank_linearMap_eq_of_smul_eq
    (E := ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ) (X := X)
    (Y := Submodule.span (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
      {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1})
    (fun ε x y => by
      obtain ⟨c, hc, hc'⟩ := exists_smul_eq_smul_pair ⊥ (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0)
        (y : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) (exists_smul_eq_smul_pair_bot _ _) ε
      exact ⟨c, Subtype.ext hc, Subtype.ext hc'⟩)
  -- the right ideal has the basis `E i₀ j`
  have hmem : ∀ v : ι → ℂ, incl (⊥ : Subalgebra ℂ M) 0 (∑ j, v j • E i₀ j) ∈ X := fun v =>
    (hX _).2 ((mem_rightIdealOf_iff _ _).2 ⟨∑ j, v j • E i₀ j, by
      rw [Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [mul_smul_comm, hmul, if_pos rfl]⟩)
  let φ : (ι → ℂ) →ₗ[ℂ] X :=
    { toFun := fun v => ⟨incl (⊥ : Subalgebra ℂ M) 0 (∑ j, v j • E i₀ j), hmem v⟩
      map_add' := fun v w => Subtype.ext (by
        change incl (⊥ : Subalgebra ℂ M) 0 (∑ j, (v + w) j • E i₀ j) =
          incl (⊥ : Subalgebra ℂ M) 0 (∑ j, v j • E i₀ j) +
            incl (⊥ : Subalgebra ℂ M) 0 (∑ j, w j • E i₀ j)
        rw [← map_add, ← Finset.sum_add_distrib]
        simp only [Pi.add_apply, add_smul])
      map_smul' := fun c v => Subtype.ext (by
        change incl (⊥ : Subalgebra ℂ M) 0 (∑ j, (c • v) j • E i₀ j) =
          c • incl (⊥ : Subalgebra ℂ M) 0 (∑ j, v j • E i₀ j)
        rw [← map_smul, Finset.smul_sum]
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul]) }
  have hφ : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun v hv => ?_, ?_⟩
    · have h2 : ∑ j, v j • E i₀ j = 0 :=
        incl_zero_injective ((congrArg Subtype.val hv).trans (map_zero _).symm)
      funext l
      have h3 : (∑ j, v j • E i₀ j) * E l i₀ = v l • E i₀ i₀ := by
        rw [Finset.sum_mul, Finset.sum_eq_single l]
        · rw [smul_mul_assoc, hmul, if_pos rfl]
        · intro j _ hjl
          rw [smul_mul_assoc, hmul, if_neg hjl, smul_zero]
        · intro h
          exact absurd (Finset.mem_univ l) h
      rw [h2, zero_mul] at h3
      exact (smul_eq_zero.1 h3.symm).resolve_right hne
    · rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := (mem_rightIdealOf_iff _ _).1 ((hX _).1 hx)
      obtain ⟨c, -, hm⟩ := exists_mul_eq_sum_smul E i₀ hmul hsum hcorner m
      exact ⟨c, Subtype.ext (congrArg (incl (⊥ : Subalgebra ℂ M) 0) hm.symm)⟩
  -- the bimodule of the scalars is a line
  let l := lineEquiv
    (⟨TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1, Submodule.subset_span rfl⟩ :
      Submodule.span (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1})
    (fun y' => by
      obtain ⟨c, hc⟩ := (mem_span_mk_one_bot_iff _).1 y'.2
      exact ⟨c, Subtype.ext hc⟩)
    (fun h0 => mk_zero_one_ne_zero ⊥ (congrArg Subtype.val h0))
  rw [h1, LinearEquiv.finrank_linearMap_congr (K := ℂ) (LinearEquiv.ofBijective φ hφ).symm l.symm
    (fun c y => map_smul _ c y), Module.finrank_linearMap_self, Module.finrank_fintype_fun_eq_card]

end MatrixUnits

end TensorPowerSucc

/-! ### The algebra on the left: left ideals and the algebra as a bimodule over itself -/

namespace TensorPowerSucc

section LeftAction

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-- Over the scalars on the right, every element of the enveloping algebra acts on the tensor
powers as left multiplication by one element of the algebra on the left. -/
theorem exists_smul_eq_tmul_one (P : Subalgebra ℂ M)
    (ε : ↥P ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ) :
    ∃ m ∈ P, ∀ {k : ℕ} (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) k),
      ε • x = (m ⊗ₜ[ℂ] op (1 : M)) • x := by
  induction ε using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, P.zero_mem, fun {k} x => ?_⟩
    rw [zero_smul (↥P ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ) x, TensorProduct.zero_tmul]
    exact (zero_smul (M ⊗[ℂ] Mᵐᵒᵖ) x).symm
  | tmul a b =>
    obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (unop b).2
    refine ⟨r • (a : M), P.smul_mem a.2 r, fun {k} x => ?_⟩
    have h1 : (a ⊗ₜ[ℂ] b : ↥P ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ) • x =
        ((a : M) ⊗ₜ[ℂ] op ((unop b : (⊥ : Subalgebra ℂ M)) : M)) • x := rfl
    rw [h1, ← hr, Algebra.algebraMap_eq_smul_one, op_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  | add ε₁ ε₂ h₁ h₂ =>
    obtain ⟨m₁, hm₁, h₁⟩ := h₁
    obtain ⟨m₂, hm₂, h₂⟩ := h₂
    refine ⟨m₁ + m₂, P.add_mem hm₁ hm₂, fun {k} x => ?_⟩
    rw [add_smul ε₁ ε₂ x, h₁, h₂, TensorProduct.add_tmul, add_smul]

/-- Left multiplication by a product is left multiplication by the second factor, followed by
left multiplication by the first one. -/
theorem tmul_mul_one_smul {N : Subalgebra ℂ M} {k : ℕ} (a b : M) (x : TensorPowerSucc N k) :
    ((a * b) ⊗ₜ[ℂ] op (1 : M)) • x = (a ⊗ₜ[ℂ] op (1 : M)) • (b ⊗ₜ[ℂ] op (1 : M)) • x := by
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, mul_one]

/-- The left ideal `M e` of an element `e`, as a sub-bimodule of `M` with `M` on the left and
the scalars on the right: the sub-bimodule that `e` generates. -/
noncomputable def leftIdealOf (e : M) :
    Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) :=
  Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
    {incl (⊥ : Subalgebra ℂ M) 0 e}

/-- The left ideal of `e` consists of the products `m * e`. -/
theorem mem_leftIdealOf_iff (e : M) (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) :
    x ∈ leftIdealOf e ↔ ∃ m : M, x = incl (⊥ : Subalgebra ℂ M) 0 (m * e) := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain rfl := hx
      exact ⟨1, by rw [one_mul]⟩
    | zero => exact ⟨0, by rw [zero_mul, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨m', rfl⟩ := hy
      exact ⟨m + m', by rw [add_mul, map_add]⟩
    | smul ε x _ hx =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨m', -, h⟩ := exists_smul_eq_tmul_one ⊤ ε
      refine ⟨m' * m, ?_⟩
      rw [h (k := 0), ← incl_zero_mul_mul, mul_one, mul_assoc]
  · rintro ⟨m, rfl⟩
    have h := tmul_smul_mem ⊥ ⊤ ⊥ (leftIdealOf e) (Algebra.mem_top (x := m))
      (Subalgebra.one_mem _) (Submodule.subset_span rfl)
    rwa [← incl_zero_mul_mul, mul_one] at h

end LeftAction

section MatrixUnitsLeft

variable {M : Type u} [Ring M] [Algebra ℂ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → ι → M) (i₀ : ι)

/-- In an algebra with matrix units `E i j` whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, every product `m * E i₀ i₀` is a combination of the units `E j i₀` of the column
`i₀`. -/
theorem exists_mul_eq_sum_smul_left
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (m : M) :
    ∃ c : ι → ℂ, (∀ j, E i₀ j * m * E i₀ i₀ = c j • E i₀ i₀) ∧
      m * E i₀ i₀ = ∑ j, c j • E j i₀ := by
  choose c hc using fun j => hcorner (E i₀ j * m)
  have h1 : ∀ j, E i₀ j * m * E i₀ i₀ = c j • E i₀ i₀ := fun j => by
    have h2 : E i₀ i₀ * E i₀ j = E i₀ j := by rw [hmul, if_pos rfl]
    rw [← hc j, ← mul_assoc, h2]
  refine ⟨c, h1, ?_⟩
  calc m * E i₀ i₀ = (∑ j, E j j) * (m * E i₀ i₀) := by rw [hsum, one_mul]
    _ = ∑ j, E j j * (m * E i₀ i₀) := Finset.sum_mul _ _ _
    _ = ∑ j, c j • E j i₀ := Finset.sum_congr rfl fun j _ => by
        have h2 : E j j = E j i₀ * E i₀ j := by rw [hmul, if_pos rfl]
        rw [h2, mul_assoc, ← mul_assoc (E i₀ j), h1, mul_smul_comm, hmul, if_pos rfl]

/-- In an algebra with matrix units whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, the left ideal of `E i₀ i₀` is an irreducible bimodule, with the algebra on the left
and the scalars on the right. -/
theorem isSimpleModule_leftIdealOf
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0) :
    IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
      (leftIdealOf (E i₀ i₀)) := by
  have he : incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀) ≠ 0 := fun h0 =>
    hne (incl_zero_injective (h0.trans (map_zero _).symm))
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => he ?_, fun T hT => ?_⟩
  · have h1 : incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀) ∈ leftIdealOf (E i₀ i₀) :=
      Submodule.subset_span rfl
    rwa [h, Submodule.mem_bot] at h1
  · by_contra hne'
    obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff T).1 hne'
    obtain ⟨m, rfl⟩ := (mem_leftIdealOf_iff _ x).1 (hT.le hxT)
    obtain ⟨c, hc, hm⟩ := exists_mul_eq_sum_smul_left E i₀ hmul hsum hcorner m
    have hj : ∃ j, c j ≠ 0 := by
      by_contra hall
      have hall' : ∀ j, c j = 0 := fun j => by_contra fun h => hall ⟨j, h⟩
      refine hx0 ?_
      rw [hm, Finset.sum_eq_zero (fun j _ => by rw [hall' j, zero_smul]), map_zero]
    obtain ⟨j, hj⟩ := hj
    have h1 : (c j)⁻¹ • E i₀ j * (m * E i₀ i₀) = E i₀ i₀ := by
      rw [smul_mul_assoc, ← mul_assoc, hc, smul_smul, inv_mul_cancel₀ hj, one_smul]
    have h2 := tmul_smul_mem ⊥ ⊤ ⊥ T (Algebra.mem_top (x := (c j)⁻¹ • E i₀ j))
      (Subalgebra.one_mem _) hxT
    rw [← incl_zero_mul_mul, mul_one, h1] at h2
    refine hT.not_ge (Submodule.span_le.2 ?_)
    rintro _ rfl
    exact h2

/-- In an algebra with matrix units whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, every irreducible sub-bimodule of a tensor power over the scalars, with the algebra on
the left and the scalars on the right, is isomorphic to the left ideal of `E i₀ i₀`. -/
theorem nonempty_linearEquiv_leftIdealOf
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0)
    {k : ℕ}
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) k))
    (hS : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ) S) :
    Nonempty (S ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ]
      leftIdealOf (E i₀ i₀)) := by
  have hatom := isSimpleModule_iff_isAtom.1 hS
  obtain ⟨x, hxS, hx0⟩ := (Submodule.ne_bot_iff S).1 hatom.1
  have hj : ∃ j, (E i₀ j ⊗ₜ[ℂ] op (1 : M)) • x ≠ 0 := by
    by_contra hall
    have hall' : ∀ j, (E i₀ j ⊗ₜ[ℂ] op (1 : M)) • x = 0 := fun j =>
      by_contra fun h => hall ⟨j, h⟩
    refine hx0 ?_
    have h1 : ((∑ j, E j j) ⊗ₜ[ℂ] op (1 : M)) • x = x := by
      rw [hsum, op_one]
      exact one_smul (M ⊗[ℂ] Mᵐᵒᵖ) x
    rw [← h1, TensorProduct.sum_tmul, Finset.sum_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h2 : E j j = E j i₀ * E i₀ j := by rw [hmul, if_pos rfl]
    rw [h2, tmul_mul_one_smul, hall' j, smul_zero]
  obtain ⟨j, hy0⟩ := hj
  have hyS : (E i₀ j ⊗ₜ[ℂ] op (1 : M)) • x ∈ S :=
    tmul_smul_mem ⊥ ⊤ ⊥ S Algebra.mem_top (Subalgebra.one_mem _) hxS
  have hye : (E i₀ i₀ ⊗ₜ[ℂ] op (1 : M)) • (E i₀ j ⊗ₜ[ℂ] op (1 : M)) • x =
      (E i₀ j ⊗ₜ[ℂ] op (1 : M)) • x := by
    rw [← tmul_mul_one_smul, hmul, if_pos rfl]
  generalize (E i₀ j ⊗ₜ[ℂ] op (1 : M)) • x = y at hy0 hyS hye
  let f : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0 →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ]
      (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ] TensorPowerSucc (⊥ : Subalgebra ℂ M) k :=
    { toFun := fun x' => (zeroEquiv ⊥ x' ⊗ₜ[ℂ] op (1 : M)) • y
      map_add' := fun a b => by rw [map_add, TensorProduct.add_tmul, add_smul]
      map_smul' := fun ε x' => by
        obtain ⟨m, -, hm⟩ := exists_smul_eq_tmul_one ⊤ ε
        simp only [RingHom.id_apply]
        rw [hm (k := 0) x', hm (k := k), zeroEquiv_tmul_smul, mul_one, tmul_mul_one_smul] }
  have hf : ∀ x' ∈ leftIdealOf (E i₀ i₀), f x' ∈ S := fun x' _ =>
    tmul_smul_mem ⊥ ⊤ ⊥ S Algebra.mem_top (Subalgebra.one_mem _) hyS
  have hfe : f (incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀)) = y := by
    change (zeroEquiv ⊥ (incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀)) ⊗ₜ[ℂ] op (1 : M)) • y = y
    rw [← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply, hye]
  have hg : f.restrict hf ≠ 0 := fun h0 => hy0 (by
    have h1 := congrArg (fun g : leftIdealOf (E i₀ i₀) →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ]
        (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ] S =>
      ((g ⟨incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀), Submodule.subset_span rfl⟩ : S) :
        TensorPowerSucc (⊥ : Subalgebra ℂ M) k)) h0
    exact hfe.symm.trans h1)
  have hR := isSimpleModule_leftIdealOf E i₀ hmul hsum hcorner hne
  have hbij : Function.Bijective (f.restrict hf) :=
    @LinearMap.bijective_of_ne_zero _ _ _ _ _ _ _ _ hR hS (f.restrict hf) hg
  exact ⟨(LinearEquiv.ofBijective (f.restrict hf) hbij).symm⟩

end MatrixUnitsLeft

section MatrixUnitsBoth

variable {M : Type u} [Ring M] [Algebra ℂ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → ι → M) (i₀ : ι)

omit [Fintype ι] in
/-- In an algebra with matrix units whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, the products `E i₀ a * m * E b i₀` are multiples of `E i₀ i₀`. -/
theorem exists_mul_mul_eq_smul
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (m : M) (a b : ι) :
    ∃ c : ℂ, E i₀ a * m * E b i₀ = c • E i₀ i₀ := by
  obtain ⟨c, hc⟩ := hcorner (E i₀ a * m * E b i₀)
  refine ⟨c, ?_⟩
  have h1 : E i₀ i₀ * E i₀ a = E i₀ a := by rw [hmul, if_pos rfl]
  have h2 : E b i₀ * E i₀ i₀ = E b i₀ := by rw [hmul, if_pos rfl]
  rw [← hc, ← mul_assoc, ← mul_assoc, h1, mul_assoc (E i₀ a * m), h2]

/-- The element `∑ i, E i i₀ ⊗ E i₀ i` of the enveloping algebra of an algebra with matrix units
turns left multiplication into right multiplication. -/
theorem tmul_one_mul_sum_eq
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (m : M) :
    (m ⊗ₜ[ℂ] op (1 : M)) * ∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i) =
      ((1 : M) ⊗ₜ[ℂ] op m) * ∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i) := by
  choose γ hγ using fun a b => exists_mul_mul_eq_smul E i₀ hmul hcorner m a b
  have h1 : ∀ l, m * E l i₀ = ∑ i, γ i l • E i i₀ := fun l => by
    calc m * E l i₀ = (∑ i, E i i) * (m * E l i₀) := by rw [hsum, one_mul]
      _ = ∑ i, E i i * (m * E l i₀) := Finset.sum_mul _ _ _
      _ = ∑ i, γ i l • E i i₀ := Finset.sum_congr rfl fun i _ => by
          have h2 : E i i = E i i₀ * E i₀ i := by rw [hmul, if_pos rfl]
          rw [h2, mul_assoc, ← mul_assoc (E i₀ i), hγ, mul_smul_comm, hmul, if_pos rfl]
  have h2 : ∀ i, E i₀ i * m = ∑ l, γ i l • E i₀ l := fun i => by
    calc E i₀ i * m = E i₀ i * m * ∑ l, E l l := by rw [hsum, mul_one]
      _ = ∑ l, E i₀ i * m * E l l := Finset.mul_sum _ _ _
      _ = ∑ l, γ i l • E i₀ l := Finset.sum_congr rfl fun l _ => by
          have h3 : E l l = E l i₀ * E i₀ l := by rw [hmul, if_pos rfl]
          rw [h3, ← mul_assoc, hγ, smul_mul_assoc, hmul, if_pos rfl]
  calc (m ⊗ₜ[ℂ] op (1 : M)) * ∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i)
      = ∑ l, (m * E l i₀) ⊗ₜ[ℂ] op (E i₀ l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, mul_one]
    _ = ∑ l, ∑ i, γ i l • (E i i₀ ⊗ₜ[ℂ] op (E i₀ l)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [h1, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.smul_tmul']
    _ = ∑ i, ∑ l, γ i l • (E i i₀ ⊗ₜ[ℂ] op (E i₀ l)) := Finset.sum_comm
    _ = ∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i * m) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h2, Finset.op_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [op_smul, TensorProduct.tmul_smul]
    _ = ((1 : M) ⊗ₜ[ℂ] op m) * ∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, one_mul]

omit [Algebra ℂ M] [Fintype ι] in
/-- A diagonal block `E a a * z * E b b`, through the corner at `i₀`. -/
theorem mul_mul_eq_mul_mul_mul
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (z : M) (a b : ι) :
    E a a * z * E b b = E a i₀ * (E i₀ a * z * E b i₀) * E i₀ b := by
  have h1 : E a i₀ * E i₀ a = E a a := by rw [hmul, if_pos rfl]
  have h2 : E b i₀ * E i₀ b = E b b := by rw [hmul, if_pos rfl]
  calc E a a * z * E b b = E a i₀ * E i₀ a * z * (E b i₀ * E i₀ b) := by rw [h1, h2]
    _ = E a i₀ * (E i₀ a * z * E b i₀) * E i₀ b := by simp only [mul_assoc]

/-- In an algebra with matrix units whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, the algebra is an irreducible bimodule over itself: the sub-bimodule that `1`
generates in the tensor power with one factor, with the algebra on both sides, is irreducible. -/
theorem isSimpleModule_span_mk_one_top
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0) :
    IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1}) := by
  have hM : Nontrivial M := nontrivial_of_ne _ _ hne
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => mk_zero_one_ne_zero (⊥ : Subalgebra ℂ M) ?_, fun T hT => ?_⟩
  · have h1 : TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1 ∈
        Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
          {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1} := Submodule.subset_span rfl
    rwa [h, Submodule.mem_bot] at h1
  · by_contra hne'
    obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff T).1 hne'
    obtain ⟨z, rfl⟩ := incl_zero_surjective x
    have hab : ∃ a b, E i₀ a * z * E b i₀ ≠ 0 := by
      by_contra hall
      have hall' : ∀ a b, E i₀ a * z * E b i₀ = 0 := fun a b =>
        by_contra fun h => hall ⟨a, b, h⟩
      refine hx0 ?_
      have h1 : z = ∑ b, ∑ a, E a a * z * E b b := by
        conv_lhs => rw [← one_mul z, ← mul_one (1 * z), ← hsum]
        simp only [Finset.sum_mul, Finset.mul_sum]
      rw [h1, Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero fun a _ => by
        rw [mul_mul_eq_mul_mul_mul E i₀ hmul, hall' a b, mul_zero, zero_mul]), map_zero]
    obtain ⟨a, b, hab⟩ := hab
    obtain ⟨c, hc⟩ := exists_mul_mul_eq_smul E i₀ hmul hcorner z a b
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hab (hc.trans (zero_smul ℂ _))
    have h1 : incl (⊥ : Subalgebra ℂ M) 0 (E i₀ i₀) ∈ T := by
      have h2 := tmul_smul_mem ⊥ ⊤ ⊤ T (Algebra.mem_top (x := E i₀ a))
        (Algebra.mem_top (x := E b i₀)) hxT
      rw [← incl_zero_mul_mul, hc, map_smul] at h2
      have h3 := T.smul_of_tower_mem c⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h3
    have h2 : TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1 ∈ T := by
      rw [← incl_one, ← hsum, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have h3 := tmul_smul_mem ⊥ ⊤ ⊤ T (Algebra.mem_top (x := E i i₀))
        (Algebra.mem_top (x := E i₀ i)) h1
      rwa [← incl_zero_mul_mul, hmul, if_pos rfl, hmul, if_pos rfl] at h3
    refine hT.not_ge (Submodule.span_le.2 ?_)
    rintro _ rfl
    exact h2

/-- In an algebra with matrix units whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, every irreducible sub-bimodule of a tensor power over the scalars, with the algebra on
both sides, is isomorphic to the algebra as a bimodule over itself. -/
theorem nonempty_linearEquiv_span_mk_one_top
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0)
    {k : ℕ}
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) k))
    (hS : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S) :
    Nonempty (S ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1}) := by
  have hatom := isSimpleModule_iff_isAtom.1 hS
  obtain ⟨x, hxS, hx0⟩ := (Submodule.ne_bot_iff S).1 hatom.1
  -- a corner of `x` that does not vanish
  have hab : ∃ a b, (E i₀ a ⊗ₜ[ℂ] op (E b i₀)) • x ≠ 0 := by
    by_contra hall
    have hall' : ∀ a b, (E i₀ a ⊗ₜ[ℂ] op (E b i₀)) • x = 0 := fun a b =>
      by_contra fun h => hall ⟨a, b, h⟩
    refine hx0 ?_
    have h1 : ((∑ a, E a a) ⊗ₜ[ℂ] op (∑ b, E b b)) • x = x := by
      rw [hsum, op_one]
      exact one_smul (M ⊗[ℂ] Mᵐᵒᵖ) x
    rw [← h1, Finset.op_sum, TensorProduct.sum_tmul, Finset.sum_smul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [TensorProduct.tmul_sum, Finset.sum_smul]
    refine Finset.sum_eq_zero fun b _ => ?_
    have h2 : E a a ⊗ₜ[ℂ] op (E b b) =
        (E a i₀ ⊗ₜ[ℂ] op (E i₀ b)) * (E i₀ a ⊗ₜ[ℂ] op (E b i₀)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, hmul, if_pos rfl, hmul, if_pos rfl]
    rw [h2, mul_smul, hall' a b, smul_zero]
  obtain ⟨a, b, hx'0⟩ := hab
  have hx'S : (E i₀ a ⊗ₜ[ℂ] op (E b i₀)) • x ∈ S :=
    tmul_smul_mem ⊥ ⊤ ⊤ S Algebra.mem_top Algebra.mem_top hxS
  have hx'e : (E i₀ i₀ ⊗ₜ[ℂ] op (E i₀ i₀)) • (E i₀ a ⊗ₜ[ℂ] op (E b i₀)) • x =
      (E i₀ a ⊗ₜ[ℂ] op (E b i₀)) • x := by
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, hmul, if_pos rfl, hmul,
      if_pos rfl]
  generalize (E i₀ a ⊗ₜ[ℂ] op (E b i₀)) • x = x' at hx'0 hx'S hx'e
  -- an element of `S` on which left and right multiplication agree
  have hcS : (∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i)) • x' ∈ S := by
    rw [Finset.sum_smul]
    exact Submodule.sum_mem _ fun i _ =>
      tmul_smul_mem ⊥ ⊤ ⊤ S Algebra.mem_top Algebra.mem_top hx'S
  have hc0 : (∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i)) • x' ≠ 0 := fun h0 => hx'0 (by
    have h1 : (E i₀ i₀ ⊗ₜ[ℂ] op (E i₀ i₀)) * ∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i) =
        E i₀ i₀ ⊗ₜ[ℂ] op (E i₀ i₀) := by
      rw [Finset.mul_sum, Finset.sum_eq_single i₀]
      · rw [Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, hmul, if_pos rfl]
      · intro i _ hi
        rw [Algebra.TensorProduct.tmul_mul_tmul, hmul, if_neg (Ne.symm hi),
          TensorProduct.zero_tmul]
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    rw [← hx'e, ← h1, mul_smul, h0, smul_zero])
  have hcomm : ∀ m : M, (m ⊗ₜ[ℂ] op (1 : M)) • (∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i)) • x' =
      ((1 : M) ⊗ₜ[ℂ] op m) • (∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i)) • x' := fun m => by
    rw [← mul_smul, ← mul_smul, tmul_one_mul_sum_eq E i₀ hmul hsum hcorner m]
  generalize (∑ i, E i i₀ ⊗ₜ[ℂ] op (E i₀ i)) • x' = c at hcS hc0 hcomm
  -- the map of bimodules that sends `1` to this element
  let g₀ : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0 →ₗ[ℂ] TensorPowerSucc (⊥ : Subalgebra ℂ M) k :=
    { toFun := fun u => (zeroEquiv ⊥ u ⊗ₜ[ℂ] op (1 : M)) • c
      map_add' := fun u v => by rw [map_add, TensorProduct.add_tmul, add_smul]
      map_smul' := fun r u => by
        simp only [RingHom.id_apply]
        rw [map_smul, ← TensorProduct.smul_tmul', smul_assoc] }
  have hg₀ : ∀ (p q : M) (u : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0),
      g₀ ((p ⊗ₜ[ℂ] op q) • u) = (p ⊗ₜ[ℂ] op q) • g₀ u := fun p q u => by
    change (zeroEquiv ⊥ ((p ⊗ₜ[ℂ] op q) • u) ⊗ₜ[ℂ] op (1 : M)) • c =
      (p ⊗ₜ[ℂ] op q) • (zeroEquiv ⊥ u ⊗ₜ[ℂ] op (1 : M)) • c
    rw [zeroEquiv_tmul_smul, tmul_mul_one_smul, tmul_mul_one_smul, hcomm q, ← mul_smul,
      ← mul_smul, ← mul_smul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, op_one, one_mul, mul_one]
  have hg : ∀ u ∈ Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1},
      restrictEnv ⊥ ⊤ ⊤ (ofTmulSMul ⊥ g₀ hg₀) u ∈ S := fun u _ =>
    tmul_smul_mem ⊥ ⊤ ⊤ S Algebra.mem_top Algebra.mem_top hcS
  have hg1 : restrictEnv ⊥ ⊤ ⊤ (ofTmulSMul ⊥ g₀ hg₀)
      (TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1) = c := by
    change (zeroEquiv ⊥ (TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1) ⊗ₜ[ℂ] op (1 : M)) • c = c
    rw [zeroEquiv_mk_one, op_one]
    exact one_smul (M ⊗[ℂ] Mᵐᵒᵖ) c
  have hne0 : (restrictEnv ⊥ ⊤ ⊤ (ofTmulSMul ⊥ g₀ hg₀)).restrict hg ≠ 0 := fun h0 => hc0 (by
    have h1 := congrArg (fun g : Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ]
        (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1} →ₗ[
          ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] S =>
      ((g ⟨TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1, Submodule.subset_span rfl⟩ : S) :
        TensorPowerSucc (⊥ : Subalgebra ℂ M) k)) h0
    exact hg1.symm.trans h1)
  have hU := isSimpleModule_span_mk_one_top E i₀ hmul hsum hcorner hne
  have hbij : Function.Bijective ((restrictEnv ⊥ ⊤ ⊤ (ofTmulSMul ⊥ g₀ hg₀)).restrict hg) :=
    @LinearMap.bijective_of_ne_zero _ _ _ _ _ _ _ _ hU hS _ hne0
  exact ⟨(LinearEquiv.ofBijective _ hbij).symm⟩

/-- In an algebra with matrix units `E i j` whose corner at `i₀` consists of the multiples of
`E i₀ i₀`, the maps of bimodules, with the algebra on the left and the scalars on the right, from
the algebra to the left ideal of `E i₀ i₀` form a space whose dimension is the number of
indices. -/
theorem finrank_linearMap_leftIdealOf
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0)
    (X : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊥ : Subalgebra ℂ M) 0))
    (hX : ∀ x, x ∈ X ↔
      x ∈ Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1}) :
    Module.finrank ℂ (X →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ]
      leftIdealOf (E i₀ i₀)) = Fintype.card ι := by
  have hXtop : ∀ x, x ∈ X := fun x => (hX x).2 ((mem_span_mk_one_iff ⊥ ⊤ x).2 Algebra.mem_top)
  -- every element of `X` is a left multiple of `1`
  have hgen : ∀ x : X, x = ((⟨zeroEquiv ⊥ (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0),
      Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (1 : (⊥ : Subalgebra ℂ M)) :
        ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ) •
      (⟨TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1, hXtop _⟩ : X) := fun x => Subtype.ext (by
    change (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) =
      (zeroEquiv ⊥ (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) ⊗ₜ[ℂ] op (1 : M)) •
        TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1
    rw [← incl_one, tmul_one_smul_incl, mul_one, ← zeroEquiv_symm_apply,
      LinearEquiv.symm_apply_apply])
  -- a map of bimodules is given by its value at `1`
  let ev : (X →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ]
      leftIdealOf (E i₀ i₀)) →ₗ[ℂ] leftIdealOf (E i₀ i₀) :=
    { toFun := fun f => f ⟨TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1, hXtop _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Bijective ev := by
    refine ⟨fun f f' hff => LinearMap.ext fun x => ?_, fun c => ?_⟩
    · rw [hgen x, map_smul, map_smul]
      exact congrArg _ hff
    · let f : X →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ]
          leftIdealOf (E i₀ i₀) :=
        { toFun := fun x => ⟨(zeroEquiv ⊥ (x : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) ⊗ₜ[ℂ]
            op (1 : M)) • (c : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0),
            tmul_smul_mem ⊥ ⊤ ⊥ _ Algebra.mem_top (Subalgebra.one_mem _) c.2⟩
          map_add' := fun u v => Subtype.ext (by
            change (zeroEquiv ⊥ ((u : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) +
              (v : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0)) ⊗ₜ[ℂ] op (1 : M)) •
                (c : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) = _ + _
            rw [map_add, TensorProduct.add_tmul, add_smul])
          map_smul' := fun ε u => Subtype.ext (by
            obtain ⟨m, -, hm⟩ := exists_smul_eq_tmul_one ⊤ ε
            change (zeroEquiv ⊥ (ε • (u : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0)) ⊗ₜ[ℂ]
              op (1 : M)) • (c : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) =
              ε • ((zeroEquiv ⊥ (u : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) ⊗ₜ[ℂ]
                op (1 : M)) • (c : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0))
            rw [hm (k := 0), hm (k := 0), zeroEquiv_tmul_smul, mul_one, tmul_mul_one_smul]) }
      refine ⟨f, Subtype.ext ?_⟩
      change (zeroEquiv ⊥ (TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1) ⊗ₜ[ℂ] op (1 : M)) •
        (c : TensorPowerSucc (⊥ : Subalgebra ℂ M) 0) = c
      rw [zeroEquiv_mk_one, op_one]
      exact one_smul (M ⊗[ℂ] Mᵐᵒᵖ) _
  -- the left ideal has the basis `E j i₀`
  have hmem : ∀ v : ι → ℂ,
      incl (⊥ : Subalgebra ℂ M) 0 (∑ j, v j • E j i₀) ∈ leftIdealOf (E i₀ i₀) := fun v =>
    (mem_leftIdealOf_iff _ _).2 ⟨∑ j, v j • E j i₀, by
      rw [Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [smul_mul_assoc, hmul, if_pos rfl]⟩
  let φ : (ι → ℂ) →ₗ[ℂ] leftIdealOf (E i₀ i₀) :=
    { toFun := fun v => ⟨incl (⊥ : Subalgebra ℂ M) 0 (∑ j, v j • E j i₀), hmem v⟩
      map_add' := fun v w => Subtype.ext (by
        change incl (⊥ : Subalgebra ℂ M) 0 (∑ j, (v + w) j • E j i₀) =
          incl (⊥ : Subalgebra ℂ M) 0 (∑ j, v j • E j i₀) +
            incl (⊥ : Subalgebra ℂ M) 0 (∑ j, w j • E j i₀)
        rw [← map_add, ← Finset.sum_add_distrib]
        simp only [Pi.add_apply, add_smul])
      map_smul' := fun c v => Subtype.ext (by
        change incl (⊥ : Subalgebra ℂ M) 0 (∑ j, (c • v) j • E j i₀) =
          c • incl (⊥ : Subalgebra ℂ M) 0 (∑ j, v j • E j i₀)
        rw [← map_smul, Finset.smul_sum]
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul]) }
  have hφ : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun v hv => ?_, ?_⟩
    · have h2 : ∑ j, v j • E j i₀ = 0 :=
        incl_zero_injective ((congrArg Subtype.val hv).trans (map_zero _).symm)
      funext l
      have h3 : E i₀ l * ∑ j, v j • E j i₀ = v l • E i₀ i₀ := by
        rw [Finset.mul_sum, Finset.sum_eq_single l]
        · rw [mul_smul_comm, hmul, if_pos rfl]
        · intro j _ hjl
          rw [mul_smul_comm, hmul, if_neg (Ne.symm hjl), smul_zero]
        · intro h
          exact absurd (Finset.mem_univ l) h
      rw [h2, mul_zero] at h3
      exact (smul_eq_zero.1 h3.symm).resolve_right hne
    · rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := (mem_leftIdealOf_iff _ _).1 hx
      obtain ⟨c, -, hm⟩ := exists_mul_eq_sum_smul_left E i₀ hmul hsum hcorner m
      exact ⟨c, Subtype.ext (congrArg (incl (⊥ : Subalgebra ℂ M) 0) hm.symm)⟩
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective ev hev),
    ← LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hφ), Module.finrank_fintype_fun_eq_card]

end MatrixUnitsBoth

end TensorPowerSucc

/-! ### Matrix algebras -/

section Matrix

variable {ι : Type*} [DecidableEq ι]

/-- The products of the matrix units of a matrix algebra. -/
theorem _root_.Matrix.single_one_mul_single_one [Fintype ι] (i j k l : ι) :
    Matrix.single i j (1 : ℂ) * Matrix.single k l (1 : ℂ) =
      if j = k then Matrix.single i l (1 : ℂ) else 0 := by
  by_cases h : j = k
  · subst h
    rw [Matrix.single_mul_single_same, mul_one, if_pos rfl]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, if_neg h]

/-- The corner of a matrix algebra at a diagonal matrix unit consists of its multiples. -/
theorem _root_.Matrix.exists_single_mul_mul_single_eq_smul [Fintype ι] (i₀ : ι)
    (m : Matrix ι ι ℂ) :
    ∃ c : ℂ, Matrix.single i₀ i₀ (1 : ℂ) * m * Matrix.single i₀ i₀ (1 : ℂ) =
      c • Matrix.single i₀ i₀ (1 : ℂ) :=
  ⟨m i₀ i₀, by rw [Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single,
    smul_eq_mul, mul_one]⟩

/-- The diagonal matrix units are not zero. -/
theorem _root_.Matrix.single_one_ne_zero (i₀ : ι) : Matrix.single i₀ i₀ (1 : ℂ) ≠ 0 := fun h => by
  have h1 := congrFun (congrFun h i₀) i₀
  simp at h1

end Matrix

end Subfactor
