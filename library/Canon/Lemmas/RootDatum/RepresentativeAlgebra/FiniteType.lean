import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Objects
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The Hopf algebra of a based root datum is of finite type

The dominant weights form a finitely generated monoid, and the irreducible module of a sum of
two dominant weights has its matrix coefficients among the products of those of the two.

## Main results

* `RootPairing.Base.fg_dominant`: the monoid of dominant weights is finitely generated.
* `RootPairing.Base.FunctionRing.finiteType`: the algebra is of finite type.
-/

noncomputable section

open Function CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra

namespace RootPairing.Base

universe u

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type u} [Field k] {b : P.Base} [Fintype ι]

/-- The dominant weights. -/
def dominant (b : P.Base) : AddSubmonoid X where
  carrier := {l | ∀ i ∈ b.support, 0 ≤ P.coroot' i l}
  zero_mem' i _ := by simp
  add_mem' h h' i hi := by rw [map_add]; exact add_nonneg (h i hi) (h' i hi)

/-- The dominant weights form a finitely generated monoid (Gordan). -/
theorem fg_dominant [Module.Free ℤ X] [Module.Finite ℤ X] : (dominant b).FG := by
  classical
  let e := Module.finBasis ℤ X
  let n := Module.finrank ℤ X
  let M := (Fin n ⊕ Fin n) ⊕ b.support → ℕ
  let π : M →+ X :=
    { toFun := fun a => ∑ j, ((a (Sum.inl (Sum.inl j)) : ℤ) - a (Sum.inl (Sum.inr j))) • e j
      map_zero' := Finset.sum_eq_zero fun j _ => by simp [M]
      map_add' := fun a c => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_smul]
        congr 1
        show (((a _ + c _ : ℕ) : ℤ) - ((a _ + c _ : ℕ) : ℤ)) = _
        rw [Nat.cast_add, Nat.cast_add, add_sub_add_comm] }
  let f : M →+ (b.support → ℤ) :=
    { toFun := fun a i => P.coroot' i (π a)
      map_zero' := funext fun i => by simp
      map_add' := fun a c => funext fun i => by simp }
  let g : M →+ (b.support → ℤ) :=
    { toFun := fun a i => (a (Sum.inr i) : ℤ)
      map_zero' := funext fun i => Nat.cast_zero
      map_add' := fun a c => funext fun i => Nat.cast_add _ _ }
  suffices dominant b = (f.eqLocusM g).map π from this ▸ (AddSubmonoid.fg_eqLocusM f g).map π
  refine le_antisymm (fun l hl => ?_) ?_
  · refine ⟨Sum.elim (Sum.elim (fun j => (e.repr l j).toNat) fun j => (-e.repr l j).toNat)
      fun i => (P.coroot' i l).toNat, ?_, ?_⟩
    · refine funext fun i => ?_
      simp only [f, g, π, M, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
        Int.toNat_sub_toNat_neg]
      exact (congrArg (P.coroot' i) (e.sum_repr l)).trans (Int.toNat_of_nonneg (hl i i.2)).symm
    · simp only [π, M, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
        Int.toNat_sub_toNat_neg]
      exact e.sum_repr l
  · rintro _ ⟨a, ha, rfl⟩ i hi
    have h : P.coroot' i (π a) = (a (Sum.inr ⟨i, hi⟩) : ℤ) := congrFun ha ⟨i, hi⟩
    rw [h]
    exact Int.natCast_nonneg _

variable [CharZero k] [P.IsReduced]

variable (k) in
/-- The highest vector of an irreducible module and the form dual to it. -/
theorem exists_topForm_simpleModule {l : X} (hl : l ∈ dominant b) :
    ∃ (v : (simpleModule k b hl).V) (c : (simpleModule k b hl).V →ₗ[k] k),
      (∀ i, (simpleModule k b hl).ρ (b.genE k i) v = 0) ∧
      (∀ y z, c ((simpleModule k b hl).ρ (b.genY k y) z) =
        ((P.toLinearMap l y : ℤ) : k) * c z) ∧
      (∀ i z, c ((simpleModule k b hl).ρ (b.genF k i) z) = 0) ∧ c v = 1 ∧
      v ∈ weightVectors (simpleModule k b hl) l := by
  classical
  have := b.finiteDimensional_highestSubmodule k hl
  set ρ := WeightRep.restrict (isStable_highestSubmodule k b l) with hρ
  obtain ⟨c, hcv, hc, hcf⟩ := WeightRep.exists_topForm (b.isSimple_highestSubmodule hl)
    (b.isSingular_highestSubmodule (k := k) l)
    (fun h => by simpa using DFunLike.congr_fun (congrArg Subtype.val h) [])
  refine ⟨_, c, fun i => ?_, fun y z => ?_, fun i z => ?_, hcv,
    ρ.wt_le_weightVectors l (b.isSingular_highestSubmodule (k := k) l).mem⟩
  · rw [ρ.toModule_genE]
    exact (b.isSingular_highestSubmodule (k := k) l).e_eq_zero i
  · rw [ρ.toModule_genY]
    suffices c ∘ₗ ρ.yOp y = ((P.toLinearMap l y : ℤ) : k) • c from LinearMap.congr_fun this z
    refine ρ.hom_ext fun μ x hx => ?_
    rw [LinearMap.comp_apply, ρ.yOp_apply y hx, map_smul, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul]
    by_cases h : μ = l
    · rw [h]
    · rw [hc μ h x hx, mul_zero, mul_zero]
  · rw [ρ.toModule_genF]
    exact hcf i z

namespace FunctionRing

omit [CharZero k] [Fintype ι] [P.IsReduced] in
/-- The coefficients of a tensor product are in the algebra of those of the factors. -/
theorem coefficient_tensor_mem {A : Subalgebra k (b.FunctionRing k)}
    {M N : Hopf.FDRep k (b.genAlgebra k)} {hM : b.IsWeighted M} {hN : b.IsWeighted N}
    (hA : ∀ x φ, coefficient hM x φ ∈ A) (hA' : ∀ x φ, coefficient hN x φ ∈ A)
    (z : M.V ⊗[k] N.V) (ψ : Module.Dual k (M.V ⊗[k] N.V)) :
    coefficient (hM.tensor hN) z ψ ∈ A := by
  obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv k M.V N.V).surjective ψ
  induction z using TensorProduct.induction_on with
  | zero =>
    show coefficientMap (hM.tensor hN) _ 0 ∈ A
    rw [map_zero]
    exact A.zero_mem
  | add p q hp hq =>
    show coefficientMap (hM.tensor hN) _ (p + q) ∈ A
    rw [map_add]
    exact A.add_mem hp hq
  | tmul p q =>
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [show coefficient (hM.tensor hN) (p ⊗ₜ[k] q) (TensorProduct.dualDistribEquiv k _ _ 0) = 0
        from ext fun u => by simp [toForm_coefficient]]
      exact A.zero_mem
    | add s t hs ht =>
      rw [show coefficient (hM.tensor hN) (p ⊗ₜ[k] q)
          (TensorProduct.dualDistribEquiv k _ _ (s + t)) =
        coefficient (hM.tensor hN) (p ⊗ₜ[k] q) (TensorProduct.dualDistribEquiv k _ _ s) +
          coefficient (hM.tensor hN) (p ⊗ₜ[k] q) (TensorProduct.dualDistribEquiv k _ _ t) from
        ext fun u => by simp only [toForm_coefficient, map_add, LinearMap.add_apply]]
      exact A.add_mem hs ht
    | tmul α β =>
      have key : coefficient (hM.tensor hN) (p ⊗ₜ[k] q)
          (TensorProduct.dualDistribEquiv k _ _ (α ⊗ₜ[k] β)) =
          coefficient hM p α * coefficient hN q β :=
        Subtype.ext (Hopf.FDRep.toConv_coeff_mul_toConv_coeff _ _ p α q β).symm
      exact key ▸ A.mul_mem (hA _ _) (hA' _ _)

omit [CharZero k] [Fintype ι] [P.IsReduced] in
/-- A module has all coefficients in a subspace that has those in a basis. -/
theorem coefficient_mem_of_basis {M : Hopf.FDRep k (b.genAlgebra k)} {hM : b.IsWeighted M}
    {n : Type*} [Fintype n] (e : Module.Basis n k M.V) {S : Submodule k (b.FunctionRing k)}
    (hS : ∀ i j, coefficient hM (e i) (e.coord j) ∈ S) (x : M.V) (φ : Module.Dual k M.V) :
    coefficient hM x φ ∈ S := by
  have hx : coefficient hM x φ =
      ∑ i, ∑ j, (e.repr x i * φ (e j)) • coefficient hM (e i) (e.coord j) := by
    refine ext fun u => ?_
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, toForm_coefficient,
      smul_eq_mul]
    conv_lhs => rw [← e.sum_repr x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    conv_lhs => rw [← e.sum_repr (M.ρ u (e i)), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply]
    ring
  rw [hx]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (hS i j)

/-- The coefficients of the sum of two dominant weights are products. -/
theorem coefficient_simpleModule_add_mem {A : Subalgebra k (b.FunctionRing k)} {l m : X}
    (hl : l ∈ dominant b) (hm : m ∈ dominant b)
    (hA : ∀ x φ, coefficient (isWeighted_simpleModule (k := k) hl) x φ ∈ A)
    (hA' : ∀ x φ, coefficient (isWeighted_simpleModule (k := k) hm) x φ ∈ A)
    (x : (simpleModule k b ((dominant b).add_mem hl hm)).V) (φ) :
    coefficient (isWeighted_simpleModule ((dominant b).add_mem hl hm)) x φ ∈ A := by
  obtain ⟨v, c, hve, hcy, hcf, hcv, -⟩ := exists_topForm_simpleModule k hl
  obtain ⟨w, d, hwe, hdy, hdf, hdw, -⟩ := exists_topForm_simpleModule k hm
  have := b.finiteDimensional_highestSubmodule k hl
  have := b.finiteDimensional_highestSubmodule k hm
  have hM := (isWeighted_simpleModule (k := k) hl).tensor (isWeighted_simpleModule (k := k) hm)
  refine IsWeighted.coefficient_simpleModule_mem hM ((dominant b).add_mem hl hm)
    (v := v ⊗ₜ[k] w) (c := LinearMap.mul' k k ∘ₗ TensorProduct.map c d)
    (fun i => ?_) (fun y z => ?_) (fun i z => ?_) ?_ (S := A.toSubmodule) (fun z ψ => ?_) x φ
  · rw [genE, tensor_ρ_ι, ← genE, hve, hwe, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      add_zero]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [genY, tensor_ρ_ι, ← genY, map_add]
      show c _ * d q + c p * d _ = _
      rw [hcy, hdy]
      simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply, Int.cast_add]
      show _ = _ * (c p * d q)
      ring
    | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [genF, tensor_ρ_ι, ← genF, map_add]
      show c _ * d q + c p * d _ = 0
      rw [hcf, hdf, zero_mul, mul_zero, add_zero]
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  · show c v * d w = 1
    rw [hcv, hdw, one_mul]
  · exact coefficient_tensor_mem hA hA' z ψ

/-- **The Hopf algebra of a based root datum is of finite type.** -/
theorem finiteType [Module.Free ℤ X] [Module.Finite ℤ X] :
    Algebra.FiniteType k (b.FunctionRing k) := by
  classical
  obtain ⟨G, hG⟩ := fg_dominant (b := b)
  have hdom : ∀ l : G, (l : X) ∈ dominant b := fun l =>
    hG ▸ AddSubmonoid.subset_closure l.2
  choose B hB using fun l : G =>
    ((fun M => ⟨_, ⟨Module.finBasis k M.V⟩⟩ :
      ∀ M : Hopf.FDRep k (b.genAlgebra k), ∃ n : ℕ, Nonempty (Module.Basis (Fin n) k M.V))
        (simpleModule k b (hdom l)) :
      ∃ n : ℕ, Nonempty (Module.Basis (Fin n) k (simpleModule k b (hdom l)).V))
  let gen : Set (b.FunctionRing k) := ⋃ l : G, Set.range fun p : Fin (B l) × Fin (B l) =>
    coefficient (isWeighted_simpleModule (hdom l)) ((hB l).some p.1) ((hB l).some.coord p.2)
  set A := Algebra.adjoin k gen
  suffices hA : ∀ l (hl : l ∈ dominant b) x φ,
      coefficient (isWeighted_simpleModule (k := k) hl) x φ ∈ A from
    ⟨Subalgebra.fg_def.2 ⟨gen, Set.finite_iUnion fun _ => Set.finite_range _,
      eq_top_iff.2 fun f _ => mem_of_simpleModule (S := A.toSubmodule) hA f⟩⟩
  suffices ∀ l (hl : l ∈ AddSubmonoid.closure (G : Set X)) x φ, coefficient
      (isWeighted_simpleModule (k := k) (hG ▸ hl : l ∈ dominant b)) x φ ∈ A from
    fun l hl x φ => this l (hG.symm ▸ hl) x φ
  intro l hl
  induction hl using AddSubmonoid.closure_induction with
  | mem l hl =>
    intro x φ
    exact coefficient_mem_of_basis (S := A.toSubmodule) (hB ⟨l, hl⟩).some (fun i j => Algebra.subset_adjoin
      (Set.mem_iUnion.2 ⟨⟨l, hl⟩, ⟨(i, j), rfl⟩⟩)) x φ
  | zero =>
    intro x φ
    have hz : ∀ z : k, ∀ (s : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)),
        Hopf.trivialRep k (b.genAlgebra k) (UniversalEnvelopingAlgebra.ι k s) z = 0 := fun z s => by
      show Coalgebra.counit (R := k) (UniversalEnvelopingAlgebra.ι k s) * z = 0
      rw [show Coalgebra.counit (R := k) (UniversalEnvelopingAlgebra.ι k s) = 0 from
        UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι k _ s, zero_mul]
    refine IsWeighted.coefficient_simpleModule_mem (IsWeighted.unit (b := b) (k := k))
      (dominant b).zero_mem (v := (1 : k)) (c := (LinearMap.id : k →ₗ[k] k))
      (fun i => hz 1 _) (fun y z => ?_) (fun i z => hz z _) rfl (S := A.toSubmodule)
      (fun z ψ => ?_) x φ
    · show Hopf.trivialRep k (b.genAlgebra k) (b.genY k y) z = _
      rw [genY, hz z, map_zero, LinearMap.zero_apply, Int.cast_zero, zero_mul]
    · have : coefficient (IsWeighted.unit (b := b) (k := k)) z ψ = ψ z • 1 := by
        refine ext fun u => ?_
        rw [toForm_coefficient, map_smul, LinearMap.smul_apply]
        show ψ (Coalgebra.counit (R := k) u * z) = ψ z * Coalgebra.counit (R := k) u
        rw [← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
      exact this ▸ A.smul_mem A.one_mem _
  | add a c _ _ ha hc => exact coefficient_simpleModule_add_mem _ _ ha hc

end FunctionRing

end RootPairing.Base
