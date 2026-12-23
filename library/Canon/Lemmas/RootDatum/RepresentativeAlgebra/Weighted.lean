import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.Hopf.MatrixCoefficient
import Canon.Lemmas.RootDatum.HighestWeight.CompleteReducibility
import Mathlib.Algebra.Lie.Free
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Order.SupIndep

/-!
# Weighted representations as modules of a Hopf algebra

Let `U` be the enveloping algebra of the free Lie algebra on generators `eᵢ`, `fᵢ` for the simple
roots and `y` for the cocharacters. A weighted representation of a based root datum is the same
thing as a finite-dimensional module of `U` in which the generators satisfy the relations of a
split reductive Lie algebra, the Serre relations aside, and in which the cocharacters act
diagonalisably with weights in the lattice. These modules are closed under tensor products and
duals, so their matrix coefficients form a commutative Hopf algebra.

## Main definitions and results

* `RootPairing.Base.genAlgebra`: the algebra `U`.
* `RootPairing.Base.IsWeighted`: the modules.
* `RootPairing.Base.IsWeighted.toWeightRep`: the weighted representation of a module.
* `RootPairing.Base.IsWeighted.tensor`, `RootPairing.Base.IsWeighted.dual`: the closure.
-/

noncomputable section

open Function CategoryTheory MonoidalCategory
open scoped TensorProduct

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra

namespace RootPairing.Base

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (k : Type u) [Field k] (b : P.Base)

/-- The enveloping algebra of the free Lie algebra on the names of the operators. -/
abbrev genAlgebra := UniversalEnvelopingAlgebra k (FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y))

/-- The generator of a raising operator. -/
def genE (i : b.support) : b.genAlgebra k :=
  UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k (Sum.inl i))

/-- The generator of a lowering operator. -/
def genF (i : b.support) : b.genAlgebra k :=
  UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k (Sum.inr (Sum.inl i)))

/-- The generator of a cocharacter. -/
def genY (y : Y) : b.genAlgebra k :=
  UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k (Sum.inr (Sum.inr y)))

variable {k b}

/-- The vectors of weight `μ` of a module: the cocharacters act through `μ`. -/
def weightVectors (M : Hopf.FDRep k (b.genAlgebra k)) (μ : X) : Submodule k M.V :=
  ⨅ y : Y, Module.End.eigenspace (M.ρ (b.genY k y)) ((P.toLinearMap μ y : ℤ) : k)

/-- Membership in a weight space. -/
theorem mem_weightVectors {M : Hopf.FDRep k (b.genAlgebra k)} {μ : X} {v : M.V} :
    v ∈ weightVectors M μ ↔
      ∀ y, M.ρ (b.genY k y) v = ((P.toLinearMap μ y : ℤ) : k) • v := by
  simp only [weightVectors, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

open Classical in
variable (b) in
/-- A module of the generators that is a weighted representation. -/
structure IsWeighted (M : Hopf.FDRep k (b.genAlgebra k)) : Prop where
  comm_y_e : ∀ y (i : b.support) v, M.ρ (b.genY k y) (M.ρ (b.genE k i) v) =
    M.ρ (b.genE k i) (M.ρ (b.genY k y) v) +
      ((P.toLinearMap (P.root i) y : ℤ) : k) • M.ρ (b.genE k i) v
  comm_y_f : ∀ y (i : b.support) v, M.ρ (b.genY k y) (M.ρ (b.genF k i) v) =
    M.ρ (b.genF k i) (M.ρ (b.genY k y) v) -
      ((P.toLinearMap (P.root i) y : ℤ) : k) • M.ρ (b.genF k i) v
  comm_e_f : ∀ (i j : b.support) v, M.ρ (b.genE k i) (M.ρ (b.genF k j) v) =
    M.ρ (b.genF k j) (M.ρ (b.genE k i) v) +
      if i = j then M.ρ (b.genY k (P.coroot i)) v else 0
  iSup_weightVectors : ⨆ μ, weightVectors M μ = ⊤

variable [CharZero k]

/-- Different weights are independent. -/
theorem iSupIndep_weightVectors (M : Hopf.FDRep k (b.genAlgebra k)) :
    iSupIndep (weightVectors M) := by
  have h : Injective fun (μ : X) (y : Y) => ((P.toLinearMap μ y : ℤ) : k) := fun μ ν h => by
    refine P.toPerfPair.injective (LinearMap.ext fun y => ?_)
    exact Int.cast_injective (congrFun h y)
  exact (iSupIndep.iInf (fun y a => Module.End.eigenspace (M.ρ (b.genY k y)) a)
    fun y => Module.End.eigenspaces_iSupIndep _).comp h

open Classical in
/-- The weighted representation on the space of a module. -/
def IsWeighted.toWeightRep {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) :
    WeightRep k b M.V where
  wt := weightVectors M
  e i := M.ρ (b.genE k i)
  f i := M.ρ (b.genF k i)
  iSupIndep_wt := iSupIndep_weightVectors M
  iSup_wt := hM.iSup_weightVectors
  e_mem i μ x hx := mem_weightVectors.2 fun y => by
    rw [hM.comm_y_e, mem_weightVectors.1 hx y, map_smul, ← add_smul, map_add, LinearMap.add_apply,
      Int.cast_add]
  f_mem i μ x hx := mem_weightVectors.2 fun y => by
    rw [hM.comm_y_f, mem_weightVectors.1 hx y, map_smul, ← sub_smul, map_sub, LinearMap.sub_apply,
      Int.cast_sub]
  comm i j μ x hx := by
    rw [hM.comm_e_f, add_sub_cancel_left]
    split_ifs
    · exact mem_weightVectors.1 hx _
    · rfl

omit [CharZero k] in
/-- An element of the Lie algebra acts on a tensor product as a derivation. -/
theorem tensor_ρ_ι (M N : Hopf.FDRep k (b.genAlgebra k))
    (x : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)) (m : M.V) (n : N.V) :
    (M ⊗ N : Hopf.FDRep k (b.genAlgebra k)).ρ (UniversalEnvelopingAlgebra.ι k x) (m ⊗ₜ[k] n) =
      M.ρ (UniversalEnvelopingAlgebra.ι k x) m ⊗ₜ[k] n +
        m ⊗ₜ[k] N.ρ (UniversalEnvelopingAlgebra.ι k x) n := by
  show Hopf.tensorRep M.ρ N.ρ (UniversalEnvelopingAlgebra.ι k x) (m ⊗ₜ[k] n) = _
  rw [Hopf.tensorRep_of_comul_eq M.ρ N.ρ (g := 1)
    (UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι k _ x), map_one]
  rfl

omit [CharZero k] in
/-- An element of the Lie algebra acts on the dual by minus the transpose. -/
theorem dual_ρ_ι (M : Hopf.FDRep k (b.genAlgebra k))
    (x : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)) (φ : Module.Dual k M.V) (v : M.V) :
    Hopf.dualRep M.ρ (UniversalEnvelopingAlgebra.ι k x) φ v =
      -φ (M.ρ (UniversalEnvelopingAlgebra.ι k x) v) := by
  show φ (M.ρ (HopfAlgebra.antipode k (UniversalEnvelopingAlgebra.ι k x)) v) = _
  rw [show HopfAlgebra.antipode k (UniversalEnvelopingAlgebra.ι k x) =
    -UniversalEnvelopingAlgebra.ι k x from
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι k _ x, map_neg, LinearMap.neg_apply,
    map_neg]

omit [CharZero k] in
/-- The trivial module is weighted. -/
theorem IsWeighted.unit : b.IsWeighted (𝟙_ (Hopf.FDRep k (b.genAlgebra k))) := by
  suffices b.IsWeighted (k := k) (Hopf.FDRep.trivial k (b.genAlgebra k)) from this
  have h : ∀ (x : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)),
      Hopf.trivialRep k (b.genAlgebra k) (UniversalEnvelopingAlgebra.ι k x) = 0 := fun x => by
    refine LinearMap.ext fun r => ?_
    show Coalgebra.counit (R := k) (UniversalEnvelopingAlgebra.ι k x) * r = 0
    rw [show Coalgebra.counit (R := k) (UniversalEnvelopingAlgebra.ι k x) = 0 from
      UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι k _ x, zero_mul]
  classical
  constructor
  · intro y i v; simp only [genY, genE, h, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  · intro y i v; simp only [genY, genF, h, LinearMap.zero_apply, map_zero, smul_zero, sub_zero]
  · intro i j v
    simp only [genY, genE, genF, h, LinearMap.zero_apply, map_zero, ite_self, add_zero]
  · refine eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem 0 (mem_weightVectors.2 fun y => ?_)
    simp only [genY, h, LinearMap.zero_apply, map_zero, Int.cast_zero, zero_smul]

omit [CharZero k] in
/-- A tensor product of weighted modules is weighted. -/
theorem IsWeighted.tensor {M N : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (hN : b.IsWeighted N) : b.IsWeighted (M ⊗ N) := by
  classical
  constructor
  · intro y i v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      have h1 := hM.comm_y_e y i m
      have h2 := hN.comm_y_e y i n
      simp only [genY, genE] at h1 h2 ⊢
      simp only [tensor_ρ_ι, map_add, h1, h2, TensorProduct.add_tmul,
        TensorProduct.tmul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add]
      abel
    | add v w hv hw => simp only [map_add, hv, hw, smul_add]; abel
  · intro y i v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      have h1 := hM.comm_y_f y i m
      have h2 := hN.comm_y_f y i n
      simp only [genY, genF] at h1 h2 ⊢
      simp only [tensor_ρ_ι, map_add, h1, h2, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add]
      abel
    | add v w hv hw => simp only [map_add, hv, hw, smul_add]; abel
  · intro i j v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      have h1 := hM.comm_e_f i j m
      have h2 := hN.comm_e_f i j n
      simp only [genY, genE, genF] at h1 h2 ⊢
      simp only [tensor_ρ_ι, map_add, h1, h2, TensorProduct.add_tmul, TensorProduct.tmul_add]
      split_ifs
      · abel
      · simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero]; abel
    | add v w hv hw =>
      simp only [map_add, hv, hw]
      split_ifs <;> abel
  · refine eq_top_iff.2 ((TensorProduct.span_tmul_eq_top k M.V N.V).ge.trans
      (Submodule.span_le.2 ?_))
    rintro _ ⟨m, n, rfl⟩
    have hm : m ∈ ⨆ μ, weightVectors M μ := hM.iSup_weightVectors ▸ Submodule.mem_top
    induction hm using Submodule.iSup_induction' with
    | mem μ m hm =>
      have hn : n ∈ ⨆ μ, weightVectors N μ := hN.iSup_weightVectors ▸ Submodule.mem_top
      induction hn using Submodule.iSup_induction' with
      | mem ν n hn =>
        refine Submodule.mem_iSup_of_mem (μ + ν) (mem_weightVectors.2 fun y => ?_)
        have h1 := mem_weightVectors.1 hm y
        have h2 := mem_weightVectors.1 hn y
        simp only [genY] at h1 h2 ⊢
        rw [tensor_ρ_ι, h1, h2, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← add_smul,
          map_add, LinearMap.add_apply, Int.cast_add]
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add v w _ _ hv hw => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hv hw
    | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | add v w _ _ hv hw => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hv hw

/-- The dual of a weighted module is weighted. -/
theorem IsWeighted.dual {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) :
    b.IsWeighted (Mᘁ) := by
  suffices b.IsWeighted (k := k) { V := Module.Dual k M.V, ρ := Hopf.dualRep M.ρ } from this
  classical
  constructor
  · intro y i φ
    refine LinearMap.ext fun v => ?_
    have h := hM.comm_y_e y i v
    simp only [genY, genE] at h ⊢
    simp only [LinearMap.add_apply, LinearMap.smul_apply, dual_ρ_ι, h, map_add, map_smul,
      smul_eq_mul]
    ring
  · intro y i φ
    refine LinearMap.ext fun v => ?_
    have h := hM.comm_y_f y i v
    simp only [genY, genF] at h ⊢
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, dual_ρ_ι, h, map_sub, map_smul,
      smul_eq_mul]
    ring
  · intro i j φ
    refine LinearMap.ext fun v => ?_
    have h := hM.comm_e_f i j v
    simp only [genY, genE, genF] at h ⊢
    rw [LinearMap.add_apply, dual_ρ_ι, dual_ρ_ι, dual_ρ_ι, dual_ρ_ι, h, map_add]
    split_ifs
    · rw [dual_ρ_ι]; ring
    · simp
  · refine eq_top_iff.2 fun φ _ => ?_
    set ρ := hM.toWeightRep with hρ
    have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep ρ.iSupIndep_wt
    have hsum : φ = ∑ μ ∈ hfin.toFinset, φ ∘ₗ ρ.component μ := by
      refine ρ.hom_ext fun μ v hv => ?_
      rw [LinearMap.sum_apply]
      simp only [LinearMap.comp_apply, ρ.component_apply_of_mem _ hv, apply_ite φ, map_zero,
        Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · have h0 : v = 0 := by
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
          exact (Submodule.mem_bot k).1 (h ▸ hv)
        rw [h0, map_zero]
    rw [hsum]
    refine Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem (-μ)
      (mem_weightVectors.2 fun y => ?_)
    refine ρ.hom_ext fun ν v hv => ?_
    have hy := mem_weightVectors.1 hv y
    simp only [genY] at hy ⊢
    rw [dual_ρ_ι, hy, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, LinearMap.comp_apply,
      ρ.component_apply_of_mem _ hv]
    split_ifs with h
    · subst h; simp
    · simp

/-- Weighted modules are closed under the monoidal structure. -/
instance : ObjectProperty.IsMonoidal (b.IsWeighted (k := k)) where
  prop_unit := IsWeighted.unit
  prop_tensor _ _ := IsWeighted.tensor

end RootPairing.Base
