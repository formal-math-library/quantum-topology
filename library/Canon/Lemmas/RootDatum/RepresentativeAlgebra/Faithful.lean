import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Group
import Mathlib.LinearAlgebra.Prod

/-!
# A faithful weighted representation

Products of weighted representations are weighted, so every function is one matrix coefficient,
and a finite set of generators of the functions occurs in one representation: its Lie algebra
action is faithful.

## Main results

* `RootPairing.Base.FunctionRing.exists_eq_coefficient`: every function is a matrix coefficient.
* `RootPairing.Base.FunctionRing.exists_faithful`: a representation on which the Lie algebra
  acts faithfully.
-/

noncomputable section

open Function HopfAlgebra

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base

universe u

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type u} [Field k] {b : P.Base}

/-- The product of two modules. -/
@[reducible]
def prodModule (M N : Hopf.FDRep k (b.genAlgebra k)) : Hopf.FDRep k (b.genAlgebra k) where
  V := M.V × N.V
  ρ := Hopf.prodRep M.ρ N.ρ

/-- A product of weighted modules is weighted. -/
theorem IsWeighted.prod {M N : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (hN : b.IsWeighted N) : b.IsWeighted (prodModule M N) := by
  classical
  constructor
  · intro y i v
    exact Prod.ext (hM.comm_y_e y i v.1) (hN.comm_y_e y i v.2)
  · intro y i v
    exact Prod.ext (hM.comm_y_f y i v.1) (hN.comm_y_f y i v.2)
  · intro i j v
    refine Prod.ext ?_ ?_
    · refine (hM.comm_e_f i j v.1).trans ?_
      split_ifs <;> rfl
    · refine (hN.comm_e_f i j v.2).trans ?_
      split_ifs <;> rfl
  · refine eq_top_iff.2 fun v _ => ?_
    have h1 : ⨆ μ, weightVectors M μ ≤
        (⨆ μ, weightVectors (prodModule M N) μ).comap (LinearMap.inl k M.V N.V) :=
      iSup_le fun μ x hx => Submodule.mem_iSup_of_mem μ (mem_weightVectors.2 fun y =>
        Prod.ext (mem_weightVectors.1 hx y)
          ((map_zero (N.ρ (b.genY k y))).trans (smul_zero ((P.toLinearMap μ y : ℤ) : k)).symm))
    have h2 : ⨆ μ, weightVectors N μ ≤
        (⨆ μ, weightVectors (prodModule M N) μ).comap (LinearMap.inr k M.V N.V) :=
      iSup_le fun μ x hx => Submodule.mem_iSup_of_mem μ (mem_weightVectors.2 fun y =>
        Prod.ext ((map_zero (M.ρ (b.genY k y))).trans (smul_zero ((P.toLinearMap μ y : ℤ) : k)).symm)
          (mem_weightVectors.1 hx y))
    have hv : v = LinearMap.inl k M.V N.V v.1 + LinearMap.inr k M.V N.V v.2 := by simp
    rw [hv]
    exact add_mem (h1 (hM.iSup_weightVectors ▸ Submodule.mem_top))
      (h2 (hN.iSup_weightVectors ▸ Submodule.mem_top))

variable [CharZero k]

namespace FunctionRing

omit [CharZero k] in
/-- The coefficients of a factor occur in a product. -/
theorem exists_coefficient_prod_left {M N : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (hN : b.IsWeighted N) (v : M.V) (φ : Module.Dual k M.V) :
    ∃ w ψ, coefficient (hM.prod hN) w ψ = coefficient hM v φ :=
  ⟨(v, 0), φ ∘ₗ LinearMap.fst k M.V N.V, ext fun _ => rfl⟩

omit [CharZero k] in
/-- The coefficients of a factor occur in a product. -/
theorem exists_coefficient_prod_right {M N : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (hN : b.IsWeighted N) (v : N.V) (φ : Module.Dual k N.V) :
    ∃ w ψ, coefficient (hM.prod hN) w ψ = coefficient hN v φ :=
  ⟨(0, v), φ ∘ₗ LinearMap.snd k M.V N.V, ext fun _ => rfl⟩

omit [CharZero k] in
/-- Every function is a matrix coefficient of one representation. -/
theorem exists_eq_coefficient (f : b.FunctionRing k) :
    ∃ (M : Hopf.FDRep k (b.genAlgebra k)) (hM : b.IsWeighted M) (v : M.V)
      (φ : Module.Dual k M.V), coefficient hM v φ = f := by
  induction f using FunctionRing.induction with
  | coeff M hM v φ => exact ⟨M, hM, v, φ, rfl⟩
  | zero =>
    exact ⟨_, IsWeighted.unit, (0 : k), (0 : k →ₗ[k] k), ext fun u => by
      rw [toForm_coefficient, map_zero, LinearMap.zero_apply]; rfl⟩
  | add f g hf hg =>
    obtain ⟨M, hM, v, φ, rfl⟩ := hf
    obtain ⟨N, hN, w, ψ, rfl⟩ := hg
    refine ⟨_, hM.prod hN, (v, w), φ ∘ₗ LinearMap.fst k M.V N.V + ψ ∘ₗ LinearMap.snd k M.V N.V,
      ext fun u => ?_⟩
    simp only [map_add, LinearMap.add_apply, toForm_coefficient, LinearMap.comp_apply]
    rfl
  | smul c f hf =>
    obtain ⟨M, hM, v, φ, rfl⟩ := hf
    exact ⟨M, hM, v, c • φ, ext fun u => by
      simp only [map_smul, toForm_coefficient, LinearMap.smul_apply]⟩

omit [CharZero k] in
/-- Finitely many functions are matrix coefficients of one representation. -/
theorem exists_forall_eq_coefficient (S : Finset (b.FunctionRing k)) :
    ∃ (M : Hopf.FDRep k (b.genAlgebra k)) (hM : b.IsWeighted M),
      ∀ f ∈ S, ∃ v φ, coefficient hM v φ = f := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_, IsWeighted.unit, by simp⟩
  | insert f S _ ih =>
    obtain ⟨M, hM, hS⟩ := ih
    obtain ⟨N, hN, v, φ, rfl⟩ := exists_eq_coefficient f
    refine ⟨_, hN.prod hM, fun g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact exists_coefficient_prod_left hN hM v φ
    · obtain ⟨w, ψ, rfl⟩ := hS g hg
      exact exists_coefficient_prod_right hN hM w ψ

variable [Fintype ι] [P.IsReduced] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **A faithful representation**: a point derivation acting as zero on it is zero. -/
theorem exists_faithful :
    ∃ (M : Hopf.FDRep k (b.genAlgebra k)) (hM : b.IsWeighted M),
      Injective (toComod hM).lieAction := by
  obtain ⟨S, hS⟩ := (finiteType (k := k) (b := b)).out
  obtain ⟨M, hM, hgen⟩ := exists_forall_eq_coefficient S
  refine ⟨M, hM, (injective_iff_map_eq_zero _).2 fun ξ hξ => PointDerivation.ext fun a => ?_⟩
  rw [map_zero, LinearMap.zero_apply]
  have ha : a ∈ Algebra.adjoin k (S : Set (b.FunctionRing k)) := hS ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨v, φ, rfl⟩ := hgen f hf
    rw [← coeffMap_toComod hM φ v, ← FDComod.apply_act, ← FDComod.lieAction_apply, hξ,
      LinearMap.zero_apply, map_zero]
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [PointDerivation.toForm_mul, hx, hy, mul_zero, zero_mul, add_zero]

end FunctionRing

end RootPairing.Base
