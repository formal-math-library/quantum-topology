import Canon.AlgebraicTopology.TQFT.FiniteGauge.Quinn.EulerChar
import Canon.Models.FirstHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UnitInterval

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable section

namespace EulerCharModels

/-- The coefficients `ULift ℚ` of `eulerChar`, as a `ℚ`-module in universe `u`. -/
abbrev QQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

/-- The functor `H_k(-; ℚ)` on `TopCat.{u}` used by `eulerChar`. -/
abbrev FQ (k : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
  (singularHomologyFunctor (ModuleCat.{u} ℚ) k).obj QQ

/-- `H_k(X; ℚ)`, the `k`-th summand of `eulerChar X`. -/
abbrev HQ (k : ℕ) (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℚ :=
  (FQ k).obj (TopCat.of X)

section Sum

variable (X : Type u) [TopologicalSpace X]

/-- If `H_k(X; ℚ)` has rank `0` for every `k` outside a finite set `s`, then `χ(X)` is the
finite sum `∑_{k ∈ s} (-1)^k dim H_k(X; ℚ)`. -/
theorem eulerChar_eq_sum (s : Finset ℕ) (h : ∀ k ∉ s, Module.finrank ℚ (HQ k X) = 0) :
    eulerChar X = ∑ k ∈ s, (-1) ^ k * (Module.finrank ℚ (HQ k X) : ℤ) := by
  unfold eulerChar
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ s
    ((GradedObject.finrankSupport_subset_iff _ _).2 h)]
  simp only [ComplexShape.eulerCharSignsDownNat_χ, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]

/-- A zero module has rank `0`: the form in which vanishing of `H_k` feeds `eulerChar_eq_sum`. -/
theorem finrank_HQ_eq_zero {k : ℕ} (h : IsZero (HQ k X)) : Module.finrank ℚ (HQ k X) = 0 :=
  have := ModuleCat.isZero_iff_subsingleton.1 h
  Module.finrank_zero_of_subsingleton

/-- A path-connected space has `dim H₀(X; ℚ) = 1`. -/
theorem finrank_HQ_zero [PathConnectedSpace X] : Module.finrank ℚ (HQ 0 X) = 1 := by
  rw [LinearEquiv.finrank_eq (asIso ((TopCat.of X).singularHomology₀ε QQ)).toLinearEquiv,
    finrank_ulift, Module.finrank_self]

/-- A path-connected space with `H_k(X; ℚ) = 0` for all `k ≥ 2` has
`χ(X) = 1 - dim H₁(X; ℚ)`. -/
theorem eulerChar_eq_one_sub_finrank_HQ_one [PathConnectedSpace X]
    (h : ∀ k, 2 ≤ k → IsZero (HQ k X)) :
    eulerChar X = 1 - (Module.finrank ℚ (HQ 1 X) : ℤ) := by
  rw [eulerChar_eq_sum X {0, 1} fun k hk => finrank_HQ_eq_zero X (h k (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    omega)), Finset.sum_pair zero_ne_one, finrank_HQ_zero]
  ring

end Sum

section Invariance

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps `f ≃ g : X → Y` induce the same map `H_k(X; ℚ) → H_k(Y; ℚ)`. -/
theorem map_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (k : ℕ) :
    (FQ k).map (TopCat.ofHom f) = (FQ k).map (TopCat.ofHom g) :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (C := ModuleCat.{u} ℚ)
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) h.some QQ k

/-- A homotopy equivalence `X ≃ₕ Y` induces an isomorphism `H_k(X; ℚ) ≅ H_k(Y; ℚ)`. -/
def isoHQOfHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) : HQ k X ≅ HQ k Y where
  hom := (FQ k).map (TopCat.ofHom e.toFun)
  inv := (FQ k).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← CategoryTheory.Functor.map_comp, ← TopCat.ofHom_comp, map_eq_of_homotopic e.left_inv,
      TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    rw [← CategoryTheory.Functor.map_comp, ← TopCat.ofHom_comp, map_eq_of_homotopic e.right_inv,
      TopCat.ofHom_id, CategoryTheory.Functor.map_id]

/-- Homotopy equivalent spaces have the same Euler characteristic. -/
theorem eulerChar_congr_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    eulerChar X = eulerChar Y := by
  unfold eulerChar GradedObject.eulerChar
  refine finsum_congr fun k => ?_
  rw [LinearEquiv.finrank_eq (isoHQOfHomotopyEquiv e k).toLinearEquiv]

/-- Homeomorphic spaces have the same Euler characteristic. -/
theorem eulerChar_congr_of_homeomorph (e : X ≃ₜ Y) : eulerChar X = eulerChar Y :=
  eulerChar_congr_of_homotopyEquiv e.toHomotopyEquiv

end Invariance

section Contractible

variable (X : Type u) [TopologicalSpace X]

/-- A contractible space has `H_k(X; ℚ) = 0` for every `k ≠ 0`. -/
theorem isZero_HQ_of_contractible [ContractibleSpace X] {k : ℕ} (hk : k ≠ 0) :
    IsZero (HQ k X) := by
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  have : TotallyDisconnectedSpace PUnit.{u + 1} :=
    ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  have hP : IsZero (HQ k PUnit.{u + 1}) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} ℚ) k QQ
      (TopCat.of PUnit.{u + 1}) hk
  have hc : TopCat.ofHom (ContinuousMap.const X x) =
      TopCat.ofHom (ContinuousMap.const X PUnit.unit) ≫
        TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x) := rfl
  have h := map_eq_of_homotopic hx k
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, hc, CategoryTheory.Functor.map_comp,
    hP.eq_of_src ((FQ k).map _) 0, comp_zero] at h
  exact (IsZero.iff_id_eq_zero _).2 h

/-- A contractible space has Euler characteristic `1`. -/
theorem eulerChar_of_contractible [ContractibleSpace X] : eulerChar X = 1 := by
  rw [eulerChar_eq_sum X {0} fun k hk =>
    finrank_HQ_eq_zero X (isZero_HQ_of_contractible X (Finset.notMem_singleton.1 hk)),
    Finset.sum_singleton, finrank_HQ_zero]
  norm_num

/-- The unit interval `[0,1]` has Euler characteristic `1`. -/
theorem eulerChar_unitInterval : eulerChar unitInterval = 1 :=
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  eulerChar_of_contractible unitInterval

end Contractible

section Discrete

/-- A finite totally disconnected space has Euler characteristic equal to its number of
points. -/
theorem eulerChar_eq_card (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X]
    [Fintype X] : eulerChar X = Fintype.card X := by
  classical
  rw [eulerChar_eq_sum X {0} fun k hk => finrank_HQ_eq_zero X
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} ℚ) k QQ
      (TopCat.of X) (Finset.notMem_singleton.1 hk)), Finset.sum_singleton]
  have e := (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{u} ℚ) QQ
    (TopCat.of X) ≪≫ ModuleCat.coprodIsoDirectSum (fun _ : X => QQ)).toLinearEquiv
  rw [LinearEquiv.finrank_eq e, Module.finrank_directSum]
  simp only [finrank_ulift, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, pow_zero, one_mul]

/-- The two endpoints `{0, 1}` of the unit interval. -/
def endpoints : Set unitInterval := {0, 1}

/-- The relative Euler characteristic of the interval relative to its endpoints is
`e([0,1], {0,1}) = χ([0,1]) - χ({0,1}) = 1 - 2 = -1`. -/
theorem relativeEulerChar_endpoints : relativeEulerChar endpoints = -1 := by
  classical
  have : Finite endpoints := ((Set.finite_singleton 1).insert 0).to_subtype
  have : Fintype endpoints := Fintype.ofFinite _
  have hc : Fintype.card endpoints = 2 := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, endpoints,
      Set.ncard_pair (by simp)]
  rw [relativeEulerChar, eulerChar_unitInterval, eulerChar_eq_card, hc]
  norm_num

end Discrete

section Coefficients

/-- `H_k(X; ℚ)` with Mathlib's coefficients `ℚ` (no `ULift`), as in
`Canon/Models/FirstHomology.lean`. -/
abbrev HR (k : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

/-- The coefficient isomorphism `ULift ℚ ≅ ℚ` of `ℚ`-modules. -/
def coeffIso : (QQ : ModuleCat.{0} ℚ) ≅ ModuleCat.of ℚ ℚ :=
  (ULift.moduleEquiv : ULift.{0} ℚ ≃ₗ[ℚ] ℚ).toModuleIso

/-- `H_k(X; ULift ℚ) ≅ H_k(X; ℚ)`: the summands of `eulerChar` are Mathlib's rational
homology. -/
def isoHQHR (k : ℕ) (X : Type) [TopologicalSpace X] : HQ k X ≅ HR k X :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).mapIso coeffIso).app (TopCat.of X)

/-- The ranks of `H_k(X; ULift ℚ)` and `H_k(X; ℚ)` agree. -/
theorem finrank_HQ_eq_finrank_HR (k : ℕ) (X : Type) [TopologicalSpace X] :
    Module.finrank ℚ (HQ k X) = Module.finrank ℚ (HR k X) :=
  LinearEquiv.finrank_eq (isoHQHR k X).toLinearEquiv

/-- `H_k(X; ULift ℚ)` vanishes iff `H_k(X; ℚ)` does. -/
theorem isZero_HQ_iff (k : ℕ) (X : Type) [TopologicalSpace X] :
    IsZero (HQ k X) ↔ IsZero (HR k X) :=
  ⟨fun h => h.of_iso (isoHQHR k X).symm, fun h => h.of_iso (isoHQHR k X)⟩

/-- The rank of `H₁(X; ULift ℚ)` is the rank of `FirstHomology.H1 ℚ X`. -/
theorem finrank_HQ_one (X : Type) [TopologicalSpace X] :
    Module.finrank ℚ (HQ 1 X) = Module.finrank ℚ (FirstHomology.H1 ℚ X) :=
  finrank_HQ_eq_finrank_HR 1 X

/-- A path-connected space with `H_k(X; ℚ) = 0` for all `k ≥ 2` has
`χ(X) = 1 - dim_ℚ FirstHomology.H1 ℚ X`. -/
theorem eulerChar_eq_one_sub_finrank_H1 (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (h : ∀ k, 2 ≤ k → IsZero (HR k X)) :
    eulerChar X = 1 - (Module.finrank ℚ (FirstHomology.H1 ℚ X) : ℤ) := by
  rw [eulerChar_eq_one_sub_finrank_HQ_one X fun k hk => (isZero_HQ_iff k X).2 (h k hk),
    finrank_HQ_one]

/-- If `H_k(S¹; ℚ) = 0` for all `k ≥ 2`, then the circle has Euler characteristic `0`
(`H₁(S¹; ℚ) ≅ ℚ` is `FirstHomology.circleEquiv`). -/
theorem eulerChar_circle_of_isZero (h : ∀ k, 2 ≤ k → IsZero (HR k Circle)) :
    eulerChar Circle = 0 := by
  rw [eulerChar_eq_one_sub_finrank_H1 Circle h,
    LinearEquiv.finrank_eq (FirstHomology.circleEquiv ℚ), Module.finrank_self]
  norm_num

end Coefficients

end EulerCharModels
