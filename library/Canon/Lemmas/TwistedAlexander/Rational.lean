import Canon.Lemmas.TwistedAlexander.Group
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Twisted Alexander modules with rational coefficients

Let `ρ` be a representation of a group `π` on an abelian group `V` and `ρ'` a representation on
a rational vector space `V'` that is the rationalisation of `V`: there is an additive map
`f : V → V'` commuting with the actions, onto up to nonzero integer factors and with kernel
consisting of elements killed by a nonzero integer. The examples are `V' = ℚ ⊗ V` and the
permutation modules `ℤ[X] → ℚ[X]` of a `π`-set `X`. Then for every `φ : π → ℤ` and every degree
the twisted Alexander module of `(π, φ, ρ')` over `ℚ[t^{±1}]` is the rationalisation of the
twisted Alexander module of `(π, φ, ρ)` over `ℤ[t^{±1}]`
(`TwistedAlexanderB.exists_semilinearMap_module`). Consequently the image in `ℚ[t^{±1}]` of a
nonzero order of the integral module is an order of the rational module, one module is a torsion
module if and only if the other is, and the dimension of the rational module over `ℚ` is the
difference between the highest and the lowest exponent of the order.

## Contents

* Short complexes of modules over two rings: a semilinear map of short complexes induces a
  semilinear map on homology (`CategoryTheory.ShortComplex.moduleCatHomologyMapₛₗ`); if the maps
  are rationalisations in the sense above, so is the map on homology.
* Finitely supported functions: the map induced by a rationalisation is a rationalisation.
* Group homology: a semilinear map of representations over two rings that commutes with the
  actions induces a semilinear map on group homology (`groupHomology.mapₛₗ`), which is a
  rationalisation if the map of coefficients is.
* Modules over `ℤ[T;T⁻¹]` and `ℚ[T;T⁻¹]`: orders, torsion and dimension under a semilinear
  rationalisation.
* Twisted Alexander modules: the map `p ⊗ v ↦ p ⊗ f v` from `ℤ[t^{±1}] ⊗ V` to
  `ℚ[t^{±1}] ⊗_ℚ V'` (`TwistedAlexanderB.rationalTensorMap`) and the induced maps of twisted
  Alexander modules.
-/

open CategoryTheory

universe v u u'

namespace CategoryTheory.ShortComplex

variable {k : Type u} {k' : Type u'} [Ring k] [Ring k'] {ι : k →+* k'}
  (S : ShortComplex (ModuleCat.{v} k)) (S' : ShortComplex (ModuleCat.{v} k'))
  (φ₁ : S.X₁ →ₛₗ[ι] S'.X₁) (φ₂ : S.X₂ →ₛₗ[ι] S'.X₂) (φ₃ : S.X₃ →ₛₗ[ι] S'.X₃)
  (h₁₂ : ∀ x, φ₂ (S.f.hom x) = S'.f.hom (φ₁ x)) (h₂₃ : ∀ x, φ₃ (S.g.hom x) = S'.g.hom (φ₂ x))

/-- The homology of a short complex of modules as the quotient of the kernel of the second map
by the image of the first, as a linear equivalence. -/
noncomputable def moduleCatHomologyLinearEquiv :
    S.homology ≃ₗ[k] LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles :=
  S.moduleCatHomologyIso.toLinearEquiv

/-- The map on cycles induced by a semilinear map of short complexes of modules over two
rings. -/
noncomputable def moduleCatCyclesMapₛₗ :
    LinearMap.ker S.g.hom →ₛₗ[ι] LinearMap.ker S'.g.hom :=
  (φ₂.comp (LinearMap.ker S.g.hom).subtype).codRestrict (LinearMap.ker S'.g.hom) fun z => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← h₂₃,
      LinearMap.mem_ker.mp z.2, map_zero]

include h₁₂ in
/-- The map on cycles induced by a semilinear map of short complexes of modules sends boundaries to
boundaries. -/
theorem range_le_comap_moduleCatCyclesMapₛₗ :
    LinearMap.range S.moduleCatToCycles ≤
      (LinearMap.range S'.moduleCatToCycles).comap (moduleCatCyclesMapₛₗ S S' φ₂ φ₃ h₂₃) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨φ₁ x, Subtype.ext (h₁₂ x).symm⟩

/-- The map on homology induced by a semilinear map of short complexes of modules over two
rings. -/
noncomputable def moduleCatHomologyMapₛₗ : S.homology →ₛₗ[ι] S'.homology :=
  (S'.moduleCatHomologyLinearEquiv.symm.toLinearMap.comp
    (Submodule.mapQ _ _ (moduleCatCyclesMapₛₗ S S' φ₂ φ₃ h₂₃)
      (range_le_comap_moduleCatCyclesMapₛₗ S S' φ₁ φ₂ φ₃ h₁₂ h₂₃))).comp
    S.moduleCatHomologyLinearEquiv.toLinearMap

/-- The map on homology induced by a semilinear map of short complexes of modules sends the class of
a cycle to the class of its image under the map on cycles. -/
theorem moduleCatHomologyMapₛₗ_symm_mk (z : LinearMap.ker S.g.hom) :
    moduleCatHomologyMapₛₗ S S' φ₁ φ₂ φ₃ h₁₂ h₂₃
        (S.moduleCatHomologyLinearEquiv.symm (Submodule.Quotient.mk z)) =
      S'.moduleCatHomologyLinearEquiv.symm
        (Submodule.Quotient.mk (moduleCatCyclesMapₛₗ S S' φ₂ φ₃ h₂₃ z)) := by
  change S'.moduleCatHomologyLinearEquiv.symm (Submodule.mapQ _ _ _ _
    (S.moduleCatHomologyLinearEquiv (S.moduleCatHomologyLinearEquiv.symm _))) = _
  rw [LinearEquiv.apply_symm_apply, Submodule.mapQ_apply]

/-- If the middle map of a semilinear map of short complexes is onto up to nonzero integer
factors and the kernel of the right map consists of elements killed by a nonzero integer, then
the map on homology is onto up to nonzero integer factors. -/
theorem exists_zsmul_eq_moduleCatHomologyMapₛₗ
    (hs₂ : ∀ y : S'.X₂, ∃ n : ℤ, n ≠ 0 ∧ ∃ x : S.X₂, n • y = φ₂ x)
    (hk₃ : ∀ x : S.X₃, φ₃ x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0) (y : S'.homology) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x : S.homology,
      n • y = moduleCatHomologyMapₛₗ S S' φ₁ φ₂ φ₃ h₁₂ h₂₃ x := by
  obtain ⟨z', hz'⟩ := Submodule.Quotient.mk_surjective _ (S'.moduleCatHomologyLinearEquiv y)
  obtain ⟨n, hn, x₂, hx₂⟩ := hs₂ z'.1
  have h3 : φ₃ (S.g.hom x₂) = 0 := by
    rw [h₂₃, ← hx₂, map_zsmul, LinearMap.mem_ker.mp z'.2, smul_zero]
  obtain ⟨m, hm, hmx⟩ := hk₃ _ h3
  have hcyc : m • x₂ ∈ LinearMap.ker S.g.hom := by
    rw [LinearMap.mem_ker, map_zsmul, hmx]
  refine ⟨m * n, mul_ne_zero hm hn,
    S.moduleCatHomologyLinearEquiv.symm (Submodule.Quotient.mk ⟨m • x₂, hcyc⟩), ?_⟩
  have h4 : moduleCatCyclesMapₛₗ S S' φ₂ φ₃ h₂₃ ⟨m • x₂, hcyc⟩ = (m * n) • z' := by
    apply Subtype.ext
    change φ₂ (m • x₂) = ((m * n) • z' : LinearMap.ker S'.g.hom)
    rw [map_zsmul, ← hx₂, mul_smul]
    rfl
  rw [moduleCatHomologyMapₛₗ_symm_mk, h4,
    ← Submodule.mkQ_apply, map_zsmul, Submodule.mkQ_apply, hz', map_zsmul,
    LinearEquiv.symm_apply_apply]

/-- If the left map of a semilinear map of short complexes is onto up to nonzero integer factors
and the kernel of the middle map consists of elements killed by a nonzero integer, then so does
the kernel of the map on homology. -/
theorem exists_zsmul_eq_zero_of_moduleCatHomologyMapₛₗ_eq_zero
    (hs₁ : ∀ y : S'.X₁, ∃ n : ℤ, n ≠ 0 ∧ ∃ x : S.X₁, n • y = φ₁ x)
    (hk₂ : ∀ x : S.X₂, φ₂ x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0) (x : S.homology)
    (hx : moduleCatHomologyMapₛₗ S S' φ₁ φ₂ φ₃ h₁₂ h₂₃ x = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (S.moduleCatHomologyLinearEquiv x)
  have hx' : x = S.moduleCatHomologyLinearEquiv.symm (Submodule.Quotient.mk z) := by
    rw [hz, LinearEquiv.symm_apply_apply]
  rw [hx', moduleCatHomologyMapₛₗ_symm_mk, LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨y', hy'⟩ := hx
  have hy'' : S'.f.hom y' = φ₂ z.1 := congrArg Subtype.val hy'
  obtain ⟨n, hn, y, hy⟩ := hs₁ y'
  have h2 : φ₂ (n • z.1 - S.f.hom y) = 0 := by
    rw [map_sub, map_zsmul, h₁₂, ← hy, map_zsmul, hy'', sub_self]
  obtain ⟨m, hm, hmz⟩ := hk₂ _ h2
  refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
  rw [hx', ← map_zsmul, LinearEquiv.map_eq_zero_iff, ← Submodule.mkQ_apply, ← map_zsmul,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨m • y, Subtype.ext ?_⟩
  change S.f.hom (m • y) = ((m * n) • z : LinearMap.ker S.g.hom)
  rw [smul_sub, sub_eq_zero, smul_smul] at hmz
  rw [map_zsmul, ← hmz]
  rfl

end CategoryTheory.ShortComplex

namespace Finsupp

variable {α A B F : Type*} [AddCommGroup A] [AddCommGroup B] [FunLike F A B]
  [AddMonoidHomClass F A B] (f : F)

/-- If every element of `B` has a nonzero integer multiple in the image of the additive map
`f : A → B`, then the same holds for the map of finitely supported functions induced by `f`. -/
theorem exists_zsmul_eq_mapRange
    (hs : ∀ b : B, ∃ n : ℤ, n ≠ 0 ∧ ∃ a : A, n • b = f a) (y : α →₀ B) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x : α →₀ A, n • y = mapRange f (map_zero f) x := by
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add y₁ y₂ h₁ h₂ =>
    obtain ⟨n₁, hn₁, x₁, hx₁⟩ := h₁
    obtain ⟨n₂, hn₂, x₂, hx₂⟩ := h₂
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, n₂ • x₁ + n₁ • x₂, ?_⟩
    have h1 : ∀ (m : ℤ) (x : α →₀ A), mapRange f (map_zero f) (m • x) =
        m • mapRange f (map_zero f) x := fun m x =>
      map_zsmul (mapRange.addMonoidHom (AddMonoidHomClass.toAddMonoidHom f)) m x
    have h2 : mapRange f (map_zero f) (n₂ • x₁ + n₁ • x₂) =
        mapRange f (map_zero f) (n₂ • x₁) + mapRange f (map_zero f) (n₁ • x₂) :=
      map_add (mapRange.addMonoidHom (AddMonoidHomClass.toAddMonoidHom f)) _ _
    rw [h2, h1, h1, ← hx₁, ← hx₂, smul_add, mul_smul, smul_comm n₁ n₂ y₁, mul_smul,
      smul_comm n₁ n₂ y₂]
  | single i b =>
    obtain ⟨n, hn, a, ha⟩ := hs b
    exact ⟨n, hn, single i a, by rw [mapRange_single, ← ha, smul_single]⟩

/-- If every element of the kernel of the additive map `f : A → B` is killed by a nonzero
integer, then the same holds for the map of finitely supported functions induced by `f`. -/
theorem exists_zsmul_eq_zero_of_mapRange_eq_zero
    (hk : ∀ a : A, f a = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • a = 0) (x : α →₀ A)
    (hx : mapRange f (map_zero f) x = 0) : ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  classical
  have h1 : ∀ i, f (x i) = 0 := fun i => by
    have := DFunLike.congr_fun hx i
    rwa [mapRange_apply, zero_apply] at this
  choose c hc hcx using fun i => hk (x i) (h1 i)
  refine ⟨∏ i ∈ x.support, c i, Finset.prod_ne_zero_iff.mpr fun i _ => hc i, ?_⟩
  ext i
  rw [smul_apply, zero_apply]
  by_cases hi : i ∈ x.support
  · rw [← Finset.prod_erase_mul _ _ hi, mul_smul, hcx, smul_zero]
  · rw [notMem_support_iff.mp hi, smul_zero]

end Finsupp

namespace groupHomology

open Finsupp Rep

variable {G : Type u} [Group G] {k k' : Type u} [CommRing k] [CommRing k'] {ι : k →+* k'}
  (A : Rep k G) (A' : Rep k' G) (f : A →ₛₗ[ι] A')
  (hf : ∀ (g : G) (a : A), f (A.ρ g a) = A'.ρ g (f a))

include hf in
/-- A semilinear map of representations that commutes with the actions induces a map of the
complexes of inhomogeneous chains. -/
theorem mapRange_inhomogeneousChains_d (i j : ℕ) (x : (inhomogeneousChains A).X i) :
    mapRange.linearMap f (((inhomogeneousChains A).d i j).hom x) =
      ((inhomogeneousChains A').d i j).hom (mapRange.linearMap f x) := by
  by_cases h : i = j + 1
  · subst h
    rw [inhomogeneousChains.d_def, inhomogeneousChains.d_def]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | single g a =>
      have h1 := inhomogeneousChains.d_single (A := A) j g a
      have h2 := inhomogeneousChains.d_single (A := A') j g (f a)
      have h3 : mapRange.linearMap f (single g a) = single g (f a) := by
        rw [mapRange.linearMap_apply, mapRange_single]
      rw [h3]
      change mapRange.linearMap f (inhomogeneousChains.d A j (single g a)) =
        inhomogeneousChains.d A' j (single g (f a))
      rw [h1, h2, map_add, map_sum]
      congr 1
      · rw [mapRange.linearMap_apply, mapRange_single]
        exact congrArg _ (hf _ a)
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [LinearMap.map_smulₛₗ, mapRange.linearMap_apply, mapRange_single, map_pow, map_neg,
          map_one]
  · rw [(inhomogeneousChains A).shape i j (fun h' => h h'.symm),
      (inhomogeneousChains A').shape i j (fun h' => h h'.symm)]
    simp

/-- The map on group homology induced by a semilinear map of representations of a group over
two rings that commutes with the actions. -/
noncomputable def mapₛₗ (n : ℕ) : groupHomology A n →ₛₗ[ι] groupHomology A' n :=
  ShortComplex.moduleCatHomologyMapₛₗ ((inhomogeneousChains A).sc n)
    ((inhomogeneousChains A').sc n) (mapRange.linearMap f) (mapRange.linearMap f)
    (mapRange.linearMap f) (mapRange_inhomogeneousChains_d A A' f hf _ _)
    (mapRange_inhomogeneousChains_d A A' f hf _ _)

/-- **Group homology commutes with rationalisation, surjectivity.** If every element of `A'` has
a nonzero integer multiple in the image of `f : A → A'` and every element of the kernel of `f` is
killed by a nonzero integer, then every class in the homology with coefficients in `A'` has a
nonzero integer multiple that comes from the homology with coefficients in `A`. -/
theorem exists_zsmul_eq_mapₛₗ (hs : ∀ b : A', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : A, n • b = f a)
    (hk : ∀ a : A, f a = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • a = 0) (n : ℕ) (y : groupHomology A' n) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ x : groupHomology A n, m • y = mapₛₗ A A' f hf n x :=
  ShortComplex.exists_zsmul_eq_moduleCatHomologyMapₛₗ _ _ _ _ _ _ _
    (fun y => Finsupp.exists_zsmul_eq_mapRange f hs y)
    (fun x hx => Finsupp.exists_zsmul_eq_zero_of_mapRange_eq_zero f hk x hx) y

/-- **Group homology commutes with rationalisation, injectivity.** Under the same hypotheses,
a class in the homology with coefficients in `A` that dies in the homology with coefficients in
`A'` is killed by a nonzero integer. -/
theorem exists_zsmul_eq_zero_of_mapₛₗ_eq_zero
    (hs : ∀ b : A', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : A, n • b = f a)
    (hk : ∀ a : A, f a = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • a = 0) (n : ℕ) (x : groupHomology A n)
    (hx : mapₛₗ A A' f hf n x = 0) : ∃ m : ℤ, m ≠ 0 ∧ m • x = 0 :=
  ShortComplex.exists_zsmul_eq_zero_of_moduleCatHomologyMapₛₗ_eq_zero _ _ _ _ _ _ _
    (fun y => Finsupp.exists_zsmul_eq_mapRange f hs y)
    (fun x hx => Finsupp.exists_zsmul_eq_zero_of_mapRange_eq_zero f hk x hx) x hx

end groupHomology

open scoped LaurentPolynomial Polynomial TensorProduct

namespace LaurentPolynomial

/-- A constant Laurent polynomial is zero only if the constant is zero. -/
theorem eq_zero_of_C_eq_zero {R : Type*} [Semiring R] {a : R} (h : (C a : R[T;T⁻¹]) = 0) :
    a = 0 := by
  have h1 : (C a : R[T;T⁻¹]).coeff 0 = (0 : R[T;T⁻¹]).coeff 0 := by rw [h]
  rwa [C_apply, if_pos rfl] at h1

section Semilinear

variable {M M' : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [AddCommGroup M']
  [Module ℚ[T;T⁻¹] M']
  (j : M →ₛₗ[AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)] M')
  (hs : ∀ y : M', ∃ n : ℤ, n ≠ 0 ∧ ∃ x : M, n • y = j x)
  (hk : ∀ x : M, j x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0)

include hs hk

/-- Let `j : M → M'` be a map from a module over `ℤ[T;T⁻¹]` to a module over `ℚ[T;T⁻¹]`,
semilinear over the inclusion of the rings, onto up to nonzero integer factors and with kernel
consisting of elements killed by a nonzero integer (so `M'` is `M ⊗ ℚ`). Then the image of a
nonzero order of `M` is an order of `M'`. -/
theorem isOrder_mapRingHom_of_semilinearMap {Δ : ℤ[T;T⁻¹]}
    (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ) (h0 : Δ ≠ 0) :
    Module.IsOrderB ℚ[T;T⁻¹] M' (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) :=
  isOrder_mapRingHom_intCast j.toAddMonoidHom (fun a m => j.map_smulₛₗ a m)
    (fun v => by
      obtain ⟨n, hn, m, hm⟩ := hs v
      refine ⟨n, hn, m, ?_⟩
      have hC : (C (n : ℚ) : ℚ[T;T⁻¹]) = (n : ℚ[T;T⁻¹]) := by simp
      rw [hC, Int.cast_smul_eq_zsmul]
      exact hm)
    (fun m hm => by
      obtain ⟨n, hn, h⟩ := hk m hm
      refine ⟨n, hn, ?_⟩
      have hC : (C n : ℤ[T;T⁻¹]) = (n : ℤ[T;T⁻¹]) := by simp
      rw [hC, Int.cast_smul_eq_zsmul, h]) hΔ h0

/-- With `j : M → M'` as in `LaurentPolynomial.isOrder_mapRingHom_of_semilinearMap`, the module
`M` is a torsion module over `ℤ[T;T⁻¹]` if and only if `M'` is one over `ℚ[T;T⁻¹]`. -/
theorem isTorsion_iff_of_semilinearMap :
    Module.IsTorsion ℤ[T;T⁻¹] M ↔ Module.IsTorsion ℚ[T;T⁻¹] M' := by
  constructor
  · intro h y
    obtain ⟨n, hn, x, hx⟩ := hs y
    obtain ⟨a, ha⟩ := @h x
    have ha0 : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (a : ℤ[T;T⁻¹]) ≠ 0 := fun h0 =>
      nonZeroDivisors.coe_ne_zero a (mapRingHom_intCast_injective (h0.trans (map_zero _).symm))
    have hn0 : (C (n : ℚ) : ℚ[T;T⁻¹]) ≠ 0 := fun h0 =>
      hn (Int.cast_injective (eq_zero_of_C_eq_zero h0))
    refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero ha0 hn0)⟩, ?_⟩
    have hC : (C (n : ℚ) : ℚ[T;T⁻¹]) = (n : ℚ[T;T⁻¹]) := by simp
    have ha2 : (a : ℤ[T;T⁻¹]) • x = 0 := ha
    change (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (a : ℤ[T;T⁻¹]) * C (n : ℚ)) • y = 0
    rw [mul_smul, hC, Int.cast_smul_eq_zsmul, hx, ← j.map_smulₛₗ, ha2, map_zero]
  · intro h x
    obtain ⟨a', ha'⟩ := @h (j x)
    obtain ⟨n, hn, a, ha⟩ := exists_int_mul_eq_mapRingHom (a' : ℚ[T;T⁻¹])
    have ha2 : (a' : ℚ[T;T⁻¹]) • j x = 0 := ha'
    have h1 : j (a • x) = 0 := by
      rw [j.map_smulₛₗ, ← ha, mul_smul, ha2, smul_zero]
    obtain ⟨m, hm, hmx⟩ := hk _ h1
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      have hn0 : (C (n : ℚ) : ℚ[T;T⁻¹]) ≠ 0 := fun h0 =>
        hn (Int.cast_injective (eq_zero_of_C_eq_zero h0))
      exact mul_ne_zero hn0 (nonZeroDivisors.coe_ne_zero a') ha
    have hm0 : (C m : ℤ[T;T⁻¹]) ≠ 0 := fun h0 => hm (eq_zero_of_C_eq_zero h0)
    refine ⟨⟨C m * a, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hm0 ha0)⟩, ?_⟩
    have hC : (C m : ℤ[T;T⁻¹]) = (m : ℤ[T;T⁻¹]) := by simp
    change (C m * a) • x = 0
    rw [mul_smul, hC, Int.cast_smul_eq_zsmul, hmx]

/-- With `j : M → M'` as in `LaurentPolynomial.isOrder_mapRingHom_of_semilinearMap` and `Δ` a
nonzero order of `M`, the rational vector space `M'` is finite dimensional and the image of `Δ`
is associated to a polynomial with nonzero constant coefficient whose degree is the dimension of
`M'`, namely the characteristic polynomial of multiplication by `T`. -/
theorem exists_natDegree_eq_finrank_of_semilinearMap [Module ℚ M']
    [IsScalarTower ℚ ℚ[T;T⁻¹] M'] {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ)
    (h0 : Δ ≠ 0) :
    ∃ _ : Module.Finite ℚ M', ∃ p : ℚ[X], p.coeff 0 ≠ 0 ∧ p.natDegree = Module.finrank ℚ M' ∧
      Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
        (Polynomial.toLaurent p) := by
  obtain ⟨hfin, hassoc⟩ := associated_mapRingHom_toLaurent_charpoly_mulT j.toAddMonoidHom
    (fun a m => j.map_smulₛₗ a m)
    (fun v => by
      obtain ⟨n, hn, m, hm⟩ := hs v
      refine ⟨n, hn, m, ?_⟩
      have hC : (C (n : ℚ) : ℚ[T;T⁻¹]) = (n : ℚ[T;T⁻¹]) := by simp
      rw [hC, Int.cast_smul_eq_zsmul]
      exact hm)
    (fun m hm => by
      obtain ⟨n, hn, h⟩ := hk m hm
      refine ⟨n, hn, ?_⟩
      have hC : (C n : ℤ[T;T⁻¹]) = (n : ℤ[T;T⁻¹]) := by simp
      rw [hC, Int.cast_smul_eq_zsmul, h]) hΔ h0
  refine ⟨hfin, LinearMap.charpoly (mulT ℚ M'), fun h => ?_, LinearMap.charpoly_natDegree _,
    hassoc⟩
  have h1 := LinearMap.det_eq_sign_charpoly_coeff (mulT ℚ M')
  rw [h, mul_zero] at h1
  have h2 : mulT ℚ M' * Algebra.lsmul ℚ ℚ M' (T (-1) : ℚ[T;T⁻¹]) = 1 := by
    ext v
    change (T 1 : ℚ[T;T⁻¹]) • (T (-1) : ℚ[T;T⁻¹]) • v = v
    rw [smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
  have h3 := congrArg LinearMap.det h2
  rw [map_mul, h1, zero_mul, map_one] at h3
  exact zero_ne_one h3

end Semilinear

end LaurentPolynomial

namespace TwistedAlexanderB

open LaurentPolynomial

variable {π V V' : Type} [Group π] [AddCommGroup V] [AddCommGroup V'] [Module ℚ V']
  (φ : π →* Multiplicative ℤ) (ρ : Representation ℤ π V) (ρ' : Representation ℚ π V')
  (f : V →+ V')

/-- The map `ℤ[t^{±1}] ⊗ V → ℚ[t^{±1}] ⊗_ℚ V'` induced by an additive map `f : V → V'` into a
rational vector space, `p ⊗ v ↦ p ⊗ f v`, as an additive map. -/
noncomputable def rationalTensorAddHom : ℤ[T;T⁻¹] ⊗[ℤ] V →+ ℚ[T;T⁻¹] ⊗[ℚ] V' :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun p : ℤ[T;T⁻¹] => AddMonoidHom.mk' (fun v : V =>
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p) ⊗ₜ[ℚ] f v)
      (fun a b => by rw [map_add, TensorProduct.tmul_add]))
      (fun p q => by
        ext v
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        rw [map_add, TensorProduct.add_tmul]))
    (fun r p v => by
      simp only [AddMonoidHom.mk'_apply]
      rw [map_zsmul, map_zsmul, TensorProduct.smul_tmul])

/-- The additive map `rationalTensorAddHom f` sends `p ⊗ v` to `p ⊗ f v`, with the coefficients of
`p` read as rational numbers. -/
theorem rationalTensorAddHom_tmul (p : ℤ[T;T⁻¹]) (v : V) :
    rationalTensorAddHom f (p ⊗ₜ[ℤ] v) =
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p) ⊗ₜ[ℚ] f v := rfl

/-- The map `ℤ[t^{±1}] ⊗ V → ℚ[t^{±1}] ⊗_ℚ V'` induced by an additive map `f : V → V'` into a
rational vector space, `p ⊗ v ↦ p ⊗ f v`; it is semilinear over the inclusion of `ℤ[t^{±1}]` into
`ℚ[t^{±1}]`. -/
noncomputable def rationalTensorMap :
    ℤ[T;T⁻¹] ⊗[ℤ] V →ₛₗ[AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)] ℚ[T;T⁻¹] ⊗[ℚ] V' where
  toFun := rationalTensorAddHom f
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul p v =>
      rw [TensorProduct.smul_tmul', rationalTensorAddHom_tmul, rationalTensorAddHom_tmul,
        smul_eq_mul, map_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The semilinear map `rationalTensorMap f` sends `p ⊗ v` to `p ⊗ f v`, with the coefficients of
`p` read as rational numbers. -/
theorem rationalTensorMap_tmul (p : ℤ[T;T⁻¹]) (v : V) :
    rationalTensorMap f (p ⊗ₜ[ℤ] v) =
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p) ⊗ₜ[ℚ] f v := rfl

/-- The map `p ⊗ v ↦ p ⊗ f v` commutes with the twisted actions when `f` commutes with the
actions. -/
theorem rationalTensorMap_coefficientRep (hf : ∀ (g : π) (v : V), f (ρ g v) = ρ' g (f v))
    (g : π) (x : ℤ[T;T⁻¹] ⊗[ℤ] V) :
    rationalTensorMap f (coefficientRep φ ρ g x) =
      coefficientRep φ ρ' g (rationalTensorMap f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p v =>
    change rationalTensorMap f ((T (φ g).toAdd : ℤ[T;T⁻¹]) • (ρ g).baseChange ℤ[T;T⁻¹] (p ⊗ₜ v)) =
      (T (φ g).toAdd : ℚ[T;T⁻¹]) • (ρ' g).baseChange ℚ[T;T⁻¹] (rationalTensorMap f (p ⊗ₜ v))
    rw [LinearMap.baseChange_tmul, rationalTensorMap_tmul, LinearMap.baseChange_tmul,
      LinearMap.map_smulₛₗ, rationalTensorMap_tmul, hf, mapRingHom_T]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The tensor product `R[t^{±1}] ⊗_R W` as the module of finitely supported families in `W`
indexed by the exponents: `p ⊗ w` has the coefficient `pₙ • w` at `n`. -/
noncomputable def laurentTensorEquiv (R W : Type*) [CommRing R] [AddCommGroup W] [Module R W] :
    R[T;T⁻¹] ⊗[R] W ≃ₗ[R] (ℤ →₀ W) :=
  TensorProduct.congr (AddMonoidAlgebra.coeffLinearEquiv R) (LinearEquiv.refl R W) ≪≫ₗ
    TensorProduct.finsuppScalarLeft R W ℤ

/-- The coefficient of `p ⊗ w` at the exponent `n` is the `n`-th coefficient of `p` times `w`. -/
theorem laurentTensorEquiv_tmul_apply {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (p : R[T;T⁻¹]) (w : W) (n : ℤ) :
    laurentTensorEquiv R W (p ⊗ₜ[R] w) n = p.coeff n • w := by
  simp [laurentTensorEquiv]

/-- In coordinates, the map `p ⊗ v ↦ p ⊗ f v` applies `f` to every coefficient. -/
theorem laurentTensorEquiv_rationalTensorMap (x : ℤ[T;T⁻¹] ⊗[ℤ] V) :
    laurentTensorEquiv ℚ V' (rationalTensorMap f x) =
      Finsupp.mapRange f (map_zero f) (laurentTensorEquiv ℤ V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p v =>
    ext n
    rw [rationalTensorMap_tmul, laurentTensorEquiv_tmul_apply, Finsupp.mapRange_apply,
      laurentTensorEquiv_tmul_apply, AddMonoidAlgebra.coeff_mapRingHom, map_zsmul,
      eq_intCast, Int.cast_smul_eq_zsmul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add f)]

/-- If `f : V → V'` is onto up to nonzero integer factors, so is `p ⊗ v ↦ p ⊗ f v`. -/
theorem exists_zsmul_eq_rationalTensorMap
    (hs : ∀ b : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : V, n • b = f a) (y : ℚ[T;T⁻¹] ⊗[ℚ] V') :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x : ℤ[T;T⁻¹] ⊗[ℤ] V, n • y = rationalTensorMap f x := by
  obtain ⟨n, hn, u, hu⟩ := Finsupp.exists_zsmul_eq_mapRange f hs (laurentTensorEquiv ℚ V' y)
  refine ⟨n, hn, (laurentTensorEquiv ℤ V).symm u, (laurentTensorEquiv ℚ V').injective ?_⟩
  rw [map_zsmul, hu, laurentTensorEquiv_rationalTensorMap, LinearEquiv.apply_symm_apply]

/-- If the kernel of `f : V → V'` consists of elements killed by a nonzero integer, so does the
kernel of `p ⊗ v ↦ p ⊗ f v`. -/
theorem exists_zsmul_eq_zero_of_rationalTensorMap_eq_zero
    (hk : ∀ a : V, f a = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • a = 0) (x : ℤ[T;T⁻¹] ⊗[ℤ] V)
    (hx : rationalTensorMap f x = 0) : ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  have h1 := laurentTensorEquiv_rationalTensorMap f x
  rw [hx, map_zero] at h1
  obtain ⟨n, hn, h⟩ := Finsupp.exists_zsmul_eq_zero_of_mapRange_eq_zero f hk _ h1.symm
  refine ⟨n, hn, (laurentTensorEquiv ℤ V).injective ?_⟩
  rw [map_zsmul, h, map_zero]

/-- The case of `TwistedAlexanderB.exists_semilinearMap_module` in which the abelian group `V`
carries its own structure of a module over the integers. -/
theorem exists_semilinearMap_module_aux (hf : ∀ (g : π) (v : V), f (ρ g v) = ρ' g (f v))
    (hs : ∀ b : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : V, n • b = f a)
    (hk : ∀ a : V, f a = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • a = 0) (i : ℕ) :
    ∃ j : TwistedAlexanderB.groupModule φ ρ i →ₛₗ[AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)]
        TwistedAlexanderB.groupModule φ ρ' i,
      (∀ y, ∃ n : ℤ, n ≠ 0 ∧ ∃ x, n • y = j x) ∧ ∀ x, j x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 :=
  ⟨groupHomology.mapₛₗ (Rep.of (coefficientRep φ ρ)) (Rep.of (coefficientRep φ ρ'))
      (rationalTensorMap f) (rationalTensorMap_coefficientRep φ ρ ρ' f hf) i,
    groupHomology.exists_zsmul_eq_mapₛₗ _ _ _ _ (exists_zsmul_eq_rationalTensorMap f hs)
      (exists_zsmul_eq_zero_of_rationalTensorMap_eq_zero f hk) i,
    groupHomology.exists_zsmul_eq_zero_of_mapₛₗ_eq_zero _ _ _ _
      (exists_zsmul_eq_rationalTensorMap f hs)
      (exists_zsmul_eq_zero_of_rationalTensorMap_eq_zero f hk) i⟩

/-- **Twisted homology commutes with rationalisation.**  Let `ρ` be a representation of `π` on
an abelian group `V`, `ρ'` a representation on a rational vector space `V'`, and `f : V → V'` an
additive map that commutes with the actions, is onto up to nonzero integer factors and whose
kernel consists of elements killed by a nonzero integer (so `V'` is `V ⊗ ℚ`).  Then in every
degree there is a map from the twisted Alexander module of `(π, φ, ρ)` to that of `(π, φ, ρ')`,
semilinear over the inclusion of `ℤ[t^{±1}]` into `ℚ[t^{±1}]`, with the same two properties. -/
theorem exists_semilinearMap_module {π V V' : Type} [Group π] [AddCommGroup V] [Module ℤ V]
    [AddCommGroup V'] [Module ℚ V'] (φ : π →* Multiplicative ℤ) (ρ : Representation ℤ π V)
    (ρ' : Representation ℚ π V') (f : V →+ V')
    (hf : ∀ (g : π) (v : V), f (ρ g v) = ρ' g (f v))
    (hs : ∀ b : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : V, (n : ℚ) • b = f a)
    (hk : ∀ a : V, f a = 0 → IsOfFinAddOrder a) (i : ℕ) :
    ∃ j : TwistedAlexanderB.groupModule φ ρ i →ₛₗ[AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)]
        TwistedAlexanderB.groupModule φ ρ' i,
      (∀ y, ∃ n : ℤ, n ≠ 0 ∧ ∃ x, n • y = j x) ∧ ∀ x, j x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  obtain rfl : ‹Module ℤ V› = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  refine exists_semilinearMap_module_aux φ ρ ρ' f hf (fun b => ?_) (fun a ha => ?_) i
  · obtain ⟨n, hn, a, ha⟩ := hs b
    exact ⟨n, hn, a, by rw [← ha, Int.cast_smul_eq_zsmul]⟩
  · obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hk a ha)
    exact ⟨n, Int.natCast_ne_zero.mpr hn.ne', by rw [natCast_zsmul, h]⟩

/-- **Permutation modules.**  For a `π`-set `X`, the twisted Alexander modules of `π` with
coefficients in `ℚ[X]` are the rationalisations of those with coefficients in `ℤ[X]`: in every
degree there is a map between them, semilinear over the inclusion of `ℤ[t^{±1}]` into
`ℚ[t^{±1}]`, onto up to nonzero integer factors and with kernel consisting of elements killed by
a nonzero integer. -/
theorem exists_semilinearMap_module_ofMulAction {π : Type} [Group π]
    (φ : π →* Multiplicative ℤ) (X : Type) [MulAction π X] (i : ℕ) :
    ∃ j : TwistedAlexanderB.groupModule φ (Representation.ofMulAction ℤ π X) i
        →ₛₗ[AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)]
        TwistedAlexanderB.groupModule φ (Representation.ofMulAction ℚ π X) i,
      (∀ y, ∃ n : ℤ, n ≠ 0 ∧ ∃ x, n • y = j x) ∧ ∀ x, j x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  refine exists_semilinearMap_module φ _ _
    (AddMonoidHom.mk' (MonoidAlgebra.map (Int.castAddHom ℚ)) (MonoidAlgebra.map_add _))
    (fun g v => ?_) (fun b => ?_) (fun a ha => ?_) i
  · simp only [AddMonoidHom.mk'_apply]
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, MonoidAlgebra.map_add, hx, hy, MonoidAlgebra.map_add, map_add]
    | single x r =>
      rw [Representation.ofMulAction_single, MonoidAlgebra.map_single, MonoidAlgebra.map_single,
        Representation.ofMulAction_single]
  · obtain ⟨n, hn, u, hu⟩ := Finsupp.exists_zsmul_eq_mapRange (Int.castAddHom ℚ)
      (fun q : ℚ => ⟨q.den, Int.natCast_ne_zero.mpr q.den_ne_zero, q.num, by
        rw [zsmul_eq_mul, Int.coe_castAddHom, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]⟩)
      b.coeff
    refine ⟨n, hn, MonoidAlgebra.ofCoeff u, MonoidAlgebra.coeff_injective ?_⟩
    rw [Int.cast_smul_eq_zsmul]
    exact hu
  · have h1 : a = 0 := by
      apply MonoidAlgebra.coeff_injective
      ext x
      have h2 := congrArg (fun p : MonoidAlgebra ℚ X => p.coeff x) ha
      simp only [AddMonoidHom.mk'_apply, MonoidAlgebra.coeff_map, Finsupp.mapRange_apply,
        Int.coe_castAddHom, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h2
      rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      exact_mod_cast h2
    rw [h1]
    exact IsOfFinAddOrder.zero

end TwistedAlexanderB
