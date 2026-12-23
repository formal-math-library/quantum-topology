/-
Tests for real first cohomology and homology through the fundamental group.
-/
import Canon.Lemmas.SingularCohomology.KroneckerPairing
import Canon.Lemmas.SingularCohomology.One
import Canon.Manifold3.RealClass
import Canon.Topology.FibersOverCircle.Sanity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for `Manifold3.realClass`, `Manifold3.integralLattice`, `Manifold3.kroneckerPairing`

* For a path-connected space the pairing is the singular Kronecker pairing.
* `Manifold3.realClass` is injective and additive.
* The pairing takes the value `r v(γ)` on `r ⊗ [γ]`, identifies `H¹(X; ℝ)` with the dual of
  `H₁(X; ℝ)` and separates the points of `H₁(X; ℝ)`; it is integral between integral classes.
* The lattice spans `H₁(X; ℝ)`, loses torsion, and the classes integral on it are the integral
  classes.
* On the circle the class of the identity pairs to `1` with the counterclockwise loop, half of
  this loop is not in the lattice and half of this class is not integral.
-/

namespace Manifold3.RealClassSanity

open scoped TensorProduct
open AlgebraicTopology

universe u

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- Value.  The image of `φ` takes the value `φ γ` on the loop `γ`. -/
theorem realClass_apply (φ : FundamentalGroup X x₀ →* Multiplicative ℤ)
    (γ : FundamentalGroup X x₀) :
    realClass φ (Additive.ofMul γ) = ((φ γ).toAdd : ℝ) := rfl

/-- Property.  `H¹(X; ℤ) → H¹(X; ℝ)` is injective. -/
theorem realClass_injective : Function.Injective (realClass (X := X) (x₀ := x₀)) := fun φ ψ h => by
  ext γ
  have h' := DFunLike.congr_fun h (Additive.ofMul γ)
  rw [realClass_apply, realClass_apply] at h'
  exact_mod_cast h'

/-- Property.  The sum of two integral classes goes to the sum. -/
theorem realClass_mul (φ ψ : FundamentalGroup X x₀ →* Multiplicative ℤ) :
    realClass (φ * ψ) = realClass φ + realClass ψ := by
  refine AddMonoidHom.ext fun γ => ?_
  obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
  simp [realClass_apply, AddMonoidHom.add_apply]

/-- Property.  The trivial class goes to zero. -/
theorem realClass_one : realClass (1 : FundamentalGroup X x₀ →* Multiplicative ℤ) = 0 := by
  refine AddMonoidHom.ext fun γ => ?_
  obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
  simp [realClass_apply]

/-- Property.  The multiple `nφ` goes to the multiple. -/
theorem realClass_zpow (φ : FundamentalGroup X x₀ →* Multiplicative ℤ) (n : ℤ) :
    realClass (φ ^ n) = (n : ℝ) • realClass φ := by
  refine AddMonoidHom.ext fun γ => ?_
  obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
  simp [realClass_apply, MonoidHom.zpow_apply]

/-- Value.  The pairing of `v` with `r ⊗ [γ]` is `r v(γ)`. -/
theorem kroneckerPairing_tmul (v : RealFirstCohomology X x₀) (r : ℝ)
    (γ : FundamentalGroup X x₀) :
    kroneckerPairing v (r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of γ)) =
      r * v (Additive.ofMul γ) := by
  simp [kroneckerPairing, abelianEval]

/-- Property.  The pairing identifies `H¹(X; ℝ)` with the dual of `H₁(X; ℝ)`. -/
theorem kroneckerPairing_bijective :
    Function.Bijective (kroneckerPairing (X := X) (x₀ := x₀)) := by
  constructor
  · intro v w h
    refine AddMonoidHom.ext fun γ => ?_
    obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
    have h' := DFunLike.congr_fun h ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of γ))
    simpa [kroneckerPairing_tmul] using h'
  · intro ℓ
    refine ⟨AddMonoidHom.mk' (fun γ => ℓ ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul
      (Abelianization.of γ.toMul))) (fun a b => ?_), ?_⟩
    · rw [toMul_add, map_mul, ofMul_mul, TensorProduct.tmul_add, map_add]
    · refine LinearMap.ext fun β => ?_
      induction β using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul r c =>
        obtain ⟨γ, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
          QuotientGroup.mk_surjective c.toMul
        rw [kroneckerPairing_tmul, AddMonoidHom.mk'_apply, ← smul_eq_mul, ← map_smul]
        congr 1
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, toMul_ofMul]

/-- Property.  A homology class that pairs to zero with every cohomology class is zero. -/
theorem eq_zero_of_forall_kroneckerPairing_eq_zero (β : RealFirstHomology X x₀)
    (h : ∀ v, kroneckerPairing v β = 0) : β = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℝ β).1 fun ℓ => ?_
  obtain ⟨v, rfl⟩ := kroneckerPairing_bijective.2 ℓ
  exact h v

/-- Property.  Integral cohomology pairs integrally with the lattice. -/
theorem kroneckerPairing_realClass_mem_integralLattice
    (φ : FundamentalGroup X x₀ →* Multiplicative ℤ) {β : RealFirstHomology X x₀}
    (hβ : β ∈ integralLattice X x₀) : ∃ c : ℤ, kroneckerPairing (realClass φ) β = c := by
  obtain ⟨c, rfl⟩ := hβ
  obtain ⟨γ, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
    QuotientGroup.mk_surjective c.toMul
  exact ⟨(φ γ).toAdd, by rw [kroneckerPairing_tmul, one_mul, realClass_apply]⟩

/-- Example.  The class of a loop is in the lattice. -/
theorem one_tmul_mem_integralLattice (γ : FundamentalGroup X x₀) :
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of γ) ∈ integralLattice X x₀ :=
  ⟨_, rfl⟩

/-- Property.  The lattice is closed under sums and negatives and contains `0`. -/
theorem integralLattice_subgroup (X : Type u) [TopologicalSpace X] (x₀ : X) :
    0 ∈ integralLattice X x₀ ∧
      ∀ a ∈ integralLattice X x₀, ∀ b ∈ integralLattice X x₀, a - b ∈ integralLattice X x₀ :=
  ⟨⟨0, TensorProduct.tmul_zero _ _⟩, by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a - b, TensorProduct.tmul_sub _ _ _⟩⟩

/-- Value.  On the circle the class of the identity pairs to `1` with some loop. -/
theorem exists_kroneckerPairing_windingNumber_eq_one (z : Circle) :
    ∃ γ : FundamentalGroup Circle z, kroneckerPairing (realClass (Circle.windingNumber z))
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of γ)) = 1 := by
  obtain ⟨γ, hγ⟩ := (Circle.windingNumber_bijective z).2 (Multiplicative.ofAdd 1)
  exact ⟨γ, by rw [kroneckerPairing_tmul, realClass_apply, hγ]; simp⟩

/-- Non-example.  On the circle half of the class of a loop of winding number `1` is not in the
lattice. -/
theorem exists_half_not_mem_integralLattice (z : Circle) :
    ∃ γ : FundamentalGroup Circle z,
      (1 / 2 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of γ) ∉ integralLattice Circle z := by
  obtain ⟨γ, hγ⟩ := (Circle.windingNumber_bijective z).2 (Multiplicative.ofAdd 1)
  refine ⟨γ, fun h => ?_⟩
  obtain ⟨c, hc⟩ :=
    kroneckerPairing_realClass_mem_integralLattice (Circle.windingNumber z) h
  rw [kroneckerPairing_tmul, realClass_apply, hγ] at hc
  have h2 : (2 * c : ℤ) = 1 := by
    have : (2 : ℝ) * c = 1 := by rw [← hc]; simp
    exact_mod_cast this
  omega

/-- Non-example.  Half of the class of the identity of the circle is not integral. -/
theorem half_windingNumber_not_mem_range (z : Circle) :
    (1 / 2 : ℝ) • realClass (Circle.windingNumber z) ∉
      Set.range (realClass (X := Circle) (x₀ := z)) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨γ, hγ⟩ := (Circle.windingNumber_bijective z).2 (Multiplicative.ofAdd 1)
  have h := DFunLike.congr_fun hψ (Additive.ofMul γ)
  change ((ψ γ).toAdd : ℝ) = 1 / 2 * ((Circle.windingNumber z γ).toAdd : ℝ) at h
  rw [hγ] at h
  have h2 : (2 * (ψ γ).toAdd : ℤ) = 1 := by
    have : (2 : ℝ) * ((ψ γ).toAdd : ℝ) = 1 := by rw [h]; simp
    exact_mod_cast this
  omega

/-- Property.  The lattice spans `H₁(X; ℝ)`. -/
theorem span_integralLattice (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Submodule.span ℝ (integralLattice X x₀) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun β => ?_
  induction β using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul r c =>
    have h : (1 : ℝ) ⊗ₜ[ℤ] c ∈ integralLattice X x₀ := ⟨c, rfl⟩
    simpa [TensorProduct.smul_tmul'] using Submodule.smul_mem _ r (Submodule.subset_span h)

/-- Property.  A class of finite order in `H₁(X; ℤ)` vanishes in `H₁(X; ℝ)`. -/
theorem one_tmul_eq_zero_of_zpow_eq_one {γ : FundamentalGroup X x₀} {n : ℤ} (hn : n ≠ 0)
    (h : γ ^ n = 1) : (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of γ) = 0 := by
  refine eq_zero_of_forall_kroneckerPairing_eq_zero _ fun v => ?_
  rw [kroneckerPairing_tmul, one_mul]
  have h' : n • v (Additive.ofMul γ) = 0 := by rw [← map_zsmul, ← ofMul_zpow, h, ofMul_one, map_zero]
  exact (smul_eq_zero.1 h').resolve_left hn

/-- Property.  The integral classes are exactly the real classes with integer values on the
lattice. -/
theorem mem_range_realClass_iff (v : RealFirstCohomology X x₀) :
    v ∈ Set.range (realClass (X := X) (x₀ := x₀)) ↔
      ∀ β ∈ integralLattice X x₀, ∃ c : ℤ, kroneckerPairing v β = c := by
  refine ⟨fun ⟨φ, hφ⟩ β hβ => hφ ▸ kroneckerPairing_realClass_mem_integralLattice φ hβ, fun h => ?_⟩
  choose c hc using fun γ : FundamentalGroup X x₀ =>
    h ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of γ)) (one_tmul_mem_integralLattice γ)
  have hc' : ∀ γ, v (Additive.ofMul γ) = (c γ : ℝ) := fun γ => by
    rw [← hc γ, kroneckerPairing_tmul, one_mul]
  refine ⟨MonoidHom.mk' (fun γ => Multiplicative.ofAdd (c γ)) fun a b => ?_,
    AddMonoidHom.ext fun γ => ?_⟩
  · have : (c (a * b) : ℝ) = (c a : ℝ) + c b := by
      rw [← hc', ← hc', ← hc', ofMul_mul, map_add]
    rw [← ofAdd_add]
    exact congrArg _ (by exact_mod_cast this)
  · obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
    simp [realClass_apply, hc']

/-! ### Singular cohomology -/

/-- Link.  On the class of a multiple `rγ` of a loop, the pairing is the Kronecker pairing of
singular cohomology and homology. -/
theorem kroneckerPairing_eq_singular [PathConnectedSpace X] (φ : singularCocyclesB ℝ X ℝ 1)
    (γ : Path x₀ x₀) (r : ℝ) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)).iCycles 1).hom z =
          singularCoeffChain.{u, 0, 0} ℝ (ULift.{u} ℝ) (SingularSimplex.ofPath γ) (ULift.up r) ∧
      LinearMap.mul' ℝ ℝ (singularCohomologyB.kroneckerPairing ℝ X ℝ ℝ 1
          ((Submodule.Quotient.mk φ : singularCohomologyB ℝ X ℝ 1) ⊗ₜ[ℝ]
            ((((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
              (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)).homologyπ 1).hom z)) =
        kroneckerPairing
          (singularCohomologyOneEquivHom ℝ X ℝ x₀ (Submodule.Quotient.mk φ))
          (r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) := by
  obtain ⟨z, hz, h⟩ :=
    singularCohomologyB.kroneckerPairing_mk_tmul_ofPath (ρ := ℝ) ℝ φ γ (ULift.up r)
  refine ⟨z, hz, ?_⟩
  rw [h, kroneckerPairing_tmul, singularCohomologyOneEquivHom_mk, LinearMap.mul'_apply, mul_comm]

end Manifold3.RealClassSanity
