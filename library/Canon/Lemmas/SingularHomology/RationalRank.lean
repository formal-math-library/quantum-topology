import Canon.AlgebraicTopology.BettiNumber
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.CoefficientChange
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Rational homology and the rank of integral homology

The change of coefficients `H_n(X; ℤ) → H_n(X; ℚ)` of the singular homology of a topological
space `X` is a localisation at the non-zero integers: every rational class has an integral
multiple that comes from an integral class, and an integral class that dies rationally is
torsion.  Hence the dimension of `H_n(X; ℚ)` over `ℚ` is the rank of the abelian group
`H_n(X; ℤ)`, the Betti number `b_n(X)`, for every space `X`.

## Main statements

* `AlgebraicTopology.singularChainComplexB.changeCoeff_injective`: change of coefficients along an
  injective ring homomorphism is injective on singular chains.
* `AlgebraicTopology.isLocalizedModule_homologyIntToRat`: `H_n(X; ℤ) → H_n(X; ℚ)` is a
  localisation at the non-zero integers.
* `AlgebraicTopology.finrank_homology_rat`: `dim_ℚ H_n(X; ℚ) = rank H_n(X; ℤ)`.
* `AlgebraicTopology.finrank_homology_rat_eq_bettiNumber`: `dim_ℚ H_n(X; ℚ) = b_n(X)`.
-/

universe u v w

open CategoryTheory Simplicial

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

section Chains

variable {R : Type v} {S : Type w} [CommRing R] [CommRing S] (ρ : R →+* S) {n : ℕ}

/-- Change of coefficients along an injective ring homomorphism is injective on singular
chains. -/
theorem singularChainComplexB.changeCoeff_injective (hρ : Function.Injective ρ) :
    Function.Injective (singularChainComplexB.changeCoeff ρ X n) := by
  intro x y h
  have h1 : (singularChainLinearEquivFinsupp S X n).symm (Finsupp.mapRange ρ (map_zero ρ)
      (singularChainLinearEquivFinsupp R X n x)) =
      (singularChainLinearEquivFinsupp S X n).symm (Finsupp.mapRange ρ (map_zero ρ)
        (singularChainLinearEquivFinsupp R X n y)) := h
  exact (singularChainLinearEquivFinsupp R X n).injective
    (Finsupp.mapRange_injective ρ (map_zero ρ) hρ
      ((singularChainLinearEquivFinsupp S X n).symm.injective h1))

/-- Every finitely supported rational function has a non-zero integral multiple with integral
values. -/
theorem exists_mapRange_intCast_eq_zsmul {ι : Type*} (g : ι →₀ ℚ) :
    ∃ (m : ℤ) (_ : m ≠ 0) (c : ι →₀ ℤ),
      Finsupp.mapRange.addMonoidHom (Int.castRingHom ℚ).toAddMonoidHom c = m • g := by
  induction g using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨m₁, h₁, c₁, e₁⟩ := hf
    obtain ⟨m₂, h₂, c₂, e₂⟩ := hg
    refine ⟨m₁ * m₂, mul_ne_zero h₁ h₂, m₂ • c₁ + m₁ • c₂, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, e₁, e₂, smul_add, mul_smul, mul_smul,
      smul_comm m₂ m₁ f]
  | single a b =>
    refine ⟨b.den, by exact_mod_cast b.den_nz, Finsupp.single a b.num, ?_⟩
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, Finsupp.smul_single]
    congr 1
    change ((b.num : ℤ) : ℚ) = ((b.den : ℕ) : ℤ) • b
    rw [zsmul_eq_mul, Int.cast_natCast, Rat.den_mul_eq_num]

/-- Every singular chain with rational coefficients has a non-zero integral multiple that is
the image of a singular chain with integral coefficients. -/
theorem singularChainComplexB.exists_changeCoeff_eq_zsmul
    (y : (singularChainComplexB ℚ X).X n) :
    ∃ (m : ℤ) (_ : m ≠ 0) (x : (singularChainComplexB ℤ X).X n),
      singularChainComplexB.changeCoeff (Int.castRingHom ℚ) X n x = m • y := by
  obtain ⟨m, hm, c, hc⟩ :=
    exists_mapRange_intCast_eq_zsmul (singularChainLinearEquivFinsupp ℚ X n y)
  refine ⟨m, hm, (singularChainLinearEquivFinsupp ℤ X n).symm c, ?_⟩
  change (singularChainLinearEquivFinsupp ℚ X n).symm
    (Finsupp.mapRange.addMonoidHom (Int.castRingHom ℚ).toAddMonoidHom
      (singularChainLinearEquivFinsupp ℤ X n ((singularChainLinearEquivFinsupp ℤ X n).symm c))) =
    m • y
  rw [LinearEquiv.apply_symm_apply, hc, map_zsmul, LinearEquiv.symm_apply_apply]

end Chains

section Homology

variable (X) (n : ℕ)

/-- The change of coefficients `H_n(X; ℤ) → H_n(X; ℚ)`, as a homomorphism of abelian groups. -/
noncomputable def homologyIntToRat :
    (singularChainComplexB ℤ X).homology n →ₗ[ℤ] (singularChainComplexB ℚ X).homology n where
  toFun := homologyChangeCoeff (Int.castRingHom ℚ) X n
  map_add' := map_add _
  map_smul' m z :=
    (congrArg (homologyChangeCoeff (Int.castRingHom ℚ) X n)
      (int_smul_eq_zsmul ((singularChainComplexB ℤ X).homology n).isModule m z)).trans
      (map_zsmul _ m z)

variable {X n}

/-- The change of coefficients to `ℚ` sends the class of an integral cycle to the class of the
same cycle read rationally. -/
theorem homologyIntToRat_cycleClass (x : (singularChainComplexB ℤ X).X n)
    (hx : IsCycle ℤ (singularChainComplexB ℤ X) n x) :
    homologyIntToRat X n (cycleClass ℤ (singularChainComplexB ℤ X) n x) =
      cycleClass ℚ (singularChainComplexB ℚ X) n
        (singularChainComplexB.changeCoeff (Int.castRingHom ℚ) X n x) :=
  homologyChangeCoeff_cycleClass (Int.castRingHom ℚ) x hx

/-- An integral chain whose rational image is a cycle is a cycle. -/
theorem isCycle_of_isCycle_changeCoeff (x : (singularChainComplexB ℤ X).X n)
    (hx : IsCycle ℚ (singularChainComplexB ℚ X) n
      (singularChainComplexB.changeCoeff (Int.castRingHom ℚ) X n x)) :
    IsCycle ℤ (singularChainComplexB ℤ X) n x := by
  cases n with
  | zero => exact isCycle_zero ℤ _
  | succ n =>
    rw [isCycle_succ_iff] at hx ⊢
    apply singularChainComplexB.changeCoeff_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [singularChainComplexB.changeCoeff_d, hx, map_zero]

variable (X n)

/-- **Rational homology is the localisation of integral homology.**  The change of coefficients
`H_n(X; ℤ) → H_n(X; ℚ)` of singular homology is a localisation at the non-zero integers. -/
theorem isLocalizedModule_homologyIntToRat :
    IsLocalizedModule (nonZeroDivisors ℤ) (homologyIntToRat X n) where
  map_units := fun m => by
    have hm : ((m : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2)
    rw [Module.End.isUnit_iff]
    refine ⟨fun z w h => ?_, fun z => ⟨((m : ℤ) : ℚ)⁻¹ • z, ?_⟩⟩
    · rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
        ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h
      exact smul_right_injective _ hm h
    · rw [Module.algebraMap_end_apply, ← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ hm]
  surj := fun z => by
    obtain ⟨y, hy, rfl⟩ := exists_cycleClass ℚ n z
    obtain ⟨m, hm, x, hx⟩ := singularChainComplexB.exists_changeCoeff_eq_zsmul y
    have hmy : IsCycle ℚ (singularChainComplexB ℚ X) n (m • y) := by
      rw [← Int.cast_smul_eq_zsmul ℚ]
      exact hy.smul ℚ n _
    have hxc : IsCycle ℤ (singularChainComplexB ℤ X) n x :=
      isCycle_of_isCycle_changeCoeff x (hx ▸ hmy)
    refine ⟨(cycleClass ℤ (singularChainComplexB ℤ X) n x,
      ⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩), ?_⟩
    rw [homologyIntToRat_cycleClass x hxc, hx, Submonoid.mk_smul,
      ← Int.cast_smul_eq_zsmul ℚ m y, cycleClass_smul ℚ n _ y hy, Int.cast_smul_eq_zsmul]
  exists_of_eq := fun {z₁ z₂} h => by
    obtain ⟨x₁, hx₁, rfl⟩ := exists_cycleClass ℤ n z₁
    obtain ⟨x₂, hx₂, rfl⟩ := exists_cycleClass ℤ n z₂
    have hx : IsCycle ℤ (singularChainComplexB ℤ X) n (x₁ - x₂) := hx₁.sub ℤ n hx₂
    have h0 : cycleClass ℚ (singularChainComplexB ℚ X) n
        (singularChainComplexB.changeCoeff (Int.castRingHom ℚ) X n (x₁ - x₂)) = 0 := by
      rw [← homologyIntToRat_cycleClass _ hx, cycleClass_sub ℤ n x₁ x₂ hx₁ hx₂, map_sub, h,
        sub_self]
    obtain ⟨b', hb'⟩ := exists_d_eq_of_cycleClass_eq_zero ℚ n _
      (hx.map_addMonoidHom (singularChainComplexB.changeCoeff (Int.castRingHom ℚ) X)
        (fun _ x => singularChainComplexB.changeCoeff_d (Int.castRingHom ℚ) x)) h0
    obtain ⟨m, hm, b, hb⟩ := singularChainComplexB.exists_changeCoeff_eq_zsmul b'
    have hd : ((singularChainComplexB ℤ X).d (n + 1) n).hom b = m • (x₁ - x₂) := by
      apply singularChainComplexB.changeCoeff_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [singularChainComplexB.changeCoeff_d, hb, map_zsmul, hb', map_zsmul]
    have h1 : cycleClass ℤ (singularChainComplexB ℤ X) n (m • (x₁ - x₂)) = 0 := by
      rw [← hd, cycleClass_d]
    have h2 := (cycleClass_smul ℤ n m _ hx).symm.trans
      ((congrArg (cycleClass ℤ (singularChainComplexB ℤ X) n)
        (int_smul_eq_zsmul ((singularChainComplexB ℤ X).X n).isModule m (x₁ - x₂))).trans h1)
    rw [cycleClass_sub ℤ n x₁ x₂ hx₁ hx₂, smul_sub, sub_eq_zero] at h2
    exact ⟨⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩, h2⟩

/-- The dimension of the rational singular homology `H_n(X; ℚ)` of a space `X` is the rank of
its integral singular homology `H_n(X; ℤ)`. -/
theorem finrank_homology_rat :
    Module.finrank ℚ ((singularChainComplexB ℚ X).homology n) =
      Module.finrank ℤ ((singularChainComplexB ℤ X).homology n) := by
  have := isLocalizedModule_homologyIntToRat X n
  rw [IsLocalization.finrank_eq ℚ (nonZeroDivisors ℤ) le_rfl,
    IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ) (homologyIntToRat X n) le_rfl]

/-- The dimension of the rational singular homology `H_n(X; ℚ)` of a space `X` is the natural
number of its `n`-th Betti number, for Mathlib's singular homology functor (both are `0` when the
dimension is infinite). -/
theorem finrank_homology_rat_eq_bettiNumber :
    Module.finrank ℚ ((singularChainComplexB ℚ X).homology n) = (bettiNumber n X).toNat :=
  (finrank_homology_rat X n).trans (toNat_bettiNumber n X).symm

end Homology

end AlgebraicTopology
