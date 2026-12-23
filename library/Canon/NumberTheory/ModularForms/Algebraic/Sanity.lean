import Canon.NumberTheory.ModularForms.Algebraic
import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Presentation.Sanity
import Canon.NumberTheory.ModularForms.DeligneSerre.Geometric
import Mathlib.Algebra.Polynomial.Laurent

noncomputable section

universe u

open CategoryTheory MvPolynomial
open scoped Polynomial LaurentPolynomial

namespace WeierstrassCurve

/-- The classifying map of `W.map φ` is `φ` after the classifying map of `W`. -/
theorem classifyingHom_map {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)
    (φ : R →+* S) : classifyingHom (W.map φ) = φ.comp (classifyingHom W) := by
  refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
  fin_cases i <;> simp [classifyingHom]

/-- The classifying map of the universal curve is the identity. -/
theorem classifyingHom_universal : classifyingHom universal = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
  fin_cases i <;> simp [classifyingHom, universal]

/-- `W` is the base change of the universal curve along its classifying map. -/
theorem universal_map_classifyingHom_self {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    universal.map (classifyingHom W) = W := by
  ext <;> simp [universal, classifyingHom]

/-- The discriminant `Δ` is a nonzero modular form of weight `12` over `ℤ`.
Catalogue: ht-def-modular-forms-of-a-given-weight. -/
theorem discriminant_mem_integralModularForms :
    universal.Δ ∈ integralModularForms 12 ∧ universal.Δ ≠ 0 := by
  refine ⟨fun R _ W C => ?_, fun h => ?_⟩
  · rw [← map_Δ, ← map_Δ, universal_map_classifyingHom_self, universal_map_classifyingHom_self,
      variableChange_Δ, zpow_ofNat, Units.val_pow_eq_pow_val]
  · have h' := congrArg (classifyingHom (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℤ)) h
    rw [← map_Δ, universal_map_classifyingHom_self, map_zero] at h'
    norm_num [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈] at h'

/-- There are no nonzero modular forms of negative weight over `ℤ`.
Catalogue: ht-def-modular-forms-of-a-given-weight. -/
theorem integralModularForms_eq_bot_of_neg {n : ℤ} (hn : n < 0) :
    integralModularForms n = ⊥ := by
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  let u : (MvPolynomial (Fin 5) ℤ)[T;T⁻¹]ˣ :=
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by rw [← LaurentPolynomial.T_add]; simp,
      by rw [← LaurentPolynomial.T_add]; simp⟩
  let C₀ : VariableChange (MvPolynomial (Fin 5) ℤ)[T;T⁻¹] := ⟨u⁻¹, 0, 0, 0⟩
  let V : WeierstrassCurve (MvPolynomial (Fin 5) ℤ)[X] :=
    ⟨Polynomial.X * Polynomial.C (X 0), Polynomial.X ^ 2 * Polynomial.C (X 1),
      Polynomial.X ^ 3 * Polynomial.C (X 2), Polynomial.X ^ 4 * Polynomial.C (X 3),
      Polynomial.X ^ 6 * Polynomial.C (X 4)⟩
  have hV : C₀ • universal.map LaurentPolynomial.C = V.map Polynomial.toLaurent := by
    ext <;> simp [C₀, u, V, universal, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, LaurentPolynomial.T_pow]
  have key := hf _ (C₀ • universal.map LaurentPolynomial.C) C₀⁻¹
  rw [inv_smul_smul, hV, classifyingHom_map, classifyingHom_map, classifyingHom_universal] at key
  have hu : ((C₀⁻¹).u⁻¹ ^ Int.negSucc m : (MvPolynomial (Fin 5) ℤ)[T;T⁻¹]ˣ) = u ^ (m + 1) := by
    simp [C₀, VariableChange.inv_def, zpow_negSucc]
  rw [hu, Units.val_pow_eq_pow_val] at key
  simp only [RingHom.comp_apply, RingHom.id_apply] at key
  have h2 : Polynomial.toLaurent (Polynomial.C f) =
      Polynomial.toLaurent (Polynomial.X ^ (m + 1) * classifyingHom V f) := by
    rw [Polynomial.toLaurent_C, key, map_mul, Polynomial.toLaurent_X_pow]
    simp [u, LaurentPolynomial.T_pow]
  have h3 := congrArg (fun p => Polynomial.coeff p 0) (Polynomial.toLaurent_injective h2)
  simpa [Polynomial.coeff_X_pow_mul'] using h3

/-- Non-instance: `a₁` is not a modular form of any weight (`s` sends it to `a₁ + 2s`).
Catalogue: ht-def-modular-forms-of-a-given-weight. -/
theorem a₁_notMem_integralModularForms (n : ℤ) :
    (X 0 : MvPolynomial (Fin 5) ℤ) ∉ integralModularForms n := fun h => by
  have h' := h ℤ ⟨0, 0, 0, 0, 0⟩ ⟨1, 0, 1, 0⟩
  simp [classifyingHom, variableChange_a₁] at h'

/-- `Δ` is a nonzero element of the ring of modular forms over `ℤ` (in weight `12`), and
`c₄³ - c₆² = 1728Δ` (Mathlib's `WeierstrassCurve.c_relation`).
Catalogue: ht-def-ring-of-modular-forms-over-z. -/
theorem discriminant_mem_integralModularFormRing :
    universal.Δ ∈ integralModularFormRing ∧ universal.Δ ≠ 0 ∧
      universal.c₄ ^ 3 - universal.c₆ ^ 2 = 1728 * universal.Δ :=
  ⟨show universal.Δ ∈ ⨆ n, integralModularForms n from
      Submodule.mem_iSup_of_mem 12 discriminant_mem_integralModularForms.1,
    discriminant_mem_integralModularForms.2, (c_relation universal).symm⟩

/-- The `q`-expansion of `Δ`, its image under evaluation at the Tate curve over `ℤ⟦q⟧`,
is `q - 24q² + 252q³ - ⋯`.
Catalogue: ht-def-ring-of-modular-forms-over-z. -/
theorem coeff_classifyingHom_tateCurve_Δ :
    PowerSeries.coeff 0 (classifyingHom tateCurve universal.Δ) = 0 ∧
      PowerSeries.coeff 1 (classifyingHom tateCurve universal.Δ) = 1 ∧
      PowerSeries.coeff 2 (classifyingHom tateCurve universal.Δ) = -24 ∧
      PowerSeries.coeff 3 (classifyingHom tateCurve universal.Δ) = 252 := by
  have hc (m : ℕ) [m.AtLeastTwo] :
      PowerSeries.constantCoeff (OfNat.ofNat m : PowerSeries ℤ) = OfNat.ofNat m := map_ofNat _ m
  have hk (m : ℕ) [m.AtLeastTwo] (n : ℕ) :
      PowerSeries.coeff (n + 1) (OfNat.ofNat m : PowerSeries ℤ) = 0 := by
    rw [← map_ofNat PowerSeries.C, PowerSeries.coeff_C, if_neg n.succ_ne_zero]
  have h1 : tateCurve.a₁ = 1 := rfl
  have h2 : tateCurve.a₂ = 0 := rfl
  have h3 : tateCurve.a₃ = 0 := rfl
  rw [← map_Δ, universal_map_classifyingHom_self]
  simp only [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
  simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, tateCurve,
    PowerSeries.coeff_mk]
  simp only [hc, hk]
  decide

/-- Characterisation: `c₄` lies in the ring of modular forms over `ℤ` (in weight `4`).
Catalogue: ht-def-ring-of-modular-forms-over-z. -/
theorem c₄_mem_integralModularFormRing : universal.c₄ ∈ integralModularFormRing :=
  show universal.c₄ ∈ ⨆ n, integralModularForms n from
    Submodule.mem_iSup_of_mem 4 fun R _ W C => by
      rw [← map_c₄, ← map_c₄, universal_map_classifyingHom_self, universal_map_classifyingHom_self,
        variableChange_c₄, zpow_ofNat, Units.val_pow_eq_pow_val]

/-- Characterisation: elements of `H⁰(G; A_*)` are invariant under every `(1, r, s, t) ∈ G(R)`.
Catalogue: ht-def-ring-of-modular-forms-over-z. -/
theorem integralModularFormRing_invariant {f : MvPolynomial (Fin 5) ℤ}
    (hf : f ∈ integralModularFormRing) (R : Type) [CommRing R] (W : WeierstrassCurve R)
    (C : VariableChange R) (hC : C.u = 1) : classifyingHom (C • W) f = classifyingHom W f := by
  change f ∈ ⨆ n, integralModularForms n at hf
  refine Submodule.iSup_induction _
    (motive := fun f => classifyingHom (C • W) f = classifyingHom W f) hf (fun n f hf => ?_)
    (by simp only [map_zero]) fun f g hf hg => by rw [map_add, map_add, hf, hg]
  rw [hf R W C, hC, inv_one, one_zpow, Units.val_one, one_mul]

/-- Non-instance: `a₁` is not in the ring of modular forms over `ℤ`.
Catalogue: ht-def-ring-of-modular-forms-over-z. -/
theorem a₁_notMem_integralModularFormRing :
    (X 0 : MvPolynomial (Fin 5) ℤ) ∉ integralModularFormRing := fun h => by
  have h' := integralModularFormRing_invariant h ℤ ⟨0, 0, 0, 0, 0⟩ ⟨1, 0, 1, 0⟩ rfl
  simp [classifyingHom, variableChange_a₁] at h'

end WeierstrassCurve

namespace AlgebraicGeometry.EllipticCurve

/-- Degenerate weight `0`: the constant rule `1` is in `MF_0 = H⁰(M̄_ell, O)`.
Catalogue: ht-def-modular-forms-algebro-geometric-definition-via-sections-of-a. -/
theorem one_mem_modularForms_zero : 1 ∈ modularForms.{u} 0 :=
  ⟨fun R C ℓ ℓ' a h => by simp, fun R R' C C' b ℓ ℓ' h => by simp⟩

/-- Characterisation: `MF_k · MF_m ⊆ MF_{k+m}`, so `MF_*` is a graded ring.
Catalogue: ht-def-modular-forms-algebro-geometric-definition-via-sections-of-a. -/
theorem mul_mem_modularForms {k m : ℤ} {f g} (hf : f ∈ modularForms.{u} k)
    (hg : g ∈ modularForms.{u} m) : f * g ∈ modularForms.{u} (k + m) :=
  ⟨fun R C ℓ ℓ' a h => by
    simp only [Pi.mul_apply, hf.1 R C ℓ ℓ' a h, hg.1 R C ℓ ℓ' a h, neg_add, zpow_add,
      Units.val_mul]
    ring,
  fun R R' C C' b ℓ ℓ' h => by simp only [Pi.mul_apply, hf.2 R R' C C' b ℓ ℓ' h,
    hg.2 R R' C C' b ℓ ℓ' h, map_mul]⟩

/-- Characterisation: `f(C, -ℓ) = (-1)ᵏ f(C, ℓ)` for `f ∈ MF_k` (the weight is seen by `-1`).
Catalogue: ht-def-modular-forms-algebro-geometric-definition-via-sections-of-a. -/
theorem modularForms_apply_neg {k : ℤ} {f} (hf : f ∈ modularForms.{u} k) (R : CommRingCat.{u})
    (C : compactifiedModuli R)
    (ℓ ℓ' : {ℓ : C.of.obj.hodge // Function.Bijective fun r : R => r • ℓ}) (h : ℓ'.1 = -ℓ.1) :
    f R C ℓ' = ↑((-1 : Rˣ) ^ k) * f R C ℓ := by
  have hneg : ℓ'.1 = ((-1 : Rˣ) : R) • ℓ.1 := by
    rw [h, Units.val_neg, Units.val_one]; exact (neg_one_smul R _).symm
  rw [hf.1 R C ℓ ℓ' (-1) hneg, ← inv_zpow', inv_neg_one]

/-- Characterisation: values of `f ∈ MF_k` are invariant under isomorphisms over `R` (cartesian
maps over `𝟙 R`): `f` is a function on the stack, not on a set of curves.
Catalogue: ht-def-modular-forms-algebro-geometric-definition-via-sections-of-a. -/
theorem modularForms_iso_invariant {k : ℤ} {f} (hf : f ∈ modularForms.{u} k)
    (R : CommRingCat.{u}) (C C' : compactifiedModuli R) (b : C'.of.obj.BaseChange C.of.obj)
    (hb : b.ring = 𝟙 R) (ℓ : {ℓ : C.of.obj.hodge // Function.Bijective fun r : R => r • ℓ})
    (ℓ' : {ℓ : C'.of.obj.hodge // Function.Bijective fun r : R => r • ℓ})
    (h : ∀ (S : Under R) (x : C'.of.obj.lie S) (y : C.of.obj.lie ((Under.map b.ring).obj S)),
      y.1 = x.1 ≫ b.smoothMap → ℓ'.1.1 S x = ℓ.1.1 _ y) :
    f R C' ℓ' = f R C ℓ := by
  rw [hf.2 R R C C' b ℓ ℓ' h, hb, CommRingCat.id_apply]

end AlgebraicGeometry.EllipticCurve

namespace AlgebraicGeometry.EllipticCurve.Generalized

/-- The identity of a generalized elliptic curve is a cartesian map over `𝟙 R`.
Catalogue: ht-def-modular-forms-algebro-geometric-definition-via-sections-of-a. -/
def BaseChange.refl {R : CommRingCat.{u}} (C : Generalized R) : C.BaseChange C where
  ring := 𝟙 R
  map := 𝟙 _
  smoothMap := 𝟙 _
  isPullback := by rw [Spec.map_id]; exact IsPullback.id_horiz _
  isPullback_smooth := by rw [Spec.map_id]; exact IsPullback.id_horiz _
  incl_comp := by rw [Category.comp_id, Category.id_comp]
  one_comp := by rw [Spec.map_id, Category.comp_id, Category.id_comp]

/-- Degenerate: the identity base change of the empty generalized elliptic curve over the zero
ring (no generalized elliptic curve over a nonzero ring exists in the library yet).
Catalogue: ht-def-modular-forms-algebro-geometric-definition-via-sections-of-a. -/
def baseChangeZeroRing : BaseChange generalizedZeroRing.{u} generalizedZeroRing.{u} :=
  BaseChange.refl _

end AlgebraicGeometry.EllipticCurve.Generalized

namespace UpperHalfPlane

/-- `τ` and `1` are the origin of `C_τ = ℂ ⧸ (ℤτ + ℤ)`.
Catalogue: ht-con-complex-elliptic-curve-c-z-z. -/
theorem torus_mk_self_eq_zero (τ : ℍ) :
    (QuotientAddGroup.mk (τ : ℂ) : Torus τ) = 0 ∧ (QuotientAddGroup.mk (1 : ℂ) : Torus τ) = 0 :=
  ⟨(QuotientAddGroup.eq_zero_iff _).2 (periodPair τ).ω₁_mem_lattice,
    (QuotientAddGroup.eq_zero_iff _).2 (periodPair τ).ω₂_mem_lattice⟩

/-- The half-periods `1/2` and `τ/2` are nonzero (`2`-torsion) points of `C_τ`.
Catalogue: ht-con-complex-elliptic-curve-c-z-z. -/
theorem torus_mk_half_ne_zero (τ : ℍ) :
    (QuotientAddGroup.mk (1 / 2 : ℂ) : Torus τ) ≠ 0 ∧
      (QuotientAddGroup.mk ((τ : ℂ) / 2) : Torus τ) ≠ 0 := by
  refine ⟨fun h => (periodPair τ).ω₂_div_two_notMem_lattice ?_,
    fun h => (periodPair τ).ω₁_div_two_notMem_lattice ?_⟩
  · exact (QuotientAddGroup.eq_zero_iff _).1 h
  · exact (QuotientAddGroup.eq_zero_iff _).1 h

/-- Test instance (`T = (1 1; 0 1)`): `C_{τ+1}` and `C_τ` are the same curve.
Catalogue: ht-con-complex-elliptic-curve-c-z-z. -/
theorem torus_one_vadd (τ : ℍ) : Torus ((1 : ℝ) +ᵥ τ) = Torus τ := by
  have h : (periodPair ((1 : ℝ) +ᵥ τ)).lattice = (periodPair τ).lattice := by
    show Submodule.span ℤ {(((1 : ℝ) +ᵥ τ : ℍ) : ℂ), 1} = Submodule.span ℤ {(τ : ℂ), 1}
    rw [coe_vadd, Complex.ofReal_one]
    apply le_antisymm <;>
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    · exact ⟨add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)),
        Submodule.subset_span (by simp)⟩
    · refine ⟨?_, Submodule.subset_span (by simp)⟩
      have h1 : (1 : ℂ) + τ ∈ Submodule.span ℤ {(1 : ℂ) + τ, 1} := Submodule.subset_span (by simp)
      have h2 : (1 : ℂ) ∈ Submodule.span ℤ {(1 : ℂ) + τ, 1} := Submodule.subset_span (by simp)
      simpa using sub_mem h1 h2
  unfold Torus PeriodPair.Torus
  rw [h]

/-- Test instance (`S = (0 -1; 1 0)`, homothety form): `z ↦ τ⁻¹z` induces `C_τ ≃+ C_{-1/τ}`,
since `τ⁻¹(ℤτ + ℤ) = ℤ(-1/τ) + ℤ`.
Catalogue: ht-con-complex-elliptic-curve-c-z-z. -/
theorem exists_torusAddEquiv_S_smul (τ : ℍ) : ∃ e : Torus τ ≃+ Torus (ModularGroup.S • τ),
    ∀ z : ℂ, e (QuotientAddGroup.mk z) = QuotientAddGroup.mk ((τ : ℂ)⁻¹ * z) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  let f : ℂ ≃+ ℂ := AddEquiv.mk' (Equiv.mulLeft₀ (τ : ℂ)⁻¹ (inv_ne_zero hτ)) (mul_add _)
  refine ⟨QuotientAddGroup.congr _ _ f ?_, fun z => rfl⟩
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [modular_S_smul, coe_mk, inv_neg]
  have hm : AddSubgroup.map (f : ℂ →+ ℂ) (periodPair τ).lattice.toAddSubgroup =
      (Submodule.map (LinearMap.mulLeft ℤ (τ : ℂ)⁻¹) (periodPair τ).lattice).toAddSubgroup := by
    ext x; exact Iff.rfl
  rw [hm]
  congr 1
  show Submodule.map _ (Submodule.span ℤ {(τ : ℂ), 1}) =
    Submodule.span ℤ {((ModularGroup.S • τ : ℍ) : ℂ), 1}
  rw [Submodule.map_span, Set.image_pair, hS]
  simp only [LinearMap.mulLeft_apply, inv_mul_cancel₀ hτ, mul_one]
  rw [Set.pair_comm, Submodule.span_insert, Submodule.span_insert (-_),
    ← Submodule.span_neg {-(τ : ℂ)⁻¹}, Set.neg_singleton, neg_neg]

end UpperHalfPlane

end

