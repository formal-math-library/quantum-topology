/-
Tests for real first cohomology and homology through the fundamental group.
-/
import Canon.Manifold3.RealClass.Sanity
import Canon.Manifold3.RealCoefficients
import Canon.Models.FirstHomology

/-!
# Tests for `Manifold3.RealFirstCohomology` and `Manifold3.RealFirstHomology`

* For a path-connected space they are singular `H¹(X; ℝ)` and `H₁(X; ℝ)`, the class of a loop
  going to its homology class.
* On the circle both are lines, so neither is countable.
-/

namespace Manifold3.RealCoefficientsSanity

open scoped TensorProduct
open AlgebraicTopology RealClassSanity

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Link.  For a path-connected space `H¹(X; ℝ)` is singular cohomology. -/
theorem nonempty_singularCohomology_equiv [PathConnectedSpace X] (x₀ : X) :
    Nonempty (AlgebraicTopology.singularCohomologyB ℝ X ℝ 1 ≃ₗ[ℝ] RealFirstCohomology X x₀) :=
  ⟨AlgebraicTopology.singularCohomologyOneEquivHom ℝ X ℝ x₀⟩

/-- Value.  The first real cohomology and homology of the circle are lines. -/
theorem finrank_circle (z : Circle) :
    Module.finrank ℝ (RealFirstCohomology Circle z) = 1 ∧
      Module.finrank ℝ (RealFirstHomology Circle z) = 1 := by
  obtain ⟨γ, hγ⟩ := (Circle.windingNumber_bijective z).2 (Multiplicative.ofAdd 1)
  let w : RealFirstCohomology Circle z := realClass (Circle.windingNumber z)
  have hw : w (Additive.ofMul γ) = 1 := by
    show ((Circle.windingNumber z γ).toAdd : ℝ) = 1
    simp [hγ]
  have hgen : ∀ δ : FundamentalGroup Circle z, δ = γ ^ (Circle.windingNumber z δ).toAdd :=
    fun δ => (Circle.windingNumber_bijective z).1 (by
      rw [map_zpow, hγ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])
  have hv : ∀ v : RealFirstCohomology Circle z, v = v (Additive.ofMul γ) • w := fun v => by
    refine AddMonoidHom.ext fun δ => ?_
    obtain ⟨δ, rfl⟩ := Additive.ofMul.surjective δ
    change v (Additive.ofMul δ) =
      v (Additive.ofMul γ) * ((Circle.windingNumber z δ).toAdd : ℝ)
    conv_lhs => rw [hgen δ, ofMul_zpow, map_zsmul, zsmul_eq_mul]
    ring
  refine ⟨finrank_eq_one w (fun h => by simp [h] at hw) fun v => ⟨_, (hv v).symm⟩,
    finrank_eq_one ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of γ)) (fun h => ?_)
      fun β => ⟨kroneckerPairing w β, ?_⟩⟩
  · have := kroneckerPairing_tmul w 1 γ
    rw [h, map_zero, one_mul, hw] at this
    exact zero_ne_one this
  · refine sub_eq_zero.1 (eq_zero_of_forall_kroneckerPairing_eq_zero _ fun v => ?_)
    rw [hv v, map_sub]
    simp [map_smul, kroneckerPairing_tmul, hw, mul_comm]

/-- Value.  On the circle neither space is countable, as the integral groups `H¹(S¹; ℤ)` and
`H₁(S¹; ℤ)` are. -/
theorem uncountable_circle (z : Circle) :
    Uncountable (RealFirstCohomology Circle z) ∧ Uncountable (RealFirstHomology Circle z) := by
  have key : ∀ (V : Type) [AddCommGroup V] [Module ℝ V],
      Module.finrank ℝ V = 1 → Uncountable V := fun V _ _ h => by
    obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 h
    exact (smul_left_injective ℝ hv).uncountable
  exact ⟨key _ (finrank_circle z).1, key _ (finrank_circle z).2⟩

/-- Link.  For a path-connected space `H₁(X; ℝ)` is singular homology, the class of a loop going
to the homology class of that loop. -/
theorem exists_equiv_singularHomology {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x₀ : X) :
    ∃ e : RealFirstHomology X x₀ ≃ₗ[ℝ] FirstHomology.H1 ℝ X, ∀ γ : Path x₀ x₀,
      e ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = FirstHomology.cls ℝ γ := by
  let g : FundamentalGroup X x₀ →* Multiplicative (FirstHomology.H1 ℝ X) :=
    MonoidHom.mk' (fun γ => Multiplicative.ofAdd
      (Quotient.liftOn γ (fun p : Path x₀ x₀ => FirstHomology.cls ℝ p)
        fun _ _ h => FirstHomology.cls_homotopic ℝ h)) (by
      rintro ⟨a⟩ ⟨b⟩
      rw [← ofAdd_add]
      refine congrArg Multiplicative.ofAdd ?_
      refine Eq.trans ?_ (add_comm (FirstHomology.cls ℝ b) (FirstHomology.cls ℝ a))
      exact FirstHomology.cls_trans ℝ b a)
  let Φ : RealFirstHomology X x₀ →ₗ[ℝ] FirstHomology.H1 ℝ X :=
    (MonoidHom.toAdditiveLeft (Abelianization.lift g)).toIntLinearMap.liftBaseChange ℝ
  have hΦ : ∀ (r : ℝ) (γ : Path x₀ x₀), Φ (r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      r • FirstHomology.cls ℝ γ := fun r γ => by
    simp [Φ, g, FundamentalGroup.fromPath]
    rfl
  refine ⟨LinearEquiv.ofBijective Φ ⟨?_, ?_⟩, fun γ => (hΦ 1 γ).trans (one_smul ℝ _)⟩
  · refine (injective_iff_map_eq_zero Φ).2 fun β hβ => ?_
    refine eq_zero_of_forall_kroneckerPairing_eq_zero β fun v => ?_
    obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _
      ((singularCohomologyOneEquivHom ℝ X ℝ x₀).symm v)
    have hc : (φ : singularCochain X ℝ 1) ∈ SingularCochain.oneCocycles X ℝ :=
      (SingularCochain.mem_oneCocyclesSubmodule ℝ).1 ((singularCocycles_one_eq ℝ X ℝ).le φ.2)
    let ρ : FirstHomology.Coc ℝ X :=
      { toFun := fun p => (φ : singularCochain X ℝ 1) (SingularSimplex.ofPath p)
        map_trans := fun p q => SingularCochain.map_ofPath_trans hc p q
        map_homotopic := fun h => SingularCochain.map_ofPath_eq_of_homotopic hc h }
    have h : ∀ β, kroneckerPairing v β = FirstHomology.pair ℝ ρ (Φ β) := fun β => by
      induction β using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | tmul r c =>
        obtain ⟨δ, rfl⟩ : ∃ δ, Additive.ofMul (Abelianization.of δ) = c :=
          QuotientGroup.mk_surjective c.toMul
        obtain ⟨γ⟩ := δ
        change kroneckerPairing v (r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = _
        rw [kroneckerPairing_tmul, ← LinearEquiv.apply_symm_apply
          (singularCohomologyOneEquivHom ℝ X ℝ x₀) v, ← hφ, singularCohomologyOneEquivHom_mk]
        refine Eq.trans ?_ (congrArg (FirstHomology.pair ℝ ρ) (hΦ r γ)).symm
        rw [map_smul, FirstHomology.pair_cls, smul_eq_mul]
        rfl
    rw [h, hβ, map_zero]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← FirstHomology.cls_span ℝ, Submodule.span_le]
    rintro _ ⟨⟨a, γ⟩, rfl⟩
    obtain ⟨p⟩ := PathConnectedSpace.joined x₀ a
    refine ⟨(1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans γ).trans p.symm)))), ?_⟩
    rw [hΦ, one_smul]
    apply FirstHomology.Singular.toOpc_injective
    rw [FirstHomology.toOpc_cls, FirstHomology.toOpc_cls, FirstHomology.Singular.opc_trans,
      FirstHomology.Singular.opc_trans, FirstHomology.Singular.opc_symm]
    abel

end Manifold3.RealCoefficientsSanity
