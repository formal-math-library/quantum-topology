/-
Two points of a connected reductive group generate the image of a representation.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Central
import Canon.Lemmas.StatementNotions.CentreHigher.Generator
import Canon.Lemmas.StatementNotions.CommutingPairs.Frame

/-!
# Two points generate the image of a representation

A representation of a connected reductive group has finitely many weights, so some point of the
torus separates them, and its powers span the action of the torus.  With one more point this
generates the action of the Lie algebra.

## Main results

* `StatementNotions.CentreHigher.exists_pair_range_le_adjoin`: the two points.
-/

open WithConv QuantumGroup ChainFactorization AffineGroup ClassicalCharacterVariety
open ReductiveDatum envelopingAlgebra ShortProofs.GoodLocus
open HopfAlgebra hiding Points

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

namespace StatementNotions.CentreHigher

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- The linear forms on functions act on a representation. -/
theorem exists_action (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] :
    ∃ R : WithConv (ClassicalFunctions G →ₗ[ℂ] ℂ) →ₐ[ℂ] Module.End ℂ L.V,
      ∀ (ψ : WithConv (ClassicalFunctions G →ₗ[ℂ] ℂ)) (v : L.V) (φ : Module.Dual ℂ L.V),
        φ (R ψ v) = ψ.ofConv (ClassicalFunctions.coeff L v φ) := by
  choose u hu using fun ψ : WithConv (ClassicalFunctions G →ₗ[ℂ] ℂ) ↦
    AzumayaFibre.exists_apply_coeff_eq ψ.ofConv L
  have key {ψ : WithConv (ClassicalFunctions G →ₗ[ℂ] ℂ)} {a : Module.End ℂ L.V}
      (h : ∀ v φ, ψ.ofConv (ClassicalFunctions.coeff L v φ) = φ (a v)) : L.ρ (u ψ) = a := by
    refine LinearMap.ext fun v ↦ sub_eq_zero.1
      ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ ?_)
    rw [map_sub, ← hu, h, sub_self]
  refine ⟨AlgHom.ofLinearMap
    { toFun := fun ψ ↦ L.ρ (u ψ)
      map_add' := fun ψ ψ' ↦ key fun v φ ↦ ?_
      map_smul' := fun z ψ ↦ key fun v φ ↦ ?_ } (key fun v φ ↦ ?_) fun ψ ψ' ↦ key fun v φ ↦ ?_,
    fun ψ v φ ↦ (hu ψ v φ).symm⟩
  · rw [LinearMap.add_apply, map_add, ← hu, ← hu]
    rfl
  · rw [RingHom.id_apply, LinearMap.smul_apply, map_smul, ← hu]
    rfl
  · rw [LinearMap.convOne_apply, Module.End.one_apply]
    change φ (L.ρ 1 v) = _
    rw [map_one, Module.End.one_apply]
  · exact AzumayaFibre.convMul_apply_coeff (hu ψ) (hu ψ') v φ

/-- **Two points generate the image of a representation.** -/
theorem exists_pair_range_le_adjoin (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] :
    ∃ x : Fin 2 → Points ℂ (ClassicalFunctions G) ℂ, ∀ a : Fin 2 → Module.End ℂ L.V,
      (∀ i v φ, φ (a i v) = (x i).hom (ClassicalFunctions.coeff L v φ)) →
        L.ρ.range ≤ Algebra.adjoin ℂ (Set.range a) := by
  classical
  obtain ⟨φ₀, hφ₀, ⟨F⟩⟩ := CommutingPairs.exists_triangularFrame G
  obtain ⟨R, hR⟩ := exists_action L
  have : Fintype G.cartan.roots := G.isFiniteType.finite_roots.fintype
  have := finiteType_classicalFunctions G
  obtain ⟨g, hg⟩ := exists_forall_mem F
  -- a point of the torus that separates the weights
  have hS : {x : Λ | weightSpace G ℂ L.ρ x ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace L.ρ)
  obtain ⟨c, hc⟩ := exists_injOn hS
  let τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ := .of (AddMonoidAlgebra.lift ℂ ℂ Λ
    { toFun := fun x ↦ (Real.exp (c x.toAdd) : ℂ)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [Complex.exp_add] })
  refine ⟨![CommutingPairs.torusPoints φ₀ τ, .of g], fun a ha ↦ ?_⟩
  set A := Algebra.adjoin ℂ (Set.range a)
  have hA (i : Fin 2) : a i ∈ A := Algebra.subset_adjoin ⟨i, rfl⟩
  have hext {a b : Module.End ℂ L.V} (h : ∀ (v : L.V) (φ : Module.Dual ℂ L.V), φ (a v) = φ (b v)) :
      a = b :=
    LinearMap.ext fun v ↦ sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ by
      rw [map_sub, h, sub_self])
  have hw {x : Λ} {v : L.V} (hv : v ∈ weightSpace G ℂ L.ρ x) (φ : Module.Dual ℂ L.V) :
      φ₀ (ClassicalFunctions.coeff L v φ) = AddMonoidAlgebra.single x (φ v) :=
    hφ₀ _ (isGroupRep_of_classicalRep G L) φ x v hv
  have h0 {x : Λ} {v : L.V} (hv : v ∈ weightSpace G ℂ L.ρ x) :
      a 0 v = (Real.exp (c x) : ℂ) • v :=
    sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ by
      rw [map_sub, sub_eq_zero, ha, map_smul]
      refine (congrArg τ.hom (hw hv φ)).trans ((AddMonoidAlgebra.lift_single _ _ _).trans ?_)
      exact mul_comm _ _)
  have hT (l : Λ →+ ℂ) : R (toConv (PointDerivation.toForm ℂ _ (torusLie φ₀ l))) ∈ A := by
    obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ x, weightSpace G ℂ L.ρ x ≠ ⊥ →
        p.eval (Real.exp (c x) : ℂ) = l x :=
      ⟨_, fun x hx ↦ Lagrange.eval_interpolate_at_node l (fun y hy z hz h ↦
        hc (hS.mem_toFinset.1 hy) (hS.mem_toFinset.1 hz)
          (Real.exp_injective (Complex.ofReal_injective h))) (hS.mem_toFinset.2 hx)⟩
    have hle : (⨆ x, weightSpace G ℂ L.ρ x) ≤ LinearMap.eqLocus
        (R (toConv (PointDerivation.toForm ℂ _ (torusLie φ₀ l)))) (Polynomial.aeval (a 0) p) := by
      refine iSup_le fun x v hv ↦ ?_
      obtain rfl | hv0 := eq_or_ne v 0
      · exact zero_mem _
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ ?_)
      rw [map_sub, sub_eq_zero, hR, aeval_apply_of_eq (h0 hv), map_smul,
        hp x fun h ↦ hv0 ((Submodule.mem_bot ℂ).1 (h ▸ hv)), smul_eq_mul, mul_comm]
      exact (congrArg (characterForm l) (hw hv φ)).trans (characterForm_single l x (φ v))
    rw [L.iSup_weightSpace] at hle
    rw [show R _ = Polynomial.aeval (a 0) p from
      LinearMap.ext fun v ↦ hle (Submodule.mem_top (x := v))]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_range_self 0))
      (Polynomial.aeval_mem_adjoin_singleton ℂ _)
  have hD (y : G.lieAlgebra ℂ) : L.ρ (ι G ℂ y) ∈ A := by
    have h := hg R A hT (by
      convert hA 1
      exact hext fun v φ ↦ (hR _ v φ).trans (ha 1 v φ).symm)
        (PointDerivation.mk (evalAt G (ι G ℂ y)) (QuantumReduction.isPointDerivation_evalAt y))
    convert h
    exact hext fun v φ ↦ by rw [hR]; rfl
  rw [← Algebra.map_top, ← adjoin_range_ιLinear, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  exact hD y

end StatementNotions.CentreHigher
