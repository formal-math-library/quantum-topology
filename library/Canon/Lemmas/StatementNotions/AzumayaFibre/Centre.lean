/-
Central points of a reductive group and the root lattice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.TorusCentralizer
import Canon.Lemmas.StatementNotions.CommutingPairs.ClassicalDensity

/-!
# Central points

A central point of a reductive group fixes its Lie algebra, so it lies in the torus, and the roots
have the value one at it. So it acts trivially on every representation whose weights are in the root
lattice (`StatementNotions.AzumayaFibre.apply_coeff_of_mem_center`).
-/

open AffineGroup QuantumGroup ChainFactorization ShortProofs.GoodLocus
open ReductiveDatum envelopingAlgebra
open HopfAlgebra hiding Points
open StatementNotions.CommutingPairs

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- Central points act trivially on representations whose weights are in the root lattice. -/
theorem apply_coeff_of_mem_center {z : Points ℂ (ClassicalFunctions G) ℂ}
    (hz : z ∈ Subgroup.center (Points ℂ (ClassicalFunctions G) ℂ))
    (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V]
    (hL : ∀ x : Λ, weightSpace G ℂ L.ρ x ≠ ⊥ → x ∈ Submodule.span ℤ (Set.range G.root))
    (v : L.V) (φ : Module.Dual ℂ L.V) : z.hom (ClassicalFunctions.coeff L v φ) = φ v := by
  classical
  obtain ⟨φ₀, hφ₀, ⟨T⟩⟩ := exists_triangularFrame G
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨F⟩ := T.nonempty_rootDecomposition
  have h1 (ξ : PointDerivation ℂ (ClassicalFunctions G)) : PointDerivation.adjoint z.hom ξ = ξ := by
    refine PointDerivation.ext fun f ↦ (PointDerivation.adjoint_apply _ _ _).trans (congrArg _ ?_)
    exact ext_points fun g ↦ (apply_conj (k := ℂ) z g f).symm.trans
      (congrArg (fun y : Points ℂ (ClassicalFunctions G) ℂ ↦ y.hom f)
        (mul_inv_eq_iff_eq_mul.2 (Subgroup.mem_center_iff.1 hz g).symm))
  obtain ⟨τ, rfl⟩ := FurtherTheory.mem_range_torusPointHom_of_adjoint_eq F (z := z) fun x ↦ h1 _
  obtain ⟨σ, hσ⟩ := (AddMonoidAlgebra.lift ℂ ℂ Λ).surjective τ.ofConv
  have h2 (i : I) : σ (.ofAdd (G.root i)) = 1 := by
    have h := adjoint_torusPoints (φ := φ₀) σ (χ := G.root i) (ξ := F.rootVec (simpleEquiv G i))
      (mem_weightSpace_adjointComodule_iff.2 fun l ↦ by rw [F.lie_torus, root_simpleEquiv])
    rw [hσ] at h
    exact smul_left_injective ℂ (F.rootVec_ne_zero (simpleEquiv G i))
      ((h.symm.trans (h1 _)).trans (one_smul _ _).symm)
  have h3 {x : Λ} (hx : x ∈ Submodule.span ℤ (Set.range G.root)) : σ (.ofAdd x) = 1 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h2 i
    | zero => exact map_one σ
    | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, mul_one]
    | smul n x _ hx => rw [ofAdd_zsmul, map_zpow, hx, one_zpow]
  let M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ) := { V := L.V, ρ := L.ρ }
  have hM : isGroupRep G M := isGroupRep_of_classicalRep G L
  have hv : v ∈ ⨆ x, weightSpace G ℂ M.ρ x := hM.ge Submodule.mem_top
  change τ.ofConv (φ₀ (coeffAt hM φ v)) = φ v
  induction hv using Submodule.iSup_induction' with
  | mem x v hv =>
    obtain rfl | hv0 := eq_or_ne v 0
    · simp
    rw [hφ₀ M hM φ x v hv, ← hσ, AddMonoidAlgebra.lift_single, h3 (hL x fun h ↦ hv0 ?_),
      smul_eq_mul, mul_one]
    exact (Submodule.eq_bot_iff _).1 h v hv
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]

end StatementNotions.AzumayaFibre
