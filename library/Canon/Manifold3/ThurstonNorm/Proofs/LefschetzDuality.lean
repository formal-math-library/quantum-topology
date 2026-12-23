/-
Poincaré–Lefschetz duality between H¹(N; ℝ) and H₂(N, ∂N; ℝ) of a compact oriented 3-manifold.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeChainOther
import Canon.Bridge.Proofs.Manifold.FundamentalCycleHalfSpace
import Canon.Bridge.Proofs.Manifold3.RelativeCapDuality
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularCohomology.One
import Canon.Manifold3.RealLefschetzDual

/-!
# Poincaré–Lefschetz duality for real first cohomology

On a compact connected oriented 3-manifold with boundary the cap product with the fundamental
class is an isomorphism of `H¹(N; ℝ)` with `H₂(N, ∂N; ℝ)`, and it is the relation
`Manifold3.IsRealLefschetzDual`.

## Main results

* `Manifold3.exists_linearEquiv_isRealLefschetzDual`
-/

open scoped Manifold
open AlgebraicTopology CategoryTheory Simplicial Opposite

noncomputable section

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- The relative chains of `(N, ∂N)`. -/
private abbrev relComplex (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] : ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  relativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)

/-- The chain, with real coefficients, of an integral chain. -/
private abbrev realChain (μ : singularChain N 3) : Canon.TwistedChains N ℝ 3 :=
  Canon.scalarChain ℝ 3 (otherChainEquiv N 3 μ)

/-- The cap product with a cochain on maps of the standard simplex. -/
private abbrev capOne (φ : Canon.SingularSimplex N 1 → ℝ) :
    Canon.TwistedChains N ℝ 3 →ₗ[ℝ] Canon.TwistedChains N ℝ 2 :=
  (Canon.EdgeTwist.trivial N ℝ).cap (show 1 + 2 = 3 from rfl) φ

/-- The relative cap product is the cap product on maps of the standard simplex. -/
private theorem relativeCap_eq (α : singularCochain N ℝ 1) (μ : singularChain N 3) :
    relativeCap α μ = relativeChainOfOther ℝ ((𝓡∂ 3).boundary N) 2
      (capOne (fun σ => α (SingularSimplex.ofMap σ)) (realChain μ)) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp [relativeCap, realChain]
  | add μ ν hμ hν =>
    rw [realChain, map_add, map_add, map_add, map_add, ← hμ, ← hν]
    unfold relativeCap
    exact Finsupp.sum_add_index' (fun σ => by simp)
      (fun σ a b => by rw [← add_smul, ← add_mul, ← Int.cast_add])
  | single s a =>
    obtain ⟨τ, rfl⟩ : ∃ τ, SingularSimplex.ofMap τ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [realChain, otherChainEquiv_single_ofMap, map_zsmul, Canon.scalarChain_toChain,
      ← Int.cast_smul_eq_zsmul ℝ, map_smul, map_smul, capOne, Canon.EdgeTwist.cap_single,
      Canon.EdgeTwist.realize_single, Canon.trivial_height, Units.val_one]
    simp only [one_smul]
    rw [map_smul, relativeChainOfOther_single, one_smul, smul_smul]
    rw [relativeCap, Finsupp.sum_single_index (by simp)]
    have key : ∀ {k : ℕ} (f : ⦋k⦌ ⟶ ⦋3⦌) (g : Fin (k + 1) → Fin 4),
        (∀ i, (f.toOrderHom i : Fin 4) = g i) →
        (TopCat.toSSet.obj (TopCat.of N)).map f.op (SingularSimplex.ofMap τ) =
          SingularSimplex.ofMap (τ.comp (Canon.affineSimplex (Canon.simplexVertex ∘ g))) :=
      fun f g hfg => SingularSimplex.ext_toMap fun t => by
        rw [SingularSimplex.toMap_ofMap]
        refine congrArg τ ?_
        rw [← funext hfg]
        exact Canon.map_eq_affineSimplex _ t
    rw [key (frontFace 1 3) (Canon.frontIndex (k := 1) (n := 3) (by omega))
        (fun i => by fin_cases i <;> rfl)]
    refine congrArg (fun f => (_ : ℝ) • ((toRelativeChainComplex ℝ (Set.univ : Set N)
      ((𝓡∂ 3).boundary N) (Set.subset_univ _)).f 2).hom (singularChainComplexB.ofSimplex ℝ 2 f))
      (ContinuousMap.ext fun t => Subtype.ext ?_)
    change SingularSimplex.toMap _ t = _
    rw [key (backFace 2 3) (Canon.backIndex (k := 1) (m := 2) rfl)
        (fun i => by fin_cases i <;> rfl),
      SingularSimplex.toMap_ofMap]
    rfl

variable [IsManifold (𝓡∂ 3) 1 N]

/-- The boundary of the real chain of a fundamental cycle lies in the boundary of the manifold. -/
private theorem boundary_realChain_mem {o : Manifold.Orientation (𝓡∂ 3) N}
    {μ : singularChain N 3} (hμ : Manifold.IsFundamentalCycle o μ) :
    (Canon.EdgeTwist.trivial N ℝ).boundary 2 (realChain μ) ∈
      Canon.twistedWithin ℝ ((𝓡∂ 3).boundary N) 2 := by
  rw [Canon.boundary_scalarChain, ← otherChainEquiv_boundary]
  exact Canon.scalarChain_mem_within ((otherChainEquiv_mem_chainsWithin_iff _).2 hμ.2.1)

omit [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) 1 N] in
/-- A singular cocycle is a cocycle on maps of the standard simplex. -/
private theorem coboundary_eq_zero {α : singularCochain N ℝ 1}
    (hα : α ∈ singularCocyclesB ℝ N ℝ 1) :
    (Canon.EdgeTwist.trivial N ℝ).coboundary 1 (fun σ => α (SingularSimplex.ofMap σ)) = 0 := by
  rw [coboundary_comp_ofMap]
  exact funext fun σ => congrFun (LinearMap.mem_ker.1 hα) _

omit [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) 1 N] in
/-- A cochain which is a cocycle on maps is a singular cocycle. -/
private theorem mem_singularCocycles {α : singularCochain N ℝ 1}
    (hα : (Canon.EdgeTwist.trivial N ℝ).coboundary 1 (fun σ => α (SingularSimplex.ofMap σ)) = 0) :
    α ∈ singularCocyclesB ℝ N ℝ 1 := by
  refine LinearMap.mem_ker.2 (funext fun s => ?_)
  have h := congrFun hα (SingularSimplex.toMap s)
  rw [coboundary_comp_ofMap] at h
  simpa using h

variable {o : Manifold.Orientation (𝓡∂ 3) N}

/-- The cap product of a cocycle with a fundamental cycle is a relative cycle. -/
private theorem isCycle_relativeCap {μ : singularChain N 3}
    (hμ : Manifold.IsFundamentalCycle o μ) {α : singularCochain N ℝ 1}
    (hα : α ∈ singularCocyclesB ℝ N ℝ 1) :
    IsCycle ℝ (relComplex N) 2 (relativeCap α μ) := by
  rw [relativeCap_eq, isCycle_relativeChainOfOther_iff,
    (Canon.EdgeTwist.trivial N ℝ).boundary_cap (k := 1) (m := 1), Canon.EdgeTwist.trivial_inv,
    coboundary_eq_zero hα, map_zero, LinearMap.zero_apply, sub_zero]
  exact Submodule.smul_mem _ _
    ((Canon.EdgeTwist.trivial N ℝ).cap_mem_within _ _ (boundary_realChain_mem hμ))

/-- Capping with a fundamental cycle, on cocycles. -/
private def capCycles (μ : singularChain N 3) (hμ : Manifold.IsFundamentalCycle o μ) :
    singularCocyclesB ℝ N ℝ 1 →ₗ[ℝ]
      relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2 where
  toFun α := cycleClass ℝ (relComplex N) 2 (relativeCap α.1 μ)
  map_add' α β := by
    refine Eq.trans ?_
      (cycleClass_add ℝ 2 _ _ (isCycle_relativeCap hμ α.2) (isCycle_relativeCap hμ β.2))
    congr 1
    simp only [relativeCap_eq, Submodule.coe_add, ← map_add]
    congr 1
    rw [← LinearMap.add_apply, capOne, ← map_add]
    rfl
  map_smul' r α := by
    refine Eq.trans ?_ (cycleClass_smul ℝ 2 r _ (isCycle_relativeCap hμ α.2))
    congr 1
    simp only [relativeCap_eq]
    rw [← map_smul]
    congr 1
    rw [← LinearMap.smul_apply, capOne, ← map_smul]
    rfl

variable [T2Space N]

/-- The cap products with two fundamental cycles have one class. -/
private theorem cycleClass_relativeCap_eq [SecondCountableTopology N] [CompactSpace N]
    {μ μ' : singularChain N 3} (hμ : Manifold.IsFundamentalCycle o μ)
    (hμ' : Manifold.IsFundamentalCycle o μ') {α : singularCochain N ℝ 1}
    (hα : α ∈ singularCocyclesB ℝ N ℝ 1) :
    cycleClass ℝ (relComplex N) 2 (relativeCap α μ) =
      cycleClass ℝ (relComplex N) 2 (relativeCap α μ') := by
  obtain ⟨w, hw⟩ := hμ.toOther.exists_sub_boundary_mem_within hμ'.toOther
  rw [relativeCap_eq, relativeCap_eq, cycleClass_relativeChainOfOther_eq_iff ℝ _
    (by rw [← relativeCap_eq]; exact isCycle_relativeCap hμ hα)
    (by rw [← relativeCap_eq]; exact isCycle_relativeCap hμ' hα), ← map_sub]
  obtain ⟨v, hv⟩ := Canon.EdgeTwist.exists_cap_boundary_sub_mem_within (show 1 + 2 = 3 from rfl)
    (coboundary_eq_zero hα) (w := Canon.scalarChain ℝ 4 w)
    (Canon.scalarChain_mem_within (R := ℝ) hw)
  rw [map_sub, Canon.boundary_scalarChain, add_sub_cancel, map_sub] at hv
  exact ⟨v, hv⟩

variable [SecondCountableTopology N] [CompactSpace N]

omit [T2Space N] [SecondCountableTopology N] [CompactSpace N] in
/-- The cap product of a coboundary with a fundamental cycle is null. -/
private theorem capCycles_eq_zero_of_mem {μ : singularChain N 3}
    (hμ : Manifold.IsFundamentalCycle o μ) (α : singularCocyclesB ℝ N ℝ 1)
    (h : (α : singularCochain N ℝ 1) ∈ singularCoboundariesB ℝ N ℝ 1) :
    capCycles μ hμ α = 0 := by
  rw [singularCoboundariesB, LinearMap.mem_range] at h
  obtain ⟨g, hg⟩ := h
  show cycleClass ℝ (relComplex N) 2 (relativeCap α.1 μ) = 0
  rw [← cycleClass_zero ℝ (K := relComplex N) 2, relativeCap_eq,
    ← map_zero (relativeChainOfOther ℝ ((𝓡∂ 3).boundary N) 2),
    cycleClass_relativeChainOfOther_eq_iff ℝ _
      (by rw [← relativeCap_eq]; exact isCycle_relativeCap hμ α.2)
      (by rw [map_zero]; exact IsCycle.zero ℝ 2), sub_zero]
  refine ⟨-(Canon.EdgeTwist.trivial N ℝ).cap (show 0 + 3 = 3 from rfl)
    (fun σ => g (SingularSimplex.ofMap σ)) (realChain μ), ?_⟩
  have e := (Canon.EdgeTwist.trivial N ℝ).boundary_cap (k := 0) (m := 2)
    (fun σ => g (SingularSimplex.ofMap σ)) (realChain μ)
  rw [Canon.EdgeTwist.trivial_inv, pow_zero, one_smul, coboundary_comp_ofMap, hg] at e
  rw [map_neg, sub_neg_eq_add, e, capOne, add_sub_cancel]
  exact (Canon.EdgeTwist.trivial N ℝ).cap_mem_within _ _ (boundary_realChain_mem hμ)

/-- The cap product with a fundamental cycle is bijective on classes. -/
private theorem bijective_capHom {μ : singularChain N 3}
    (hμ : Manifold.IsFundamentalCycle o μ) :
    Function.Bijective (Submodule.liftQ
      ((singularCoboundariesB ℝ N ℝ 1).submoduleOf (singularCocyclesB ℝ N ℝ 1)) (capCycles μ hμ)
      fun α h => LinearMap.mem_ker.2 (capCycles_eq_zero_of_mem hμ α h)) := by
  have hX : Canon.IsTopologicalManifoldWithBoundary 3 N :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hbd := boundary_realChain_mem hμ
  rw [← Canon.manifoldBoundary_eq_boundary] at hbd
  have hac := Canon.EdgeTwist.capTheory_isAcyclicOn_univ_of_isLocalGenerator
    (Canon.EdgeTwist.trivial (Set.univ : Set N) ℝ) (m := 1) hX isOpen_univ hbd
    fun x _ => hμ.isLocalGenerator_otherChainEquiv (m := 1) ℝ x
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [Submodule.liftQ_apply] at hc
    replace hc : cycleClass ℝ (relComplex N) 2 (relativeCap α.1 μ) = 0 := hc
    rw [← cycleClass_zero ℝ (K := relComplex N) 2, relativeCap_eq,
      ← map_zero (relativeChainOfOther ℝ ((𝓡∂ 3).boundary N) 2),
      cycleClass_relativeChainOfOther_eq_iff ℝ _
        (by rw [← relativeCap_eq]; exact isCycle_relativeCap hμ α.2)
        (by rw [map_zero]; exact IsCycle.zero ℝ 2), sub_zero,
      ← Canon.manifoldBoundary_eq_boundary] at hc
    obtain ⟨g, hg⟩ := Canon.EdgeTwist.exists_coboundary_eq_of_relCap_eq_boundary (k := 0) (j := 2)
      hbd hac rfl (coboundary_eq_zero α.2) hc
    refine (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2
      ⟨fun s => g (SingularSimplex.toMap s), funext fun s => ?_⟩)
    have h := congrFun (coboundary_comp_ofMap (R := ℝ)
      (fun s => g (SingularSimplex.toMap s))) (SingularSimplex.toMap s)
    simp only [SingularSimplex.toMap_ofMap, SingularSimplex.ofMap_toMap] at h
    rw [← h, hg]
    exact congrArg α.1 (SingularSimplex.ofMap_toMap s)
  · intro y
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℝ (K := relComplex N) 2 y
    obtain ⟨c, rfl⟩ := relativeChainOfOther_surjective ℝ ((𝓡∂ 3).boundary N) x
    have hc := (isCycle_relativeChainOfOther_iff ℝ _ c).1 hx
    rw [← Canon.manifoldBoundary_eq_boundary] at hc
    obtain ⟨φ, hφ, hw⟩ := Canon.EdgeTwist.exists_relCap_sub_eq_boundary (k := 1) (j := 1)
      hbd hac rfl hc
    let α : singularCochain N ℝ 1 := fun s => φ (SingularSimplex.toMap s)
    have hφα : (fun σ => α (SingularSimplex.ofMap σ)) = φ := funext fun σ =>
      congrArg φ (SingularSimplex.toMap_ofMap σ)
    have hα : α ∈ singularCocyclesB ℝ N ℝ 1 := mem_singularCocycles (by rw [hφα]; exact hφ)
    refine ⟨Submodule.Quotient.mk ⟨α, hα⟩, ?_⟩
    rw [Submodule.liftQ_apply]
    show cycleClass ℝ (relComplex N) 2 (relativeCap α μ) = _
    rw [relativeCap_eq, cycleClass_relativeChainOfOther_eq_iff ℝ _
      (by rw [← relativeCap_eq]; exact isCycle_relativeCap hμ hα) hx, hφα,
      ← Canon.manifoldBoundary_eq_boundary]
    exact hw

/-- **Poincaré–Lefschetz duality.** On a compact connected oriented 3-manifold with boundary the
relation of being the cap product with the fundamental class is a linear isomorphism of
`H¹(N; ℝ)` with `H₂(N, ∂N; ℝ)`. -/
theorem exists_linearEquiv_isRealLefschetzDual [ConnectedSpace N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    ∃ D : RealFirstCohomology N x₀ ≃ₗ[ℝ]
        relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2,
      ∀ v z, IsRealLefschetzDual o v z ↔ D v = z := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 1) o
  let e := singularCohomologyOneEquivHom ℝ N ℝ x₀
  refine ⟨e.symm.trans (LinearEquiv.ofBijective _ (bijective_capHom hμ)), fun v z => ?_⟩
  rw [LinearEquiv.trans_apply]
  erw [LinearEquiv.ofBijective_apply]
  constructor
  · rintro ⟨μ', α, hμ', hα, hv, -, rfl⟩
    have he : e.symm v = Submodule.Quotient.mk ⟨α, hα⟩ := by
      refine e.injective ?_
      rw [LinearEquiv.apply_symm_apply]
      refine AddMonoidHom.ext fun p => ?_
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
        (FundamentalGroup.toPath (Additive.toMul p))
      obtain rfl : Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = p :=
        by rw [hγ]; rfl
      rw [singularCohomologyOneEquivHom_mk]
      exact (hv γ).symm
    rw [he]
    exact cycleClass_relativeCap_eq hμ hμ' hα
  · rintro rfl
    obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ (e.symm v)
    rw [← hα]
    refine ⟨μ, α.1, hμ, α.2, fun γ => ?_, isCycle_relativeCap hμ α.2, rfl⟩
    rw [← singularCohomologyOneEquivHom_mk x₀ α γ, hα, LinearEquiv.apply_symm_apply]

end Manifold3

end
