/-
The sign of intersection numbers read on the oriented boundary circle.
-/
import Canon.Lemmas.Surface.BoundaryDuality

/-!
# The orientation of the boundary and the sign of the cup product

Let the fundamental group of a space be free, an embedded circle being the surface relator
`∏ [aᵢ, bᵢ]` in a basis.  If the boundary of a two-chain is `k` times the loop of the circle, with
`k` a sign, then the cup products of the dual cocycles take on the chain the value `k` times the
symplectic product: the multiplicity of the boundary is the sign of `aᵢ · bᵢ`.

## Main results

* `Surface.exists_dual_cocycles_of_boundary_eq`
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology

noncomputable section

namespace Surface

variable {g : ℕ} {X : Type} [TopologicalSpace X]

/-- A multiple of the loop of a circle lies on the circle. -/
theorem zsmul_single_circleLoop_mem (γ : C(Circle, X)) (k : ℤ) :
    k • Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) 1 ∈
      singularChainsIn X (range γ) 1 := by
  classical
  refine Submodule.smul_mem _ k ((mem_singularChainsIn_iff _).2 fun σ hσ t => ?_)
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hσ
  subst hσ
  exact ⟨_, rfl⟩

/-- **The multiplicity of the boundary is the sign of the intersection number.**  For a chain
with boundary `k` times the loop of the circle there are relative cocycles whose cap products
have the classes with given coordinates and whose cup products take the value `k` times the
symplectic product. -/
theorem exists_dual_cocycles_of_boundary_eq [T2Space X] [PathConnectedSpace X]
    (γ : C(Circle, X)) (hγ : Function.Injective γ) {x₀ : X} (hx : γ 1 = x₀)
    (ε : FundamentalGroup X x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hε : ε (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g)
    {μ : singularChain X 2} {k : ℤ} (hk : k * k = 1)
    (hμ : singularChainBoundary X 2 μ =
      k • Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) 1) :
    ∃ A : (Fin g ⊕ Fin g → ℤ) → singularCochain X ℤ 1,
      ∀ v, A v ∈ relativeCocycles ℤ X ℤ (range γ) 1 ∧
        cycleClass ℤ (singularChainComplexB ℤ X) 1
            ((singularChainLinearEquivFinsupp ℤ X 1).symm (capChain 1 1 2 (A v) μ)) =
          ∑ x, v x • Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
            (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
            (Additive.ofMul (ε.symm (FreeGroup.of x))) ∧
        ∀ w, Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 (A v) (A w)) μ =
          k * symplecticSum v w := by
  classical
  subst hx
  set δ := FundamentalGroup.circleClass γ with hδdef
  have hδ : ε δ = surfaceRelator g := hε
  obtain ⟨ℓ, hℓ, hloop, hcirc⟩ := FundamentalGroup.exists_edgeLoops γ hγ
  let r : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → ℤ := fun σ =>
    if h : ∀ t : unitInterval, Hurewicz.simplexPath σ t ∈ range γ then
      Classical.choose (hcirc σ h) else 0
  have hr : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ range γ) → ℓ σ = δ ^ r σ := by
    intro σ hσ
    have h : ∀ t : unitInterval, Hurewicz.simplexPath σ t ∈ range γ := fun t => hσ _
    simp only [r, dif_pos h]
    exact Classical.choose_spec (hcirc σ h)
  have hμS : singularChainBoundary X 2 μ ∈ singularChainsIn X (range γ) 1 :=
    hμ ▸ zsmul_single_circleLoop_mem γ k
  -- the loop of the circle has multiplicity one in itself
  have hone : ∀ a b : Fin g ⊕ Fin g → ℤ,
      r (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) * symplecticSum a b =
        symplecticSum a b := fun a b => by
    obtain ⟨z, -, hpow, hz⟩ := exists_central_surfaceRelator ε a b hδ
    have hσ := hr (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) fun t =>
      (mem_singularChainsIn_iff _).1 (zsmul_single_circleLoop_mem γ 1) _ (by simp) t
    rw [hloop] at hσ
    have hzσ := congrArg z hσ
    change z δ = _ at hzσ
    rw [hpow, hz] at hzσ
    linarith
  have hkn : ∀ a b : Fin g ⊕ Fin g → ℤ,
      Finsupp.linearCombination ℤ r (singularChainBoundary X 2 μ) * symplecticSum a b =
        k * symplecticSum a b := fun a b => by
    rw [hμ, map_zsmul, Finsupp.linearCombination_single, one_smul, smul_eq_mul, mul_assoc, hone]
  refine ⟨fun v σ => Multiplicative.toAdd (valueHom ε (dualVector k v) (ℓ σ)), fun v =>
    ⟨edgeHom_mem_relativeCocycles ε hℓ hr hδ _, ?_, fun w' => ?_⟩⟩
  · obtain ⟨y, hy, hyv⟩ :=
      exists_loop_cycleClass_capChain ε hℓ hloop hr hδ hμS (dualVector k v)
    rw [hy, loopClass_eq_sum_valueHom ε y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hyv, hkn, symplecticSum_single_dualVector hk]
  · rw [linearCombination_cochainCup_edgeHom ε hℓ hr hδ hμS, hkn, symplecticSum_dualVector hk]

end Surface

end
