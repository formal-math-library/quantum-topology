import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.TubeSystem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero

/-!
# Surgery on framed links is surgery along tubes

Tubes parametrised by the open solid torus, read on the universal cover, turn surgery on a framed
link in a closed oriented three-manifold into a surgery exchange.

## Main results

* `Canon.IsFramedSurgery.isSurgeryEquivalent`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open Link (tubeCover surjective_tubeCover)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Disjoint embedded solid tori read on the universal cover form a system of tubes. -/
theorem isTubeSystem_comp_tubeCover {τ : Fin n → Circle × ℂ → M}
    (hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i))
    (hi : ∀ i, Injective (τ i)) (hd : ∀ i j p q, τ i p = τ j q → i = j) :
    IsTubeSystem fun i => τ i ∘ tubeCover where
  isLocalDiffeomorph i p := (CircleSurgery.isLocalDiffeomorph_tubeCover p).comp _ _ (hl i _)
  periodic i t z := congrArg (τ i) (Prod.ext (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) rfl)
  eq_imp i j p q e := by
    obtain rfl := hd i j _ _ e
    exact ⟨rfl, Link.exists_int_of_tubeCover_eq (hi i e)⟩

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The cores of tubes read on the universal cover. -/
theorem tubeCores_comp_tubeCover (τ : Fin n → Circle × ℂ → M) :
    tubeCores (fun i => τ i ∘ tubeCover) = ⋃ i, coreCircle (τ i) := by
  refine iUnion_congr fun i => ?_
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * t), rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, congrArg (τ i) (Link.tubeCover_arg z 0)⟩

/-- A framed surgery gluing, read on the universal covers, is an exchange along tubes. -/
theorem IsFramedSurgeryGluing.isSurgeryExchange {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space M]
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
    {τ : Fin n → Circle × ℂ → M} {σ : Fin n → Circle × ℂ → N} {ψ : M → N}
    (g : IsFramedSurgeryGluing o o' τ σ ψ) :
    IsSurgeryExchange o o' (fun i => τ i ∘ tubeCover) (fun i => σ i ∘ tubeCover) ψ := by
  have hdis : ∀ i j p q, τ i p = τ j q → i = j := fun i j p q hpq => by
    by_contra hij
    exact disjoint_left.1 (g.link.disjoint hij) (mem_range_self p) (hpq ▸ mem_range_self q)
  have hoff : ∀ i {q : Circle × ℂ}, q.2 ≠ 0 → τ i q ∈ (⋃ j, coreCircle (τ j))ᶜ :=
      fun i q hq hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact g.notMem_core i j hq hj
  have hdis' : ∀ i j p q, σ i p = σ j q → i = j := by
    intro i j p q hpq
    by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0
    · have hp' : p = (p.1, 0) := Prod.ext rfl hp
      have hq' : q = (q.1, 0) := Prod.ext rfl hq
      rw [hp', hq'] at hpq
      exact (g.newTube_eq_core hpq).1
    · rw [g.newTube_eq j hq] at hpq
      exact absurd ⟨p.1, by rw [← hp]; exact hpq⟩
        (g.map_notMem_core (hoff j (exchangeCircles_snd_ne_zero hq)) i)
    · rw [g.newTube_eq i hp] at hpq
      exact absurd ⟨q.1, by rw [← hq]; exact hpq.symm⟩
        (g.map_notMem_core (hoff i (exchangeCircles_snd_ne_zero hp)) j)
    · rw [g.newTube_eq i hp, g.newTube_eq j hq] at hpq
      exact hdis i j _ _ (g.injOn (hoff i (exchangeCircles_snd_ne_zero hp))
        (hoff j (exchangeCircles_snd_ne_zero hq)) hpq)
  refine
    { source_tubes := isTubeSystem_comp_tubeCover (fun i => (g.link.tube _).isLocalDiffeomorph)
        (fun i => (g.link.tube _).isOpenEmbedding.injective)
        fun i j p q h => hdis _ _ p q h
      target_tubes := isTubeSystem_comp_tubeCover (fun i => g.newTube_isLocalDiffeomorph _)
        (fun i => (g.newTube_isOpenEmbedding _).injective)
        fun i j p q h => hdis' _ _ p q h
      isLocalDiffeomorphAt := ?_
      injOn := ?_
      image_compl := ?_
      preservesOrientation := ?_
      exchange := fun i t u r hr => ?_ }
  · rw [tubeCores_comp_tubeCover]
    exact fun x hx => g.isLocalDiffeomorphAt hx
  · rw [tubeCores_comp_tubeCover]
    exact g.injOn
  · rw [tubeCores_comp_tubeCover, tubeCores_comp_tubeCover]
    exact g.image_compl
  · rw [tubeCores_comp_tubeCover]
    exact fun x hx => g.preservesOrientationAt hx
  · have hz : (r : ℂ) * unitPoint t ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
    change σ i _ = ψ (τ i (Circle.exp (2 * Real.pi * u), (r : ℂ) * unitPoint t))
    rw [g.gluing i _ _ hz]
    refine congrArg _ (Prod.ext ?_ ?_)
    · change Circle.exp (2 * Real.pi * t) = Circle.exp ((r : ℂ) * unitPoint t).arg
      rw [Complex.arg_real_mul _ hr, unitPoint, Circle.exp_arg]
    · change (r : ℂ) * unitPoint u =
        (‖(r : ℂ) * unitPoint t‖ : ℂ) * (Circle.exp (2 * Real.pi * u) : ℂ)
      rw [norm_mul, Complex.norm_real, unitPoint, unitPoint, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_pos hr]

/-- Surgery on a framed link between closed oriented manifolds is a surgery along tubes. -/
theorem IsFramedSurgery.isSurgeryEquivalent {M N : ClosedOrientedManifold 3} {ι : Type*}
    {τ : ι → Circle × ℂ → M.carrier} (h : IsFramedSurgery M.orientation N.orientation τ) :
    IsSurgeryEquivalent M N := by
  obtain ⟨σ, ψ, g⟩ := h
  have := g.link.finite
  exact ⟨Nat.card ι, _, _, ψ, (g.reindex (Finite.equivFin ι).symm).isSurgeryExchange⟩

end Canon
