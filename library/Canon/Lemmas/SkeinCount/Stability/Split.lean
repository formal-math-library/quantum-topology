/-
The linking number split along an open set.
-/
import Canon.Lemmas.SkeinCount.Stability.Transfer

/-!
# Splitting the linking number

The interior hits of a transverse curve on the chain are finitely many, so its linking number is
the count off an open set `O` and the count inside `O`.

## Main results

* `SkeinsOnBranes.NodalMap.chainNumber_eq_chainHits_add_mem`: the split.
-/

open scoped Manifold Topology ContDiff
open Set Function Manifold Module AlgebraicTopology

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace NodalMap

variable (u : NodalMap E X) (B : BraneFamily σ IM M) {s : ℝ}

/-- A transverse curve, holomorphic along its boundary for a compatible tame `J`, has finitely
many interior hits. -/
theorem IsTransverse.finite_hits [T2Space X]
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hdim : finrank ℝ E = 6) (htr : u.IsTransverse B s)
    (hhol : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _))
    (hJt : (σ s).IsTamed J) (hJc : B.IsCompatible s J) :
    {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧
      u.toFun x.1 = B.chainMap s x.2}.Finite :=
  (finite_interior_hits u B (Z := ∅) (R := univ) (O := ∅) hdim htr hhol hJt hJc
    (fun _ hp => hp.elim) isCompact_univ isOpen_empty).2.subset
    fun _ hx => ⟨hx.1, trivial, hx.2, notMem_empty _⟩

/-- The linking number is the count off `O` and the count in `O`. -/
theorem chainNumber_eq_chainHits_add_mem (O : Set X)
    (hfin : {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧
      u.toFun x.1 = B.chainMap s x.2}.Finite) :
    u.chainNumber B s = chainHits u B u.toFun s univ O +
      ∑ᶠ x ∈ {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧ u.toFun x.1 ∈ O},
        B.chainWeight x.2 * intersectionSign u.orientation B.chainOrientation B.ambientOrientation
          u.toFun (B.chainMap s) x.1 x.2 := by
  rw [chainNumber_eq_chainHits]
  set f : u.carrier × B.Chain → ℤ := fun x => B.chainWeight x.2 *
    intersectionSign u.orientation B.chainOrientation B.ambientOrientation u.toFun (B.chainMap s)
      x.1 x.2 with hf
  have hsupp : ∀ S : Set (u.carrier × B.Chain), (∀ x ∈ S, x.1 ∈ (𝓡∂ 2).interior u.carrier) →
      (S ∩ support f).Finite := fun S hS => hfin.subset fun x hx =>
    ⟨hS x hx.1, (intersectionSign_ne_zero_iff.1 (right_ne_zero_of_mul hx.2)).1⟩
  unfold chainHits
  rw [← finsum_mem_union' (Set.disjoint_left.2 fun x hx hx' => hx.2.2 hx'.2)
    (hsupp _ fun x hx => hx.1) (hsupp _ fun x hx => hx.1)]
  refine congrArg (fun S => ∑ᶠ x ∈ S, f x) (Set.ext fun x => ?_)
  exact ⟨fun h => (em (u.toFun x.1 ∈ O)).symm.imp (fun hO => ⟨h.1, trivial, hO⟩) fun hO =>
    ⟨h.1, hO⟩,
    fun h => h.elim (fun h => ⟨h.1, trivial, notMem_empty _⟩) fun h =>
    ⟨h.1, trivial, notMem_empty _⟩⟩

end NodalMap

end SkeinsOnBranes
