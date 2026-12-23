import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantModB

/-!
# Chains of the indices of a field on a manifold

A chain of points of a three-manifold is a chain of indices of a field when the field has finitely
many zeros and the chain lies on them, its coefficient at each being the index of the field read
in space through every local diffeomorphism at that point. Diffeomorphisms carry such chains.

## Main definitions

* `Canon.HasFieldIndices`

## Main results

* `Canon.HasFieldIndices.map`
* `Canon.hasFieldIndices_zero`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace FieldDegree

/-- The index only depends on the field next to the point. -/
theorem fieldIndex_congr {g g' : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
    {p : (EuclideanSpace ℝ (Fin 3))} (h : g =ᶠ[𝓝 p] g') :
    fieldIndex g p = fieldIndex g' p := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2
      (tetrahedronAt p r)) =
      fieldDegree g' (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p r)) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < δ / 6 by positivity)] with r hr
    rw [fieldDegree, fieldDegree, fieldPush_congr (fun x hx => hball hx)
      (chainsWithin_mono (Metric.closedBall_subset_closedBall (by linarith [hr.2]))
        (singularBoundary_mem_chainsWithin (tetrahedronAt_mem p hr.1.le)))]
  have hiff : ∀ k, (∀ᶠ r in 𝓝[>] (0 : ℝ),
      fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p r)) = k) ↔
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        fieldDegree g' (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p r)) = k :=
            fun k =>
    eventually_congr (hev.mono fun r hr => by rw [hr])
  have he : (fun k => ∀ᶠ r in 𝓝[>] (0 : ℝ),
      fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p r)) = k) = fun
          k =>
        ∀ᶠ r in 𝓝[>] (0 : ℝ), fieldDegree g' (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2
            (tetrahedronAt p r)) = k :=
    funext fun k => propext (hiff k)
  have key : ∀ {F G : ℤ → Prop}, F = G → ∀ [Decidable (∃ k, F k)] [Decidable (∃ k, G k)],
      (if h : ∃ k, F k then h.choose else 0) = if h : ∃ k, G k then h.choose else 0 := by
    intro F G h i j; subst h; congr
  classical exact key he

end FieldDegree

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {X : ∀ x : M, TangentSpace (𝓡 3) x}

/-- A chain of indices of a field with finitely many zeros: at each zero the coefficient is the
index of the field read through any local diffeomorphism. -/
def HasFieldIndices (X : ∀ x : M, TangentSpace (𝓡 3) x) (d : singularChains M 0) : Prop :=
  ∃ (P : Finset M) (n : M → ℤ), (∀ x, X x = 0 ↔ x ∈ P) ∧
    d = ∑ p ∈ P, n p • Hurewicz.pointChain p ∧
    ∀ p ∈ P, ∀ (f : (EuclideanSpace ℝ (Fin 3)) → M) (x : (EuclideanSpace ℝ (Fin 3))),
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x → f x = p →
      fieldIndex (pullVector f X) x = n p

omit [IsManifold (𝓡 3) ∞ M] in
/-- A field without zeros has no indices. -/
theorem hasFieldIndices_zero (h : ∀ x, X x ≠ 0) : HasFieldIndices X 0 :=
  ⟨∅, 0, fun x => iff_of_false (h x) (Finset.notMem_empty x), rfl, by simp⟩

/-- Diffeomorphisms carry the chains of indices. -/
theorem HasFieldIndices.map {d : singularChains M 0} (h : HasFieldIndices X d)
    (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    HasFieldIndices (pushforwardField φ X) (pushChain ⟨φ, φ.continuous⟩ 0 d) := by
  classical
  obtain ⟨P, n, hP, rfl, hn⟩ := h
  refine ⟨P.image φ, fun q => n (φ.symm q), fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_,
    fun q hq f x hf hfx => ?_⟩
  · refine Finset.mem_image.2 ⟨φ.symm x, (hP _).1 ?_, φ.apply_symm_apply x⟩
    by_contra hne
    exact mfderiv_diffeomorph_ne_zero φ _ hne hx
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    refine (pushforwardField_apply φ X p).trans ?_
    rw [(hP p).2 hp]
    exact map_zero _
  · beta_reduce
    have hinj : InjOn (⇑φ) ↑P := φ.injective.injOn
    rw [map_sum, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_zsmul, φ.symm_apply_apply]
    exact congrArg (n p • ·) (pushChain_toChain (X := M) ⟨φ, φ.continuous⟩
      (ContinuousMap.const _ p))
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨Φ, hxΦ, he⟩ := hf
    have hf' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ.symm ∘ f) x :=
      IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := M) ⟨Φ, hxΦ, he⟩ (φ.symm.isLocalDiffeomorph _)
    beta_reduce
    rw [φ.symm_apply_apply, ← hn p hp (φ.symm ∘ f) x hf'
      (by rw [Function.comp_apply, hfx, φ.symm_apply_apply])]
    refine fieldIndex_congr (eventually_of_mem (Φ.open_source.mem_nhds hxΦ) fun y hy => ?_)
    have e : φ ∘ (φ.symm ∘ f) = f := funext fun z => φ.apply_symm_apply (f z)
    conv_lhs => rw [← e]
    exact pullVector_pushforwardField φ X (IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := M)
      ⟨Φ, hy, he⟩ (φ.symm.isLocalDiffeomorph _))

end Canon

end
