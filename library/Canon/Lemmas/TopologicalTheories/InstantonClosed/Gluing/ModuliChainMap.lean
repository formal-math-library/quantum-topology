/-
A continuation map is a chain map when the broken solutions are the ends of oriented one-manifolds.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BoundaryCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ChainMap

/-!
# Broken solutions as the ends of the moduli spaces of index one

The solutions of index one from a class `a` to a class `c` form an oriented one-manifold whose
ends are the broken solutions, a trajectory before a solution of index zero running outwards with
the product of the two signs and a trajectory after one with minus this product.  Then the signed
broken solutions balance and the continuation map commutes with the differentials.

## Main results

* `FarTopology.InstantonClosed.sum_eq_sum_of_isEndSystem`: two sums which are the two kinds of ends
  of an oriented one-manifold are equal.
* `FarTopology.InstantonClosed.continuationMap_comp_differential_of_moduli`.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- **Two kinds of ends balance.** If the points of two finite sets are the ends of an oriented
one-manifold, with the signs `f` and `-g`, the sums of `f` and of `g` are equal. -/
theorem sum_eq_sum_of_isEndSystem {X ι α β : Type*} [TopologicalSpace X] [T2Space X]
    {φ : ι → OpenPartialHomeomorph X ℝ} (hφ : IsOrientedAtlas φ) {S : Set α} {T : Set β}
    (hS : S.Finite) (hT : T.Finite) (f : α → ℤ) (g : β → ℤ) (G : S ⊕ T → ℝ → X)
    (h : IsEndSystem φ G (Sum.elim (fun p => f p.1) fun q => -g q.1)) :
    ∑ p ∈ hS.toFinset, f p = ∑ q ∈ hT.toFinset, g q := by
  classical
  have := hS.fintype
  have := hT.fintype
  have h0 := h.sum_eq_zero hφ
  rw [Fintype.sum_sum_type] at h0
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, ← sub_eq_add_neg] at h0
  rw [Finset.sum_subtype hS.toFinset (p := (· ∈ S)) (fun p => hS.mem_toFinset) f,
    Finset.sum_subtype hT.toFinset (p := (· ∈ T)) (fun q => hT.mem_toFinset) g]
  exact sub_eq_zero.1 h0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (d : OrientationData P π) (d' : OrientationData P' π')

/-- **A continuation map is a chain map** if the classes are finitely many, the counted sets are
finite with one sign on each element, and for all classes `a`, `c` the broken solutions from `a`
to `c` are the ends of an oriented one-manifold, a trajectory before a solution with the product
of the signs and a trajectory after one with minus the product. -/
theorem continuationMap_comp_differential_of_moduli [Finite (IrreducibleCriticalClass P π)]
    [Finite (IrreducibleCriticalClass P' π')]
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite)
    (hO' : ∀ a b, (trajectoryOrbits d' a b).Finite)
    (hA : ∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (s' : IrreducibleCriticalClass P' π' → IrreducibleCriticalClass P' π' → Set (ℝ → Form M) → ℤ)
    (t : IrreducibleCriticalClass P π → IrreducibleCriticalClass P' π' → (ℝ → Form M) → ℤ)
    (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
    (hs' : ∀ a b, ∀ O ∈ trajectoryOrbits d' a b,
      IsOrbitSign d' a b O (s' a b O) ∧ ∀ σ, IsOrbitSign d' a b O σ → σ = s' a b O)
    (ht : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      H.IsSolutionSign d d' a b A (t a b A) ∧
        ∀ σ, H.IsSolutionSign d d' a b A σ → σ = t a b A)
    (hmoduli : ∀ a c, ∃ (X : Type*) (_ : TopologicalSpace X) (_ : T2Space X) (ι : Type*)
      (φ : ι → OpenPartialHomeomorph X ℝ)
      (G : brokenBefore H d d' a c ⊕ brokenAfter H d d' a c → ℝ → X),
      IsOrientedAtlas φ ∧ IsEndSystem φ G
        (Sum.elim (fun p => s a p.1.1 p.1.2.1 * t p.1.1 c p.1.2.2)
          fun q => -(t a q.1.1 q.1.2.1 * s' q.1.1 c q.1.2.2))) :
    H.continuationMap d d' ∘ₗ differential d = differential d' ∘ₗ H.continuationMap d d' := by
  refine continuationMap_comp_differential H d d' hO hO' hA s s' t hs hs' ht fun a c => ?_
  obtain ⟨X, _, _, ι, φ, G, hφ, hG⟩ := hmoduli a c
  exact sum_eq_sum_of_isEndSystem hφ _ _ (fun p => s a p.1 p.2.1 * t p.1 c p.2.2)
    (fun q => t a q.1 q.2.1 * s' q.1 c q.2.2) G hG

end FarTopology.InstantonClosed

end
