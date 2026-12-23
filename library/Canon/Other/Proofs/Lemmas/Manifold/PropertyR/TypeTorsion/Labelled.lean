import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.Gaps
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.NoAllTypes
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Basic

/-!
# The labelled graph of a surgery sphere does not represent all types

Let the vertices of a labelled graph stand for the marks of a surgery sphere, with their signs up
to a common one, its labels for the points of the knot on a collared sphere, in circle order, so
that the corner `(v, i)` is the strip over the `i`th gap at the mark of `v`, and its regions for
faces of the trace that meet only in that sphere. Then some type is constant on none of the
regions whose corners are joined in their faces off the sphere.

## Main results

* `Canon.PropertyR.SurgerySphere.exists_type_not_constant`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff Real

namespace Canon.PropertyR.SurgerySphere

variable {K : Knot} (S : SurgerySphere K) {V : Type*} {m : ℕ} [NeZero m]
  {Γ : LabelledGraph V m} {G : Type*} [Finite G]
  {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → SphereThree}

/-- **The graph does not represent all types.** If regions of the labelled graph are faces of
the trace with at least two corners, those of some of them joined in them off the sphere, then
some type takes two values at the corners of each of these. -/
theorem exists_type_not_constant (hc : IsOpenEmbedding c) (region : GraphDart V m → G) (X : Set G)
    (mark : V ≃ S.marks)
    (hsign : ∀ v w, Γ.sign v = Γ.sign w ↔
      S.markSign (mark v : Circle) = S.markSign (mark w : Circle))
    (a b : ZMod m → ℝ) (hab : ∀ i, a i < b i) (hlen : ∀ i, b i ≤ a i + 2 * π)
    (hdisj : Pairwise fun i k =>
      Disjoint (Circle.exp '' Ioo (a i) (b i)) (Circle.exp '' Ioo (a k) (b k)))
    (hin : ∀ i, ∀ s ∈ Ioo (a i) (b i), ∀ w : ℂ, ‖w‖ < 1 →
      S.tube (Circle.exp s, w) ∉ range fun u => c (u, 0))
    (hgaps : ∀ u, S.tube (u, 0) ∉ range (fun u => c (u, 0)) →
      ∃ i, u ∈ Circle.exp '' Ioo (a i) (b i))
    (Face : G → Set SphereThree) (hsub : ∀ x, Face x ⊆ S.planar)
    (hclosed : ∀ x, IsClosed (Face x ∪ coreCircle S.tube)) (hcover : S.planar ⊆ ⋃ x, Face x)
    (hmeet : Pairwise fun x y => Face x ∩ Face y ⊆ range fun u => c (u, 0))
    (hstrip : ∀ v i, ∀ s ∈ Ioo (a i) (b i), ∀ r ∈ Ioo (0 : ℝ) 1,
      S.tube (Circle.exp s, (r : ℂ) * (mark v : Circle)) ∈ Face (region (v, i)))
    (hjoin : ∀ x ∈ X, ∃ A, IsPreconnected A ∧
      A ⊆ Face x \ (range fun u => c (u, 0)) ∧ ∀ v i, region (v, i) = x →
        ∃ s ∈ Ioo (a i) (b i), ∃ r ∈ Ioo (0 : ℝ) 1,
          S.tube (Circle.exp s, (r : ℂ) * (mark v : Circle)) ∈ A)
    (htwo : ∀ x ∈ X, ∃ d d', d ≠ d' ∧ region d = x ∧ region d' = x) :
    ∃ τ : ZMod m → Bool, ∀ x ∈ X, ∃ d d', region d = x ∧ region d' = x ∧
      Γ.value τ d ≠ Γ.value τ d' := by
  classical
  rcases isEmpty_or_nonempty G with hG | hG
  · exact ⟨fun _ => true, fun x => isEmptyElim x⟩
  let corner : Circle → ZMod m → G := fun u i =>
    if h : u ∈ S.marks then region (mark.symm ⟨u, h⟩, i) else Classical.arbitrary G
  have hcorner : ∀ v i, corner (mark v : Circle) i = region (v, i) := fun v i => by
    simp [corner]
  have key := S.not_forall_uniform_face hc a b Face corner hab hlen hdisj hin hgaps hsub hclosed
    hcover hmeet (fun u hu i s hs r hr => by
      obtain ⟨v, hv⟩ := mark.surjective ⟨u, hu⟩
      obtain rfl : (mark v : Circle) = u := congrArg Subtype.val hv
      exact hcorner v i ▸ hstrip v i s hs r hr)
    X (fun x hx => by
      obtain ⟨A, hA, hAF, hA'⟩ := hjoin x hx
      refine ⟨A, hA, hAF, fun u hu i hi => ?_⟩
      obtain ⟨v, hv⟩ := mark.surjective ⟨u, hu⟩
      obtain rfl : (mark v : Circle) = u := congrArg Subtype.val hv
      exact hA' v i (hcorner v i ▸ hi))
    fun x hx => by
      obtain ⟨⟨v, i⟩, ⟨v', i'⟩, hne, h, h'⟩ := htwo x hx
      refine Finset.one_lt_card.2 ⟨((mark v : Circle), i), ?_, ((mark v' : Circle), i'), ?_, ?_⟩
      · simp [hcorner, h]
      · simp [hcorner, h']
      · exact fun e => hne (Prod.ext (mark.injective (Subtype.ext (congrArg Prod.fst e)))
          (congrArg Prod.snd e :))
  simp only [not_forall, not_exists, not_and] at key
  obtain ⟨τ, hτ⟩ := key
  refine ⟨fun i => decide (τ i = 1), fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu, u', hu', i, i', hi, hi', hne⟩ := hτ x hx
  refine hne ?_
  obtain ⟨v, hv⟩ := mark.surjective ⟨u, hu⟩
  obtain rfl : (mark v : Circle) = u := congrArg Subtype.val hv
  obtain ⟨w, hw⟩ := mark.surjective ⟨u', hu'⟩
  obtain rfl : (mark w : Circle) = u' := congrArg Subtype.val hw
  have hval := hcon (v, i) (w, i') (hcorner v i ▸ hi) (hcorner w i' ▸ hi')
  have hs := hsign v w
  simp only [LabelledGraph.value] at hval
  rcases Int.units_eq_one_or (S.markSign (mark v : Circle)) with e | e <;>
    rcases Int.units_eq_one_or (S.markSign (mark w : Circle)) with e' | e' <;>
    rcases Int.units_eq_one_or (τ i) with f | f <;>
    rcases Int.units_eq_one_or (τ i') with f' | f' <;>
    cases hv' : Γ.sign v <;> cases hw' : Γ.sign w <;>
    simp [e, e', f, f', hv', hw'] at hs hval ⊢

end Canon.PropertyR.SurgerySphere
