import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Canon.Other.Proofs.Lemmas.Manifold.SignedTetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfComplex
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Oriented triangulations of a connected manifold

A homeomorphism from an oriented singular manifold onto a connected closed oriented three-manifold
triangulates it for one of its two orientations, however smooth it is: there is a tetrahedron, its
inner points have one of the two local classes, and the signed sum is a cycle.

## Main results

* `Canon.OrientedSingularManifold.nonempty_simplex_three_of_homeomorph`;
* `Canon.OrientedSingularManifold.isOrientedTriangulation_or_neg`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.OrientedSingularManifold

open ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V} {M : Type}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- An oriented singular manifold homeomorphic to a nonempty three-manifold has a tetrahedron. -/
theorem nonempty_simplex_three_of_homeomorph [Nonempty M] (h : Space T ≃ₜ M) :
    Nonempty (T.Simplex 3) := by
  by_contra he
  rw [not_nonempty_iff] at he
  have hsingle : ∀ s ∈ T.faces, s.card < 2 := fun s hs => by
    by_contra! hc
    obtain ⟨t, -⟩ := TruncatedGluing.exists_tetrahedron hs hc
    exact isEmptyElim t
  have hfin : Finite (Space T) := by
    refine Set.Finite.to_subtype ((finite_range fun v : V => (Pi.single v 1 : V → ℝ)).subset ?_)
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 (hsingle s hs))
      (T.toAbstractSimplicialComplex.isRelLowerSet_faces hs).1.card_pos)
    refine ⟨v, funext fun w => ?_⟩
    show (Pi.single v 1 : V → ℝ) w = x w
    have hz : ∀ u, u ≠ v → x u = 0 := fun u hu => hxs.2 u (by simpa using hu)
    rcases eq_or_ne w v with rfl | hw
    · rw [Pi.single_eq_same, ← hxs.1.2,
        Finset.sum_eq_single_of_mem w (Finset.mem_univ _) fun u _ hu => hz u hu]
    · rw [Pi.single_eq_of_ne hw, hz w hw]
  have : Finite M := Finite.of_equiv _ h.toEquiv
  obtain ⟨x⟩ := ‹Nonempty M›
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have ho : IsOpen ({c x} : Set (EuclideanSpace ℝ (Fin 3))) := by
    have := c.isOpen_image_of_subset_source (s := {x}) (isOpen_discrete _)
      (singleton_subset_iff.2 (mem_chart_source _ x))
    rwa [image_singleton] at this
  exact not_isOpen_singleton (c x) ho

variable [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M]

/-- A homeomorphism from an oriented singular manifold onto a connected closed oriented
three-manifold triangulates it for the orientation or for the opposite one. -/
theorem isOrientedTriangulation_or_neg (o : ManifoldOrientation (𝓡 3) M) (h : Space T ≃ₜ M) :
    T.IsOrientedTriangulation h o ∨ T.IsOrientedTriangulation h (-o) := by
  obtain ⟨t⟩ := nonempty_simplex_three_of_homeomorph (T := T) h
  let f : C(EuclideanSpace ℝ (Fin 3), M) :=
    ⟨fun z => h (t.toRealization (expPoint z)), (isOpenEmbedding_tetrahedron t).continuous⟩
  have hσ : f.comp shrunkSimplex = ContinuousMap.comp ⟨h, h.continuous⟩ (tetSimplex t) :=
    ContinuousMap.ext fun u ↦ congrArg h (by
      show t.toRealization (expPoint (shrunkSimplex u)) = _
      rw [expPoint_shrunkSimplex]
      rfl)
  set τ := (⟨h, h.continuous⟩ : C(Space T, M)).comp
    (OrderedSimplicialComplex.Simplex.toRealization t)
  set p := τ SimplexSphere.barycentre with hp
  have hx : f 0 = p := by
    rw [← shrunkSimplex_barycentre]
    refine (congrArg (fun g : SingularSimplex M 3 ↦ g SimplexSphere.barycentre) hσ).trans ?_
    exact congrArg (fun u => h (t.toRealization u)) shrinkPoint_barycentre
  have hτ : Injective τ := fun u v e ↦ Subtype.ext (funext fun k ↦ by
    have e' := congrArg (fun x : Space T ↦ x.1 (t.1 k)) (h.injective e)
    simp only [OrderedSimplicialComplex.Simplex.toRealization_apply] at e'
    exact e')
  have hshrink : IsNullAway {p} (SingularSimplex.toChain τ -
      SingularSimplex.toChain (ContinuousMap.comp ⟨h, h.continuous⟩ (tetSimplex t))) := by
    have := isNullAway_shrinkPoint.pushChain τ (B := {p}) fun u hu e ↦ hu (hτ e)
    simp only [map_sub, pushChain_toChain, ContinuousMap.comp_id] at this
    exact this
  -- an inner point of a tetrahedron has one of the two classes
  have hone : ∀ ε : ℤˣ, HasLocalOrientationClass (n := 3) o p
        ((ε : ℤ) • SingularSimplex.toChain τ) ∨
      HasLocalOrientationClass (n := 3) (-o) p ((ε : ℤ) • SingularSimplex.toChain τ) := by
    have hcl : HasLocalOrientationClass (n := 3) o p (SingularSimplex.toChain τ) ∨
        HasLocalOrientationClass (n := 3) (-o) p (SingularSimplex.toChain τ) := by
      rcases isTopologicallyOrientationPreserving_or_neg o (isOpenEmbedding_tetrahedron (h := h) t)
        with hd | hd
      · left
        have hc := hasLocalOrientationClass_shrunkSimplex.pushChain_of_injective (f := f)
          (isOpenEmbedding_tetrahedron t).injective hd
        rw [pushChain_toChain, hσ, hx] at hc
        exact hc.congr hshrink
      · right
        have hd' := hd.neg_orientations
        rw [neg_neg] at hd'
        have hc := hasLocalOrientationClass_shrunkSimplex.pushChain_of_injective (f := f)
          (isOpenEmbedding_tetrahedron t).injective hd'
        rw [pushChain_toChain, hσ, hx] at hc
        exact hc.congr hshrink
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using hcl
    · rcases hcl with hc | hc
      · exact Or.inr (by simpa using hc.neg)
      · exact Or.inl (by simpa using hc.neg)
  have hcyc : IsSingularCycle (∑ r : T.Simplex 3, (T.sign r : ℤ) • SingularSimplex.toChain
      (ContinuousMap.comp ⟨h, h.continuous⟩ r.toRealization)) :=
    isSingularCycle_succ.2 (T.singularBoundary_signedSum _
      (fun r ↦ ContinuousMap.comp ⟨h, h.continuous⟩ r.toRealization) fun r i ↦
        ContinuousMap.ext fun s ↦ congrArg h (Subtype.ext
          (congrArg (fun q : stdSimplex ℝ _ ↦ ⇑q)
            (stdSimplex.map_comp_apply (S := ℝ) i.succAbove r.1 s))))
  have hsum : ∀ {o' : ManifoldOrientation (𝓡 3) M},
      HasLocalOrientationClass (n := 3) o' p ((T.sign t : ℤ) • SingularSimplex.toChain τ) →
        T.IsOrientedTriangulation h o' := fun hc ↦
    isFundamentalCycle_of_hasLocalOrientationClass (m := 2) hcyc (x₀ := p) (hc.congr
      (isNullAway_sum_sub_single (f := fun r ↦ (T.sign r : ℤ))
        (τ := fun r : T.Simplex 3 ↦ ContinuousMap.comp ⟨h, h.continuous⟩ r.toRealization) (i := t)
        fun r hr ⟨s, hs⟩ ↦ OrderedSimplicialComplex.Simplex.toRealization_ne hr
          (fun k ↦ by rw [SimplexSphere.barycentre_apply]; positivity) s (h.injective hs)))
  exact (hone (T.sign t)).imp hsum hsum

end Canon.OrientedSingularManifold

end
