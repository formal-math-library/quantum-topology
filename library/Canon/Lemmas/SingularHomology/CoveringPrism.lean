import Canon.Lemmas.SingularHomology.AffineRelativeHomotopy
import Mathlib.Topology.Homotopy.Lifting

/-!
# The relative class of a triangle lifted along a homotopy

Let `p : Y → X` be a covering map, `B` a subset of `X` and `Q` a convex set.  A homotopy
`Γ : [0, 1] × Q → X` lifts to `Y` once a lift `e₀ : Q → Y` of its start is given.  The end of
the lifted homotopy is a given lift `e₁ : Q → Y` of the end of `Γ` as soon as the two agree at
one point `q₀`, which holds when a lift of the path `t ↦ Γ (t, q₀)` joins `e₀ q₀` to `e₁ q₀`
(`IsCoveringMap.exists_homotopy_lifts`).

If moreover the homotopy keeps the three edges of an affine triangle `a b c` of `Q` inside
`B`, then the triangles `e₀ ∘ (a b c)` and `e₁ ∘ (a b c)` have the same class in the homology
of `Y` modulo the preimage of `B`
(`AlgebraicTopology.relativeHomology.ofTriangle_eq_of_liftHomotopy`).
-/

open unitInterval

universe u u' v w

variable {Y : Type u} {X : Type u'} [TopologicalSpace Y] [TopologicalSpace X] {p : Y → X}

/-- **Lifting a homotopy between two given lifts.**  Let `p : Y → X` be a covering map, `A` a
preconnected space, `Γ : [0, 1] × A → X` a homotopy and `e₀`, `e₁` lifts of its start and of
its end.  If a path over `t ↦ Γ (t, a₀)` joins `e₀ a₀` to `e₁ a₀` for one point `a₀`, then `Γ`
lifts to a homotopy from `e₀` to `e₁`. -/
theorem IsCoveringMap.exists_homotopy_lifts (cov : IsCoveringMap p) {A : Type*}
    [TopologicalSpace A] [PreconnectedSpace A] (Γ : C(I × A, X)) (e₀ e₁ : C(A, Y))
    (h₀ : ∀ x, p (e₀ x) = Γ (0, x)) (h₁ : ∀ x, p (e₁ x) = Γ (1, x)) (a₀ : A) (ℓ : C(I, Y))
    (hℓ : ∀ t, p (ℓ t) = Γ (t, a₀)) (hℓ₀ : ℓ 0 = e₀ a₀) (hℓ₁ : ℓ 1 = e₁ a₀) :
    ∃ H : e₀.Homotopy e₁, ∀ z, p (H z) = Γ z := by
  let H : C(I × A, Y) := cov.liftHomotopy Γ e₀ fun x => (h₀ x).symm
  have hH : ∀ z, p (H z) = Γ z := fun z => congrFun (cov.liftHomotopy_lifts Γ e₀ _) z
  have hH0 : ∀ x, H (0, x) = e₀ x := fun x => cov.liftHomotopy_zero Γ e₀ _ x
  have hpath : (fun t : I => H (t, a₀)) = ℓ := by
    refine cov.eq_of_comp_eq (H.continuous.comp (Continuous.prodMk_left a₀)) ℓ.continuous
      (funext fun t => ?_) 0 ((hH0 a₀).trans hℓ₀.symm)
    exact (hH (t, a₀)).trans (hℓ t).symm
  have hend : (fun x : A => H (1, x)) = e₁ := by
    refine cov.eq_of_comp_eq (H.continuous.comp (Continuous.prodMk_right 1)) e₁.continuous
      (funext fun x => ?_) a₀ ((congrFun hpath 1).trans hℓ₁)
    exact (hH (1, x)).trans (h₁ x).symm
  exact ⟨{ toContinuousMap := H
           map_zero_left := hH0
           map_one_left := fun x => congrFun hend x }, hH⟩

namespace AlgebraicTopology

variable {V : Type w} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] {Q : Set V}

/-- **The class of a triangle lifted along a homotopy.**  Let `p : Y → X` be a covering map
and `Γ : [0, 1] × Q → X` a homotopy of maps from a convex set `Q`, with lifts `e₀` and `e₁` of
its start and of its end.  Let the homotopy keep the three edges of the affine triangle `a b c`
of `Q` inside a set `B`, and let a path over `t ↦ Γ (t, q₀)` join `e₀ q₀` to `e₁ q₀` for one
point `q₀` of `Q`.  Then the triangles `e₀ ∘ (a b c)` and `e₁ ∘ (a b c)` have the same class in
the homology of `Y` modulo the preimage of `B`. -/
theorem relativeHomology.ofTriangle_eq_of_liftHomotopy (cov : IsCoveringMap p) (R : Type v)
    [CommRing R] (hQ : Convex ℝ Q) (B : Set X) (Γ : C(I × Q, X)) (e₀ e₁ : C(Q, Y))
    (h₀ : ∀ x, p (e₀ x) = Γ (0, x)) (h₁ : ∀ x, p (e₁ x) = Γ (1, x)) {a b c : Q}
    (hab : ∀ (t : I) (x : Q), (x : V) ∈ segment ℝ (a : V) (b : V) → Γ (t, x) ∈ B)
    (hbc : ∀ (t : I) (x : Q), (x : V) ∈ segment ℝ (b : V) (c : V) → Γ (t, x) ∈ B)
    (hac : ∀ (t : I) (x : Q), (x : V) ∈ segment ℝ (a : V) (c : V) → Γ (t, x) ∈ B)
    (q₀ : Q) (ℓ : C(I, Y)) (hℓ : ∀ t, p (ℓ t) = Γ (t, q₀)) (hℓ₀ : ℓ 0 = e₀ q₀)
    (hℓ₁ : ℓ 1 = e₁ q₀) :
    relativeHomology.ofTriangle R hQ Set.univ (p ⁻¹' B) (Set.subset_univ _) e₀ a b c =
      relativeHomology.ofTriangle R hQ Set.univ (p ⁻¹' B) (Set.subset_univ _) e₁ a b c := by
  have hQc : PreconnectedSpace Q := Subtype.preconnectedSpace hQ.isPreconnected
  obtain ⟨H, hH⟩ := cov.exists_homotopy_lifts Γ e₀ e₁ h₀ h₁ q₀ ℓ hℓ hℓ₀ hℓ₁
  have key : ∀ {x y : Q},
      (∀ (t : I) (z : Q), (z : V) ∈ segment ℝ (x : V) (y : V) → Γ (t, z) ∈ B) →
      ∀ (t : I) (z : Q), (z : V) ∈ segment ℝ (x : V) (y : V) → H (t, z) ∈ p ⁻¹' B :=
    fun hxy t z hz => by
      show p (H (t, z)) ∈ B
      rw [hH]
      exact hxy t z hz
  exact relativeHomology.ofTriangle_eq_of_homotopy hQ R (Set.subset_univ _) H
    (fun _ => trivial) (key hab) (key hbc) (key hac)

end AlgebraicTopology
