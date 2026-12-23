/-
The intersection number with a map that is made of two pieces.
-/
import Canon.Lemmas.Manifold.TubeIntersection.Count
import Canon.Lemmas.Surface.CircleIntersection

/-!
# Intersection numbers with a map made of two pieces

Let `f : A → N` and `k, g₁, g₂ : B → N` be maps of oriented manifolds.  If `k` agrees on two
disjoint open sets with `g₁` and `g₂` after orientation preserving changes of variable, and these
sets contain all points in which `f` meets the three maps, then the intersection number of `f` and
`k` is the sum of those of `f` with `g₁` and with `g₂`.

## Main result

* `ComparisonTheorems.Walker.Sweep.intersectionNumber_eq_add_of_pieces`
-/

open scoped Manifold ContDiff Topology
open Module Function Set Manifold

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oN : Manifold.Orientation IN N} {f : A → N} {k g g₁ g₂ : B → N}

/-- The sign of a pair does not change if the second map is replaced, near the point, by another one
after an orientation preserving change of variable. -/
theorem intersectionSign_eq_of_eventuallyEq_comp (φ : B ≃ₘ⟮IB, IB⟯ B) (hφ : oB.Preserves oB φ)
    {a : A} {b : B} (h : k =ᶠ[𝓝 b] g ∘ φ) :
    intersectionSign oA oB oN f k a b = intersectionSign oA oB oN f g a (φ b) := by
  have e : intersectionSign oB oA oN k f b a = intersectionSign oB oA oN g f (φ b) a :=
    (intersectionSign_congr_of_eventuallyEq h).trans
      (intersectionSign_comp_left oB oB oA oN g f φ b a (hφ b)
        (mfderiv_comp_equiv φ.toEquiv (φ.mdifferentiable (by simp))
          (φ.symm.mdifferentiable (by simp)) g b))
  rw [intersectionSign_swap oB oA oN, intersectionSign_swap oB oA oN, e]

/-- One of the two pieces. -/
theorem finsum_intersectionSign_piece (φ : B ≃ₘ⟮IB, IB⟯ B) (hφ : oB.Preserves oB φ) {U : Set B}
    (hU : IsOpen U) (he : EqOn k (g ∘ φ) U) (hg : ∀ a b, f a = g b → φ.symm b ∈ U) :
    ∑ᶠ p ∈ {p : A × B | f p.1 = k p.2 ∧ p.2 ∈ U}, intersectionSign oA oB oN f k p.1 p.2 =
      intersectionNumber oA oB oN f g := by
  rw [intersectionNumber_eq_finsum_mem]
  refine finsum_mem_eq_of_bijOn (fun p => (p.1, φ p.2)) ⟨?_, ?_, ?_⟩ ?_
  · rintro ⟨a, b⟩ ⟨h, hb⟩
    exact h.trans (he hb)
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    exact Prod.ext (Prod.mk.inj h).1 (φ.injective (Prod.mk.inj h).2)
  · rintro ⟨a, b⟩ h
    have hb := hg a b h
    refine ⟨(a, φ.symm b), ⟨?_, hb⟩, ?_⟩
    · rw [he hb]
      simpa using h
    · simp
  · rintro ⟨a, b⟩ ⟨-, hb⟩
    exact intersectionSign_eq_of_eventuallyEq_comp φ hφ (he.eventuallyEq_of_mem (hU.mem_nhds hb))

/-- **The intersection number with a map made of two pieces** is the sum of two intersection
numbers. -/
theorem intersectionNumber_eq_add_of_pieces (φ₁ φ₂ : B ≃ₘ⟮IB, IB⟯ B) (hφ₁ : oB.Preserves oB φ₁)
    (hφ₂ : oB.Preserves oB φ₂) {U₁ U₂ : Set B} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hU : Disjoint U₁ U₂) (h₁ : EqOn k (g₁ ∘ φ₁) U₁) (h₂ : EqOn k (g₂ ∘ φ₂) U₂)
    (hk : ∀ a b, f a = k b → b ∈ U₁ ∪ U₂) (hg₁ : ∀ a b, f a = g₁ b → φ₁.symm b ∈ U₁)
    (hg₂ : ∀ a b, f a = g₂ b → φ₂.symm b ∈ U₂) (hfin₁ : {p : A × B | f p.1 = g₁ p.2}.Finite)
    (hfin₂ : {p : A × B | f p.1 = g₂ p.2}.Finite) :
    intersectionNumber oA oB oN f k =
      intersectionNumber oA oB oN f g₁ + intersectionNumber oA oB oN f g₂ := by
  have fin : ∀ {g : B → N} (φ : B ≃ₘ⟮IB, IB⟯ B) {U : Set B}, EqOn k (g ∘ φ) U →
      {p : A × B | f p.1 = g p.2}.Finite → {p : A × B | f p.1 = k p.2 ∧ p.2 ∈ U}.Finite := by
    intro g φ U he hfin
    refine Finite.of_finite_image (f := fun p => (p.1, φ p.2)) (hfin.subset ?_) ?_
    · rintro - ⟨⟨a, b⟩, ⟨h, hb⟩, rfl⟩
      exact h.trans (he hb)
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
      exact Prod.ext (Prod.mk.inj h).1 (φ.injective (Prod.mk.inj h).2)
  have hset : {p : A × B | f p.1 = k p.2} =
      {p | f p.1 = k p.2 ∧ p.2 ∈ U₁} ∪ {p | f p.1 = k p.2 ∧ p.2 ∈ U₂} := by
    ext p
    constructor
    · exact fun h => (hk _ _ h).imp (fun hb => ⟨h, hb⟩) fun hb => ⟨h, hb⟩
    · exact fun h => h.elim And.left And.left
  rw [intersectionNumber_eq_finsum_mem, hset, ← finsum_intersectionSign_piece φ₁ hφ₁ hU₁ h₁ hg₁,
    ← finsum_intersectionSign_piece φ₂ hφ₂ hU₂ h₂ hg₂,
    ← finsum_mem_union (disjoint_left.2 fun p hp hp' => disjoint_left.1 hU hp.2 hp'.2)
      (fin φ₁ h₁ hfin₁) (fin φ₂ h₂ hfin₂)]

end ComparisonTheorems.Walker.Sweep
