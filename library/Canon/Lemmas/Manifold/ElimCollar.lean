/-
Properties of the collar made of two collars with a common target.
-/
import Canon.Manifold.ElimCollar
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.ProdSum

/-!
# Properties of `Manifold.elimCollar`

The map `Manifold.elimCollar f g : P × (M ⊕ M') → A` made of `f : P × M → A` and
`g : P × M' → A` is a local diffeomorphism and preserves orientation as soon as `f` and `g` do;
it is injective when `f` and `g` are injective with disjoint ranges; its range and images are
the unions of those of `f` and `g`.
-/

open scoped Manifold Topology ContDiff
open Module Set

noncomputable section

namespace Manifold

section Basic

variable {P M M' A : Type*} (f : P × M → A) (g : P × M' → A)

@[simp]
theorem elimCollar_apply_inl (p : P) (x : M) : elimCollar f g (p, Sum.inl x) = f (p, x) := rfl

@[simp]
theorem elimCollar_apply_inr (p : P) (x : M') : elimCollar f g (p, Sum.inr x) = g (p, x) := rfl

/-- The restriction of `elimCollar f g` to `P × M` is `f`. -/
theorem elimCollar_comp_prodMap_id_inl : elimCollar f g ∘ Prod.map id Sum.inl = f := rfl

/-- The restriction of `elimCollar f g` to `P × M'` is `g`. -/
theorem elimCollar_comp_prodMap_id_inr : elimCollar f g ∘ Prod.map id Sum.inr = g := rfl

variable {f g}

/-- Two injective maps with disjoint ranges make an injective map. -/
theorem injective_elimCollar (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : Disjoint (range f) (range g)) : Function.Injective (elimCollar f g) := by
  rintro ⟨p, x | x⟩ ⟨q, y | y⟩ h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf h)
    rfl
  · have h' : f (p, x) = g (q, y) := h
    exact (Set.disjoint_left.1 hfg (mem_range_self (p, x)) ⟨(q, y), h'.symm⟩).elim
  · have h' : g (p, x) = f (q, y) := h
    exact (Set.disjoint_left.1 hfg ⟨(q, y), h'.symm⟩ (mem_range_self (p, x))).elim
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hg h)
    rfl

variable (f g)

/-- The image under `elimCollar f g` of a set defined by a condition on the first coordinate is
the union of its images under `f` and `g`. -/
theorem image_elimCollar (s : Set P) :
    elimCollar f g '' {q | q.1 ∈ s} = f '' {q | q.1 ∈ s} ∪ g '' {q | q.1 ∈ s} := by
  ext y
  constructor
  · rintro ⟨⟨p, x | x⟩, hp, rfl⟩
    · exact Or.inl ⟨(p, x), hp, rfl⟩
    · exact Or.inr ⟨(p, x), hp, rfl⟩
  · rintro (⟨⟨p, x⟩, hp, rfl⟩ | ⟨⟨p, x⟩, hp, rfl⟩)
    · exact ⟨(p, Sum.inl x), hp, rfl⟩
    · exact ⟨(p, Sum.inr x), hp, rfl⟩

/-- The range of `elimCollar f g` is the union of the ranges of `f` and `g`. -/
theorem range_elimCollar : range (elimCollar f g) = range f ∪ range g := by
  ext y
  constructor
  · rintro ⟨⟨p, x | x⟩, rfl⟩
    · exact Or.inl ⟨(p, x), rfl⟩
    · exact Or.inr ⟨(p, x), rfl⟩
  · rintro (⟨⟨p, x⟩, rfl⟩ | ⟨⟨p, x⟩, rfl⟩)
    · exact ⟨(p, Sum.inl x), rfl⟩
    · exact ⟨(p, Sum.inr x), rfl⟩

end Basic

section Smooth

universe u v w

variable {𝕜 E H E₁ H₁ E₂ H₂ : Type u} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M M' : Type v} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [TopologicalSpace H₁] {J : ModelWithCorners 𝕜 E₁ H₁}
  {P : Type w} [TopologicalSpace P] [ChartedSpace H₁ P]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₂] {K : ModelWithCorners 𝕜 E₂ H₂}
  {A : Type w} [TopologicalSpace A] [ChartedSpace H₂ A]
  {n : WithTop ℕ∞} {f : P × M → A} {g : P × M' → A}

/-- Two local diffeomorphisms `P × M → A` and `P × M' → A` make a local diffeomorphism
`P × (M ⊕ M') → A`. -/
theorem isLocalDiffeomorph_elimCollar (hf : IsLocalDiffeomorph (J.prod I) K n f)
    (hg : IsLocalDiffeomorph (J.prod I) K n g) :
    IsLocalDiffeomorph (J.prod I) K n (elimCollar f g) := fun q ↦
  ((Diffeomorph.prodSumDistrib I J M M' P n).isLocalDiffeomorph q).comp K A
    (isLocalDiffeomorph_sum_iff.2 ⟨hf, hg⟩ _)

/-- The map `P × (M ⊕ M') → A` made of `f` and `g` is a local diffeomorphism at a point over the
left summand as soon as `f` is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_elimCollar_inl {p : P} {x : M}
    (hf : IsLocalDiffeomorphAt (J.prod I) K n f (p, x)) :
    IsLocalDiffeomorphAt (J.prod I) K n (elimCollar f g) (p, Sum.inl x) :=
  ((Diffeomorph.prodSumDistrib I J M M' P n).isLocalDiffeomorph (p, Sum.inl x)).comp K A
    (isLocalDiffeomorphAt_comp_inl_iff.1 hf)

/-- The map `P × (M ⊕ M') → A` made of `f` and `g` is a local diffeomorphism at a point over the
right summand as soon as `g` is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_elimCollar_inr {p : P} {x : M'}
    (hg : IsLocalDiffeomorphAt (J.prod I) K n g (p, x)) :
    IsLocalDiffeomorphAt (J.prod I) K n (elimCollar f g) (p, Sum.inr x) :=
  ((Diffeomorph.prodSumDistrib I J M M' P n).isLocalDiffeomorph (p, Sum.inr x)).comp K A
    (isLocalDiffeomorphAt_comp_inr_iff.1 hg)

end Smooth

namespace Orientation

universe u v w

variable {E H E₁ H₁ E₂ H₂ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
  {J : ModelWithCorners ℝ E₁ H₁} {P : Type w} [TopologicalSpace P] [ChartedSpace H₁ P]
  [IsManifold J 1 P] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {K : ModelWithCorners ℝ E₂ H₂} {A : Type w} [TopologicalSpace A] [ChartedSpace H₂ A]
  [IsManifold K 1 A] {oP : Orientation J P} {o : Orientation I M} {o' : Orientation I M'}
  {oA : Orientation K A} {f : P × M → A} {g : P × M' → A}

/-- Two orientation-preserving maps `P × M → A` and `P × M' → A` make an orientation-preserving
map `P × (M ⊕ M') → A`. -/
theorem preserves_elimCollar (hf : (oP.prod o).Preserves oA f) (hg : (oP.prod o').Preserves oA g) :
    (oP.prod (o.sum o')).Preserves oA (elimCollar f g) :=
  (preserves_prod_sum_iff oP o o' oA (elimCollar f g)).2 ⟨hf, hg⟩

/-- Two orientation-reversing maps `P × M → A` and `P × M' → A` make an orientation-reversing
map `P × (M ⊕ M') → A`. -/
theorem reverses_elimCollar (hf : (oP.prod o).Reverses oA f) (hg : (oP.prod o').Reverses oA g) :
    (oP.prod (o.sum o')).Reverses oA (elimCollar f g) :=
  preserves_elimCollar hf hg

end Orientation

end Manifold
