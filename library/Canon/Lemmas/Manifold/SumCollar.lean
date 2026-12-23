/-
Properties of the disjoint union of two collars.
-/
import Canon.Manifold.SumCollar
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.ProdSum
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Properties of `Manifold.sumCollar`

The disjoint union `Manifold.sumCollar f g : P × (M ⊕ M') → A ⊕ B` of two maps `f : P × M → A`
and `g : P × M' → B` is injective, a local diffeomorphism, orientation preserving or reversing
as soon as `f` and `g` are, and its range and images are the unions of those of `f` and `g`.
-/

open scoped Manifold Topology ContDiff
open Module Set

noncomputable section

namespace Manifold

section Basic

variable {P M M' A B : Type*} (f : P × M → A) (g : P × M' → B)

@[simp]
theorem sumCollar_apply_inl (p : P) (x : M) :
    sumCollar f g (p, Sum.inl x) = Sum.inl (f (p, x)) := rfl

@[simp]
theorem sumCollar_apply_inr (p : P) (x : M') :
    sumCollar f g (p, Sum.inr x) = Sum.inr (g (p, x)) := rfl

/-- The restriction of `sumCollar f g` to `P × M` is `f`, followed by the left inclusion. -/
theorem sumCollar_comp_prodMap_id_inl :
    sumCollar f g ∘ Prod.map id Sum.inl = Sum.inl ∘ f := rfl

/-- The restriction of `sumCollar f g` to `P × M'` is `g`, followed by the right inclusion. -/
theorem sumCollar_comp_prodMap_id_inr :
    sumCollar f g ∘ Prod.map id Sum.inr = Sum.inr ∘ g := rfl

variable {f g}

/-- The disjoint union of two injective maps is injective. -/
theorem injective_sumCollar (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (sumCollar f g) :=
  (Sum.map_injective.2 ⟨hf, hg⟩).comp (Equiv.prodSumDistrib P M M').injective

variable (f g)

/-- The image under `sumCollar f g` of the points whose first coordinate lies in `s` is the
union of the corresponding images under `f` and `g`. -/
theorem image_sumCollar (s : Set P) :
    sumCollar f g '' {q | q.1 ∈ s} =
      Sum.inl '' (f '' {q | q.1 ∈ s}) ∪ Sum.inr '' (g '' {q | q.1 ∈ s}) := by
  ext y
  constructor
  · rintro ⟨⟨p, x | x⟩, hq, rfl⟩
    · exact Or.inl ⟨f (p, x), ⟨(p, x), hq, rfl⟩, rfl⟩
    · exact Or.inr ⟨g (p, x), ⟨(p, x), hq, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨⟨p, x⟩, hq, rfl⟩, rfl⟩ | ⟨_, ⟨⟨p, x⟩, hq, rfl⟩, rfl⟩)
    · exact ⟨(p, Sum.inl x), hq, rfl⟩
    · exact ⟨(p, Sum.inr x), hq, rfl⟩

/-- The range of `sumCollar f g` is the union of the ranges of `f` and `g`. -/
theorem range_sumCollar :
    range (sumCollar f g) = Sum.inl '' range f ∪ Sum.inr '' range g := by
  ext y
  constructor
  · rintro ⟨⟨p, x | x⟩, rfl⟩
    · exact Or.inl ⟨f (p, x), mem_range_self _, rfl⟩
    · exact Or.inr ⟨g (p, x), mem_range_self _, rfl⟩
  · rintro (⟨_, ⟨⟨p, x⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨p, x⟩, rfl⟩, rfl⟩)
    · exact ⟨(p, Sum.inl x), rfl⟩
    · exact ⟨(p, Sum.inr x), rfl⟩

/-- If `f`, `f'` have disjoint ranges and `g`, `g'` have disjoint ranges, then the disjoint
unions `sumCollar f g` and `sumCollar f' g'` have disjoint ranges. -/
theorem disjoint_range_sumCollar {Q N N' : Type*} {f' : Q × N → A} {g' : Q × N' → B}
    (hf : Disjoint (range f) (range f')) (hg : Disjoint (range g) (range g')) :
    Disjoint (range (sumCollar f g)) (range (sumCollar f' g')) := by
  rw [range_sumCollar, range_sumCollar, Set.disjoint_left]
  rintro y (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) (⟨a', ha', h⟩ | ⟨b', hb', h⟩)
  · exact Set.disjoint_left.1 hf ha (Sum.inl_injective h ▸ ha')
  · exact Sum.inr_ne_inl h
  · exact Sum.inl_ne_inr h
  · exact Set.disjoint_left.1 hg hb (Sum.inr_injective h ▸ hb')

end Basic

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners 𝕜 E₁ H₁}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₁ P]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {K : ModelWithCorners 𝕜 E₂ H₂}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H₂ A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H₂ B]
  {n : WithTop ℕ∞} {f : P × M → A} {g : P × M' → B}

/-- The disjoint union of two local diffeomorphisms `P × M → A` and `P × M' → B` is a local
diffeomorphism `P × (M ⊕ M') → A ⊕ B`. -/
theorem isLocalDiffeomorph_sumCollar (hf : IsLocalDiffeomorph (J.prod I) K n f)
    (hg : IsLocalDiffeomorph (J.prod I) K n g) :
    IsLocalDiffeomorph (J.prod I) K n (sumCollar f g) := fun q ↦
  ((Diffeomorph.prodSumDistrib I J M M' P n).isLocalDiffeomorph q).comp K (A ⊕ B)
    (hf.sum_map hg _)

/-- The disjoint union of two maps `P × M → A` and `P × M' → B` is a local diffeomorphism at a
point over the left summand as soon as the left map is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_sumCollar_inl {p : P} {x : M}
    (hf : IsLocalDiffeomorphAt (J.prod I) K n f (p, x)) :
    IsLocalDiffeomorphAt (J.prod I) K n (sumCollar f g) (p, Sum.inl x) :=
  ((Diffeomorph.prodSumDistrib I J M M' P n).isLocalDiffeomorph (p, Sum.inl x)).comp K (A ⊕ B)
    (isLocalDiffeomorphAt_sumMap_inl_iff.2 hf)

/-- The disjoint union of two maps `P × M → A` and `P × M' → B` is a local diffeomorphism at a
point over the right summand as soon as the right map is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_sumCollar_inr {p : P} {x : M'}
    (hg : IsLocalDiffeomorphAt (J.prod I) K n g (p, x)) :
    IsLocalDiffeomorphAt (J.prod I) K n (sumCollar f g) (p, Sum.inr x) :=
  ((Diffeomorph.prodSumDistrib I J M M' P n).isLocalDiffeomorph (p, Sum.inr x)).comp K (A ⊕ B)
    (isLocalDiffeomorphAt_sumMap_inr_iff.2 hg)

/-- A map on `P × (M ⊕ M')` is a local diffeomorphism at a point over the left summand as soon
as its restriction to `P × M` is. -/
theorem isLocalDiffeomorphAt_of_comp_prodMap_id_inl {f : P × (M ⊕ M') → A} {p : P} {x : M}
    (h : IsLocalDiffeomorphAt (J.prod I) K n (fun q : P × M => f (q.1, Sum.inl q.2)) (p, x)) :
    IsLocalDiffeomorphAt (J.prod I) K n f (p, Sum.inl x) := by
  have hj : IsLocalDiffeomorphAt (J.prod I) (J.prod I) n
      (Prod.map id Sum.inl : P × M → P × (M ⊕ M')) (p, x) :=
    (isLocalDiffeomorphAt_inl (p, x)).comp (J.prod I) _
      ((Diffeomorph.prodSumDistrib I J M M' P n).symm.isLocalDiffeomorph _)
  exact isLocalDiffeomorphAt_of_comp_right (j := Prod.map id Sum.inl) (ψ := f) hj h

/-- A map on `P × (M ⊕ M')` is a local diffeomorphism at a point over the right summand as soon
as its restriction to `P × M'` is. -/
theorem isLocalDiffeomorphAt_of_comp_prodMap_id_inr {f : P × (M ⊕ M') → A} {p : P} {x : M'}
    (h : IsLocalDiffeomorphAt (J.prod I) K n (fun q : P × M' => f (q.1, Sum.inr q.2)) (p, x)) :
    IsLocalDiffeomorphAt (J.prod I) K n f (p, Sum.inr x) := by
  have hj : IsLocalDiffeomorphAt (J.prod I) (J.prod I) n
      (Prod.map id Sum.inr : P × M' → P × (M ⊕ M')) (p, x) :=
    (isLocalDiffeomorphAt_inr (p, x)).comp (J.prod I) _
      ((Diffeomorph.prodSumDistrib I J M M' P n).symm.isLocalDiffeomorph _)
  exact isLocalDiffeomorphAt_of_comp_right (j := Prod.map id Sum.inr) (ψ := f) hj h

end Smooth

section Boundary

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {K : ModelWithCorners 𝕜 E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {P M M' N N' : Type*} {f : P × M → A} {g : P × M' → B} {f' : P × N → A} {g' : P × N' → B}

/-- If the boundary of `A` is the union of the images under `f` and `f'` of the points over a
set `s`, and likewise the boundary of `B` under `g` and `g'`, then the boundary of `A ⊕ B` is
the union of the images under `sumCollar f g` and `sumCollar f' g'` of the points over `s`. -/
theorem boundary_sum_eq {s : Set P}
    (hA : K.boundary A = f '' {q | q.1 ∈ s} ∪ f' '' {q | q.1 ∈ s})
    (hB : K.boundary B = g '' {q | q.1 ∈ s} ∪ g' '' {q | q.1 ∈ s}) :
    K.boundary (A ⊕ B) =
      sumCollar f g '' {q | q.1 ∈ s} ∪ sumCollar f' g' '' {q | q.1 ∈ s} := by
  rw [ModelWithCorners.boundary_disjointUnion, hA, hB, image_sumCollar, image_sumCollar,
    Set.image_union, Set.image_union]
  exact Set.union_union_union_comm _ _ _ _

end Boundary

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₁ P] [IsManifold J 1 P]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {K : ModelWithCorners ℝ E₂ H₂}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H₂ A] [IsManifold K 1 A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H₂ B] [IsManifold K 1 B]
  {oP : Orientation J P} {o : Orientation I M} {o' : Orientation I M'}
  {oA : Orientation K A} {oB : Orientation K B} {f : P × M → A} {g : P × M' → B}

/-- The disjoint union of two orientation-preserving maps `P × M → A` and `P × M' → B`
preserves the orientations of `P × (M ⊕ M')` and `A ⊕ B`. -/
theorem preserves_sumCollar (hf : (oP.prod o).Preserves oA f) (hg : (oP.prod o').Preserves oB g) :
    (oP.prod (o.sum o')).Preserves (oA.sum oB) (sumCollar f g) :=
  (preserves_prod_sum_iff oP o o' (oA.sum oB) (sumCollar f g)).2
    ⟨(preserves_inl_comp_iff oA oB (oP.prod o) f).2 hf,
      (preserves_inr_comp_iff oA oB (oP.prod o') g).2 hg⟩

/-- The disjoint union of two orientation-reversing maps `P × M → A` and `P × M' → B`
reverses the orientations of `P × (M ⊕ M')` and `A ⊕ B`. -/
theorem reverses_sumCollar (hf : (oP.prod o).Reverses oA f) (hg : (oP.prod o').Reverses oB g) :
    (oP.prod (o.sum o')).Reverses (oA.sum oB) (sumCollar f g) := by
  unfold Reverses at *
  rw [neg_sum]
  exact preserves_sumCollar hf hg

end Orientation

end Manifold
