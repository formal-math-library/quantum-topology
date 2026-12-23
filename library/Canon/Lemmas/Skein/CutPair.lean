/-
Lifts of a stated tangle along a map from a disjoint union of two copies of a surface.
-/
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Skein.Splitting

/-!
# Lifts along a map from a disjoint union of two copies

Let `χ 0`, `χ 1` be two maps from a surface `S₀` to a surface `S`.  A stated tangle of the
disjoint union of two copies of `S₀` is the union of two stated tangles of `S₀`
(`Skein.StatedTangle.exists_sum_parts_boundary`), and it is a lift of a stated tangle `T` of `S`
along the one map `Sum.elim (χ 0) (χ 1)` exactly if the pair of its parts is a lift of `T` along
the family `χ`.  So a sum over the lifts along the one map is a sum over the lifts along the
family.

## Main results

* `Skein.StatedTangle.isFaceLift_sumElim_iff`: a union of two stated tangles is a lift along
  `Sum.elim (χ 0) (χ 1)` exactly if the pair is a lift along `χ`.
* `Skein.IsTriangularDecomposition.finsum_lifts_sumElim`: the two sums agree.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [Nonempty S₀]

section Sets

variable {α β : Type*} {A : Set (α × ℝ)} {B : Set (β × ℝ)}

/-- The points over the first summand of a union of a set over the first summand and a set over
the second. -/
theorem mk_inl_mem_union_image_iff (x : α) (h : ℝ) :
    ((Sum.inl x : α ⊕ β), h) ∈ Prod.map Sum.inl (id : ℝ → ℝ) '' A ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' B ↔ (x, h) ∈ A := by
  constructor
  · rintro (⟨⟨a, t⟩, ha, hat⟩ | ⟨⟨b, t⟩, -, hbt⟩)
    · simp only [Prod.map_apply, id, Prod.mk.injEq, Sum.inl.injEq] at hat
      obtain ⟨rfl, rfl⟩ := hat
      exact ha
    · simp at hbt
  · intro hx
    exact Or.inl ⟨(x, h), hx, rfl⟩

/-- The points over the second summand of a union of a set over the first summand and a set over
the second. -/
theorem mk_inr_mem_union_image_iff (x : β) (h : ℝ) :
    ((Sum.inr x : α ⊕ β), h) ∈ Prod.map Sum.inl (id : ℝ → ℝ) '' A ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' B ↔ (x, h) ∈ B := by
  constructor
  · rintro (⟨⟨a, t⟩, -, hat⟩ | ⟨⟨b, t⟩, hb, hbt⟩)
    · simp at hat
    · simp only [Prod.map_apply, id, Prod.mk.injEq, Sum.inr.injEq] at hbt
      obtain ⟨rfl, rfl⟩ := hbt
      exact hb
  · intro hx
    exact Or.inr ⟨(x, h), hx, rfl⟩

end Sets

omit [FiniteDimensional ℝ E] [Nonempty S₀] in
/-- A stated tangle `T₁` of the disjoint union of two copies of `S₀` that is the union of the
stated tangles `T₀ 0`, `T₀ 1` of `S₀`, each end with its state, is a lift of the stated tangle
`T` of `S` along the map `Sum.elim (χ 0) (χ 1)` exactly if the pair `T₀` is a lift of `T` along
the family `χ`. -/
theorem StatedTangle.isFaceLift_sumElim_iff (χ : Fin 2 → S₀ → S) (T : StatedSurfaceTangle I S)
    (T₀ : Fin 2 → StatedSurfaceTangle I S₀) (T₁ : StatedSurfaceTangle I (S₀ ⊕ S₀))
    (h1 : T₁.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.1 ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.1)
    (h2 : ∀ l, T₁.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.2 l ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.2 l) :
    StatedTangle.IsFaceLift (fun _ : Unit => Sum.elim (χ 0) (χ 1)) T (fun _ => T₁) ↔
      StatedTangle.IsFaceLift χ T T₀ := by
  have b0 : ∀ x h, ((Sum.inl x : S₀ ⊕ S₀), h) ∈ T₁.1.1 ↔ (x, h) ∈ (T₀ 0).1.1 := fun x h => by
    rw [h1, mk_inl_mem_union_image_iff]
  have b1 : ∀ x h, ((Sum.inr x : S₀ ⊕ S₀), h) ∈ T₁.1.1 ↔ (x, h) ∈ (T₀ 1).1.1 := fun x h => by
    rw [h1, mk_inr_mem_union_image_iff]
  have e0 : ∀ l x h, ((Sum.inl x : S₀ ⊕ S₀), h) ∈ T₁.1.2 l ↔ (x, h) ∈ (T₀ 0).1.2 l :=
    fun l x h => by rw [h2, mk_inl_mem_union_image_iff]
  have e1 : ∀ l x h, ((Sum.inr x : S₀ ⊕ S₀), h) ∈ T₁.1.2 l ↔ (x, h) ∈ (T₀ 1).1.2 l :=
    fun l x h => by rw [h2, mk_inr_mem_union_image_iff]
  constructor
  · rintro ⟨ha, hb, hc⟩
    have ha' := Set.ext_iff.1 (ha ())
    refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · ext ⟨x, h⟩
      rw [← b0]
      exact ha' (Sum.inl x, h)
    · ext ⟨x, h⟩
      rw [← b1]
      exact ha' (Sum.inr x, h)
    · rintro l ⟨x, h⟩ hx
      rw [← e0]
      exact hb () l (Sum.inl x, h) hx
    · rintro l ⟨x, h⟩ hx
      rw [← e1]
      exact hb () l (Sum.inr x, h) hx
    · rintro l ⟨x, h⟩ ⟨y, k⟩ hxy hhk
      rw [← e0, ← e0]
      exact hc () () l (Sum.inl x, h) (Sum.inl y, k) hxy hhk
    · rintro l ⟨x, h⟩ ⟨y, k⟩ hxy hhk
      rw [← e0, ← e1]
      exact hc () () l (Sum.inl x, h) (Sum.inr y, k) hxy hhk
    · rintro l ⟨x, h⟩ ⟨y, k⟩ hxy hhk
      rw [← e1, ← e0]
      exact hc () () l (Sum.inr x, h) (Sum.inl y, k) hxy hhk
    · rintro l ⟨x, h⟩ ⟨y, k⟩ hxy hhk
      rw [← e1, ← e1]
      exact hc () () l (Sum.inr x, h) (Sum.inr y, k) hxy hhk
  · rintro ⟨ha, hb, hc⟩
    have ha0 := Set.ext_iff.1 (ha 0)
    have ha1 := Set.ext_iff.1 (ha 1)
    refine ⟨fun _ => ?_, fun _ l => ?_, fun _ _ l => ?_⟩
    · ext ⟨x | x, h⟩
      · rw [b0]
        exact ha0 (x, h)
      · rw [b1]
        exact ha1 (x, h)
    · rintro ⟨x | x, h⟩ hx
      · rw [e0]
        exact hb 0 l (x, h) hx
      · rw [e1]
        exact hb 1 l (x, h) hx
    · rintro ⟨x | x, h⟩ ⟨y | y, k⟩ hxy hhk
      · rw [e0, e0]
        exact hc 0 0 l (x, h) (y, k) hxy hhk
      · rw [e0, e1]
        exact hc 0 1 l (x, h) (y, k) hxy hhk
      · rw [e1, e0]
        exact hc 1 0 l (x, h) (y, k) hxy hhk
      · rw [e1, e1]
        exact hc 1 1 l (x, h) (y, k) hxy hhk

/-- A sum over the lifts of a stated tangle along the map `Sum.elim (χ 0) (χ 1)`
from the disjoint union of two copies of `S₀` is the sum over its lifts along the family `χ`:
if `G` takes on every stated tangle of the disjoint union that is the union of two stated
tangles `T₀ 0`, `T₀ 1` of `S₀`, each end with its state, the value `g T₀`, then the two sums
agree. -/
theorem IsTriangularDecomposition.finsum_lifts_sumElim (o₀ : Manifold.Orientation I S₀)
    {N : Type*} [AddCommMonoid N] (χ : Fin 2 → S₀ → S) (T : StatedSurfaceTangle I S)
    (G : StatedSurfaceTangle I (S₀ ⊕ S₀) → N) (g : (Fin 2 → StatedSurfaceTangle I S₀) → N)
    (hG : ∀ (T₀ : Fin 2 → StatedSurfaceTangle I S₀) (T₁ : StatedSurfaceTangle I (S₀ ⊕ S₀)),
      T₁.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.1 →
      (∀ l, T₁.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.2 l) →
      G T₁ = g T₀) :
    ∑ᶠ T₁ ∈ IsSplittingHom.lifts (Sum.elim (χ 0) (χ 1)) T, G T₁ =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T, g T₀ := by
  choose u hu1 hu2 using fun T₀ : Fin 2 → StatedSurfaceTangle I S₀ =>
    StatedTangle.exists_sum_union_boundary o₀ o₀ (T₀ 0) (T₀ 1)
  refine (finsum_mem_eq_of_bijOn u ⟨fun T₀ hT₀ => ?_, fun T₀ _ T₀' _ h => ?_, fun T₁ hT₁ => ?_⟩
    fun T₀ _ => (hG T₀ (u T₀) (hu1 T₀) (hu2 T₀)).symm).symm
  · exact (StatedTangle.isFaceLift_sumElim_iff χ T T₀ (u T₀) (hu1 T₀) (hu2 T₀)).2 hT₀
  · -- the two parts of a union are determined by the union
    have hb : ∀ f, (T₀ f).1.1 = (T₀' f).1.1 := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · ext ⟨x, t⟩
        rw [← mk_inl_mem_union_image_iff (B := (T₀ 1).1.1), ← hu1 T₀, h, hu1 T₀',
          mk_inl_mem_union_image_iff]
      · ext ⟨x, t⟩
        rw [← mk_inr_mem_union_image_iff (A := (T₀ 0).1.1), ← hu1 T₀, h, hu1 T₀',
          mk_inr_mem_union_image_iff]
    have he : ∀ f, (T₀ f).1.2 = (T₀' f).1.2 := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · funext l
        ext ⟨x, t⟩
        rw [← mk_inl_mem_union_image_iff (B := (T₀ 1).1.2 l), ← hu2 T₀, h, hu2 T₀',
          mk_inl_mem_union_image_iff]
      · funext l
        ext ⟨x, t⟩
        rw [← mk_inr_mem_union_image_iff (A := (T₀ 0).1.2 l), ← hu2 T₀, h, hu2 T₀',
          mk_inr_mem_union_image_iff]
    funext f
    exact Subtype.ext (Prod.ext (hb f) (he f))
  · obtain ⟨A, B, hAB1, hAB2⟩ := StatedTangle.exists_sum_parts_boundary o₀ o₀ T₁
    refine ⟨![A, B], (StatedTangle.isFaceLift_sumElim_iff χ T ![A, B] T₁ hAB1 hAB2).1 hT₁, ?_⟩
    exact Subtype.ext (Prod.ext ((hu1 ![A, B]).trans hAB1.symm)
      (funext fun l => (hu2 ![A, B] l).trans (hAB2 l).symm))

end Skein
