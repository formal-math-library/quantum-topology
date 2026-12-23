/-
The image of a product under the boundary operator, with the vertex variable set to one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionOrders
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage

/-!
# The image of a product of two parts

The orders of the boundary operator on a given list are bounded below uniformly in the number of
vertices, so the sum over these numbers may be taken through products with a fixed series.  The
image of a product of functionals seen on two complementary unions is then the sum of the parts of
their images, with the Koszul sign.

## Main definitions

* `QuantisationTheory.BVBFV.Union.IsVertexSum`: a series of Laurent series with bounded orders and
  its sum.

## Main results

* `QuantisationTheory.BVBFV.Union.isVertexSum_orderOperator`
* `QuantisationTheory.BVBFV.Union.formalImage_mul`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

/-- The series `X K` have orders bounded below together, at each order finitely many are not zero,
and their coefficients add up to those of `Y`. -/
def IsVertexSum (X : ℕ → LaurentSeries ℂ) (Y : LaurentSeries ℂ) : Prop :=
  (∃ b : ℤ, ∀ K, ∀ e < b, (X K).coeff e = 0) ∧
    ∀ e : ℤ, {K : ℕ | (X K).coeff e ≠ 0}.Finite ∧ Y.coeff e = ∑ᶠ K, (X K).coeff e

/-- A sum is unique. -/
theorem IsVertexSum.unique {X : ℕ → LaurentSeries ℂ} {Y Y' : LaurentSeries ℂ}
    (h : IsVertexSum X Y) (h' : IsVertexSum X Y') : Y = Y' :=
  HahnSeries.ext (funext fun e => (h.2 e).2.trans (h'.2 e).2.symm)

/-- Nothing adds up to zero. -/
theorem IsVertexSum.zero : IsVertexSum (fun _ => 0) 0 :=
  ⟨⟨0, fun _ _ _ => rfl⟩, fun e => by simp⟩

/-- Sums of series of series. -/
theorem IsVertexSum.add {X X' : ℕ → LaurentSeries ℂ} {Y Y' : LaurentSeries ℂ}
    (h : IsVertexSum X Y) (h' : IsVertexSum X' Y') :
    IsVertexSum (fun K => X K + X' K) (Y + Y') := by
  obtain ⟨b, hb⟩ := h.1
  obtain ⟨b', hb'⟩ := h'.1
  refine ⟨⟨min b b', fun K e he => ?_⟩, fun e => ?_⟩
  · simp [hb K e (he.trans_le (min_le_left _ _)), hb' K e (he.trans_le (min_le_right _ _))]
  · obtain ⟨f₁, e₁⟩ := h.2 e
    obtain ⟨f₂, e₂⟩ := h'.2 e
    refine ⟨(f₁.union f₂).subset fun K hK => ?_, ?_⟩
    · by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hK (by simp [hc.1, hc.2])
    · simp only [HahnSeries.coeff_add]
      rw [finsum_add_distrib f₁ f₂, ← e₁, ← e₂]

/-- **A fixed factor comes out of a sum over vertices.** -/
theorem IsVertexSum.const_mul {X : ℕ → LaurentSeries ℂ} {Y : LaurentSeries ℂ}
    (h : IsVertexSum X Y) (a : LaurentSeries ℂ) :
    IsVertexSum (fun K => a * X K) (a * Y) := by
  obtain ⟨b, hb⟩ := h.1
  have ha : ∀ i < a.order, a.coeff i = 0 := fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi
  have hY : ∀ e < b, Y.coeff e = 0 := fun e he => by
    rw [(h.2 e).2]
    exact finsum_eq_zero_of_forall_eq_zero fun K => hb K e he
  refine ⟨⟨a.order + b, fun K e he => ?_⟩, fun e => ?_⟩
  · rw [coeff_mul_eq_sum_Icc ha (hb K) e, Finset.Icc_eq_empty (by linarith), Finset.sum_empty]
  · simp only [fun K => coeff_mul_eq_sum_Icc ha (hb K) e]
    have hf : ∀ i, (Function.support fun K => a.coeff i * (X K).coeff (e - i)).Finite := fun i =>
      (h.2 (e - i)).1.subset fun K hK hz => hK (mul_eq_zero_of_right _ hz)
    refine ⟨?_, ?_⟩
    · refine ((Finset.Icc a.order (e - b)).finite_toSet.biUnion fun i _ => hf i).subset
        fun K hK => ?_
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
      exact Set.mem_biUnion hi hne
    · rw [finsum_sum_comm _ _ fun i _ => hf i, coeff_mul_eq_sum_Icc ha hY e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(h.2 (e - i)).2]
      exact mul_finsum' _ _ (h.2 (e - i)).1

/-- Sums over lists. -/
theorem IsVertexSum.list_sum {α : Type*} (L : List α) {X : α → ℕ → LaurentSeries ℂ}
    {Y : α → LaurentSeries ℂ} (h : ∀ a ∈ L, IsVertexSum (X a) (Y a)) :
    IsVertexSum (fun K => (L.map fun a => X a K).sum) (L.map Y).sum := by
  induction L with
  | nil => exact IsVertexSum.zero
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

variable {W : GradedSpace.{0}} {Φ : ℕ → List W.Point → LaurentSeries ℂ}
  {F : List W.Point → LaurentSeries ℂ}

/-- A product with a fixed right factor. -/
theorem IsVertexSum.mul_right (hΦ : ∀ l, IsVertexSum (fun K => Φ K l) (F l))
    (g : List W.Point → LaurentSeries ℂ) (l : List W.Point) :
    IsVertexSum (fun K => mul (Φ K) g l) (mul F g l) := by
  refine IsVertexSum.list_sum (splits (LaurentSeries ℂ) l)
    (X := fun s K => s.2.2 * (Φ K s.1 * g s.2.1)) (Y := fun s => s.2.2 * (F s.1 * g s.2.1))
    fun s _ => ?_
  simp only [mul_comm (Φ _ s.1), mul_comm (F s.1)]
  exact ((hΦ s.1).const_mul _).const_mul _

/-- A product with a fixed left factor. -/
theorem IsVertexSum.mul_left (hΦ : ∀ l, IsVertexSum (fun K => Φ K l) (F l))
    (f : List W.Point → LaurentSeries ℂ) (l : List W.Point) :
    IsVertexSum (fun K => mul f (Φ K) l) (mul f F l) :=
  IsVertexSum.list_sum (splits (LaurentSeries ℂ) l)
    (X := fun s K => s.2.2 * (f s.1 * Φ K s.2.1)) (Y := fun s => s.2.2 * (f s.1 * F s.2.1))
    fun s _ => ((hΦ s.2.1).const_mul _).const_mul _

section Operator

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)
  (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
  (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The orders of the boundary operator add up to the image.** -/
theorem isVertexSum_orderOperator [Fintype ι] (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V (G.boundaryData η))
    {f F : List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ}
    (hf : f ∈ formalFunctionals (boundarySpace n N ι G.aPart) (LaurentSeries ℂ))
    (hlow : HasLowerOrders (G := G.boundaryData η) f)
    (h : IsFormalImage (W := boundarySpace n N ι G.aPart)
      (boundaryOperator V (G.boundaryData η) oN) f F)
    (l : List (boundarySpace n N ι G.aPart).Point) :
    IsVertexSum (fun K => orderOperator V G η oN K f l) (F l) := by
  refine ⟨?_, coeff_formalImage V G η oN f hn h l⟩
  obtain ⟨e₀, he⟩ := exists_bound_boundaryOperator (G := G.boundaryData η) oN hn h3 hwords hf hlow l
  refine ⟨e₀ - letterCount (G := G.boundaryData η) l, fun K e hlt => ?_⟩
  rw [(isOrderSum_boundaryOperator V G η oN f hn K l e).2]
  refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := he a K e hne
  omega

/-- **The image of a product of two parts** is the sum of the parts of the images, with the
Koszul sign. -/
theorem formalImage_mul [Fintype ι] (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V (G.boundaryData η)) (hA : IsClopen G.aPart)
    (hsm : BoundaryFacesAreSmooth V (G.boundaryData η) oN) (s : TopologicalSpace.Clopens N)
    {f g F₁ F₂ F : List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ}
    (hf : f ∈ formalFunctionals (boundarySpace n N ι G.aPart) (LaurentSeries ℂ))
    (hg : g ∈ formalFunctionals (boundarySpace n N ι G.aPart) (LaurentSeries ℂ))
    (hflow : HasLowerOrders (G := G.boundaryData η) f)
    (hglow : HasLowerOrders (G := G.boundaryData η) g)
    (hfs : IsSeenOn f (s : Set N)) (hgs : IsSeenOn g ((sᶜ : TopologicalSpace.Clopens N) : Set N))
    (h₁ : IsFormalImage (W := boundarySpace n N ι G.aPart)
      (boundaryOperator V (G.boundaryData η) oN) f F₁)
    (h₂ : IsFormalImage (W := boundarySpace n N ι G.aPart)
      (boundaryOperator V (G.boundaryData η) oN) g F₂)
    (h : IsFormalImage (W := boundarySpace n N ι G.aPart)
      (boundaryOperator V (G.boundaryData η) oN) (mul f g) F) :
    F = mul (comap (partMap s) F₁) g + mul (twist 1 f) (comap (partMap sᶜ) F₂) := by
  funext l
  have hp : ∀ (t : TopologicalSpace.Clopens N) (f' F' : List (boundarySpace n N ι G.aPart).Point →
      LaurentSeries ℂ), (∀ l', IsVertexSum (fun K => orderOperator V G η oN K f' l') (F' l')) →
      ∀ l', IsVertexSum (fun K => comap (partMap t) (orderOperator V G η oN K f') l')
        (comap (partMap t) F' l') := fun t f' F' hs l' => by
    simp only [comap_partMap]
    exact hs _
  have hsum : IsVertexSum (fun K => orderOperator V G η oN K (mul f g) l)
      ((mul (comap (partMap s) F₁) g + mul (twist 1 f) (comap (partMap sᶜ) F₂) :
          List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ) l) := by
    simp only [orderOperator_mul V G η oN hA hsm s hf hg hfs hgs, Pi.add_apply]
    exact (IsVertexSum.mul_right (hp s f F₁
      (isVertexSum_orderOperator V G η oN hn h3 hwords hf hflow h₁)) g l).add
      (IsVertexSum.mul_left (hp sᶜ g F₂
        (isVertexSum_orderOperator V G η oN hn h3 hwords hg hglow h₂)) (twist 1 f) l)
  exact HahnSeries.ext (funext fun e =>
    (coeff_formalImage V G η oN (mul f g) hn h l e).2.trans (hsum.2 e).2.symm)

end Operator

end QuantisationTheory.BVBFV.Union
