import Canon.Published2.Subtangle
import Canon.Lemmas.Tangle.Coloured.Isotopy
import Canon.Tangle.Category

/-!
# Subtangles under isotopies, products and tensor products

Components deleted from a framed tangle can be deleted along an isotopy, and the components of one
colour of a product or a tensor product are the product or tensor product of the components of that
colour of the factors.

* `FramedTangleB.FreeEndIsotopic.exists_framedSubtangle`: isotopic framed tangles have isotopic
  subtangles.
* `FramedTangleB.IsPart`: one framed tangle consists of the points of another with a property.
* `FramedTangleB.isPart_framedSubtangle`: the components of one colour.
* `FramedTangleB.IsPart.isProduct`, `FramedTangleB.IsPart.isTensor`: parts of the factors.
-/

open Set Published2
open scoped ContDiff

namespace FramedTangleB

variable {a c b m : ℕ}

/-! ### Isotopies -/

/-- Subtangles of a framed tangle in two parametrisations are the same in two parametrisations. -/
theorem IsReparam.exists_framedSubtangle {T T' : FramedTangleB a c} (h : T.IsReparam T') :
    ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)), T.toTangleB.EndsMatch T'.toTangleB σ ∧
      ∀ {b m : ℕ} (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c), (framedSubtangle T e f).IsReparam
        (framedSubtangle T' (e.trans σ.toEmbedding) (f.trans τ.toEmbedding)) := by
  obtain ⟨σ, τ, φ, ψ, ⟨hw, hh, hA, hC⟩, hA', hC'⟩ := h
  refine ⟨σ, τ, TangleB.endsMatch_of_endPoint_eq hh ?_, fun e f => ⟨1, 1, fun i => φ (e i),
    fun j => ψ (f j), ⟨hw, hh, fun i => hA (e i), fun j => hC (f j)⟩, fun i => hA' (e i),
    fun j => hC' (f j)⟩⟩
  rintro ⟨i, b⟩
  obtain ⟨-, h0, h1, h⟩ := hA i
  cases b
  · exact (h 0 (left_mem_Icc.2 zero_le_one)).trans (congrArg _ h0)
  · exact (h 1 (right_mem_Icc.2 zero_le_one)).trans (congrArg _ h1)

/-- **Isotopic framed tangles have isotopic subtangles**: a bijection between the arcs that keeps
the order of the end points, and one between the closed components, carry every subtangle to one
that is isotopic to it. -/
theorem FreeEndIsotopic.exists_framedSubtangle {T T' : FramedTangleB a c}
    (h : T.FreeEndIsotopic T') :
    ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)), T.toTangleB.EndsMatch T'.toTangleB σ ∧
      ∀ {b m : ℕ} (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c), (framedSubtangle T e f).FreeEndIsotopic
        (framedSubtangle T' (e.trans σ.toEmbedding) (f.trans τ.toEmbedding)) := by
  obtain ⟨T₁, ⟨f₀, g₀, hr, hrA, hrC⟩, F, ⟨⟨hw, hh, hA, hC⟩, hA', hC'⟩, h0, h1⟩ := h
  obtain ⟨σ₀, τ₀, m₀, s₀⟩ := h0.exists_framedSubtangle
  obtain ⟨σ₁, τ₁, m₁, s₁⟩ := h1.exists_framedSubtangle
  have hF : TangleB.IsSmoothFamily fun s => (F s).toTangleB := ⟨hw, hh, hA, hC⟩
  refine ⟨σ₀.trans σ₁, τ₀.trans τ₁, ?_, fun e f => ?_⟩
  · exact (((TangleB.IsRescaling.endsMatch ⟨f₀, g₀, hr⟩).trans m₀).trans
      (hF.endsMatch 1)).trans m₁
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hr
    exact ⟨framedSubtangle T₁ e f, ⟨f₀, g₀, ⟨h₁, h₂, h₃, h₄, h₅, h₆, fun i => h₇ (e i),
      fun j => h₈ (f j)⟩, fun i => hrA (e i), fun j => hrC (f j)⟩,
      fun s => framedSubtangle (F s) (e.trans σ₀.toEmbedding) (f.trans τ₀.toEmbedding),
      ⟨⟨hw, hh, fun i => hA _, fun j => hC _⟩, fun i => hA' _, fun j => hC' _⟩, s₀ e f, s₁ _ _⟩

/-! ### Parts -/

/-- `T.IsPart p U`: the framed tangle `U` lies in the box of `T` and consists of the points of `T`
that have the property `p`. -/
def IsPart (T : FramedTangleB a c) (p : ℝ × ℝ × ℝ → Prop) (U : FramedTangleB b m) : Prop :=
  U.width = T.width ∧ U.height = T.height ∧
    U.orientedCarrier = {q | q ∈ T.orientedCarrier ∧ p q.1} ∧
    U.framing = {q | q ∈ T.framing ∧ p q.1}

/-- The components of one colour of a framed tangle are a part of it. -/
theorem isPart_framedSubtangle {S : Type*} (T : FramedTangleB a c) {κ : ℝ × ℝ × ℝ → S}
    (hκ : T.toTangleB.IsColouring κ) (x : S) (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c)
    (he : ∀ i, i ∈ range e ↔ κ (T.arc i 0) = x) (hf : ∀ j, j ∈ range f ↔ κ (T.circle j 0) = x) :
    T.IsPart (fun p => κ p = x) (framedSubtangle T e f) := by
  refine ⟨rfl, rfl, Set.ext fun q => ⟨?_, ?_⟩, Set.ext fun q => ⟨?_, ?_⟩⟩
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · exact ⟨Or.inl ⟨e i, t, ht, k, hk, rfl⟩, (hκ.1 _ t ht).trans ((he _).1 ⟨i, rfl⟩)⟩
    · exact ⟨Or.inr ⟨f j, t, k, hk, rfl⟩, (hκ.2 _ t).trans ((hf _).1 ⟨j, rfl⟩)⟩
  · rintro ⟨⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩, hx⟩
    · obtain ⟨i, rfl⟩ := (he i).2 ((hκ.1 _ t ht).symm.trans hx)
      exact Or.inl ⟨i, t, ht, k, hk, rfl⟩
    · obtain ⟨j, rfl⟩ := (hf j).2 ((hκ.2 _ t).symm.trans hx)
      exact Or.inr ⟨j, t, k, hk, rfl⟩
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨Or.inl ⟨e i, t, ht, rfl⟩, (hκ.1 _ t ht).trans ((he _).1 ⟨i, rfl⟩)⟩
    · exact ⟨Or.inr ⟨f j, t, rfl⟩, (hκ.2 _ t).trans ((hf _).1 ⟨j, rfl⟩)⟩
  · rintro ⟨⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, hx⟩
    · obtain ⟨i, rfl⟩ := (he i).2 ((hκ.1 _ t ht).symm.trans hx)
      exact Or.inl ⟨i, t, ht, rfl⟩
    · obtain ⟨j, rfl⟩ := (hf j).2 ((hκ.2 _ t).symm.trans hx)
      exact Or.inr ⟨j, t, rfl⟩

section Factors

variable {a₁ c₁ a₂ c₂ b₁ m₁ b₂ m₂ : ℕ} {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
  {T : FramedTangleB a c} {U₁ : FramedTangleB b₁ m₁} {U₂ : FramedTangleB b₂ m₂}
  {U : FramedTangleB b m} {p : ℝ × ℝ × ℝ → Prop}

/-- The points with a property of a union and of a moved set. -/
theorem setOf_mem_union_image (A B : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (v : ℝ × ℝ × ℝ) :
    {q | q ∈ A ∪ (fun q => (q.1 + v, q.2)) '' B ∧ p q.1} =
      {q | q ∈ A ∧ p q.1} ∪ (fun q => (q.1 + v, q.2)) '' {q | q ∈ B ∧ p (q.1 + v)} := by
  ext q
  constructor
  · rintro ⟨hq | ⟨r, hr, rfl⟩, hp⟩
    · exact Or.inl ⟨hq, hp⟩
    · exact Or.inr ⟨r, ⟨hr, hp⟩, rfl⟩
  · rintro (⟨hq, hp⟩ | ⟨r, ⟨hr, hp⟩, rfl⟩)
    · exact ⟨Or.inl hq, hp⟩
    · exact ⟨Or.inr ⟨r, hr, rfl⟩, hp⟩

/-- The part of a product is the product of the parts of the factors. -/
theorem IsPart.isProduct (hU : T.IsPart p U) (h : T₁.IsProduct T₂ T)
    (h₁ : T₁.IsPart (fun q => p (q + (0, 0, T₂.height))) U₁) (h₂ : T₂.IsPart p U₂) :
    U₁.IsProduct U₂ U := by
  obtain ⟨⟨k₁, k₂, k₃, k₄, k₅⟩, k₆⟩ := h
  refine ⟨⟨h₁.1.trans (k₁.trans h₂.1.symm), hU.1.trans (k₂.trans h₂.1.symm), ?_, fun x v => ?_, ?_⟩,
    ?_⟩
  · rw [hU.2.1, h₁.2.1, h₂.2.1, k₃]
  · rw [h₁.2.2.1, h₂.2.2.1, h₂.2.1]
    exact and_congr (k₄ x v) (by simp)
  · rw [hU.2.2.1, h₁.2.2.1, h₂.2.2.1, h₂.2.1, k₅]
    exact setOf_mem_union_image _ _ _
  · rw [hU.2.2.2, h₁.2.2.2, h₂.2.2.2, h₂.2.1, k₆]
    exact setOf_mem_union_image _ _ _

/-- The part of a tensor product is the tensor product of the parts of the factors. -/
theorem IsPart.isTensor (hU : T.IsPart p U) (h : T₁.IsTensor T₂ T) (h₁ : T₁.IsPart p U₁)
    (h₂ : T₂.IsPart (fun q => p (q + (T₁.width, 0, 0))) U₂) : U₁.IsTensor U₂ U := by
  obtain ⟨⟨k₁, k₂, k₃, k₄⟩, k₅⟩ := h
  refine ⟨⟨h₁.2.1.trans (k₁.trans h₂.2.1.symm), hU.2.1.trans (k₂.trans h₁.2.1.symm), ?_, ?_⟩, ?_⟩
  · rw [hU.1, h₁.1, h₂.1, k₃]
  · rw [hU.2.2.1, h₁.2.2.1, h₂.2.2.1, h₁.1, k₄]
    exact setOf_mem_union_image _ _ _
  · rw [hU.2.2.2, h₁.2.2.2, h₂.2.2.2, h₁.1, k₅]
    exact setOf_mem_union_image _ _ _

end Factors

end FramedTangleB
