/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Classical.SeparatedOrder
import Canon.Lemmas.QuantumTrace.Unique.ArcPeel
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleStates
import Canon.Skein.VerticalBand

/-!
# A vertical band above all the others is a factor

Let a family of vertical bands over arcs of a surface parametrise a stated tangle.  If the band
of one arc lies wholly above the bands of all the other arcs, the class of the family in the
stated skein algebra is the product of the class of this arc and the class of the others.  The
arcs may cross each other: only the heights are compared.

The proof is a change of heights.  A stated tangle which is the union of a tangle above a level
and of a tangle below a lower level is isotopic to the stack of the two
(`Skein.StatedTangle.isotopicB_stack_of_forall_le`).

Subfamilies of a separated family of vertical bands (`Skein.IsSeparatedArcs`) are separated.

## Main statements

* `Skein.IsSeparatedArcs.comp`: a subfamily of a separated family, listed without repetition,
  is separated along the restricted relation.
* `Skein.arcBandSet_succAbove`, `Skein.bandEnds_succAbove`: the rectangles and the ends of a
  family are those of one member and those of the others.
* `Skein.StatedTangle.isotopicB_stack_of_forall_le`: a tangle cut by a level into two tangles
  is isotopic to their stack.
* `Skein.StatedSkein.mk_verticalBand_eq_mul_of_forall_lt`: a vertical band above all the others
  is a left factor of the class of the family.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- A subfamily of a separated family of vertical bands, listed without repetition, is separated
along the restriction of the relation. -/
theorem IsSeparatedArcs.comp {S : Type*} {m k : ℕ} {γ : Fin m → ℝ → S} {η : Fin m → ℝ → ℝ}
    {ρ : ℝ} {below : Fin m → Fin m → Prop} (h : IsSeparatedArcs γ η ρ below) {e : Fin k → Fin m}
    (he : Function.Injective e) :
    IsSeparatedArcs (fun i => γ (e i)) (fun i => η (e i)) ρ fun i i' => below (e i) (e i') where
  injOn i := h.injOn (e i)
  below_or_below i i' hne := h.below_or_below (e i) (e i') (he.ne hne)
  add_lt i i' := h.add_lt (e i) (e i')

section Split

variable {M : Type*} {L : Type*} {m : ℕ}

/-- The rectangles of a family are the rectangle of the index `j₀` and the rectangles of the
other indices. -/
theorem arcBandSet_succAbove (a : Fin (m + 1) → ℝ × ℝ → M) (j₀ : Fin (m + 1)) :
    arcBandSet a = arcBandSet (fun _ : Fin 1 => a j₀) ∪
      arcBandSet fun j : Fin m => a (j₀.succAbove j) := by
  ext p
  simp only [arcBandSet, mem_union, mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    rcases eq_or_ne j j₀ with rfl | hne
    · exact Or.inl ⟨0, hj⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      exact Or.inr ⟨k, hj⟩
  · rintro (⟨-, hj⟩ | ⟨j, hj⟩)
    · exact ⟨j₀, hj⟩
    · exact ⟨j₀.succAbove j, hj⟩

/-- The ends of a family of rectangles with a given label are those of the rectangle of the
index `j₀` and those of the rectangles of the other indices. -/
theorem bandEnds_succAbove (a : Fin (m + 1) → ℝ × ℝ → M) (σ : Fin (m + 1) → Bool → L)
    (j₀ : Fin (m + 1)) (l : L) :
    bandEnds a σ l = bandEnds (fun _ : Fin 1 => a j₀) (fun _ => σ j₀) l ∪
      bandEnds (fun j : Fin m => a (j₀.succAbove j)) (fun j => σ (j₀.succAbove j)) l := by
  ext p
  simp only [bandEnds, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨j, s, hs, hj⟩
    rcases eq_or_ne j j₀ with rfl | hne
    · exact Or.inl ⟨0, s, hs, hj⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      exact Or.inr ⟨k, s, hs, hj⟩
  · rintro (⟨-, s, hs, hj⟩ | ⟨j, s, hs, hj⟩)
    · exact ⟨j₀, s, hs, hj⟩
    · exact ⟨j₀.succAbove j, s, hs, hj⟩

end Split

section Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*}

/-- **A tangle cut by a level is isotopic to a stack.**  Let the stated tangle `T` be the union
of the stated tangles `T₁` and `T₂`, ends and labels included, and suppose that all the points
of `T₁` have heights at least `b` and all the points of `T₂` heights at most `a`, where
`a < b`.  Then `T` is isotopic to the stack of `T₁` above `T₂`. -/
theorem StatedTangle.isotopicB_stack_of_forall_le {T T₁ T₂ : StatedTangle I X L} {a b : ℝ}
    (hab : a < b) (hT : T.1 = (T₁.1.1 ∪ T₂.1.1, fun l => T₁.1.2 l ∪ T₂.1.2 l))
    (h₁ : ∀ p ∈ T₁.1.1, b ≤ p.2) (h₂ : ∀ p ∈ T₂.1.1, p.2 ≤ a) :
    T.IsotopicB (T₁.stack T₂) := by
  obtain ⟨ψ, hψ, hdψ, hψdown, hψup⟩ := Height.exists_contDiff_down_up hab
  have hup : ∀ A ⊆ T₁.1.1, Prod.map (id : S → S) ψ '' A = Prod.map (id : S → S) Height.up '' A :=
    fun A hA => image_congr fun p hp => Prod.ext rfl (hψup p.2 (h₁ p (hA hp)))
  have hdown : ∀ A ⊆ T₂.1.1,
      Prod.map (id : S → S) ψ '' A = Prod.map (id : S → S) Height.down '' A :=
    fun A hA => image_congr fun p hp => Prod.ext rfl (hψdown p.2 (h₂ p (hA hp)))
  refine StatedTangle.isotopicB_of_heightChange hψ hdψ (Prod.ext ?_ (funext fun l => ?_))
  · show Prod.map id Height.up '' T₁.1.1 ∪ Prod.map id Height.down '' T₂.1.1 =
      Prod.map id ψ '' T.1.1
    rw [hT, image_union, hup _ subset_rfl, hdown _ subset_rfl]
  · show Prod.map id Height.up '' T₁.1.2 l ∪ Prod.map id Height.down '' T₂.1.2 l =
      Prod.map id ψ '' T.1.2 l
    rw [hT, image_union, hup _ fun p hp => (T₁.ends_subset_inter_boundary l hp).1,
      hdown _ fun p hp => (T₂.ends_subset_inter_boundary l hp).1]

end Level

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **A vertical band above all the others is a left factor.**  Let the vertical bands of
half-width `ρ > 0` over the arcs `γ j`, with the continuous heights `η j`, parametrise a stated
tangle of the surface `S`, and let the band of the arc `j₀` lie wholly above the bands of all
the other arcs.  Then, for any states `σ`, the class of the family in the stated skein algebra
is the product of the class of the band of `j₀` alone and the class of the family of the other
bands, each with its own heights, half-width and states (the first factor of a product is
above).  The arcs may cross: nothing is asked of them beyond the parametrisation. -/
theorem StatedSkein.mk_verticalBand_eq_mul_of_forall_lt (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (r : Rˣ) {m : ℕ} {γ : Fin (m + 1) → ℝ → S}
    {η : Fin (m + 1) → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hη : ∀ j, ContinuousOn (η j) (Icc 0 1))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (σ : Fin (m + 1) → Bool → ℤˣ) (j₀ : Fin (m + 1))
    (htop : ∀ j, j ≠ j₀ → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j τ + ρ < η j₀ τ' - ρ) :
    StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
      StatedSkein.mk o R r (StatedTangle.ofParam
        (h.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => j₀)
          fun i i' _ => Subsingleton.elim i i') fun _ : Fin 1 => σ j₀) *
      StatedSkein.mk o R r (StatedTangle.ofParam
        (h.reindex (e := id) Function.injective_id (Fin.succAbove_right_injective (p := j₀)))
        fun j : Fin m => σ (j₀.succAbove j)) := by
  have h01 : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  -- the lowest point of the core of the band `j₀` and the highest points of the other cores
  obtain ⟨τ₁, hτ₁, hmin⟩ := isCompact_Icc.exists_isMinOn h01 (hη j₀)
  have hmax : ∀ j : Fin m, ∃ τ ∈ Icc (0 : ℝ) 1, IsMaxOn (η (j₀.succAbove j)) (Icc 0 1) τ :=
    fun j => isCompact_Icc.exists_isMaxOn h01 (hη (j₀.succAbove j))
  choose τ₀ hτ₀ hτ₀max using hmax
  -- a level between the other bands and the band `j₀`
  obtain ⟨a, hab, ha⟩ : ∃ a, a < η j₀ τ₁ - ρ ∧
      ∀ j : Fin m, η (j₀.succAbove j) (τ₀ j) + ρ ≤ a := by
    rcases isEmpty_or_nonempty (Fin m) with he | hne
    · exact ⟨η j₀ τ₁ - ρ - 1, by linarith, fun j => (he.false j).elim⟩
    · obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
        (fun j : Fin m => η (j₀.succAbove j) (τ₀ j) + ρ) Finset.univ_nonempty
      exact ⟨_, htop _ (Fin.succAbove_ne j₀ k) _ (hτ₀ k) τ₁ hτ₁,
        fun j => hk j (Finset.mem_univ j)⟩
  -- without closed components the points of the bands are those of the rectangles
  have hz : ∀ {k : ℕ} (c : Fin 0 → ℝ × ℝ → S × ℝ) (a' : Fin k → ℝ × ℝ → S × ℝ),
      bandSystemSet c a' = arcBandSet a' := fun c a' => by
    obtain rfl : c = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
    exact bandSystemSet_elim0 a'
  rw [StatedSkein.mk_mul_mk]
  refine StatedSkein.mk_eq_of_isotopic (StatedTangle.isotopicB_stack_of_forall_le hab
    (Prod.ext ?_ (funext fun l => ?_)) ?_ ?_)
  · show bandSystemSet _ _ = bandSystemSet _ _ ∪ bandSystemSet _ _
    rw [hz, hz, hz]
    exact arcBandSet_succAbove (fun j => verticalBand (γ j) (η j) ρ) j₀
  · exact bandEnds_succAbove (fun j => verticalBand (γ j) (η j) ρ) σ j₀ l
  · intro p hp
    have hp' : p ∈ bandSystemSet _ _ := hp
    rw [hz] at hp'
    obtain ⟨-, q, hq, rfl⟩ := mem_iUnion.1 hp'
    have h1 : η j₀ τ₁ ≤ η j₀ q.1 := isMinOn_iff.1 hmin q.1 hq.1
    have h2 : -ρ ≤ ρ * q.2 := by nlinarith [hq.2.1]
    show η j₀ τ₁ - ρ ≤ η j₀ q.1 + ρ * q.2
    linarith
  · intro p hp
    have hp' : p ∈ bandSystemSet _ _ := hp
    rw [hz] at hp'
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp'
    have h1 : η (j₀.succAbove j) q.1 ≤ η (j₀.succAbove j) (τ₀ j) :=
      isMaxOn_iff.1 (hτ₀max j) q.1 hq.1
    have h2 : ρ * q.2 ≤ ρ := by nlinarith [hq.2.2]
    show η (j₀.succAbove j) q.1 + ρ * q.2 ≤ a
    linarith [ha j]

end Skein
