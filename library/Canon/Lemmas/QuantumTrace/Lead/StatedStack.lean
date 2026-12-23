/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.PieceEx
import Canon.Lemmas.QuantumTrace.Lead.PieceIso
import Canon.Lemmas.QuantumTrace.Lead.PieceStack
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle
import Canon.Lemmas.QuantumTrace.Unique.FanTrace

/-!
# Stacks of stated vertical arcs of the model triangle

A family of vertical bands over pairwise disjoint regular arcs, with any states at the ends
(`Skein.IsStatedArcFamily`), is the family with all states `+` relabelled.  If the bands lie one
above the other, the class of the family in the stated skein algebra is the product of the
classes of the single arcs, the top one first.  In the model triangle an arc which joins two
different sides is a corner generator, so the class of a stack of such arcs is the image of a
word in the corner generators under the presentation by the corner arcs.  The same holds when
the heights order the ends on every side of the triangle as the indices of the arcs.

## Main definitions

* `Skein.IsStatedArcFamily T α η r σ`: the stated tangle `T` is the family of vertical bands of
  half-width `r` over the arcs `α j`, with the heights `η j` and the states `σ j` at the ends.
* `Skein.arcGen a b ε ε'`: the corner generator of an arc from the side `a`, with the state `ε`,
  to the side `b`, with the state `ε'`.

## Main results

* `Skein.isTangleParam_verticalBand_of_slab`: vertical bands in disjoint slabs form a boundary
  tangle, even when the arcs under them cross.
* `Skein.mk_ofParam_verticalBand_eq_mul`: peeling the top band off a stack.
* `Skein.IsStatedArcFamily.mk_eq_gen`: one arc which joins two different sides of the model
  triangle is a corner generator.
* `Skein.mk_ofParam_verticalBand_eq_wordProd_of_slab`,
  `Skein.IsStatedArcFamily.mk_eq_wordProd_of_slab`: a stack in disjoint slabs is the word of its
  corner generators, the top one first.
* `Skein.IsStatedArcFamily.mk_eq_wordProd`: the same for a family of pairwise disjoint arcs
  whose ends are ordered by height as the indices of the arcs on every side.
-/

open scoped Manifold ContDiff
open Set Surface

universe u

noncomputable section

namespace Skein

/-- The stated tangle `T` of the surface `D` is a *family of vertical arcs with the states `σ`*:
the stated tangle of the vertical bands of half-width `r > 0` over the pairwise disjoint regular
arcs `α j`, with the smooth heights `η j`; the end `t = 0` of the arc `j` has the state
`σ j false` and its end `t = 1` the state `σ j true`.  The arcs and the heights matter on
`[0, 1]` only. -/
def IsStatedArcFamily {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] (T : StatedSurfaceTangle (𝓡∂ 2) D) {m : ℕ} (α : Fin m → ℝ → D)
    (η : Fin m → ℝ → ℝ) (r : ℝ) (σ : Fin m → Bool → ℤˣ) : Prop :=
  0 < r ∧
  (∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α j) (Icc 0 1)) ∧
  (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (α j) (Icc 0 1) t ≠ 0) ∧
  (∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) ∧
  (∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, α j t = α j' t' → j = j' ∧ t = t') ∧
  ∃ h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary D) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (α j) (η j) r,
    T = StatedTangle.ofParam h σ

/-- The corner generator of an arc of the triangle from the side `a`, where its state is `ε`, to
the side `b`, where its state is `ε'`: the generator `(b, ε, ε')` if `a = b + 1`, the arc being
read in the direction of the generator, and `(a, ε', ε)` otherwise. -/
def arcGen (a b : Fin 3) (ε ε' : ℤˣ) : TriangleGen :=
  if a = b + 1 then (b, ε, ε') else (a, ε', ε)

/-- The corner generator of an arc from the side `k + 1` to the side `k` is `(k, ε, ε')`. -/
theorem arcGen_add_one (k : Fin 3) (ε ε' : ℤˣ) : arcGen (k + 1) k ε ε' = (k, ε, ε') :=
  if_pos rfl

/-- The corner generator of an arc from the side `k` to the side `k + 1` is `(k, ε', ε)`. -/
theorem arcGen_self_add_one (k : Fin 3) (ε ε' : ℤˣ) : arcGen k (k + 1) ε ε' = (k, ε', ε) := by
  have h : ∀ k : Fin 3, k ≠ k + 1 + 1 := by decide
  exact if_neg (h k)

section General

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {m : ℕ} {T T' : StatedSurfaceTangle (𝓡∂ 2) D} {α : Fin m → ℝ → D}
  {η η' : Fin m → ℝ → ℝ} {r r' : ℝ} {σ : Fin m → Bool → ℤˣ}

namespace IsPlusArcFamily

/-- The bands of a family of vertical arcs with all states `+` carry a family of vertical arcs
with any given states. -/
theorem exists_isStatedArcFamily (hT : IsPlusArcFamily T α η r) (σ : Fin m → Bool → ℤˣ) :
    ∃ T' : StatedSurfaceTangle (𝓡∂ 2) D, IsStatedArcFamily T' α η r σ := by
  obtain ⟨hr, h1, h2, h3, h4, h, -⟩ := hT
  exact ⟨_, hr, h1, h2, h3, h4, h, rfl⟩

end IsPlusArcFamily

namespace IsStatedArcFamily

/-- The bands of a family of vertical arcs carry the family with all states `+`. -/
theorem exists_isPlusArcFamily (hT : IsStatedArcFamily T α η r σ) :
    ∃ T' : StatedSurfaceTangle (𝓡∂ 2) D, IsPlusArcFamily T' α η r := by
  obtain ⟨hr, h1, h2, h3, h4, h, -⟩ := hT
  exact ⟨_, hr, h1, h2, h3, h4, h, rfl⟩

/-- **The class of a family of vertical arcs depends only on the orders of the heights of the
ends.**  Two families of vertical arcs over the same arcs, with the same states, whose heights
order the ends over every connected component of the boundary in the same way, are isotopic. -/
theorem isotopicB (hT : IsStatedArcFamily T α η r σ) (hT' : IsStatedArcFamily T' α η' r' σ)
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary D) (α p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary D) (α q.1 (endParam q.2)) →
      (arcEndHeight η p < arcEndHeight η q ↔ arcEndHeight η' p < arcEndHeight η' q)) :
    T.IsotopicB T' := by
  obtain ⟨hr, hα, hα', hη, hinj, h, rfl⟩ := hT
  obtain ⟨hr', -, -, hη', -, h', rfl⟩ := hT'
  exact isotopicB_ofParam_verticalBand_of_order hr hr' hα hα' hη hη' hinj h h' hord _

/-- **A family of vertical arcs with prescribed end heights.**  Over the arcs of a family of
vertical arcs there is a family with the same states and any prescribed end heights which are
different for different ends over one connected component of the boundary; its heights are
affine in the parameter of each arc. -/
theorem exists_affine (hT : IsStatedArcFamily T α η r σ) (g : Fin m × Bool → ℝ)
    (hg : ∀ p q : Fin m × Bool, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary D) (α p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary D) (α q.1 (endParam q.2)) → g p ≠ g q) :
    ∃ (T' : StatedSurfaceTangle (𝓡∂ 2) D) (r' : ℝ), r' ≤ 1 ∧
      IsStatedArcFamily T' α (fun j τ => (1 - τ) * g (j, false) + τ * g (j, true)) r' σ := by
  obtain ⟨T₀, hT₀⟩ := hT.exists_isPlusArcFamily
  obtain ⟨T₁, r', hr', hT₁⟩ := hT₀.exists_affine g hg
  obtain ⟨T', hT'⟩ := hT₁.exists_isStatedArcFamily σ
  exact ⟨T', r', hr', hT'⟩

end IsStatedArcFamily

omit [IsManifold (𝓡∂ 2) ∞ D] in
/-- **Vertical bands in disjoint slabs form a boundary tangle.**  Let the arcs `α j` be regular
and injective on `[0, 1]`, meet the boundary of the surface exactly at their two ends, and let
the two ends of each arc lie in different components of the boundary.  If the vertical bands of
half-width `r` over the arcs, with the heights `η j`, lie one above the other in the order of
their indices, they form a boundary tangle; the arcs under different bands may cross. -/
theorem isTangleParam_verticalBand_of_slab (hr : 0 < r)
    (hα : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α j) (Icc 0 1))
    (hα' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (α j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hinj : ∀ j, InjOn (α j) (Icc 0 1))
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α j t ∈ (𝓡∂ 2).boundary D ↔ t = 0 ∨ t = 1))
    (hcomp : ∀ j, connectedComponentIn ((𝓡∂ 2).boundary D) (α j 0) ≠
      connectedComponentIn ((𝓡∂ 2).boundary D) (α j 1))
    (hslab : ∀ j j' : Fin m, j < j' → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j τ + r < η j' τ' - r) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary D) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (α j) (η j) r := by
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> simp
  -- two different bands are further apart than their widths
  have hgap : ∀ j j' : Fin m, j ≠ j' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      r + r < |η j t - η j' t'| := by
    intro j j' hjj' t ht t' ht'
    rcases lt_or_gt_of_ne hjj' with hlt | hlt
    · have := hslab j j' hlt t ht t' ht'
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    · have := hslab j' j hlt t' ht' t ht
      rw [abs_of_pos (by linarith)]
      linarith
  refine isTangleParam_verticalArcs (r := fun _ => r) (isBandFamily_fin_zero _ _) ?_ hα hα' hη
    (fun _ => hr) (fun j j' t ht t' ht' e => ?_) hbd
    (fun j => ⟨(hbd j 0 (by simp)).2 (Or.inl rfl), (hbd j 1 (by simp)).2 (Or.inr rfl)⟩)
    fun j j' t ht t' ht' e => ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · by_cases hjj' : j = j'
    · subst hjj'
      exact Or.inl ⟨rfl, hinj j ht ht' e⟩
    · exact Or.inr (hgap j j' hjj' t ht t' ht')
  · by_cases hjj' : j = j'
    · subst hjj'
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd e (hcomp j)
      · exact absurd e.symm (hcomp j)
      · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (hgap j j' hjj' t (h01 t ht) t' (h01 t' ht'))

end General

section Peel

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {m : ℕ} {α : Fin (m + 1) → ℝ → D} {η : Fin (m + 1) → ℝ → ℝ} {r : ℝ}
  {σ : Fin (m + 1) → Bool → ℤˣ} {T : StatedSurfaceTangle (𝓡∂ 2) D}

variable (o : Manifold.Orientation (𝓡∂ 2) D) (R : Type*) [CommRing R] (r₀ : Rˣ)

/-- **Peeling the top band off a stack of vertical bands.**  If the last band of a family of
vertical bands which is a boundary tangle lies above all the other bands, the class of the
family, with any states, is the product of the class of the last band and the class of the
others (the first factor of a product is above).  The arcs under different bands may cross. -/
theorem mk_ofParam_verticalBand_eq_mul (hr : 0 < r) (hη : ∀ j, ContinuousOn (η j) (Icc 0 1))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary D) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (α j) (η j) r)
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary D) (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => verticalBand (α (Fin.last m)) (η (Fin.last m)) r)
    (h₂ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary D) (fun i : Fin 0 => i.elim0)
      fun j : Fin m => verticalBand (α j.castSucc) (η j.castSucc) r)
    (σ : Fin (m + 1) → Bool → ℤˣ)
    (htop : ∀ j : Fin m, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j.castSucc τ + r < η (Fin.last m) τ' - r) :
    StatedSkein.mk o R r₀ (StatedTangle.ofParam h σ) =
      StatedSkein.mk o R r₀ (StatedTangle.ofParam h₁ fun _ : Fin 1 => σ (Fin.last m)) *
        StatedSkein.mk o R r₀ (StatedTangle.ofParam h₂ fun j : Fin m => σ j.castSucc) := by
  have hcont := hη
  -- a level under the last band and a level over the others
  obtain ⟨τ₁, hτ₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hcont (Fin.last m))
  have hmax : ∀ j : Fin m, ∃ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j.castSucc τ' ≤ η j.castSucc τ := fun j => by
    obtain ⟨τ, hτ, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (hcont j.castSucc)
    exact ⟨τ, hτ, fun τ' hτ' => isMaxOn_iff.1 h τ' hτ'⟩
  choose τ₀ hτ₀ hτ₀max using hmax
  obtain ⟨a, hab, ha⟩ : ∃ a, a < η (Fin.last m) τ₁ - r ∧
      ∀ j : Fin m, η j.castSucc (τ₀ j) + r ≤ a := by
    rcases isEmpty_or_nonempty (Fin m) with he | hne
    · exact ⟨η (Fin.last m) τ₁ - r - 1, by linarith, fun j => (he.false j).elim⟩
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ
        (fun j : Fin m => η j.castSucc (τ₀ j) + r) Finset.univ_nonempty
      exact ⟨_, htop j₀ _ (hτ₀ j₀) τ₁ hτ₁, fun j => hj₀ j (Finset.mem_univ j)⟩
  obtain ⟨ψ, hψ, hdψ, hψdown, hψup⟩ := Height.exists_contDiff_down_up hab
  -- the heights of the points of the last band and of the other bands
  have hhigh : ∀ p ∈ arcBandSet (fun _ : Fin 1 => verticalBand (α (Fin.last m))
      (η (Fin.last m)) r), η (Fin.last m) τ₁ - r ≤ p.2 := by
    intro p hp
    obtain ⟨-, q, hq, rfl⟩ := mem_iUnion.1 hp
    have h1 : η (Fin.last m) τ₁ ≤ η (Fin.last m) q.1 := isMinOn_iff.1 hmin q.1 hq.1
    have h2 : -r ≤ r * q.2 := by nlinarith [hq.2.1]
    change η (Fin.last m) τ₁ - r ≤ η (Fin.last m) q.1 + r * q.2
    linarith
  have hlow : ∀ p ∈ arcBandSet (fun j : Fin m => verticalBand (α j.castSucc) (η j.castSucc) r),
      p.2 ≤ a := by
    intro p hp
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    have h1 : η j.castSucc q.1 ≤ η j.castSucc (τ₀ j) := hτ₀max j q.1 hq.1
    have h2 : r * q.2 ≤ r := by nlinarith [hq.2.2]
    change η j.castSucc q.1 + r * q.2 ≤ a
    linarith [ha j]
  have hup : ∀ A' ⊆ arcBandSet (fun _ : Fin 1 => verticalBand (α (Fin.last m))
      (η (Fin.last m)) r),
      Prod.map (id : D → D) ψ '' A' = Prod.map (id : D → D) Height.up '' A' := fun A' hA' =>
    image_congr fun p hp => Prod.ext rfl (hψup p.2 (hhigh p (hA' hp)))
  have hdown : ∀ A' ⊆ arcBandSet (fun j : Fin m => verticalBand (α j.castSucc)
      (η j.castSucc) r),
      Prod.map (id : D → D) ψ '' A' = Prod.map (id : D → D) Height.down '' A' := fun A' hA' =>
    image_congr fun p hp => Prod.ext rfl (hψdown p.2 (hlow p (hA' hp)))
  have key : (StatedTangle.ofParam h σ).IsotopicB
      ((StatedTangle.ofParam h₁ fun _ : Fin 1 => σ (Fin.last m)).stack
        (StatedTangle.ofParam h₂ fun j : Fin m => σ j.castSucc)) := by
    refine StatedTangle.isotopicB_of_heightChange hψ hdψ (Prod.ext ?_ (funext fun l => ?_))
    · change Prod.map id Height.up '' bandSystemSet _ _ ∪
        Prod.map id Height.down '' bandSystemSet _ _ = Prod.map id ψ '' bandSystemSet _ _
      rw [bandSystemSet_elim0, bandSystemSet_elim0, bandSystemSet_elim0,
        arcBandSet_succ (fun j => verticalBand (α j) (η j) r), image_union, hup _ subset_rfl,
        hdown _ subset_rfl]
    · change Prod.map id Height.up '' bandEnds _ (fun _ : Fin 1 => σ (Fin.last m)) l ∪
        Prod.map id Height.down '' bandEnds _ (fun j : Fin m => σ j.castSucc) l =
          Prod.map id ψ '' bandEnds _ σ l
      rw [bandEnds_succ (fun j => verticalBand (α j) (η j) r), image_union,
        hup _ (bandEnds_subset_arcBandSet _ _ l), hdown _ (bandEnds_subset_arcBandSet _ _ l)]
  rw [StatedSkein.mk_mul_mk]
  exact StatedSkein.mk_eq_of_isotopic key

end Peel

section Triangle

variable {R : Type*} [CommRing R] (r₀ : Rˣ)
  {ψ : TriangleAlgebra R r₀ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R r₀}

/-- **A family with one vertical arc is a vertical arc**, from the point over the start of the
arc, at the height of the start, to the point over its end, with the states of the two ends. -/
theorem IsStatedArcFamily.isVerticalArc {D : Type u} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {T : StatedSurfaceTangle (𝓡∂ 2) D} {α : Fin 1 → ℝ → D} {η : Fin 1 → ℝ → ℝ} {r : ℝ}
    {σ : Fin 1 → Bool → ℤˣ} (hT : IsStatedArcFamily T α η r σ) :
    T.IsVerticalArc (α 0 0, η 0 0) (α 0 1, η 0 1) (σ 0 false) (σ 0 true) := by
  obtain ⟨hr, -, -, -, hinj, h, rfl⟩ := hT
  have ea : (fun j : Fin 1 => verticalBand (α j) (η j) r) =
      fun _ : Fin 1 => verticalBand (α 0) (η 0) r := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  have eσ : σ = fun _ b => bif b then σ 0 true else σ 0 false := by
    funext j b
    obtain rfl : j = 0 := Subsingleton.elim _ _
    cases b <;> rfl
  refine ⟨verticalBand (α 0) (η 0) r, ea ▸ h, ?_, fun t _ s _ => rfl,
    fun t _ s _ s' _ hss' => ?_, fun t ht t' ht' e => (hinj 0 0 t ht t' ht' e).2,
    by simp [verticalBand], by simp [verticalBand]⟩
  · refine Prod.ext ?_ ?_
    · change bandSystemSet (fun i : Fin 0 => i.elim0)
        (fun j : Fin 1 => verticalBand (α j) (η j) r) = _
      rw [ea]
    · change bandEnds (fun j : Fin 1 => verticalBand (α j) (η j) r) σ =
        bandEnds (fun _ : Fin 1 => verticalBand (α 0) (η 0) r)
          (fun _ b => bif b then σ 0 true else σ 0 false)
      rw [ea, ← eσ]
  · have := mul_lt_mul_of_pos_left hss' hr
    simpa [verticalBand] using this

/-- **One stated arc around a corner is a generator.**  A single vertical arc of the model
triangle which joins two different sides is a corner generator: its class in the stated skein
algebra is the image of the generator `Skein.arcGen` of its two sides and its two states under
every presentation of that algebra by the corner arcs. -/
theorem IsStatedArcFamily.mk_eq_gen (hψ : IsCornerArcPresentation r₀ ψ)
    {T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}} {α : Fin 1 → ℝ → ModelTriangle.{u}}
    {η : Fin 1 → ℝ → ℝ} {r : ℝ} {σ : Fin 1 → Bool → ℤˣ} (hT : IsStatedArcFamily T α η r σ)
    {a b : Fin 3} (hab : a ≠ b) (h0 : α 0 0 ∈ ModelTriangle.triangulation.{u}.edgeSet a)
    (h1 : α 0 1 ∈ ModelTriangle.triangulation.{u}.edgeSet b) :
    StatedSkein.mk ModelTriangle.orientation R r₀ T =
      ψ (TriangleAlgebra.gen R r₀ (arcGen a b (σ 0 false) (σ 0 true))) := by
  have hcases : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ b = a + 1 := by decide
  have hK := hT.isVerticalArc
  rcases hcases a b with e | rfl | rfl
  · exact absurd e hab
  · rw [arcGen_add_one]
    exact (hψ b _ _ T _ _ hK h0 h1).symm
  · rw [arcGen_self_add_one]
    exact (hψ a _ _ T _ _ hK.symm h1 h0).symm

variable {m : ℕ} {T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
  {α : Fin m → ℝ → ModelTriangle.{u}} {η : Fin m → ℝ → ℝ} {r : ℝ} {σ : Fin m → Bool → ℤˣ}

/-- **A stack of vertical bands in disjoint slabs is the word of its corner generators.**  Let
a family of vertical bands over regular injective arcs of the model triangle be a boundary
tangle, the arc `j` joining the side `a j` to the different side `b j`, and let the bands lie
one above the other in the order of their indices; the arcs under different bands may cross.
Then the class of the family, with any states, in the stated skein algebra is the image, under
the presentation by the corner arcs, of the product of the corner generators of the arcs with
their states, the top one first. -/
theorem mk_ofParam_verticalBand_eq_wordProd_of_slab (hψ : IsCornerArcPresentation r₀ ψ)
    (hr : 0 < r) (hα : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α j) (Icc 0 1))
    (hα' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (α j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hinj : ∀ j, InjOn (α j) (Icc 0 1))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u}) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (α j) (η j) r)
    (σ : Fin m → Bool → ℤˣ) {a b : Fin m → Fin 3} (hab : ∀ j, a j ≠ b j)
    (h0 : ∀ j, α j 0 ∈ ModelTriangle.triangulation.{u}.edgeSet (a j))
    (h1 : ∀ j, α j 1 ∈ ModelTriangle.triangulation.{u}.edgeSet (b j))
    (hslab : ∀ j j' : Fin m, j < j' → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j τ + r < η j' τ' - r) :
    StatedSkein.mk ModelTriangle.orientation.{u} R r₀ (StatedTangle.ofParam h σ) =
      ψ (TriangleAlgebra.wordProd R r₀
        (List.ofFn fun j => arcGen (a j) (b j) (σ j false) (σ j true)).reverse) := by
  induction m with
  | zero =>
    rw [List.ofFn_zero, List.reverse_nil, TriangleAlgebra.wordProd_nil, map_one,
      StatedSkein.one_def]
    congr 1
    refine StatedTangle.eq_empty_of_fst_eq_empty ?_
    change bandSystemSet _ _ = ∅
    rw [bandSystemSet_elim0]
    exact eq_empty_of_forall_notMem fun p hp => (mem_iUnion.1 hp).elim fun j _ => j.elim0
  | succ m ih =>
    have h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u})
        (fun i : Fin 0 => i.elim0)
        fun _ : Fin 1 => verticalBand (α (Fin.last m)) (η (Fin.last m)) r :=
      h.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => Fin.last m)
        fun j j' _ => Subsingleton.elim j j'
    have h₂ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u})
        (fun i : Fin 0 => i.elim0)
        fun j : Fin m => verticalBand (α j.castSucc) (η j.castSucc) r :=
      h.reindex (e := id) Function.injective_id (Fin.castSucc_injective m)
    have hmul := mk_ofParam_verticalBand_eq_mul ModelTriangle.orientation.{u} R r₀ hr
      (fun j => (hη j).continuousOn) h h₁ h₂ σ
      fun j τ hτ τ' hτ' => hslab j.castSucc (Fin.last m) (Fin.castSucc_lt_last j) τ hτ τ' hτ'
    have hT₁ : IsStatedArcFamily (StatedTangle.ofParam h₁ fun _ : Fin 1 => σ (Fin.last m))
        (fun _ : Fin 1 => α (Fin.last m)) (fun _ : Fin 1 => η (Fin.last m)) r
        fun _ : Fin 1 => σ (Fin.last m) :=
      ⟨hr, fun _ => hα _, fun _ => hα' _, fun _ => hη _,
        fun j j' t ht t' ht' e => ⟨Subsingleton.elim j j', hinj _ ht ht' e⟩, h₁, rfl⟩
    have hk := hT₁.mk_eq_gen r₀ hψ (hab (Fin.last m)) (h0 (Fin.last m)) (h1 (Fin.last m))
    have hu := ih (fun j => hα j.castSucc) (fun j => hα' j.castSucc) (fun j => hη j.castSucc)
      (fun j => hinj j.castSucc) h₂ (fun j => σ j.castSucc) (fun j => hab j.castSucc)
      (fun j => h0 j.castSucc) (fun j => h1 j.castSucc)
      fun j j' hjj' => hslab j.castSucc j'.castSucc (Fin.castSucc_lt_castSucc_iff.2 hjj')
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, TriangleAlgebra.wordProd_cons, map_mul, ← hk, ← hu, hmul]

/-- **A stack of stated arcs in disjoint slabs is the word of its corner generators.**  Let the
bands of a family of vertical arcs of the model triangle, the arc `j` joining the side `a j` to
the different side `b j`, lie one above the other in the order of their indices.  Then the class
of the family in the stated skein algebra is the image, under the presentation by the corner
arcs, of the product of the corner generators of the arcs with their states, the top one
first. -/
theorem IsStatedArcFamily.mk_eq_wordProd_of_slab (hψ : IsCornerArcPresentation r₀ ψ)
    (hT : IsStatedArcFamily T α η r σ) {a b : Fin m → Fin 3} (hab : ∀ j, a j ≠ b j)
    (h0 : ∀ j, α j 0 ∈ ModelTriangle.triangulation.{u}.edgeSet (a j))
    (h1 : ∀ j, α j 1 ∈ ModelTriangle.triangulation.{u}.edgeSet (b j))
    (hslab : ∀ j j' : Fin m, j < j' → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j τ + r < η j' τ' - r) :
    StatedSkein.mk ModelTriangle.orientation.{u} R r₀ T =
      ψ (TriangleAlgebra.wordProd R r₀
        (List.ofFn fun j => arcGen (a j) (b j) (σ j false) (σ j true)).reverse) := by
  obtain ⟨hr, hα, hα', hη, hinj, h, rfl⟩ := hT
  exact mk_ofParam_verticalBand_eq_wordProd_of_slab r₀ hψ hr hα hα' hη
    (fun j t ht t' ht' e => (hinj j j t ht t' ht' e).2) h σ hab h0 h1 hslab

/-- **A family of stated arcs with the ends ordered as the indices is the word of its corner
generators.**  Let `T` be a family of vertical arcs of the model triangle, the arc `j` joining
the side `a j` to the different side `b j`, such that on every side of the triangle the end of
an arc of smaller index is lower than the end of an arc of greater index.  Then the class of `T`
in the stated skein algebra is the image, under the presentation by the corner arcs, of the
product of the corner generators of the arcs with their states, the top one first. -/
theorem IsStatedArcFamily.mk_eq_wordProd (hψ : IsCornerArcPresentation r₀ ψ)
    (hT : IsStatedArcFamily T α η r σ) {a b : Fin m → Fin 3} (hab : ∀ j, a j ≠ b j)
    (h0 : ∀ j, α j 0 ∈ ModelTriangle.triangulation.{u}.edgeSet (a j))
    (h1 : ∀ j, α j 1 ∈ ModelTriangle.triangulation.{u}.edgeSet (b j))
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α q.1 (endParam q.2)) →
      p.1 < q.1 → arcEndHeight η p < arcEndHeight η q) :
    StatedSkein.mk ModelTriangle.orientation.{u} R r₀ T =
      ψ (TriangleAlgebra.wordProd R r₀
        (List.ofFn fun j => arcGen (a j) (b j) (σ j false) (σ j true)).reverse) := by
  have := ModelTriangle.triangulation.{u}.t2Space
  have hs : Function.Injective (ModelTriangle.triangulation.{u}.side ()) :=
    IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u}
  -- the two ends of an arc lie on different sides
  have hcomp : ∀ j, connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α j 0) ≠
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α j 1) := fun j =>
    IdealTriangulation.connectedComponentIn_boundary_ne ModelTriangle.triangulation.{u} () hs
      (hab j) (h0 j) (h1 j)
  have hne : ∀ p q : Fin m × Bool, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) (α q.1 (endParam q.2)) →
      p.1 ≠ q.1 := by
    rintro ⟨j, e⟩ ⟨j', e'⟩ hpq hc hjj'
    obtain rfl : j = j' := hjj'
    cases e <;> cases e'
    · exact hpq rfl
    · exact hcomp j (by simpa [endParam] using hc)
    · exact hcomp j (by simpa [endParam] using hc.symm)
    · exact hpq rfl
  -- a family over the same arcs in disjoint slabs
  obtain ⟨T₀, r₁, hr₁', hT₀⟩ := hT.exists_affine (fun p => 3 * ((p.1 : ℕ) : ℝ)) (by
    intro p q hpq hc he
    have : ((p.1 : ℕ) : ℝ) = ((q.1 : ℕ) : ℝ) := mul_left_cancel₀ (by norm_num) he
    exact hne p q hpq hc (Fin.ext (by exact_mod_cast this)))
  have hr₁ : 0 < r₁ := hT₀.1
  have hend : ∀ p : Fin m × Bool,
      arcEndHeight (fun j τ => (1 - τ) * (3 * ((j : ℕ) : ℝ)) + τ * (3 * ((j : ℕ) : ℝ))) p =
        3 * ((p.1 : ℕ) : ℝ) := by
    rintro ⟨j, e⟩
    cases e <;> simp [arcEndHeight, endParam]
  have hiso : T.IsotopicB T₀ := by
    refine hT.isotopicB hT₀ fun p q hc => ?_
    rw [hend p, hend q]
    have hiff : 3 * ((p.1 : ℕ) : ℝ) < 3 * ((q.1 : ℕ) : ℝ) ↔ p.1 < q.1 := by
      rw [Fin.lt_def, ← Nat.cast_lt (α := ℝ)]
      constructor <;> intro h <;> linarith
    rw [hiff]
    refine ⟨fun hlt => ?_, hord p q hc⟩
    by_contra hnot
    by_cases hpq : p = q
    · rw [hpq] at hlt
      exact lt_irrefl _ hlt
    · rcases lt_or_gt_of_ne (hne p q hpq hc) with h' | h'
      · exact hnot h'
      · exact lt_asymm hlt (hord q p hc.symm h')
  rw [StatedSkein.mk_eq_of_isotopic hiso]
  refine hT₀.mk_eq_wordProd_of_slab r₀ hψ hab h0 h1 fun j j' hjj' t ht t' ht' => ?_
  have e1 : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast hjj'
  have e2 : (1 - t) * (3 * ((j : ℕ) : ℝ)) + t * (3 * ((j : ℕ) : ℝ)) = 3 * ((j : ℕ) : ℝ) := by
    ring
  have e3 : (1 - t') * (3 * ((j' : ℕ) : ℝ)) + t' * (3 * ((j' : ℕ) : ℝ)) =
      3 * ((j' : ℕ) : ℝ) := by ring
  change (1 - t) * (3 * ((j : ℕ) : ℝ)) + t * (3 * ((j : ℕ) : ℝ)) + r₁ <
    (1 - t') * (3 * ((j' : ℕ) : ℝ)) + t' * (3 * ((j' : ℕ) : ℝ)) - r₁
  rw [e2, e3]
  linarith

end Triangle

end Skein
