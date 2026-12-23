/-
Invariants of isotopy of ribbon diagrams with surgery ribbons: the colours of the graph, and
whether the surgery ribbons fall into at least three pieces.
-/
import Canon.Lemmas.SurgeredRibbon.Round
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Invariants of isotopy of ribbon diagrams with surgery ribbons

An isotopy of ribbon diagrams with surgery ribbons carries the graph onto the graph with its
colours, so the set of the colours of the ribbons of the graph is an invariant.  It carries the
points of the surgery ribbons, a compact set, injectively onto the points of the surgery
ribbons, so a division of this set into three non-empty closed pieces is carried to such a
division: two round surgery ribbons are not isotopic to three surgery ribbons.

## Main definitions

* `RibbonGraphB.ESRG.Rep.HasThreePieces`: the points of the surgery ribbons are covered by
  three pairwise disjoint closed sets, each of which contains one of them.

## Main results

* `RibbonGraphB.ESRG.Rep.Isotopic.range_colouring_ribbon_eq`: isotopic ribbon diagrams with
  surgery ribbons have the same colours on their graphs.
* `RibbonGraphB.ESRG.Rep.Isotopic.hasThreePieces_iff`: falling into three pieces is an
  invariant of isotopy.
* `RibbonGraphB.ESRG.Rep.hasThreePieces_of_round`: surgery ribbons with two round ribbons in
  two disjoint cubes beside them fall into three pieces.
* `RibbonGraphB.ESRG.Rep.not_hasThreePieces_of_isPreconnected`: surgery ribbons whose points
  form two connected sets do not.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {P : Set C}

namespace ESRG.Rep

/-- An isotopy of ribbon diagrams with surgery ribbons keeps the set of the colours of the
ribbons of the graph. -/
theorem IsIsotopy.range_colouring_ribbon_eq {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {R R' : ESRG.Rep P A B} (h : R.IsIsotopy H R') :
    range R'.graph.colouring.ribbon = range R.graph.colouring.ribbon := by
  obtain ⟨Λ, Λ', E, E', hΛ, hΛ', hE, hE', hH, hg⟩ := h
  rw [R'.graph.range_colouring_ribbon, R.graph.range_colouring_ribbon,
    show R'.graph.figure.1 = (R.graph.figure.map (H 1)).1 from (congrArg Prod.fst hg :)]
  show _ '' (_ '' R.graph.figure.1) = _
  rw [image_image]

/-- Isotopic ribbon diagrams with surgery ribbons have the same set of colours of the ribbons
of their graphs. -/
theorem Isotopic.range_colouring_ribbon_eq {R R' : ESRG.Rep P A B} (h : R.Isotopic R') :
    range R'.graph.colouring.ribbon = range R.graph.colouring.ribbon := by
  induction h with
  | rel R R' h =>
    obtain ⟨H, hH⟩ | ⟨-, hD⟩ := h
    · exact hH.range_colouring_ribbon_eq
    · exact congrArg (fun d => range d.2.ribbon) hD.isDeformationStep.colouring_eq
  | refl R => rfl
  | symm R R' _ ih => exact ih.symm
  | trans R R' R'' _ _ ih ih' => exact ih'.trans ih

/-- The points of the surgery ribbons of `R` fall into at least three pieces: three pairwise
disjoint closed sets cover them, and each of the three contains one of them. -/
def HasThreePieces (R : ESRG.Rep P A B) : Prop :=
  ∃ F₁ F₂ F₃ : Set (ℝ × ℝ × ℝ), IsClosed F₁ ∧ IsClosed F₂ ∧ IsClosed F₃ ∧ Disjoint F₁ F₂ ∧
    Disjoint F₁ F₃ ∧ Disjoint F₂ F₃ ∧
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons ⊆ F₁ ∪ F₂ ∪ F₃ ∧
    (∃ z ∈ R.ribbons, z.1 ∈ F₁) ∧ (∃ z ∈ R.ribbons, z.1 ∈ F₂) ∧ ∃ z ∈ R.ribbons, z.1 ∈ F₃

/-- An isotopy of ribbon diagrams with surgery ribbons keeps the property that the surgery
ribbons fall into at least three pieces. -/
theorem IsIsotopy.hasThreePieces_iff {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R R' : ESRG.Rep P A B}
    (h : R.IsIsotopy H R') : R.HasThreePieces ↔ R'.HasThreePieces := by
  have hr := h.ribbons_eq
  obtain ⟨Λ, Λ', E, E', hΛ, hΛ', hE, hE', hH, hg⟩ := h
  have hc : IsCompact
      ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) := by
    rw [← hΛ.support_eq]
    exact Λ.isCompact_support
  have hsub : (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons ⊆
      E.support := by
    rw [← hΛ.support_eq, Diagram.support_eq_union_of_figure_eq_sup E R.graph Λ hE]
    exact subset_union_right
  have hcont : Continuous (H 1) := (contDiff_slice hH.1 1).continuous
  have hinj := (hH.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).1.mono hsub
  constructor
  · rintro ⟨F₁, F₂, F₃, c₁, c₂, c₃, d₁₂, d₁₃, d₂₃, hcov, ⟨z₁, hz₁, m₁⟩, ⟨z₂, hz₂, m₂⟩,
      ⟨z₃, hz₃, m₃⟩⟩
    have hcl : ∀ F : Set (ℝ × ℝ × ℝ), IsClosed F → IsClosed (H 1 ''
        ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons ∩ F)) :=
      fun F hF => ((hc.inter_right hF).image hcont).isClosed
    have hdj : ∀ F F' : Set (ℝ × ℝ × ℝ), Disjoint F F' → Disjoint
        (H 1 '' ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons ∩ F))
        (H 1 '' ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons ∩ F')) := by
      intro F F' hFF'
      refine disjoint_left.2 ?_
      rintro _ ⟨p, ⟨hp, hpF⟩, rfl⟩ ⟨p', ⟨hp', hpF'⟩, e⟩
      have e' : p' = p := hinj hp' hp e
      exact disjoint_left.1 hFF' hpF (e' ▸ hpF')
    have hmem : ∀ z ∈ R.ribbons, ∀ F : Set (ℝ × ℝ × ℝ), z.1 ∈ F → ∃ z' ∈ R'.ribbons, z'.1 ∈ H 1 ''
        ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons ∩ F) := by
      intro z hz F hF
      refine ⟨(H 1 z.1, fderiv ℝ (H 1) z.1 z.2.1, fderiv ℝ (H 1) z.1 z.2.2), ?_,
        ⟨z.1, ⟨⟨z, hz, rfl⟩, hF⟩, rfl⟩⟩
      rw [hr]
      exact ⟨z, hz, rfl⟩
    refine ⟨_, _, _, hcl F₁ c₁, hcl F₂ c₂, hcl F₃ c₃, hdj _ _ d₁₂, hdj _ _ d₁₃, hdj _ _ d₂₃, ?_,
      hmem z₁ hz₁ F₁ m₁, hmem z₂ hz₂ F₂ m₂, hmem z₃ hz₃ F₃ m₃⟩
    rintro _ ⟨z', hz', rfl⟩
    rw [hr] at hz'
    obtain ⟨z, hz, rfl⟩ := hz'
    have hzS : z.1 ∈ (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons :=
      ⟨z, hz, rfl⟩
    rcases hcov hzS with (h1 | h1) | h1
    · exact Or.inl (Or.inl ⟨z.1, ⟨hzS, h1⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨z.1, ⟨hzS, h1⟩, rfl⟩)
    · exact Or.inr ⟨z.1, ⟨hzS, h1⟩, rfl⟩
  · rintro ⟨F₁, F₂, F₃, c₁, c₂, c₃, d₁₂, d₁₃, d₂₃, hcov, ⟨z₁, hz₁, m₁⟩, ⟨z₂, hz₂, m₂⟩,
      ⟨z₃, hz₃, m₃⟩⟩
    have hmem : ∀ z' ∈ R'.ribbons, ∀ F : Set (ℝ × ℝ × ℝ), z'.1 ∈ F →
        ∃ z ∈ R.ribbons, z.1 ∈ H 1 ⁻¹' F := by
      intro z' hz' F hF
      rw [hr] at hz'
      obtain ⟨z, hz, rfl⟩ := hz'
      exact ⟨z, hz, hF⟩
    refine ⟨H 1 ⁻¹' F₁, H 1 ⁻¹' F₂, H 1 ⁻¹' F₃, c₁.preimage hcont, c₂.preimage hcont,
      c₃.preimage hcont, d₁₂.preimage _, d₁₃.preimage _, d₂₃.preimage _, ?_,
      hmem z₁ hz₁ F₁ m₁, hmem z₂ hz₂ F₂ m₂, hmem z₃ hz₃ F₃ m₃⟩
    rintro _ ⟨z, hz, rfl⟩
    refine hcov ⟨(H 1 z.1, fderiv ℝ (H 1) z.1 z.2.1, fderiv ℝ (H 1) z.1 z.2.2), ?_, rfl⟩
    rw [hr]
    exact ⟨z, hz, rfl⟩

/-- Isotopic ribbon diagrams with surgery ribbons: the surgery ribbons of both fall into at
least three pieces, or those of neither do. -/
theorem Isotopic.hasThreePieces_iff {R R' : ESRG.Rep P A B} (h : R.Isotopic R') :
    R.HasThreePieces ↔ R'.HasThreePieces := by
  induction h with
  | rel R R' h =>
    obtain ⟨H, hH⟩ | ⟨hr, -⟩ := h
    · exact hH.hasThreePieces_iff
    · rw [HasThreePieces, HasThreePieces, hr]
  | refl R => exact Iff.rfl
  | symm R R' _ ih => exact ih.symm
  | trans R R' R'' _ _ ih ih' => exact ih.trans ih'

/-- Surgery ribbons together with two round ribbons, in two disjoint closed cubes that contain
no point of them, fall into at least three pieces. -/
theorem hasThreePieces_of_round {R R' : ESRG.Rep P A B} {q q' : ℝ × ℝ × ℝ} {ρ ρ' : ℝ}
    {k k' : ℤ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (hd : Disjoint (Metric.closedBall q ρ) (Metric.closedBall q' ρ'))
    (hR : Disjoint (Metric.closedBall q ρ ∪ Metric.closedBall q' ρ')
      (R.graph.support ∪ (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons))
    (hr : R'.ribbons = R.ribbons ∪ roundBand q ρ k ∪ roundBand q' ρ' k')
    (h0 : R.ribbons ≠ ∅) : R'.HasThreePieces := by
  obtain ⟨Λ, hΛ⟩ := R.exists_link
  have hcl : IsClosed
      ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) := by
    rw [← hΛ.support_eq]
    exact Λ.isCompact_support.isClosed
  obtain ⟨z₀, hz₀⟩ := nonempty_iff_ne_empty.2 h0
  refine ⟨_, _, _, hcl, Metric.isClosed_closedBall (x := q) (ε := ρ),
    Metric.isClosed_closedBall (x := q') (ε := ρ'),
    (hR.mono subset_union_left subset_union_right).symm,
    (hR.mono subset_union_right subset_union_right).symm, hd, ?_, ⟨z₀, ?_, ⟨z₀, hz₀, rfl⟩⟩,
    ⟨(roundCircle q ρ 0, (1 : ℝ) • roundTangent 0,
      (1 : ℝ) • roundFraming k 0 + (0 : ℝ) • roundTangent 0), ?_,
      roundCircle_mem_closedBall q hρ 0⟩,
    ⟨(roundCircle q' ρ' 0, (1 : ℝ) • roundTangent 0,
      (1 : ℝ) • roundFraming k' 0 + (0 : ℝ) • roundTangent 0), ?_,
      roundCircle_mem_closedBall q' hρ' 0⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hr] at hz
    rcases hz with (hz | hz) | hz
    · exact Or.inl (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inl (Or.inr (fst_mem_closedBall_of_mem_roundBand hρ hz))
    · exact Or.inr (fst_mem_closedBall_of_mem_roundBand hρ' hz)
  · rw [hr]
    exact Or.inl (Or.inl hz₀)
  · rw [hr]
    exact Or.inl (Or.inr ⟨0, 1, 1, 0, one_ne_zero, one_pos, rfl⟩)
  · rw [hr]
    exact Or.inr ⟨0, 1, 1, 0, one_ne_zero, one_pos, rfl⟩

/-- Surgery ribbons whose points form the union of two connected sets do not fall into three
pieces. -/
theorem not_hasThreePieces_of_isPreconnected {R : ESRG.Rep P A B} {T₁ T₂ : Set (ℝ × ℝ × ℝ)}
    (h₁ : IsPreconnected T₁) (h₂ : IsPreconnected T₂)
    (h : (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons = T₁ ∪ T₂) :
    ¬R.HasThreePieces := by
  rintro ⟨F₁, F₂, F₃, c₁, c₂, c₃, d₁₂, d₁₃, d₂₃, hcov, ⟨z₁, hz₁, m₁⟩, ⟨z₂, hz₂, m₂⟩,
    ⟨z₃, hz₃, m₃⟩⟩
  rw [h] at hcov
  -- a connected part lies in one of the three closed sets
  have key : ∀ T : Set (ℝ × ℝ × ℝ), IsPreconnected T → T ⊆ T₁ ∪ T₂ →
      T ⊆ F₁ ∨ T ⊆ F₂ ∨ T ⊆ F₃ := by
    intro T hT hTs
    have hT' : T ⊆ F₁ ∪ (F₂ ∪ F₃) := by
      rw [← union_assoc]
      exact hTs.trans hcov
    have e1 : T ∩ (F₁ ∩ (F₂ ∪ F₃)) = ∅ := by
      rw [inter_union_distrib_left, d₁₂.inter_eq, d₁₃.inter_eq, union_empty, inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hT F₁ (F₂ ∪ F₃) c₁ (c₂.union c₃) hT'
      e1 with h' | h'
    · exact Or.inl h'
    · rcases isPreconnected_iff_subset_of_disjoint_closed.1 hT F₂ F₃ c₂ c₃ h'
        (by rw [d₂₃.inter_eq, inter_empty]) with h'' | h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr h'')
  have hp : ∀ z ∈ R.ribbons, z.1 ∈ T₁ ∨ z.1 ∈ T₂ := fun z hz => by
    have hz' : z.1 ∈ T₁ ∪ T₂ := by
      rw [← h]
      exact ⟨z, hz, rfl⟩
    exact hz'
  have p₁ := hp z₁ hz₁
  have p₂ := hp z₂ hz₂
  have p₃ := hp z₃ hz₃
  have n₁₂ : ∀ p, p ∈ F₁ → p ∈ F₂ → False := fun p hp hp' => disjoint_left.1 d₁₂ hp hp'
  have n₁₃ : ∀ p, p ∈ F₁ → p ∈ F₃ → False := fun p hp hp' => disjoint_left.1 d₁₃ hp hp'
  have n₂₃ : ∀ p, p ∈ F₂ → p ∈ F₃ → False := fun p hp hp' => disjoint_left.1 d₂₃ hp hp'
  have n₂₁ : ∀ p, p ∈ F₂ → p ∈ F₁ → False := fun p hp hp' => n₁₂ p hp' hp
  have n₃₁ : ∀ p, p ∈ F₃ → p ∈ F₁ → False := fun p hp hp' => n₁₃ p hp' hp
  have n₃₂ : ∀ p, p ∈ F₃ → p ∈ F₂ → False := fun p hp hp' => n₂₃ p hp' hp
  -- the two connected parts miss one of the three closed sets
  have fin : ∀ (Fa Fb Fk : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ), T₁ ⊆ Fa → T₂ ⊆ Fb →
      p ∈ T₁ ∨ p ∈ T₂ → p ∈ Fk → (∀ p, p ∈ Fa → p ∈ Fk → False) →
      (∀ p, p ∈ Fb → p ∈ Fk → False) → False := by
    intro Fa Fb Fk p ha hb hp hk na nb
    rcases hp with hp | hp
    · exact na p (ha hp) hk
    · exact nb p (hb hp) hk
  rcases key T₁ h₁ subset_union_left with s | s | s <;>
    rcases key T₂ h₂ subset_union_right with t | t | t
  · exact fin F₁ F₁ F₂ z₂.1 s t p₂ m₂ n₁₂ n₁₂
  · exact fin F₁ F₂ F₃ z₃.1 s t p₃ m₃ n₁₃ n₂₃
  · exact fin F₁ F₃ F₂ z₂.1 s t p₂ m₂ n₁₂ n₃₂
  · exact fin F₂ F₁ F₃ z₃.1 s t p₃ m₃ n₂₃ n₁₃
  · exact fin F₂ F₂ F₁ z₁.1 s t p₁ m₁ n₂₁ n₂₁
  · exact fin F₂ F₃ F₁ z₁.1 s t p₁ m₁ n₂₁ n₃₁
  · exact fin F₃ F₁ F₂ z₂.1 s t p₂ m₂ n₃₂ n₁₂
  · exact fin F₃ F₂ F₁ z₁.1 s t p₁ m₁ n₃₁ n₂₁
  · exact fin F₃ F₃ F₁ z₁.1 s t p₁ m₁ n₃₁ n₃₁

end ESRG.Rep

end RibbonGraphB
