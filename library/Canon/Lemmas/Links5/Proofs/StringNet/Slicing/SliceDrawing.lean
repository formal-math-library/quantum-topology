/-
Legs joined by straight pieces.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.SegmentLegs
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.GermLegs

/-!
# Legs joined by straight pieces

In a disc in which a graph consists of straight pieces two legs are joined by one piece, or by two
pieces with a bend between them.

## Main results

* `Links5.StringNet.IsMadeOf.isJoined`: legs joined by one piece.
* `Links5.StringNet.IsMadeOf.isJoined_of_bend`: legs joined by two pieces.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets
open Canon.StringNet.SlicedNet (Segment endSegment)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {h : ℂ → S} {𝓢 : List (Segment C)}

/-- The part of an edge along a piece. -/
theorem IsMadeOf.exists_part {G : GraphData C S} (hM : IsMadeOf G h 𝓢) {s : Segment C}
    (hs : s ∈ 𝓢) : ∃ e, ∃ τ₀ ∈ Icc (0 : ℝ) 1, ∃ τ₁ ∈ Icc (0 : ℝ) 1, τ₀ < τ₁ ∧
      G.edge e τ₀ = h s.start ∧ G.edge e τ₁ = h s.finish ∧
        G.edge e '' Icc τ₀ τ₁ ⊆ h '' unitSquare := by
  obtain ⟨e, φ, -, hm, hc, hI, he⟩ := hM.segment s hs
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  refine ⟨e, φ 0, hI h0, φ 1, hI h1, hm h0 h1 zero_lt_one, (he 0 h0).trans ?_,
    (he 1 h1).trans ?_, ?_⟩
  · simp [Segment.path]
  · simp [Segment.path]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hc ht
    exact ⟨s.path u, hM.path_mem s hs u hu, (he u hu).symm⟩

/-- **A piece joins the legs at its ends.** -/
theorem IsMadeOf.isJoined {G : GraphData C S} (hM : IsMadeOf G h 𝓢) {x : Leg C} {p : ℂ}
    (hs : endSegment p x.point x.colour ∈ 𝓢) :
    IsJoined G h unitSquare x ⟨p, opposite x.colour⟩ := by
  obtain ⟨e, τ₀, h₀, τ₁, h₁, hlt, e₀, e₁, hsub⟩ := hM.exists_part hs
  refine ⟨rfl, e, τ₀, h₀, τ₁, h₁, hlt, e₀.trans ?_, e₁.trans ?_, hsub⟩ <;>
    obtain ⟨q, X, _ | _⟩ := x <;> rfl

variable [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S}

/-- **Two pieces with a bend between them join two legs.** -/
theorem IsMadeOf.isJoined_of_bend {G : ColouredGraph C σ U'} (hM : IsMadeOf G.toGraphData h 𝓢)
    {x y : Leg C} {p : ℂ} (hc : y.colour = opposite x.colour)
    (hx : endSegment p x.point x.colour ∈ 𝓢) (hy : endSegment p y.point y.colour ∈ 𝓢)
    (hv : ∀ v, G.vertex v ≠ h p) : IsJoined G.toGraphData h unitSquare x y := by
  obtain ⟨e, τ₀, h₀, τ₁, h₁, hlt, e₀, e₁, hsub⟩ := hM.exists_part hx
  obtain ⟨e', τ₂, h₂, τ₃, h₃, hlt', e₂, e₃, hsub'⟩ := hM.exists_part hy
  refine ⟨hc, ?_⟩
  obtain ⟨q, X, _ | _⟩ := x <;> obtain ⟨q', X', b⟩ := y <;> simp only [opposite, Bool.not_false,
    Bool.not_true, Prod.mk.injEq] at hc <;> obtain ⟨rfl, rfl⟩ := hc <;>
    simp only [endSegment, cond_true, cond_false, Segment.start, Segment.finish] at *
  · -- from `x` to the bend and on to `y`
    obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G (mem_Ioo_of_edge_eq G h₁ e₁ hv) h₂ (e₁.trans e₂.symm)
    refine ⟨_, τ₀, h₀, τ₃, h₃, hlt.trans hlt', e₀, e₃, ?_⟩
    rw [← Icc_union_Icc_eq_Icc hlt.le hlt'.le, image_union]
    exact union_subset hsub hsub'
  · obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G (mem_Ioo_of_edge_eq G h₃ e₃ hv) h₀ (e₃.trans e₀.symm)
    refine ⟨_, τ₂, h₂, τ₁, h₁, hlt'.trans hlt, e₂, e₁, ?_⟩
    rw [← Icc_union_Icc_eq_Icc hlt'.le hlt.le, image_union]
    exact union_subset hsub' hsub

end Links5.StringNet
