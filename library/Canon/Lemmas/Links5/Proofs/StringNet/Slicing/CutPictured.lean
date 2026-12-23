/-
Two stars on the two sides of a straight cut are pictured.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Value.Legs
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.CutMap
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.FromDrawn
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.DoubleStar

/-!
# Two stars on the two sides of a cut

Where a graph is one vertex with straight legs on either side of a line through a piece, it is a
picture of two vertices, whose value is the composite along the line. For the piece is the square
with a wall, in which two such stars can be drawn by slices.

## Main results

* `Links5.StringNet.isStar_comp_cone`: stars and maps that are linear on segments from the centre.
* `Links5.StringNet.isPictured_cut`: two stars on the two sides of a line are pictured.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped ComplexConjugate

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (Leg legsObj castLine oppositeLine glueLines GraphData)
open BordismPresentation.StringNets (IsPiece IsCutLegs lowerSide upperSide flipLeg revFlip
  mem_segment_iff_exists)
open Canon.StringNet (unitSquare)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} {D : GraphData C S} {h : ℂ → S}

/-- A star is one before a map of plates that is linear on the segments from its centre. -/
theorem isStar_comp_cone {A B : Set ℂ} {F : ℂ → ℂ} {a b : ℂ} {q q' : List ℂ} {v : Fin D.numVertices}
    (ha : a ∈ interior A) (hq : ∀ z ∈ q, z ∈ frontier A) (hF : F '' A = B) (hab : F a = b)
    (hl : ∀ p ∈ frontier A, ∀ t ∈ Icc (0 : ℝ) 1,
      F ((1 - t : ℝ) * a + (t : ℝ) * p) = (1 - t : ℝ) * b + (t : ℝ) * F p)
    (e : q.map F = q') (hs : D.IsStar h B v b q') : D.IsStar (h ∘ F) A v a q := by
  subst e hF hab
  obtain ⟨-, -, hlen, hv, hleg, hw, he⟩ := hs
  rw [← image_comp] at hw he
  refine ⟨ha, hq, by simpa using hlen, hv, fun i k z hk hz => ?_, hw, fun e t ht het => ?_⟩
  · obtain ⟨ψ, h0, hm, hc, hI, hg⟩ := hleg i k (F z) hk (by simp [hz])
    refine ⟨ψ, h0, hm, hc, hI, fun t ht => (hg t ht).trans (congrArg h ?_)⟩
    exact (hl z (hq z (List.mem_of_getElem? hz)) t ht).symm
  · obtain ⟨_, hz, w, hw, hwe⟩ := he e t ht het
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
    obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 hw
    exact ⟨z, hz', _, mem_segment_iff_exists.2 ⟨r, hr, rfl⟩,
      (congrArg h (hl z (hq z hz') r hr)).trans hwe⟩

variable [PivotalCategoryB C] [TopologicalSpace S]

attribute [local instance] PivotalCategoryB.toOther

/-- **Two stars on the two sides of a cut are pictured.** -/
theorem isPictured_cut {Q : Set ℂ} (hQ : IsPiece Q) (hh : InjOn h unitSquare) {n : ℂ} {b' : ℝ}
    {V X W : List (Leg C)} (hc : IsCutLegs Q n b' V X W)
    (hfr : ∀ x ∈ V ++ W, x.point ∈ frontier Q) (hnd : ((V ++ W).map Leg.point).Nodup)
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b') {v₁ v₂ : Fin D.numVertices} {z₁ z₂ : ℂ}
    (e₁ : D.ends v₁ = V.map Leg.colour ++ X.map Leg.colour)
    (e₂ : D.ends v₂ = oppositeLine (X.map Leg.colour) ++ W.map Leg.colour)
    (s₁ : D.IsStar h (Q ∩ lowerSide n b') v₁ z₁ ((V ++ X).map Leg.point))
    (s₂ : D.IsStar h (Q ∩ upperSide n b') v₂ z₂ ((revFlip flipLeg X ++ W).map Leg.point)) :
    IsPictured D h Q (V ++ W)
      (glueLines (V.map Leg.colour) (X.map Leg.colour) (W.map Leg.colour)
        (D.vertexColour v₁ ≫ castLine e₁) (D.vertexColour v₂ ≫ castLine e₂) ≫
          castLine (by simp)) := by
  obtain ⟨c, a₁, a₂, y, b, ha₁, ha₂, hy, hb, hbV, hbW, key⟩ := exists_isDrawn_doubleStar (S := S)
    (V.map Leg.colour) (X.map Leg.colour) (W.map Leg.colour)
  simp only [List.length_map] at hy hb hbV hbW key
  obtain ⟨F, hF, hL, hX, i₁, i₂, l₁, l₂⟩ :=
    exists_cutMap hQ hc hfr hnd hl s₁.1 s₂.1 ha₁ ha₂ hy hb hbV hbW
  obtain ⟨hV, hW⟩ := List.append_inj (by rw [← List.map_append, ← List.range_add, hL,
    List.map_append] : (List.range V.length).map (fun i => F ⟨b i, 0⟩) ++
      ((List.range W.length).map (V.length + ·)).map (fun i => F ⟨b i, 0⟩) =
        V.map Leg.point ++ W.map Leg.point) (by simp)
  have hc' : c ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.1.1.trans ha₁.1.2, ha₂.1.1.trans ha₂.1.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have t₁ : D.IsStar (h ∘ F) (Icc 0 c ×ℂ Icc (0 : ℝ) 1) v₁ a₁
      ((List.range V.length).map (fun i : ℕ => (⟨b i, 0⟩ : ℂ)) ++
        (List.range X.length).map fun i : ℕ => (⟨c, y i⟩ : ℂ)) := by
    refine isStar_comp_cone (by rwa [Complex.interior_reProdIm, interior_Icc, interior_Icc])
      (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i hi => ?_,
        List.forall_mem_map.2 fun i hi => ?_⟩) i₁ ?_ l₁ ?_ s₁
    · rw [List.mem_range] at hi
      exact mem_frontier_sides ⟨⟨(hb.1 i (by omega)).1.le, (hbV i hi).le⟩, h0⟩ (by simp)
    · exact mem_frontier_sides ⟨⟨hc'.1.le, le_rfl⟩,
        Ioo_subset_Icc_self (hy.1 i (List.mem_range.1 hi))⟩ (by simp)
    · simpa using l₁ ⟨c, 0⟩ (mem_frontier_sides ⟨⟨hc'.1.le, le_rfl⟩, h0⟩ (by simp)) 0 h0
    · rw [List.map_append, List.map_append, ← hV, ← hX, List.map_map, List.map_map]
      rfl
  have t₂ : D.IsStar (h ∘ F) (Icc c 1 ×ℂ Icc (0 : ℝ) 1) v₂ a₂
      (((List.range X.length).map fun i : ℕ => (⟨c, y i⟩ : ℂ)).reverse ++
        (List.range W.length).map fun i : ℕ => (⟨b (V.length + i), 0⟩ : ℂ)) := by
    refine isStar_comp_cone (by rwa [Complex.interior_reProdIm, interior_Icc, interior_Icc])
      (List.forall_mem_append.2 ⟨fun z hz => ?_, List.forall_mem_map.2 fun i hi => ?_⟩) i₂ ?_ l₂ ?_
      s₂
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
      exact mem_frontier_sides ⟨⟨le_rfl, hc'.2.le⟩,
        Ioo_subset_Icc_self (hy.1 i (List.mem_range.1 hi))⟩ (by simp)
    · rw [List.mem_range] at hi
      exact mem_frontier_sides ⟨⟨(hbW i hi).le, (hb.1 _ (by omega)).2.le⟩, h0⟩ (by simp)
    · simpa using l₂ ⟨c, 0⟩ (mem_frontier_sides ⟨⟨le_rfl, hc'.2.le⟩, h0⟩ (by simp)) 0 h0
    · have hf : (revFlip flipLeg X).map Leg.point = (X.map Leg.point).reverse := by
        simp [revFlip, comp_def, List.map_reverse]
      rw [List.map_append, List.map_append, hf, ← hW, ← hX, List.map_reverse, List.map_map,
        List.map_map, List.map_map]
      rfl
  obtain ⟨N, hN, hv⟩ := key D (h ∘ F) v₁ v₂ e₁ e₂
    (hh.comp hF.injOn fun z hz => hQ.subset (hF.mapsTo hz)) t₁ t₂
  refine hN.isPictured hF (by simp) (fun i x hx => ?_) hv
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have h1 := List.getElem_of_eq hL (i := i) (by simpa using hi)
  rwa [List.getElem_map, List.getElem_map, List.getElem_range] at h1

end Links5.StringNet

end
