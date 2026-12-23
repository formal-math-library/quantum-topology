/-
The orientation of the surfaces of a cut region, seen on their filled triangles.
-/
import Canon.Lemmas.Combinatorics.FinePattern.OrientedSubdivision
import Canon.Lemmas.Manifold3.Pattern.CutRegionCells
import Canon.Lemmas.Manifold3.Pattern.CutRegionSymmetry

/-!
# Orientation on the filled surfaces

With the deleted edges put back and following labels taken as adjacent every cell at a face of the
region is a triangle or two.  If the orientation of the surfaces is coherent and the boundary runs
along it, the sign on the surfaces orients these triangles: it is opposite on the two readings of
one of them and on the two of them at one edge.

## Main definitions and results

* `Manifold3.Pattern.CutRegion.IsOriented`, `Manifold3.Pattern.CutRegion.filled`.
* `Manifold3.Pattern.CutRegion.surfaceSign_swap`.
* `Manifold3.Pattern.CutRegion.IsOriented.surfaceSign_opposite`.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- The orientation of the surfaces is coherent and the boundary runs along it. -/
structure IsOriented : Prop where
  /-- Two positive triangles never share an edge in one direction. -/
  coherent : ∀ a b c d, S.positive a b c → S.positive a b d → c = d
  /-- Every edge of the boundary is followed by a positive triangle. -/
  next_positive : ∀ y, ∃ c, S.positive (S.region.bd y) (S.region.bd (S.region.next y)) c

/-- The surfaces filled in: no edge deleted, labels adjacent to those that follow them. -/
abbrev filled : SimpleGraph ((F ⊕ L) ⊕ S.region.Face) :=
  attach S.relaxGraph S.region.fineRegion.graph S.region.faceBoundary
    (doublePerm S.region.fineRegion.next) (S.region.faceLabel S.label)

/-- The model is part of the filled surfaces. -/
theorem model_le_filled : S.model ≤ S.filled :=
  attach_mono S.labelGraph_le_relaxGraph (SimpleGraph.deleteEdges_le _)

/-- The orientation of the fine pattern is one. -/
theorem isOrientation_facePositive :
    FinePattern.IsOrientation (cliques S.region.fineRegion.graph) S.facePositive :=
  isOrientation_finePositive (isOrientation_finePositive (isOrientation_finePositive S.isOrientation))

variable {S}

/-- The fine orientation is coherent. -/
theorem IsOriented.facePositive_coherent (hor : S.IsOriented) {p q r r' : S.region.Face}
    (h : S.facePositive p q r) (h' : S.facePositive p q r') : r = r' :=
  finePositive_coherent (isOrientation_finePositive (isOrientation_finePositive S.isOrientation))
    (fun _ _ _ _ => finePositive_coherent (isOrientation_finePositive S.isOrientation)
      fun _ _ _ _ => finePositive_coherent S.isOrientation hor.coherent) h h'

/-- The fine boundary runs along the orientation. -/
theorem IsOriented.exists_facePositive_next (hor : S.IsOriented)
    (x : S.region.fineRegion.Pos × Bool) : ∃ c, S.facePositive (S.region.faceBoundary x)
      (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)) c :=
  exists_finePositive_next S.region.fineRegion.isBoundary
    (isOrientation_finePositive (isOrientation_finePositive S.isOrientation))
    (exists_finePositive_next S.region.subdivide.isBoundary
      (isOrientation_finePositive S.isOrientation)
      (exists_finePositive_next S.region.isBoundary S.isOrientation hor.next_positive)) x

variable (S)

/-- The surface sign does not see which face is first. -/
theorem surfaceSign_rotate (a b c : (F ⊕ L) ⊕ S.region.Face) :
    S.surfaceSign b c a = S.surfaceSign a b c := by
  classical
  unfold surfaceSign
  exact if_congr (by tauto) rfl rfl

/-- A positive triple has sign one. -/
theorem surfaceSign_of_positive {a b c : (F ⊕ L) ⊕ S.region.Face} (h : S.PositiveAt a b c) :
    S.surfaceSign a b c = 1 := by
  classical
  exact if_pos (.inl h)

/-- The surface sign is one or minus one. -/
theorem surfaceSign_ne_zero (a b c : (F ⊕ L) ⊕ S.region.Face) : S.surfaceSign a b c ≠ 0 := by
  classical
  unfold surfaceSign
  split <;> decide

/-- A triple with two positive readings is none: labels that do not change are one. -/
theorem not_positiveAt_swap {a b c : (F ⊕ L) ⊕ S.region.Face} (hbc : b ≠ c)
    (h : S.PositiveAt a b c) :
    ¬ (S.PositiveAt b a c ∨ S.PositiveAt a c b ∨ S.PositiveAt c b a) := by
  have hH := S.isConvexBoundary_faceGraph.toIsInducedBoundary
  have hP := S.isOrientation_facePositive
  rcases a with t | p <;> rcases b with t' | q <;> rcases c with t'' | r <;>
    simp only [PositiveAt, or_false, false_or, or_self] at h ⊢
  · obtain ⟨x, hx, hl, hl'⟩ := h
    rintro ⟨y, hy, hm, hm'⟩
    obtain rfl : x = y := (doublePerm _).injective (hH.injective (hx.trans hy.symm))
    exact hbc (congrArg Sum.inl (hl.symm.trans hm))
  · obtain ⟨x, hx, hx', -⟩ := h
    rintro ⟨y, hy, hy', -⟩
    have e₁ : doublePerm S.region.fineRegion.next x = y := hH.injective (hx.trans hy'.symm)
    have e₂ : x = doublePerm S.region.fineRegion.next y := hH.injective (hx'.trans hy.symm)
    exact hH.apply_apply_ne y (by rw [← e₂, e₁])
  · have h' := hP.rotate h
    rintro (e | e | e)
    · exact hP.not_swap h e
    · exact hP.not_swap (hP.rotate h') (hP.rotate (hP.rotate (hP.rotate e)))
    · exact hP.not_swap h' e

/-- The other reading of a positive triple has sign minus one. -/
theorem surfaceSign_of_positive_swap {a b c : (F ⊕ L) ⊕ S.region.Face} (hbc : b ≠ c)
    (h : S.PositiveAt a b c) : S.surfaceSign a c b = -1 := by
  classical
  refine if_neg fun h' => S.not_positiveAt_swap hbc h ?_
  tauto

variable {S}

/-- **A filled triangle at a face of the region has opposite signs in its two readings.** -/
theorem surfaceSign_swap {p : S.region.Face}
    {a z : (F ⊕ L) ⊕ S.region.Face} (ha : S.filled.Adj (.inr p) a) (hz : S.filled.Adj (.inr p) z)
    (haz : S.filled.Adj a z) :
    S.surfaceSign (.inr p) z a = -S.surfaceSign (.inr p) a z := by
  have hH : IsInducedBoundary S.region.fineRegion.graph S.region.faceBoundary
      (doublePerm S.region.fineRegion.next) :=
    S.region.subdivide.isConvexBoundary_subdivide.toIsInducedBoundary
  have hl := S.isLabelling_label
  have key : ∀ {b c : (F ⊕ L) ⊕ S.region.Face}, b ≠ c →
      (S.PositiveAt (.inr p) b c ∨ S.PositiveAt b c (.inr p) ∨ S.PositiveAt c (.inr p) b) →
      S.surfaceSign (.inr p) c b = -S.surfaceSign (.inr p) b c := by
    intro b c hbc h
    have e₁ : S.surfaceSign (.inr p) b c = 1 := by
      classical
      exact if_pos h
    rcases h with h | h | h
    · rw [e₁, S.surfaceSign_of_positive_swap hbc h]
    · have hne : c ≠ .inr p := fun e => by
        subst e
        rcases b with t | q
        · exact h
        · exact ((S.isOrientation_facePositive).mem h).2.2.1 rfl
      rw [e₁, ← S.surfaceSign_rotate, ← S.surfaceSign_of_positive_swap hne h,
        ← S.surfaceSign_rotate, ← S.surfaceSign_rotate]
    · have hne : (Sum.inr p : (F ⊕ L) ⊕ S.region.Face) ≠ b := fun e => by
        subst e
        rcases c with t | q
        · exact h
        · exact ((S.isOrientation_facePositive).mem h).2.2.1 rfl
      rw [e₁, S.surfaceSign_rotate, ← S.surfaceSign_of_positive_swap hne h,
        S.surfaceSign_rotate]
  suffices h : (S.PositiveAt (.inr p) a z ∨ S.PositiveAt a z (.inr p) ∨
        S.PositiveAt z (.inr p) a) ∨ (S.PositiveAt (.inr p) z a ∨ S.PositiveAt z a (.inr p) ∨
        S.PositiveAt a (.inr p) z) by
    rcases h with h | h
    · exact key haz.ne h
    · rw [key haz.ne.symm h, neg_neg]
  rcases a with t | q <;> rcases z with t' | r
  · obtain ⟨x, rfl, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      attach_corner (H := S.region.fineRegion.graph) hH (s := t') (t := t)
        (fun e => haz.ne' (congrArg Sum.inl e)) (show S.TouchAt t' p from hz) (show S.TouchAt t p from ha)
    · exact .inr (.inl ⟨x, rfl, rfl, rfl⟩)
    · exact .inl (.inl ⟨x, rfl, rfl, rfl⟩)
  · obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ := attach_junction hH hl hz ha haz.symm
    · exact .inl (.inr (.inr ⟨x, rfl, rfl, rfl⟩))
    · exact .inr (.inl ⟨x, rfl, rfl, rfl⟩)
  · obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ := attach_junction hH hl ha hz haz
    · exact .inr (.inr (.inr ⟨x, rfl, rfl, rfl⟩))
    · exact .inl (.inl ⟨x, rfl, rfl, rfl⟩)
  · have hP := S.isOrientation_facePositive
    have h₁ : S.region.fineRegion.graph.Adj p q := ha
    have h₂ : S.region.fineRegion.graph.Adj p r := hz
    have h₃ : S.region.fineRegion.graph.Adj q r := haz
    refine (hP.total h₁.ne h₂.ne h₃.ne ⟨Finset.card_le_three, ?_⟩).imp .inl fun h =>
      .inr (.inr h)
    simp [SimpleGraph.isClique_insert, h₁, h₂, h₃]

/-- **Two filled triangles on one edge at a face of the region have opposite signs.** -/
theorem IsOriented.surfaceSign_opposite (hor : S.IsOriented) (hS : S.IsCellular)
    {p : S.region.Face} {a z z' : (F ⊕ L) ⊕ S.region.Face} (ha : S.filled.Adj (.inr p) a)
    (hz : S.filled.Adj (.inr p) z) (haz : S.filled.Adj a z) (hz' : S.filled.Adj (.inr p) z')
    (haz' : S.filled.Adj a z') (hne : z ≠ z') :
    S.surfaceSign (.inr p) a z' = -S.surfaceSign (.inr p) a z := by
  have hH : IsInducedBoundary S.region.fineRegion.graph S.region.faceBoundary
      (doublePerm S.region.fineRegion.next) :=
    S.region.subdivide.isConvexBoundary_subdivide.toIsInducedBoundary
  have hl := S.isLabelling_label
  have hcl : ∀ {q r}, S.region.fineRegion.graph.Adj p q → S.region.fineRegion.graph.Adj p r →
      S.region.fineRegion.graph.Adj q r → S.facePositive p q r ∨ S.facePositive q p r := by
    intro q r h₁ h₂ h₃
    refine S.isOrientation_facePositive.total h₁.ne h₂.ne h₃.ne ⟨Finset.card_le_three, ?_⟩
    simp [SimpleGraph.isClique_insert, h₁, h₂, h₃]
  rcases a with t | q
  · obtain ⟨x, rfl, ht⟩ : S.TouchAt t p := ha
    -- the two triangles at the edge of a face and a label
    have hval : ∀ {w}, S.filled.Adj (.inr (S.region.faceBoundary
          (doublePerm S.region.fineRegion.next x))) w → S.filled.Adj (.inl t) w →
        (S.surfaceSign (.inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)))
            (.inl t) w = -1 ∧ t = S.region.faceLabel S.label x ∧
              w = .inr (S.region.faceBoundary x)) ∨
        (S.surfaceSign (.inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)))
            (.inl t) w = 1 ∧ t = S.region.faceLabel S.label x ∧
              w = .inl (S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x)) ∧
              S.region.faceLabel S.label x ≠
                S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x)) ∨
        (S.surfaceSign (.inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)))
            (.inl t) w = 1 ∧ t = S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) ∧
              w = .inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next
                (doublePerm S.region.fineRegion.next x)))) ∨
        (S.surfaceSign (.inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)))
            (.inl t) w = -1 ∧ t = S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) ∧
              w = .inl (S.region.faceLabel S.label x) ∧
              S.region.faceLabel S.label x ≠
                S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x)) := by
      intro w hw hw'
      rcases w with t' | r
      · have ht' := (touches_apply_iff hH.injective).1
          (show S.TouchAt t' (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)) from hw)
        have hne' : t ≠ t' := fun e => hw'.ne (congrArg Sum.inl e)
        rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
        · exact absurd rfl hne'
        · exact .inr (.inl ⟨S.surfaceSign_of_positive ⟨x, rfl, rfl, rfl⟩, rfl, rfl, hne'⟩)
        · exact .inr (.inr (.inr ⟨S.surfaceSign_of_positive_swap
            (fun e => hne' (Sum.inl_injective e).symm) ⟨x, rfl, rfl, rfl⟩, rfl, rfl, hne'.symm⟩))
        · exact absurd rfl hne'
      · rcases (touches_neighbour_iff hH hl ht).1 ⟨hw, hw'⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨S.surfaceSign_of_positive_swap Sum.inr_ne_inl ⟨x, rfl, rfl, rfl⟩, rfl, rfl⟩
        · refine .inr (.inr (.inl ⟨?_, rfl, rfl⟩))
          rw [← S.surfaceSign_rotate, ← S.surfaceSign_rotate]
          exact S.surfaceSign_of_positive ⟨_, rfl, rfl, rfl⟩
    rcases hval hz haz with ⟨h₁, t₁, w₁⟩ | ⟨h₁, t₁, w₁, d₁⟩ | ⟨h₁, t₁, w₁⟩ | ⟨h₁, t₁, w₁, d₁⟩ <;>
      rcases hval hz' haz' with ⟨h₂, t₂, w₂⟩ | ⟨h₂, t₂, w₂, d₂⟩ | ⟨h₂, t₂, w₂⟩ |
        ⟨h₂, t₂, w₂, d₂⟩ <;> rw [h₁, h₂] <;> first | decide | grind
  · -- the two triangles at the edge of two faces
    have hfine : S.region.fineRegion.graph.Adj p q := ha
    have one : ∀ {x : S.region.fineRegion.Pos × Bool} {r r'},
        r ∈ trianglesAt (cliques S.region.fineRegion.graph) (S.region.faceBoundary x)
          (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)) →
        r' ∈ trianglesAt (cliques S.region.fineRegion.graph) (S.region.faceBoundary x)
          (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)) → r = r' := by
      intro x r r' hr hr'
      obtain ⟨c, hc⟩ := Set.encard_eq_one.1 (hS.surface_face.boundary x)
      rw [hc] at hr hr'
      exact hr.trans hr'.symm
    have mem : ∀ {r}, S.region.fineRegion.graph.Adj p r → S.region.fineRegion.graph.Adj q r →
        r ∈ trianglesAt (cliques S.region.fineRegion.graph) p q ∧
          r ∈ trianglesAt (cliques S.region.fineRegion.graph) q p := fun h₁ h₂ => by
      rw [trianglesAt_cliques hfine, trianglesAt_cliques hfine.symm]
      exact ⟨⟨h₁, h₂⟩, h₂, h₁⟩
    have val : ∀ {r}, S.region.fineRegion.graph.Adj p r → S.region.fineRegion.graph.Adj q r →
        (S.facePositive p q r ∧ S.surfaceSign (.inr p) (.inr q) (.inr r) = 1) ∨
          (S.facePositive q p r ∧ S.surfaceSign (.inr p) (.inr q) (.inr r) = -1) := by
      intro r h₁ h₂
      refine (hcl hfine h₁ h₂).imp (fun h => ⟨h, S.surfaceSign_of_positive h⟩) fun h => ⟨h, ?_⟩
      have hp : S.PositiveAt (.inr q) (.inr p) (.inr r) := h
      rw [← S.surfaceSign_rotate (a := .inr p)]
      exact S.surfaceSign_of_positive_swap (fun e => h₁.ne (Sum.inr_injective e)) hp
    -- a fine triangle and a junction
    have mixed : ∀ {r : S.region.Face} {t : F ⊕ L}, S.region.fineRegion.graph.Adj p r →
        S.region.fineRegion.graph.Adj q r → S.TouchAt t p → S.TouchAt t q →
        S.surfaceSign (.inr p) (.inr q) (.inl t) = -S.surfaceSign (.inr p) (.inr q) (.inr r) := by
      intro r t h₁ h₂ h₃ h₄
      obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ := attach_junction hH hl hfine h₃ h₄
      · obtain ⟨c, hc⟩ := hor.exists_facePositive_next x
        obtain ⟨n₁, n₂, n₃, hK⟩ := S.isOrientation_facePositive.mem hc
        obtain rfl : r = c := one (mem h₁ h₂).1 ⟨n₂.symm, n₃.symm, hK⟩
        rw [S.surfaceSign_of_positive (a := .inr _) (b := .inr _) (c := .inr _) hc,
          ← S.surfaceSign_rotate]
        exact S.surfaceSign_of_positive_swap Sum.inr_ne_inl
          (a := .inr _) (b := .inr _) (c := .inl _) ⟨x, rfl, rfl, rfl⟩
      · obtain ⟨c, hc⟩ := hor.exists_facePositive_next x
        obtain ⟨n₁, n₂, n₃, hK⟩ := S.isOrientation_facePositive.mem hc
        obtain rfl : r = c := one (mem h₁ h₂).2 ⟨n₂.symm, n₃.symm, hK⟩
        rw [S.surfaceSign_of_positive (a := .inr _) (b := .inr _) (c := .inl _) ⟨x, rfl, rfl, rfl⟩,
          ← S.surfaceSign_rotate (a := .inr _),
          S.surfaceSign_of_positive_swap (fun e => n₃ (Sum.inr_injective e))
            (a := .inr _) (b := .inr _) (c := .inr _) hc, neg_neg]
    rcases z with t | r <;> rcases z' with t' | r'
    · obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, e⟩ := attach_junction hH hl hfine hz haz
      · have := (touches_consecutive_iff hH hl).1 ⟨hz', haz'⟩
        exact absurd (congrArg Sum.inl (e.trans this.symm)) hne
      · have := (touches_consecutive_iff hH hl).1 ⟨haz', hz'⟩
        exact absurd (congrArg Sum.inl (e.trans this.symm)) hne
    · rw [mixed hz' haz' hz haz, neg_neg]
    · exact mixed hz haz hz' haz'
    · rcases val hz haz with ⟨h₁, e₁⟩ | ⟨h₁, e₁⟩ <;> rcases val hz' haz' with ⟨h₂, e₂⟩ | ⟨h₂, e₂⟩
      · exact absurd (congrArg Sum.inr (hor.facePositive_coherent h₁ h₂)) hne
      · rw [e₁, e₂]
      · rw [e₁, e₂, neg_neg]
      · exact absurd (congrArg Sum.inr (hor.facePositive_coherent h₁ h₂)) hne

end CutRegion

end Manifold3.Pattern

end
