/-
Closed curves of marked edges on one side of a curve.
-/
import Canon.Lemmas.Links5.Proofs.DrawnCrossings
import Canon.Lemmas.Links5.Proofs.GraphCurves

/-!
# Closed curves of marked edges on one side of a curve

A simple closed curve in the marked edges on one side of the curve drawn on the boundary consists of
whole edges of the complex, two at each vertex on it.

## Main results

* `Links5.not_isJordanCurve_of_no_circle`.
-/

open Equiv Set Topology StateCircles FlagSurface Published5
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern} {hsep : C.HasSeparateCaps}

/-- Two sides of a closed curve begin at each of its vertices. -/
theorem card_sides_of_isJordanCurve {A : Set P.CutDart} (hA : ∀ u ∈ A, drawnMate P u ∈ A)
    (hJ : Jordan.IsJordanCurve (edgeSet (drawnChanges hsep) {ψ | ψ.1.1 ∈ A}))
    {φ : LakeSide P × Bool} (hφ : φ.1.1 ∈ A) : Nat.card {u : LakeSide P // u.1 ∈ A ∧
      (turnPlace P).SameCycle (vertexPlace φ) (tailPlace u.1)} = 2 := by
  have hS := exists_chart_drawn (P := P) hsep
  obtain ⟨γ, hγ, hγi, hγJ⟩ := hJ
  obtain ⟨z, hz⟩ : FlagSpace.point _ φ (sidePoint 0 0) ∈ range γ :=
    hγJ ▸ ⟨φ, hφ, _, by simp [sidePoint], rfl⟩
  have h := Surface.planarAt_range_circle hS hγ hγi z
  rw [hz, hγJ] at h
  exact hasValence_unique hS (hasValence_drawn hsep hA φ rfl) ((hasValence_two_iff hS).2 h)

/-- The sides of a closed curve of marked edges. -/
theorem exists_sides_of_isJordanCurve {J : Set (DrawnSurface P hsep)} (hJ : Jordan.IsJordanCurve J)
    (hJM : J ⊆ markSet P hsep) : ∃ A ⊆ markSides P, (∀ u ∈ A, InLake P u) ∧
      (∀ u ∈ A, drawnMate P u ∈ A) ∧ J = edgeSet (drawnChanges hsep) {ψ | ψ.1.1 ∈ A} := by
  have hb := isBorderedSurface_darts (next := nextLake) (mateLake_mateLake (P := P) hsep)
  obtain ⟨H, hHG, h0, h2, rfl⟩ := exists_eq_edgeSet_of_isJordanCurve (changes_changes hb) hb.comm
    hb.ne₀ hb.ne₀₂ (exists_chart_drawn (P := P) hsep) (G := {φ | φ.1.1 ∈ markSides P})
    (fun φ h => h) (fun φ h => drawnMate_mem_markSides h) hJ hJM
  have h0' : ∀ u b b', (u, b) ∈ H → (u, b') ∈ H := fun u b b' h => by
    have := h0 _ h
    cases b <;> cases b' <;> first | exact h | exact this
  refine ⟨{u | ∃ h : InLake P u, (⟨u, h⟩, false) ∈ H}, fun u hu => ?_, fun u hu => hu.1,
    fun u ⟨h, hu⟩ => ?_, ?_⟩
  · obtain ⟨h, hu⟩ := hu
    exact hHG hu
  · have := h2 _ hu
    rw [show ![endChange (LakeSide P), cornerChange nextLake, mateChange _ (mateLake_mateLake hsep)]
      2 (⟨u, h⟩, false) = _ from drawnChanges_two hsep _] at this
    exact ⟨(mateLake hsep ⟨u, h⟩).2, h0' _ _ _ this⟩
  · refine congrArg (edgeSet (drawnChanges hsep)) (ext fun φ => ⟨fun h => ⟨φ.1.2, h0' _ _ _ h⟩, ?_⟩)
    rintro ⟨h, h'⟩
    exact h0' _ _ _ h'

/-- **No closed curve of marked edges on a side** when no marked edges make a circle there. -/
theorem not_isJordanCurve_of_no_circle (hreg : C.HasRegularVertices) {col : Place P.count → Bool}
    (hcol : P.IsColouring col) (h : ∀ A : Set (Fin C.size),
      (∀ d ∈ A, P.IsMarkedTail col d ∧ P.count d = 0 ∧
        ∃ e ∈ A, e ≠ d ∧ P.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩) →
      (∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) → A = ∅)
    {J : Set (DrawnSurface P hsep)} (hJ : J ⊆ markSet P hsep ∩ sideSet hsep col) :
    ¬ Jordan.IsJordanCurve J := by
  intro hJJ
  obtain ⟨A, hAM, hAL, hA, rfl⟩ := exists_sides_of_isJordanCurve hJJ (hJ.trans inter_subset_left)
  have hne : ∀ {d : Fin C.size}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by
    rw [h]
    decide
  have hb := isBorderedSurface_darts (next := nextLake) (mateLake_mateLake (P := P) hsep)
  -- the sides of the curve are on the side
  have hcolA : ∀ u : LakeSide P, u.1 ∈ A → InColour P col u.1 := by
    rintro ⟨u, hu⟩ huA
    obtain ⟨x, rfl, -⟩ := hAM huA
    have hmem : edgeArc (drawnChanges hsep) (⟨.seg x, hu⟩, false) 1 ∈
        edgeSet (drawnChanges hsep) {ψ | ψ.1.1 ∈ A} := by
      refine edgeArc_mem_edgeSet (s := drawnChanges hsep) ?_ ?_ 1 <;> exact huA
    have hr := edgeArc_notMem_rimSet hsep (φ := (⟨.seg x, hu⟩, false)) rfl
      (show (1 : ℝ) ∈ Ioo (0 : ℝ) 2 by norm_num)
    obtain ⟨ψ, hψ, z, e⟩ := (hJ hmem).2
    rw [edgeArc, if_pos le_rfl] at e hr
    obtain ⟨rfl, h⟩ := FlagSpace.point_eq_point_iff.1 e.symm
    exact ((inColour_iff_or_mem_rimSet hcol h).resolve_right hr).2 hψ
  -- the curve misses the points of the surface
  have hpoint : ∀ p : Point P.count, .seg p.place ∉ A := fun p hp => by
    have hk : C.kind p.1 = .lake := hAL _ hp
    have h2 := card_sides_of_isJordanCurve hA hJJ (φ := (⟨.seg p.place, hk⟩, false)) hp
    have : Subsingleton {u : LakeSide P // u.1 ∈ A ∧
        (turnPlace P).SameCycle (vertexPlace (⟨.seg p.place, hk⟩, false)) (tailPlace u.1)} := by
      refine ⟨fun u v => ?_⟩
      suffices H : ∀ u : LakeSide P, u.1 ∈ A → (turnPlace P).SameCycle p.place (tailPlace u.1) →
          u.1 = .seg p.place from
        Subtype.ext (Subtype.ext ((H _ u.2.1 u.2.2).trans (H _ v.2.1 v.2.2).symm))
      rintro ⟨u, hu⟩ huA h
      obtain ⟨x, rfl, -⟩ := hAM huA
      rcases (sameCycle_turnPlace_point (hne hk)).1 h with h | h
      · exact congrArg CutDart.seg h
      · have h1 : col x = true := (hcolA _ huA).2
        have h2 : col p.place = true := (hcolA ⟨.seg p.place, hk⟩ hp).2
        rw [show x = _ from h, hcol.apply_place_matePoint hk, h2] at h1
        cases h1
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  have hcorner : ∀ d, .seg ⟨d, 0⟩ ∈ A → P.count d = 0 := fun d hd => by
    by_contra h0
    let p : Point P.count := ⟨d, ⟨0, Nat.pos_of_ne_zero h0⟩⟩
    have hm := hA _ hd
    rw [show drawnMate P (.seg ⟨d, 0⟩) = .seg (P.matePoint p).place from
      congrArg CutDart.seg (P.mateGap_gapBefore (p := p) (hne (hAL _ hd)))] at hm
    exact hpoint _ hm
  have hmate : ∀ d, .seg ⟨d, 0⟩ ∈ A → P.mateGap ⟨d, 0⟩ = ⟨C.boundaryMate d, 0⟩ := fun d hd => by
    refine Place.ext_val rfl ((P.val_mateGap _).trans ?_)
    show P.count d - 0 = 0
    rw [hcorner d hd]
  have hcard : ∀ d, .seg ⟨d, 0⟩ ∈ A →
      Nat.card {e // .seg ⟨e, 0⟩ ∈ A ∧ C.vertexSetoid d e} = 2 := fun d hd => by
    have hk : C.kind d = .lake := hAL _ hd
    rw [← card_sides_of_isJordanCurve hA hJJ (φ := (⟨.seg ⟨d, 0⟩, hk⟩, false)) hd]
    let f : {e // .seg ⟨e, 0⟩ ∈ A ∧ C.vertexSetoid d e} → {u : LakeSide P // u.1 ∈ A ∧
        (turnPlace P).SameCycle (vertexPlace (⟨.seg ⟨d, 0⟩, hk⟩, false)) (tailPlace u.1)} :=
      fun e => ⟨⟨.seg ⟨e.1, 0⟩, hAL _ e.2.1⟩, e.2.1, sameCycle_turnPlace_corner.2
        ⟨e.1, (vertexSetoid_iff_sameCycle hreg (hne hk) (hne (hAL _ e.2.1))).1 e.2.2, rfl⟩⟩
    refine Nat.card_eq_of_bijective f ⟨fun e e' h => ?_, ?_⟩
    · exact Subtype.ext (congrArg Sigma.fst (CutDart.seg.inj (congrArg (fun u => u.1.1) h)))
    · rintro ⟨⟨u, hu⟩, huA, h⟩
      obtain ⟨x, rfl, -⟩ := id (hAM huA)
      obtain ⟨e, he, rfl⟩ := sameCycle_turnPlace_corner.1 h
      exact ⟨⟨e, huA, (vertexSetoid_iff_sameCycle hreg (hne hk) (hne hu)).2 he⟩, rfl⟩
  have hempty := h {d | .seg ⟨d, 0⟩ ∈ A}
    (fun d hd => by
      have hk : C.kind d = .lake := hAL _ hd
      obtain ⟨x, hx, hm⟩ := hAM hd
      obtain rfl := CutDart.seg.inj hx
      refine ⟨⟨hm, hcolA ⟨.seg ⟨d, 0⟩, hk⟩ hd⟩, hcorner d hd, C.boundaryMate d, ?_,
        boundaryMate_ne (hne hk), ?_⟩
      · show .seg ⟨C.boundaryMate d, 0⟩ ∈ A
        rw [← hmate d hd]
        exact hA _ hd
      · exact (P.gapSetoid_iff_mateGap (hne hk) (kind_boundaryMate_ne (hne hk))).2
          (.inr (hmate d hd).symm))
    fun d hd => (hcard d hd).symm ▸ even_two
  obtain ⟨γ, -, -, hγ⟩ := hJJ
  obtain ⟨φ, hφ, -⟩ : γ 1 ∈ edgeSet (drawnChanges hsep) {ψ | ψ.1.1 ∈ A} := hγ ▸ mem_range_self 1
  obtain ⟨x, hx, -⟩ := hAM hφ
  have hxA : .seg x ∈ A := hx ▸ hφ
  obtain ⟨d, rfl⟩ | ⟨p, rfl⟩ := corner_or_point x
  · exact (hempty ▸ hxA : d ∈ (∅ : Set (Fin C.size)))
  · exact hpoint p hxA

end Links5
