/-
Moving an arc of a disc over a vertex of the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.AddVertexDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.RemovePair

/-!
# Moving a disc over a vertex

Adding the disc at the tail of a lake dart makes the first two points on it neighbours joined in
the lake, which then can be deleted. If the arc at the first point came from the last point of the
dart before, round the corner, that one becomes a return as well and can be deleted too. When one
of the edges that lose a pair is marked and at most two marked edges meet at the vertex, the
marks are crossed no more often.

## Main results

* `PatternedComplex.Pattern.IsDisc.exists_moveOverVertex`: the first deletion.
* `PatternedComplex.Pattern.IsDisc.exists_moveOverCorner`: both deletions at a corner.
* `PatternedComplex.Pattern.crossings_le_of_count_vertexLow`: the crossings.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Tails at one vertex count alike. -/
theorem vertexLow_congr (x : Fin C.size) {d e : Fin C.size} (h : C.vertexSetoid d e) :
    vertexLow x d = vertexLow x e := by
  classical
  exact if_congr ⟨fun h' => Setoid.trans' _ h' h, fun h' => Setoid.trans' _ h' (Setoid.symm' _ h)⟩
    rfl rfl

/-- The marked lake darts with tails at a vertex are at most two. -/
theorem sum_vertexLow_le_two {x m₁ m₂ : Fin C.size}
    (hmarks : ∀ d, C.mark d = true → C.kind d = .lake → C.vertexSetoid x d → d = m₁ ∨ d = m₂) :
    ∑ d with C.mark d ∧ C.kind d = .lake, vertexLow x d ≤ 2 := by
  classical
  simp only [vertexLow, Finset.sum_boole, Nat.cast_id]
  refine le_trans (Finset.card_le_card (t := {m₁, m₂}) fun d hd => ?_) Finset.card_le_two
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  simpa using hmarks d hd.1.1 hd.1.2 hd.2

namespace Pattern

/-- **The marks are crossed no more often** when a marked edge loses a pair and the others gain at
most their ends at the vertex. -/
theorem crossings_le_of_count_vertexLow (hsep : C.HasSeparateCaps) {R P : C.Pattern}
    {x y m₁ m₂ : Fin C.size}
    (hmarks : ∀ d, C.mark d = true → C.kind d = .lake → C.vertexSetoid x d → d = m₁ ∨ d = m₂)
    (hy : C.mark y = true ∧ C.kind y = .lake)
    (h : ∀ d, C.mark d = true → C.kind d = .lake →
      R.count d + (if d = y ∨ d = C.boundaryMate y then 2 else 0) ≤
        P.count d + (vertexLow x d + vertexLow x (C.next d))) :
    R.crossings ≤ P.crossings := by
  classical
  set S := Finset.univ.filter fun d => C.mark d ∧ C.kind d = .lake with hS
  have hmem : ∀ d, C.mark d = true ∧ C.kind d = .lake → d ∈ S := fun d hd => by
    simpa [hS] using hd
  have hmate : ∀ d ∈ S, C.boundaryMate d ∈ S := fun d hd => by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact ⟨(mark_boundaryMate d).trans hd.1, hsep d hd.2⟩
  have hheads : ∑ d ∈ S, vertexLow x (C.next d) = ∑ d ∈ S, vertexLow x d := by
    refine Finset.sum_nbij' (fun d => C.boundaryMate d) (fun d => C.boundaryMate d) hmate hmate
      (fun d _ => boundaryMate_boundaryMate d) (fun d _ => boundaryMate_boundaryMate d) ?_
    intro d hd
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have := vertexSetoid_next_boundaryMate (d := C.boundaryMate d)
      (kind_boundaryMate_ne (ne_glued_of_lake hd.2))
    rw [boundaryMate_boundaryMate] at this
    exact (vertexLow_congr x this).symm
  have hpair : 4 ≤ ∑ d ∈ S, if d = y ∨ d = C.boundaryMate y then 2 else 0 := by
    have hsub : ({y, C.boundaryMate y} : Finset _) ⊆ S := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      exacts [hmem _ hy, hmate _ (hmem _ hy)]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_pair (boundaryMate_ne (ne_glued_of_lake hy.2)).symm]
    simp
  have hsum := Finset.sum_le_sum (s := S) fun d hd => by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact h d hd.1 hd.2
  simp only [Finset.sum_add_distrib, hheads] at hsum
  have htwo : ∑ d ∈ S, vertexLow x d ≤ 2 := sum_vertexLow_le_two hmarks
  show (∑ d ∈ S, R.count d) / 2 ≤ (∑ d ∈ S, P.count d) / 2
  omega

variable {P : C.Pattern} (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
  (hlinks : C.HasDiscLinks) (hP : P.IsDisc) {x : Fin C.size} (hx : C.kind x = .lake)
  {m₁ m₂ : Fin C.size}
  (hmarks : ∀ d, C.mark d = true → C.kind d = .lake → C.vertexSetoid x d → d = m₁ ∨ d = m₂)
  (hm : 0 < P.count m₁)
  {a : Point P.count} (ha : a.1 = x) (ha0 : a.2.1 = 0)
include hsep hreg hlinks hP hx hmarks hm ha ha0

/-- **The first two points are deleted after the disc at the tail is added.** The last point of the
dart before is then joined to the old partner of the first point. -/
theorem IsDisc.exists_moveOverVertex :
    P.HasTrivialBoundary ∨ ∃ Q : C.Pattern, Q.IsDisc ∧
      (Q.HasTrivialBoundary → P.HasTrivialBoundary) ∧
      (∀ d, C.kind d = .lake → Q.count d + (if d = x ∨ d = C.boundaryMate x then 2 else 0) =
        P.count d + (vertexLow x d + vertexLow x (C.next d))) ∧
      ∀ q : Point Q.count, C.next q.1 = x → q.1 ≠ x → q.1 ≠ C.boundaryMate x →
        (P.arc a).1 ≠ x → (P.arc a).1 ≠ C.boundaryMate x → q.2.1 + 1 = Q.count q.1 →
        (Q.arc q).1 = (P.arc a).1 ∧
          (Q.arc q).2.1 = vertexLow x (P.arc a).1 + (P.arc a).2.1 := by
  have hpos : 0 < P.count x := by
    have := a.2.2
    have := congrArg P.count ha
    omega
  obtain ⟨T, hT, hadd, htr⟩ := hP.exists_vertexAdded hsep hreg hlinks hx hpos hmarks hm
  have htwo : 1 < T.count x := by
    have := hadd.count x
    have := vertexLow_of_rel (Setoid.refl' C.vertexSetoid x)
    omega
  rcases hT.exists_removePair hsep (p := ⟨x, ⟨0, by omega⟩⟩) (q := ⟨x, ⟨1, htwo⟩⟩) rfl rfl hx
      (hadd.arc_first _ _ rfl rfl rfl rfl) with h | ⟨Q, hQ, hrem, htr'⟩
  · exact Or.inl (htr h)
  refine Or.inr ⟨Q, hQ, fun h => htr (htr' h), fun d hd => ?_,
    fun q hqn hq₁ hq₂ h₁ h₂ hlast => ?_⟩
  · have := hrem.count_lake d hd
    rw [hadd.count d] at this
    dsimp only at this
    omega
  have hk : C.kind q.1 = .lake := by
    rw [← C.kind_next q.1]
    exact (congrArg C.kind hqn).trans hx
  have hc : T.count q.1 = Q.count q.1 := by
    have := hrem.count_lake q.1 hk
    rwa [if_neg (by exact fun h => h.elim hq₁ hq₂), add_zero] at this
  let p : Point T.count := ⟨q.1, ⟨q.2.1, by omega⟩⟩
  obtain ⟨e₁, e₂⟩ := hadd.arc_last a p ha ha0 hqn (by show q.2.1 + 1 = T.count q.1; omega)
  obtain ⟨f₁, f₂⟩ := hrem.arc p q hk hq₁ hq₂ (by rw [e₁]; exact h₁) (by rw [e₁]; exact h₂) rfl rfl
  exact ⟨f₁.trans e₁, f₂.trans e₂⟩

/-- **An arc round a corner is moved over it.** -/
theorem IsDisc.exists_moveOverCorner {d : Fin C.size} (hd : C.next d = x) (hdx : d ≠ x)
    (hdx' : d ≠ C.boundaryMate x) (harc : (P.arc a).1 = d)
    (harc' : (P.arc a).2.1 + 1 = P.count d) :
    P.HasTrivialBoundary ∨ ∃ R : C.Pattern, R.IsDisc ∧
      (R.HasTrivialBoundary → P.HasTrivialBoundary) ∧
      ∀ y, C.kind y = .lake → R.count y + (if y = x ∨ y = C.boundaryMate x then 2 else 0) +
          (if y = d ∨ y = C.boundaryMate d then 2 else 0) =
        P.count y + (vertexLow x y + vertexLow x (C.next y)) := by
  rcases hP.exists_moveOverVertex hsep hreg hlinks hx hmarks hm ha ha0 with
    h | ⟨Q, hQ, htr, hcount, harcQ⟩
  · exact Or.inl h
  have hk : C.kind d = .lake := by
    rw [← C.kind_next d]
    exact (congrArg C.kind hd).trans hx
  have hc := hcount d hk
  rw [if_neg (by exact fun h => h.elim hdx hdx'), add_zero, hd,
    vertexLow_of_rel (Setoid.refl' _ x)] at hc
  have := vertexLow_le x d
  let q : Point Q.count := ⟨d, ⟨Q.count d - 1, by omega⟩⟩
  let p : Point Q.count := ⟨d, ⟨Q.count d - 2, by omega⟩⟩
  obtain ⟨e₁, e₂⟩ := harcQ q hd hdx hdx' (by rw [harc]; exact hdx) (by rw [harc]; exact hdx')
    (by show Q.count d - 1 + 1 = Q.count d; omega)
  have e : Q.arc q = p := Point.ext_val (e₁.trans harc) (by
    rw [e₂, show vertexLow x (P.arc a).1 = vertexLow x d from congrArg (vertexLow x) harc]
    show _ = Q.count d - 2
    omega)
  rcases hQ.exists_removePair hsep (p := p) (q := q) rfl
      (show Q.count d - 1 = Q.count d - 2 + 1 by omega) hk (by rw [← e, Q.arc_arc]) with
    h | ⟨R, hR, hrem, htr'⟩
  · exact Or.inl (htr h)
  refine Or.inr ⟨R, hR, fun h => htr (htr' h), fun y hy => ?_⟩
  have h₁ := hcount y hy
  have h₂ := hrem.count_lake y hy
  rw [h₂] at h₁
  dsimp only [p] at h₁
  omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
