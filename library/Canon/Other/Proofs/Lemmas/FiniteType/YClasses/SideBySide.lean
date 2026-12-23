import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.SideBySide
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Radius
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SplitUnion
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink

/-!
# Surgery braids side by side

Two braids with numbers, put side by side, close to a split union of framed links, and the empty
braid presents the sphere.

## Main results

* `Canon.BraidGroup.IsClosureClass.exists_isSplitUnion`: the split union.
* `Canon.BraidGroup.IsClosureClass.exists_isOrientedConnectedSum`: the connected sum.
* `Canon.BraidGroup.isClosureClass_sphere`: the empty braid.
-/

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace Canon.BraidGroup

variable {n m : ℕ} {β : BraidGroup n} {β' : BraidGroup m} {φ : Fin n → ℤ} {φ' : Fin m → ℤ}
  {c c' : HomologySphereClass}

/-- An isotopy that matches components carries the framing numbers to an isotopic framed link. -/
private theorem exists_transport {F : SpatialFramedLink} {L : Link} {α : Type*}
    {f : α → Fin F.numComponents} {g : α → Fin L.numComponents}
    (h : F.toLink.IsIsotopicMatching L f g) :
    ∃ (w : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hw : ∀ i, IsFraming (L.curve i) (w i)), F.IsIsotopic ⟨L, w, hw⟩ ∧
        ∀ a, SpatialFramedLink.framingNumber ⟨L, w, hw⟩ (g a) = F.framingNumber (f a) := by
  obtain ⟨e, ψ, k, hk, he⟩ := h
  obtain ⟨w, hw, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L fun j =>
    F.framingNumber (e.symm j)
  exact ⟨w, hw, ⟨e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := F)
    (G := ⟨L, w, hw⟩) e ψ k hk fun i => (hn _).trans (by rw [e.symm_apply_apply])⟩,
    fun a => (hn _).trans (by rw [← he a, e.symm_apply_apply])⟩

private theorem sweep_radius (θ : ℝ) (x : ℝ × ℝ) :
    StrandSystem.sweep θ x 0 ^ 2 + StrandSystem.sweep θ x 1 ^ 2 = Real.exp (-x.1) ^ 2 := by
  simp [StrandSystem.sweep, mul_pow, ← mul_add]

/-- Braids that present two classes, side by side: split unions of presentations of the two
present what the braids side by side present. -/
theorem IsClosureClass.exists_isSplitUnion (h : IsClosureClass β φ c)
    (h' : IsClosureClass β' φ' c') :
    ∃ (A B L : SpatialFramedLink) (M N : OrientedHomologySphere),
      M.toClass = c ∧ N.toClass = c' ∧ A.IsSurgeryPresentation M.orientation ∧
        B.IsSurgeryPresentation N.orientation ∧ A.IsSplitUnion B L ∧
        ∀ P : OrientedHomologySphere, L.IsSurgeryPresentation P.orientation →
          IsClosureClass (inclusion (Nat.le_add_right n m) β * shift n le_rfl β')
            (Fin.append φ φ') P.toClass := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨w, rfl⟩ := ofWord_surjective β'
  obtain ⟨a, ha, M, hφ, hM, hMc⟩ := h.exists_closedLink rfl
  obtain ⟨b, hb, N, hφ', hN, hNc⟩ := h'.exists_closedLink rfl
  obtain ⟨u, P, Q, hu, hv, hw, hPn, hQn, hP, hQ⟩ := BraidWord.exists_sideBySide v w
  obtain ⟨a', ha', hA, hφA⟩ := exists_transport (F := ⟨v.closedLink, a, ha⟩) hv
  obtain ⟨b', hb', hB, hφB⟩ := exists_transport (F := ⟨w.closedLink, b, hb⟩) hw
  set A : SpatialFramedLink := ⟨P.toLink, a', ha'⟩
  set B : SpatialFramedLink := ⟨Q.toLink, b', hb'⟩
  have hrA : ∀ i t, Real.exp (-((n : ℝ) + 1 / 2)) ^ 2 < A.curve i t 0 ^ 2 + A.curve i t 1 ^ 2 :=
    fun i t => by
      show _ < P.sweptCurve (P.componentEquiv.symm i) t 0 ^ 2 +
        P.sweptCurve (P.componentEquiv.symm i) t 1 ^ 2
      rw [StrandSystem.sweptCurve, sweep_radius]
      gcongr
      linarith [hPn (P.componentEquiv.symm i).out (P.turnCount (P.componentEquiv.symm i) * t)]
  have hrB : ∀ j t, B.curve j t 0 ^ 2 + B.curve j t 1 ^ 2 < Real.exp (-((n : ℝ) + 1 / 2)) ^ 2 :=
    fun j t => by
      show Q.sweptCurve (Q.componentEquiv.symm j) t 0 ^ 2 +
        Q.sweptCurve (Q.componentEquiv.symm j) t 1 ^ 2 < _
      rw [StrandSystem.sweptCurve, sweep_radius]
      gcongr
      linarith [hQn (Q.componentEquiv.symm j).out (Q.turnCount (Q.componentEquiv.symm j) * t)]
  have hap : A.IsApart B := fun i j s t e => by
    have := (hrB j t).trans (hrA i s)
    rw [e] at this
    exact lt_irrefl _ this
  have hm := StrandSystem.exists_isIsotopicMatching_of_blocks (J := (A.join B hap).toLink) hP hQ
    finSumFinEquiv (fun i => SpatialFramedLink.join_curve_left hap i)
    fun j => SpatialFramedLink.join_curve_right hap j
  obtain ⟨x, hx, hL, hφL⟩ := exists_transport (F := A.join B hap) (L := u.closedLink) hm
  refine ⟨A, B, A.join B hap, M, N, hMc, hNc,
    hM.of_isIsotopicUnoriented hA.symm.isIsotopicUnoriented,
    hN.of_isIsotopicUnoriented hB.symm.isIsotopicUnoriented,
    SpatialFramedLink.isSplitUnion_join_of_radius hap hrA hrB, fun X hX => ?_⟩
  obtain ⟨hg, hl⟩ := u.exists_isLabelledClosure_closedLink
  refine ⟨u.closedLink, _, _, x, hx, u.componentAt, X, hu ▸ hl, fun p => ?_,
    hX.of_isIsotopicUnoriented hL.symm.isIsotopicUnoriented, rfl⟩
  refine (hφL p).trans ?_
  induction p using Fin.addCases with
  | left p =>
    rw [Fin.append_left, Fin.append_left, ← hφ p, ← hφA p]
    exact SpatialFramedLink.framingNumber_join_left hap _
  | right q =>
    rw [Fin.append_right, Fin.append_right, ← hφ' q, ← hφB q]
    exact SpatialFramedLink.framingNumber_join_right hap _

/-- Braids that present two classes, side by side, present a connected sum of the two. -/
theorem IsClosureClass.exists_isOrientedConnectedSum (h : IsClosureClass β φ c)
    (h' : IsClosureClass β' φ' c') :
    ∃ M N P : OrientedHomologySphere, M.toClass = c ∧ N.toClass = c' ∧
      IsOrientedConnectedSum M.orientation N.orientation P.orientation ∧
        IsClosureClass (inclusion (Nat.le_add_right n m) β * shift n le_rfl β')
          (Fin.append φ φ') P.toClass := by
  obtain ⟨A, B, L, M, N, hM, hN, hA, hB, hL, hP⟩ := h.exists_isSplitUnion h'
  obtain ⟨P, Q, hs, hQ, hPQ⟩ := hL.exists_isOrientedConnectedSum hA hB
  exact ⟨M, N, P, hM, hN, hs, hPQ ▸ hP Q hQ⟩

/-- The braid on no strands presents the sphere. -/
theorem isClosureClass_sphere :
    IsClosureClass (1 : BraidGroup 0) Fin.elim0 OrientedHomologySphere.sphere.toClass := by
  set v : BraidWord 0 := []
  obtain ⟨hg, hl⟩ := v.exists_isLabelledClosure_closedLink
  obtain ⟨w, hw, -⟩ := SpatialFramedLink.exists_framingNumber_eq_apply v.closedLink fun _ => 0
  have h0 : v.closedLink.numComponents = 0 := by
    rcases Nat.eq_zero_or_pos v.closedLink.numComponents with h | h
    · exact h
    · obtain ⟨p, -⟩ := v.componentAt_surjective ⟨0, h⟩
      exact p.elim0
  exact ⟨v.closedLink, _, _, w, hw, v.componentAt, OrientedHomologySphere.sphere,
    ofWord_nil (n := 0) ▸ hl, fun p => p.elim0,
    SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero h0, rfl⟩

end Canon.BraidGroup

end
