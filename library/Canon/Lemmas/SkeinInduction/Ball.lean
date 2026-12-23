/-
Induction on links along skein triples in a ball.
-/
import Canon.Lemmas.SkeinInduction.Unique
import Canon.Lemmas.Knot.SkeinTripleRealisation
import Canon.Lemmas.Knot.SkeinTripleSphere

/-!
# Skein induction along skein triples in a ball

Every link is obtained from trivial links by crossing changes.  A crossing change at a crossing
of a diagram is realised by two members `L₊`, `L₋` of a skein triple in a ball
(`Knot.IsSkeinTriple`), whose third member `L₀` has a diagram with fewer crossings
(`Knot.exists_isSkeinTriple_of_isMarking`).  This gives the induction principle of
`Knot.skein_induction` for the skein triples in a ball.

## Main results

* `Knot.IsSkeinTriple.pos`: the smoothing of a skein triple has at least one component.
* `Knot.skein_induction_ball`: a property of oriented links of `ℝ³` with at least one component
  that is invariant under isotopy, holds for the trivial links, and holds for `L₊` if and only if
  it holds for `L₋` whenever `(L₊, L₋, L₀)` is a skein triple in a ball and it holds for `L₀`,
  holds for all links.
* `Knot.skein_induction_ball_toSphere`: the same for links of the 3-sphere.
-/

open scoped Manifold ContDiff

open Diagram

namespace Knot

section Pos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The point `(-1/2, 1/2, 0)` lies on the standard smoothing, in the standard ball. -/
theorem mem_smoothingArcs_inter_standardBall :
    (!₂[-1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArcs ∩ Skein.standardBall := by
  have h0 : Skein.smoothAbs 0 = 1 := by
    simp [Skein.smoothAbs, Real.smoothTransition.one_of_one_le]
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · show |(1 / 2 : ℝ) - -1 / 2| = Skein.smoothAbs (-1 / 2 + 1 / 2)
    rw [show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, h0]
    norm_num
  · rw [Skein.mem_standardBall_iff]
    show |(-1 / 2 : ℝ)| ≤ 3 ∧ |(1 / 2 : ℝ)| ≤ 3 ∧ |(0 : ℝ)| ≤ 3
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- The smoothing of a skein triple has at least one component: it passes through the ball. -/
theorem IsSkeinTriple.pos {o : Manifold.Orientation I M} {n m : ℕ} {Lp Lm : Link I M n}
    {L0 : Link I M m} (h : IsSkeinTriple o Lp Lm L0) : 0 < m := by
  obtain ⟨φ, -, -, -, -, e, -, -⟩ := h
  have hmem : φ !₂[-1 / 2, 1 / 2, 0] ∈ L0.carrier ∩ φ '' Skein.standardBall := by
    rw [e]
    exact ⟨_, mem_smoothingArcs_inter_standardBall, rfl⟩
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hmem.1
  exact i.pos

end Pos

/-- **Skein induction along skein triples in a ball.**  Let `Q` be a property of oriented links
of `ℝ³` with at least one component such that

* isotopic links have the property together;
* the trivial links have the property;
* for every skein triple `(L₊, L₋, L₀)` in a ball in which `L₀` has the property, `L₊` has the
  property if and only if `L₋` has it.

Then every link has the property. -/
theorem skein_induction_ball
    {Q : (n : ℕ) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1) → Prop}
    (hQ : ∀ n L L', L.IsotopicB L' → (Q n L ↔ Q n L'))
    (h0 : ∀ n, Q n (unlink (n + 1)))
    (hs : ∀ (n m : ℕ)
      (Lp Lm : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (L0 : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 1)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0 → Q m L0 →
        (Q n Lp ↔ Q n Lm)) :
    ∀ n L, Q n L := by
  have main : ∀ (N k : ℕ) (P : PD) (o : P.Orientation) (D : PlaneDiagram (k + 1))
      (comp : P.Dart → Fin (k + 1)) (par : P.Dart → ℝ), P.numCrossings = N →
      P.IsMarking o D comp par → ∀ L, D.IsDiagramOf L → Q k L := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N IH =>
      have inner : ∀ (d k : ℕ) (P : PD) (o : P.Orientation) (D D₀ : PlaneDiagram (k + 1))
          (comp : P.Dart → Fin (k + 1)) (par : P.Dart → ℝ), P.numCrossings = N →
          P.IsMarking o D comp par → (∀ i t, D₀ i t = D i t) → D₀.IsDiagramOf (unlink (k + 1)) →
          (∃ s : Finset P.Crossing, s.card ≤ d ∧ ∀ c, ¬ (D₀.IsOver (comp (c, 1)) (par (c, 1)) ↔
            D.IsOver (comp (c, 1)) (par (c, 1))) → c ∈ s) →
          ∀ L, D.IsDiagramOf L → Q k L := by
        intro d
        induction d with
        | zero =>
          rintro k P o D D₀ comp par - hm hc h₀ ⟨s, hs0, hbad⟩ L hL
          have hD : D₀ = D := hm.eq_of_isOver_iff hc fun c => by
            by_contra hcon
            have hcs := hbad c hcon
            rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hs0)] at hcs
            exact Finset.notMem_empty c hcs
          rw [hD] at h₀
          exact (hQ k L _ (hL.isotopic h₀)).2 (h0 k)
        | succ d ih =>
          rintro k P o D D₀ comp par hN hm hc h₀ ⟨s, hsd, hbad⟩ L hL
          by_cases hex : ∀ c : P.Crossing, D₀.IsOver (comp (c, 1)) (par (c, 1)) ↔
              D.IsOver (comp (c, 1)) (par (c, 1))
          · have hD : D₀ = D := hm.eq_of_isOver_iff hc hex
            rw [hD] at h₀
            exact (hQ k L _ (hL.isotopic h₀)).2 (h0 k)
          · obtain ⟨c, hcb⟩ := not_forall.1 hex
            obtain ⟨D', hc', hov', hm'⟩ := hm.exists_crossingChange c
            have hcard : (s.erase c).card ≤ d := by
              rw [Finset.card_erase_of_mem (hbad c hcb)]
              omega
            have hcov : ∀ c' : P.Crossing, ¬ (D₀.IsOver (comp (c', 1)) (par (c', 1)) ↔
                D'.IsOver (comp (c', 1)) (par (c', 1))) → c' ∈ s.erase c := by
              intro c' hc'b
              have e := hm.isOver_crossingChange_iff hm' c'
              by_cases hcc : c' = c
              · subst hcc
                refine absurd ?_ hc'b
                rw [e]
                tauto
              · refine Finset.mem_erase.2 ⟨hcc, hbad c' fun hiff => hc'b ?_⟩
                rw [e, hiff]
                exact ⟨fun h => ⟨fun _ => hcc, fun _ => h⟩, fun h => h.2 hcc⟩
            have hQ' : ∀ L', D'.IsDiagramOf L' → Q k L' :=
              ih k (P.crossingChange c) (o.crossingChange c) D' D₀ comp par hN hm'
                (fun i t => (hc i t).trans (hc' i t).symm) h₀ ⟨s.erase c, hcard, hcov⟩
            obtain ⟨m, Kp, Km, K0, hT, hor, P0, o0, D0, comp0, par0, hm0, hD0, hlt⟩ :=
              exists_isSkeinTriple_of_isMarking hm hL c hc' hov'
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.pos.ne'
            have hQ0 : Q m K0 :=
              IH P0.numCrossings (hN ▸ hlt) m P0 o0 D0 comp0 par0 rfl hm0 K0 hD0
            rcases hor with ⟨hLp, hDm⟩ | ⟨hLm, hDp⟩
            · exact (hQ k L Kp hLp).2 ((hs k m Kp Km K0 hT hQ0).2 (hQ' Km hDm))
            · exact (hQ k L Km hLm).2 ((hs k m Kp Km K0 hT hQ0).1 (hQ' Kp hDp))
      intro k P o D comp par hN hm L hL
      obtain ⟨D₀, hc, h₀⟩ := D.exists_isDiagramOf_unlink
      exact inner Finset.univ.card k P o D D₀ comp par hN hm hc h₀
        ⟨Finset.univ, le_rfl, fun c _ => Finset.mem_univ c⟩ L hL
  intro n L
  obtain ⟨P, o, D, ⟨comp, par, hm⟩, hD⟩ := PD.exists_isDiagramOf_link L
  exact main P.numCrossings n P o D comp par rfl hm L hD

/-- **Skein induction along skein triples in a ball, for links of the 3-sphere.**  Let `Q` be a
property of oriented links of the 3-sphere with at least one component such that isotopic links
have the property together, the trivial links have the property, and for every skein triple
`(L₊, L₋, L₀)` in a ball of the 3-sphere in which `L₀` has the property, `L₊` has the property if
and only if `L₋` has it.  Then every link has the property. -/
theorem skein_induction_ball_toSphere
    {Q : (n : ℕ) → Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → Prop}
    (hQ : ∀ n K K', K.IsotopicB K' → (Q n K ↔ Q n K'))
    (h0 : ∀ n, Q n (unlink (n + 1)).toSphere)
    (hs : ∀ (n m : ℕ)
      (Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 → Q m K0 → (Q n Kp ↔ Q n Km)) :
    ∀ n K, Q n K := by
  intro n K
  obtain ⟨L, hL⟩ := Link.exists_isotopic_toSphere K
  exact (hQ n K _ hL).2 (skein_induction_ball (Q := fun n L => Q n L.toSphere)
    (fun n L L' h => hQ n _ _ (Link.isotopic_toSphere_iff.2 h)) h0
    (fun n m Lp Lm L0 hT => hs n m _ _ _ hT.toSphere) n L)

end Knot
