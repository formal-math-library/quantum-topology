/-
Induction on links along skein triples, and the uniqueness of skein invariants.
-/
import Canon.Diagram.LinkSkein
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.MarkingCrossingChange
import Canon.Lemmas.Diagram.ResolveInduced
import Canon.Lemmas.Diagram.SmoothingPresents
import Canon.Lemmas.Diagram.UnlinkData

/-!
# Skein induction

Every link is obtained from trivial links by crossing changes, and a crossing change is two
members of a skein triple whose third member, the oriented smoothing, has a diagram with fewer
crossings.  This gives an induction principle for properties of oriented links, and with it the
uniqueness of a link invariant that satisfies a skein relation `a F(L₊) - a' F(L₋) = z F(L₀)`
with `a`, `a'` invertible and `z` regular.

The induction runs over the number of crossings of a diagram and then over the number of
crossings at which the diagram differs from a diagram of the trivial link on the same curves
(`Diagram.PlaneDiagram.exists_isDiagramOf_unlink`).  A crossing change of a plane diagram with a
code placed on it is `Diagram.PD.IsMarking.exists_crossingChange`, and the oriented smoothing of
a crossing is again the code of a plane diagram by
`Diagram.PD.IsMarking.exists_presents_resolve`.

## Main results

* `Knot.skein_induction`: a property of oriented links of `ℝ³` with at least one component that
  is invariant under isotopy, holds for the trivial links, and holds for `L₊` if and only if it
  holds for `L₋` whenever it holds for `L₀`, holds for all links.
* `Knot.skein_unique`: two isotopy invariants of oriented links of `ℝ³` that satisfy the same
  skein relation and agree on the unknot are equal.
* `Knot.skein_induction_toSphere`, `Knot.skein_unique_toSphere`: the same for links of the
  3-sphere.
-/

open scoped Manifold

open Diagram

namespace Knot

/-- **Skein induction.**  Let `Q` be a property of oriented links of `ℝ³` with at least one
component such that

* isotopic links have the property together;
* the trivial links have the property;
* for every skein triple `(L₊, L₋, L₀)` in which `L₀` has the property, `L₊` has the property if
  and only if `L₋` has it.

Then every link has the property. -/
theorem skein_induction
    {Q : (n : ℕ) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1) → Prop}
    (hQ : ∀ n L L', L.IsotopicB L' → (Q n L ↔ Q n L'))
    (h0 : ∀ n, Q n (unlink (n + 1)))
    (hs : ∀ (n m : ℕ)
      (Lp Lm : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (L0 : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 1))
      (P M Z : Σ D : PD, D.Orientation), PD.IsSkeinTriple P M Z → P.1.IsDiagramOf P.2 Lp →
      M.1.IsDiagramOf M.2 Lm → Z.1.IsDiagramOf Z.2 L0 → Q m L0 → (Q n Lp ↔ Q n Lm)) :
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
            obtain ⟨D', hc', -, hm'⟩ := hm.exists_crossingChange c
            obtain ⟨L', hL'⟩ := D'.exists_isDiagramOf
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
            have hQ' : Q k L' := ih k (P.crossingChange c) (o.crossingChange c) D' D₀ comp par hN
              hm' (fun i t => (hc i t).trans (hc' i t).symm) h₀ ⟨s.erase c, hcard, hcov⟩ L' hL'
            have hpos : N - 1 < N := by
              have := c.pos
              omega
            rcases P.sign_eq_one_or o c with hsign | hsign
            · obtain ⟨oz, hoz⟩ := P.exists_isInduced o c
              obtain ⟨m, Dz, compz, parz, hmz⟩ := hm.exists_presents_resolve c oz hoz
              obtain ⟨Lz, hLz⟩ := Dz.exists_isDiagramOf
              have hQz : Q m Lz := IH (N - 1) hpos m _ oz Dz compz parz (by rw [← hN]; rfl) hmz
                Lz hLz
              exact (hs k m L L' Lz _ _ _ (P.isSkeinTriple_of_pos o c _ hsign rfl oz hoz)
                ⟨D, ⟨comp, par, hm⟩, hL⟩ ⟨D', ⟨comp, par, hm'⟩, hL'⟩
                ⟨Dz, ⟨compz, parz, hmz⟩, hLz⟩ hQz).2 hQ'
            · obtain ⟨oz, hoz⟩ := (P.crossingChange c).exists_isInduced (o.crossingChange c) c
              obtain ⟨m, Dz, compz, parz, hmz⟩ := hm'.exists_presents_resolve c oz hoz
              obtain ⟨Lz, hLz⟩ := Dz.exists_isDiagramOf
              have hQz : Q m Lz := IH (N - 1) hpos m _ oz Dz compz parz (by rw [← hN]; rfl) hmz
                Lz hLz
              exact (hs k m L' L Lz _ _ _ (P.isSkeinTriple_of_neg o c _ hsign rfl oz hoz)
                ⟨D', ⟨comp, par, hm'⟩, hL'⟩ ⟨D, ⟨comp, par, hm⟩, hL⟩
                ⟨Dz, ⟨compz, parz, hmz⟩, hLz⟩ hQz).1 hQ'
      intro k P o D comp par hN hm L hL
      obtain ⟨D₀, hc, h₀⟩ := D.exists_isDiagramOf_unlink
      exact inner Finset.univ.card k P o D D₀ comp par hN hm hc h₀
        ⟨Finset.univ, le_rfl, fun c _ => Finset.mem_univ c⟩ L hL
  intro n L
  obtain ⟨P, o, D, ⟨comp, par, hm⟩, hD⟩ := PD.exists_isDiagramOf_link L
  exact main P.numCrossings n P o D comp par rfl hm L hD

/-- **Uniqueness of skein invariants.**  Let `a`, `a'` be units and `z` a regular element of a
commutative ring.  Two isotopy invariants `F`, `G` of oriented links of `ℝ³` with at least one
component that both satisfy the skein relation `a F(L₊) - a' F(L₋) = z F(L₀)` and take the same
value on the unknot are equal. -/
theorem skein_unique {R : Type*} [CommRing R] {a a' z : R} (ha : IsUnit a)
    (ha' : IsUnit a') (hz : IsLeftRegular z)
    {F G : (n : ℕ) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1) → R}
    (hF : ∀ n L L', L.IsotopicB L' → F n L = F n L')
    (hG : ∀ n L L', L.IsotopicB L' → G n L = G n L')
    (hFs : ∀ (n m : ℕ)
      (Lp Lm : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (L0 : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 1))
      (P M Z : Σ D : PD, D.Orientation), PD.IsSkeinTriple P M Z → P.1.IsDiagramOf P.2 Lp →
      M.1.IsDiagramOf M.2 Lm → Z.1.IsDiagramOf Z.2 L0 → a * F n Lp - a' * F n Lm = z * F m L0)
    (hGs : ∀ (n m : ℕ)
      (Lp Lm : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (L0 : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 1))
      (P M Z : Σ D : PD, D.Orientation), PD.IsSkeinTriple P M Z → P.1.IsDiagramOf P.2 Lp →
      M.1.IsDiagramOf M.2 Lm → Z.1.IsDiagramOf Z.2 L0 → a * G n Lp - a' * G n Lm = z * G m L0)
    (h1 : F 0 unknot = G 0 unknot) : ∀ n L, F n L = G n L := by
  refine skein_induction (Q := fun n L => F n L = G n L) ?_ ?_ ?_
  · intro n L L' h
    show F n L = G n L ↔ F n L' = G n L'
    rw [hF n L L' h, hG n L L' h]
  · intro n
    show F n (unlink (n + 1)) = G n (unlink (n + 1))
    induction n with
    | zero =>
      have hu : unlink 1 = unknot := by
        refine Link.ext fun i t => ?_
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        show unlinkCurve ((0 : Fin 1) : ℕ) t = unknotCurve t
        rw [Fin.val_zero, unlinkCurve_zero]
      have h1' : F 0 (unlink 1) = G 0 (unlink 1) := by
        rw [hu]
        exact h1
      exact h1'
    | succ n ih =>
      obtain ⟨P, M, Z, hT, hP, hM, hZ⟩ := exists_isSkeinTriple_unlink n
      have hP' := hP.isDiagramOf (Link.IsotopicB.refl _)
      have hM' := hM.isDiagramOf (Link.IsotopicB.refl _)
      have hZ' := hZ.isDiagramOf (Link.IsotopicB.refl _)
      have e1 := hFs n (n + 1) _ _ _ P M Z hT hP' hM' hZ'
      have e2 := hGs n (n + 1) _ _ _ P M Z hT hP' hM' hZ'
      apply hz
      show z * F (n + 1) (unlink (n + 1 + 1)) = z * G (n + 1) (unlink (n + 1 + 1))
      rw [← e1, ← e2, ih]
  · intro n m Lp Lm L0 P M Z hT hP hM hZ hQ0
    have e1 := hFs n m Lp Lm L0 P M Z hT hP hM hZ
    have e2 := hGs n m Lp Lm L0 P M Z hT hP hM hZ
    have hQ0' : F m L0 = G m L0 := hQ0
    have e : a * (F n Lp - G n Lp) = a' * (F n Lm - G n Lm) := by
      linear_combination e1 - e2 + z * hQ0'
    show F n Lp = G n Lp ↔ F n Lm = G n Lm
    constructor
    · intro h
      have h' : a' * (F n Lm - G n Lm) = 0 := by rw [← e, h, sub_self, mul_zero]
      exact sub_eq_zero.1 (ha'.mul_right_eq_zero.1 h')
    · intro h
      have h' : a * (F n Lp - G n Lp) = 0 := by rw [e, h, sub_self, mul_zero]
      exact sub_eq_zero.1 (ha.mul_right_eq_zero.1 h')

/-- **Skein induction for links of the 3-sphere.**  Let `Q` be a property of oriented links of
the 3-sphere with at least one component such that isotopic links have the property together, the
trivial links have the property, and for every skein triple `(L₊, L₋, L₀)` in which `L₀` has the
property, `L₊` has the property if and only if `L₋` has it.  Then every link has the property. -/
theorem skein_induction_toSphere
    {Q : (n : ℕ) → Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → Prop}
    (hQ : ∀ n K K', K.IsotopicB K' → (Q n K ↔ Q n K'))
    (h0 : ∀ n, Q n (unlink (n + 1)).toSphere)
    (hs : ∀ (n m : ℕ)
      (Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsLinkSkeinTriple Kp Km K0 → Q m K0 → (Q n Kp ↔ Q n Km)) :
    ∀ n K, Q n K := by
  intro n K
  obtain ⟨L, hL⟩ := Link.exists_isotopic_toSphere K
  exact (hQ n K _ hL).2 (skein_induction (Q := fun n L => Q n L.toSphere)
    (fun n L L' h => hQ n _ _ (Link.isotopic_toSphere_iff.2 h)) h0
    (fun n m Lp Lm L0 P M Z hT hP hM hZ =>
      hs n m _ _ _ ⟨P, M, Z, hT, hP.toSphere, hM.toSphere, hZ.toSphere⟩) n L)

/-- **Uniqueness of skein invariants of links of the 3-sphere.**  Let `a`, `a'` be units and `z`
a regular element of a commutative ring.  Two isotopy invariants `F`, `G` of oriented links of
the 3-sphere with at least one component that both satisfy the skein relation
`a F(L₊) - a' F(L₋) = z F(L₀)` and take the same value on the unknot are equal. -/
theorem skein_unique_toSphere {R : Type*} [CommRing R] {a a' z : R} (ha : IsUnit a)
    (ha' : IsUnit a') (hz : IsLeftRegular z)
    {F G : (n : ℕ) → Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (hF : ∀ n K K', K.IsotopicB K' → F n K = F n K')
    (hG : ∀ n K K', K.IsotopicB K' → G n K = G n K')
    (hFs : ∀ (n m : ℕ)
      (Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsLinkSkeinTriple Kp Km K0 → a * F n Kp - a' * F n Km = z * F m K0)
    (hGs : ∀ (n m : ℕ)
      (Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsLinkSkeinTriple Kp Km K0 → a * G n Kp - a' * G n Km = z * G m K0)
    (h1 : F 0 unknot.toSphere = G 0 unknot.toSphere) : ∀ n K, F n K = G n K := by
  intro n K
  obtain ⟨L, hL⟩ := Link.exists_isotopic_toSphere K
  rw [hF n K _ hL, hG n K _ hL]
  exact skein_unique (F := fun n L => F n L.toSphere)
    (G := fun n L => G n L.toSphere) ha ha' hz
    (fun n L L' h => hF n _ _ (Link.isotopic_toSphere_iff.2 h))
    (fun n L L' h => hG n _ _ (Link.isotopic_toSphere_iff.2 h))
    (fun n m Lp Lm L0 P M Z hT hP hM hZ =>
      hFs n m _ _ _ ⟨P, M, Z, hT, hP.toSphere, hM.toSphere, hZ.toSphere⟩)
    (fun n m Lp Lm L0 P M Z hT hP hM hZ =>
      hGs n m _ _ _ ⟨P, M, Z, hT, hP.toSphere, hM.toSphere, hZ.toSphere⟩) h1 n L

end Knot
