/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Realisation
import Canon.Lemmas.Skein.Kauffman.Unlink
import Canon.Lemmas.Skein.Kauffman.Basic
import Canon.Lemmas.Diagram.UnlinkData
import Canon.Lemmas.Diagram.MarkingCrossingChange
import Canon.Lemmas.Diagram.ExistsCode

/-!
# The empty link spans the Kauffman skein module of `ℝ³`

In the quotient of the module of the skein and framing relations of `ℝ³` by the relations removing a
trivial component, the class of every framed link is a multiple of the class of the empty link.

The proof is the induction of the skein theory of diagrams: on the number of crossings of a
plane diagram of the cores, and on the number of crossings at which the diagram differs from a
diagram of a trivial link on the same curves.  A crossing at which they differ is the crossing of
a Kauffman quadruple; the Kauffman relation expresses the link through the link with that
crossing changed and two links with fewer crossings.  A framed link whose cores form a trivial
link is a multiple of the empty link by the relations of the framing and of the trivial
component.

## Main results

* `Skein.KauffmanSphere.mem_of_forall_isotopic_unlink`: the induction, for any function of
  framed links which satisfies the Kauffman relation.
* `Skein.KauffmanSphere.mkQ_mem_span_empty_euclidean`: the class of the empty link spans.
-/

open scoped Manifold ContDiff Topology

open Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- **The induction of the skein theory of diagrams.**  Let `f` be a function of framed links of
`ℝ³` with values in a module which is constant on isotopy classes and satisfies the Kauffman
relation `f L₊ + f L₋ = x (f L₀ + f L∞)`.  If the values of `f` on the framed links whose cores
form a trivial link lie in a submodule, then so do all its values. -/
theorem mem_of_forall_isotopic_unlink {R : Type*} [Ring R] {N : Type*} [AddCommGroup N]
    [Module R N] (f : FramedLink 𝓘(ℝ, E3) E3 → N) (x : R) (S : Submodule R N)
    (hiso : ∀ L L', L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li, IsKauffmanQuadruple (Manifold.Orientation.euclidean 3) Lp Lm L0 Li →
      f Lp + f Lm = x • (f L0 + f Li))
    (hunlink : ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
      {L : FramedLink 𝓘(ℝ, E3) E3}, (L : Set E3) = bandSet b →
      (coreLink b hb).IsotopicB (Knot.unlink n) → f L ∈ S)
    (L : FramedLink 𝓘(ℝ, E3) E3) : f L ∈ S := by
  have main : ∀ (N k : ℕ) (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
      (comp : P.Dart → Fin k) (par : P.Dart → ℝ), P.numCrossings = N →
      P.IsMarking o D comp par → ∀ (b : Fin k → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b)
      (L : FramedLink 𝓘(ℝ, E3) E3), (L : Set E3) = bandSet b → D.IsDiagramOf (coreLink b hb) →
      f L ∈ S := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N IH =>
      have inner : ∀ (d k : ℕ) (P : PD) (o : P.Orientation) (D D₀ : PlaneDiagram k)
          (comp : P.Dart → Fin k) (par : P.Dart → ℝ), P.numCrossings = N →
          P.IsMarking o D comp par → (∀ i t, D₀ i t = D i t) → D₀.IsDiagramOf (Knot.unlink k) →
          (∃ s : Finset P.Crossing, s.card ≤ d ∧ ∀ c, ¬ (D₀.IsOver (comp (c, 1)) (par (c, 1)) ↔
            D.IsOver (comp (c, 1)) (par (c, 1))) → c ∈ s) →
          ∀ (b : Fin k → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b)
          (L : FramedLink 𝓘(ℝ, E3) E3), (L : Set E3) = bandSet b →
          D.IsDiagramOf (coreLink b hb) → f L ∈ S := by
        intro d
        induction d with
        | zero =>
          rintro k P o D D₀ comp par - hm hc h₀ ⟨s, hs0, hbad⟩ b hb L hL hD
          have hDD : D₀ = D := hm.eq_of_isOver_iff hc fun c => by
            by_contra hcon
            have hcs := hbad c hcon
            rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hs0)] at hcs
            exact Finset.notMem_empty c hcs
          rw [hDD] at h₀
          exact hunlink hb hL (hD.isotopic h₀)
        | succ d ih =>
          rintro k P o D D₀ comp par hN hm hc h₀ ⟨s, hsd, hbad⟩ b hb L hL hD
          by_cases hex : ∀ c : P.Crossing, D₀.IsOver (comp (c, 1)) (par (c, 1)) ↔
              D.IsOver (comp (c, 1)) (par (c, 1))
          · have hDD : D₀ = D := hm.eq_of_isOver_iff hc hex
            rw [hDD] at h₀
            exact hunlink hb hL (hD.isotopic h₀)
          · obtain ⟨c, hcb⟩ := not_forall.1 hex
            obtain ⟨D', hc', hov', hm'⟩ := hm.exists_crossingChange c
            obtain ⟨Lp, Lm, L0, Li, hq, hLp, ⟨bm, hbm, hLm, hDm⟩, ⟨P0, hP0, hlt0⟩,
              ⟨Pi, hPi, hlti⟩⟩ := exists_isKauffmanQuadruple_of_isMarking hb hL hm hD c hc' hov'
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
            have hQm := ih k (P.crossingChange c) (o.crossingChange c) D' D₀ comp par hN hm'
              (fun i t => (hc i t).trans (hc' i t).symm) h₀ ⟨s.erase c, hcard, hcov⟩ bm hbm Lm hLm
              hDm
            have hQ0 : f L0 ∈ S := by
              obtain ⟨n0, b0, hb0, o0, hL0, D0, ⟨comp0, par0, hm0⟩, hD0⟩ := hP0
              exact IH P0.numCrossings (hN ▸ hlt0) n0 P0 o0 D0 comp0 par0 rfl hm0 b0 hb0 L0 hL0
                hD0
            have hQi : f Li ∈ S := by
              obtain ⟨n1, b1, hb1, o1, hL1, D1, ⟨comp1, par1, hm1⟩, hD1⟩ := hPi
              exact IH Pi.numCrossings (hN ▸ hlti) n1 Pi o1 D1 comp1 par1 rfl hm1 b1 hb1 Li hL1
                hD1
            rw [hiso L Lp hLp, eq_sub_of_add_eq (hquad Lp Lm L0 Li hq)]
            exact S.sub_mem (S.smul_mem _ (S.add_mem hQ0 hQi)) hQm
      intro k P o D comp par hN hm b hb L hL hD
      obtain ⟨D₀, hc, h₀⟩ := D.exists_isDiagramOf_unlink
      exact inner Finset.univ.card k P o D D₀ comp par hN hm hc h₀
        ⟨Finset.univ, le_rfl, fun c _ => Finset.mem_univ c⟩ b hb L hL hD
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨P, o, D, ⟨comp, par, hm⟩, hD⟩ := PD.exists_isDiagramOf_link (coreLink b hb)
  exact main P.numCrossings n P o D comp par rfl hm b hb L hL hD

/-- **The class of the empty link spans** the quotient of the module of the skein and framing
relations of `ℝ³` by the relations removing a trivial component: the class of every framed link is a
multiple of the class of the empty link. -/
theorem mkQ_mem_span_empty_euclidean {R : Type*} [CommRing R] (a x : Rˣ)
    (L : FramedLink 𝓘(ℝ, E3) E3) :
    (KauffmanLinkModule.trivialComponentRelations (Manifold.Orientation.euclidean 3) R a x).mkQ
        (KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x L) ∈
      Submodule.span R
        {(KauffmanLinkModule.trivialComponentRelations (Manifold.Orientation.euclidean 3)
            R a x).mkQ (KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x ∅)} :=
  mem_of_forall_isotopic_unlink
    (fun L => (KauffmanLinkModule.trivialComponentRelations (Manifold.Orientation.euclidean 3)
      R a x).mkQ (KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x L)) (x : R) _
    (fun _ _ h => by rw [KauffmanLinkModule.mk_eq_mk_of_isotopic _ R a x h])
    (fun _ _ _ _ h => by
      rw [← map_add, KauffmanLinkModule.mk_add_mk_eq _ R a x h, map_smul, map_add])
    (fun {_ _} hb {_} hL h => mkQ_mem_span_of_isotopic_unlink a x hb hL h) L

end KauffmanSphere

end Skein
