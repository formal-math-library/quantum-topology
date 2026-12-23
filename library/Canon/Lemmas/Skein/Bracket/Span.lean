/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Realisation
import Canon.Lemmas.Skein.Kauffman.Unlink
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Diagram.UnlinkData
import Canon.Lemmas.Diagram.MarkingCrossingChange
import Canon.Lemmas.Diagram.ExistsCode

/-!
# The empty link spans the Kauffman bracket skein module of `ℝ³`

The class of every framed link of `ℝ³` in the Kauffman bracket skein module is a multiple of the
class of the empty link.  The proof is an induction on the number of crossings of a plane diagram
of the cores: a crossing is the crossing of a skein triple whose two smoothings have diagrams with
fewer crossings (`Skein.KauffmanSphere.exists_isKauffmanQuadruple_of_isMarking`), and a framed
link whose cores have a diagram without crossings is a multiple of the empty link by the framing
relation and the trivial component relation (`Skein.KauffmanSphere.mem_span_of_isotopic_unlink`).

## Main results

* `Skein.SkeinModule.mk_mem_span_empty`: the class of every framed link is a multiple of the
  class of the empty link.
* `Skein.SkeinModule.span_mk_empty`: the class of the empty link generates the skein module.
-/

open scoped Manifold ContDiff

open Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

open KauffmanSphere

variable {R : Type*} [CommRing R]

namespace SkeinModule

/-- **The empty link spans the Kauffman bracket skein module of `ℝ³`**: the class of every
framed link of `ℝ³` is a multiple of the class of the empty link. -/
theorem mk_mem_span_empty (A : Rˣ)
    (L : FramedLink 𝓘(ℝ, E3) E3) :
    mk (Manifold.Orientation.euclidean 3) R A L ∈
      Submodule.span R {mk (Manifold.Orientation.euclidean 3) R A ∅} := by
  set S := Submodule.span R {mk (Manifold.Orientation.euclidean 3) R A ∅} with hS
  have main : ∀ (N k : ℕ) (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
      (comp : P.Dart → Fin k) (par : P.Dart → ℝ), P.numCrossings = N →
      P.IsMarking o D comp par → ∀ (b : Fin k → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b)
      (L : FramedLink 𝓘(ℝ, E3) E3), (L : Set E3) = bandSet b → D.IsDiagramOf (coreLink b hb) →
      mk (Manifold.Orientation.euclidean 3) R A L ∈ S := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N IH =>
      intro k P o D comp par hN hm b hb L hL hD
      by_cases hpos : 0 < P.numCrossings
      · -- a crossing: the skein relation
        let c : P.Crossing := ⟨0, hpos⟩
        obtain ⟨D', hc', hov', -⟩ := hm.exists_crossingChange c
        obtain ⟨Lp, Lm, L0, Li, hq, hLp, -, ⟨P0, hP0, hlt0⟩, ⟨Pi, hPi, hlti⟩⟩ :=
          exists_isKauffmanQuadruple_of_isMarking hb hL hm hD c hc' hov'
        have htriple : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li := by
          obtain ⟨φ, hφ, hbp, -, hp, -, h0, hi, -, hp0, hpi⟩ := hq
          exact ⟨φ, hφ, hbp, hp, h0, hi, hp0, hpi⟩
        have hQ0 : mk (Manifold.Orientation.euclidean 3) R A L0 ∈ S := by
          obtain ⟨n0, b0, hb0, o0, hL0, D0, ⟨comp0, par0, hm0⟩, hD0⟩ := hP0
          exact IH P0.numCrossings (hN ▸ hlt0) n0 P0 o0 D0 comp0 par0 rfl hm0 b0 hb0 L0 hL0 hD0
        have hQi : mk (Manifold.Orientation.euclidean 3) R A Li ∈ S := by
          obtain ⟨n1, b1, hb1, o1, hL1, D1, ⟨comp1, par1, hm1⟩, hD1⟩ := hPi
          exact IH Pi.numCrossings (hN ▸ hlti) n1 Pi o1 D1 comp1 par1 rfl hm1 b1 hb1 Li hL1 hD1
        rw [mk_eq_of_isotopic _ _ _ hLp, mk_skeinTriple _ _ _ htriple]
        exact S.add_mem (S.smul_mem _ hQ0) (S.smul_mem _ hQi)
      · -- no crossing: the cores form a trivial link
        obtain ⟨D₀, hc, h₀⟩ := D.exists_isDiagramOf_unlink
        have hDD : D₀ = D := hm.eq_of_isOver_iff hc fun c => absurd c.2 (by omega)
        rw [hDD] at h₀
        refine mem_span_of_isotopic_unlink
          (fun L => mk (Manifold.Orientation.euclidean 3) R A L) (-A ^ 3)
          (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)))
          (fun L L' h => mk_eq_of_isotopic _ _ _ h) (fun L L' h => ?_) (fun L L' h => ?_) hb hL
          (hD.isotopic h₀)
        · rw [mk_eq_neg_pow_three_smul_of_isFramingTwist _ R A h, Units.val_neg,
            Units.val_pow_eq_pow_val, neg_smul]
        · rw [mk_trivialUnion _ _ _ h, neg_smul]
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨P, o, D, ⟨comp, par, hm⟩, hD⟩ := PD.exists_isDiagramOf_link (coreLink b hb)
  exact main P.numCrossings n P o D comp par rfl hm b hb L hL hD

/-- **The class of the empty link generates the Kauffman bracket skein module of `ℝ³`.** -/
theorem span_mk_empty (A : Rˣ) :
    Submodule.span R {mk (Manifold.Orientation.euclidean 3) R A ∅} = ⊤ := by
  refine top_unique ?_
  rw [← span_range_mk (Manifold.Orientation.euclidean 3) R A, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  exact mk_mem_span_empty A L

end SkeinModule

end Skein
