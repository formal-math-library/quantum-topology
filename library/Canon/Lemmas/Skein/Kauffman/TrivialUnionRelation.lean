/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Spanning
import Canon.Lemmas.Skein.Kauffman.Polynomial
import Canon.Lemmas.Skein.Kauffman.CurlRelation
import Canon.Lemmas.Skein.Kauffman.TwoRelations
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Diagram.LoopReversal
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# The module of the skein and framing relations of `ℝ³`

The module of the skein and framing relations is defined by the Kauffman relation
`L₊ + L₋ = x (L₀ + L∞)` and the framing relation `L⁽¹⁾ = a L`, before the trivial component is
removed.  This file determines the module of `ℝ³` defined by these two relations alone, over
every commutative ring and at all units `a`, `x`: it is free of rank two, on the classes of the
empty link and of the trivial framed knot.

The relation `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` removing a trivial component from a nonempty link
holds in it: it follows from the two relations, by resolving the crossing of a curl.  Only for
the empty link is it a further relation, and the submodule of all relations removing a trivial
component is spanned by the single element `T₁ - ((a + a⁻¹) x⁻¹ - 1) ∅`.

## Main results

* `Skein.KauffmanSphere.mk_eq_smul_mk_annulusLink_one`: in the module of the skein and framing
  relations of `ℝ³` a nonempty framed link `L` is `F(L)` times the trivial framed knot, for every
  Kauffman polynomial `F` of framed links.
* `Skein.KauffmanSphere.mk_trivialUnion_of_nonempty`: the relation removing a trivial component
  from a nonempty framed link of `ℝ³`.
* `Skein.KauffmanSphere.trivialComponentRelations_eq_span`: the relations removing a trivial
  component are spanned by the one for the empty link.
* `Skein.KauffmanSphere.exists_basis_mk_empty_mk_annulusLink_one`: the module of `ℝ³` defined by
  the two relations is free on the empty link and the trivial framed knot.
* `Skein.IsKauffmanPolynomial.eq_of_ne_empty_euclidean`: two Kauffman polynomials of framed
  links of `ℝ³` agree on the nonempty links.
-/

open scoped Manifold ContDiff Topology

open Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

namespace KauffmanSphere

open Unlink

/-! ### Codes without crossings -/

/-- A framed link of `ℝ³` with a code without crossings is swept out by bands whose cores form a
trivial link, as many as the code has components. -/
theorem IsCode.exists_isotopic_unlink {L : FramedLink 𝓘(ℝ, E3) E3} {P : PD} (h : IsCode L P)
    (h0 : P.numCrossings = 0) :
    ∃ (b : Fin P.numComponentsB → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b),
      (L : Set E3) = bandSet b ∧ (coreLink b hb).IsotopicB (Knot.unlink P.numComponentsB) := by
  obtain ⟨n, b, hb, o, hL, D, hP, hD⟩ := h
  obtain rfl : n = P.numComponentsB := hP.numComponents_eq.symm
  have hcr : D.crossings = ∅ := by
    have h1 := hP.numCrossings_eq
    rw [h0, PlaneDiagram.crossingNumber] at h1
    exact (Set.ncard_eq_zero D.finite_crossings).1 h1.symm
  exact ⟨b, hb, hL, hD.isotopic_unlink_of_crossings_eq_empty hcr⟩

/-- The first `m` flat annuli about the circles of the standard unlink have a code without
crossings, with `m` components. -/
theorem exists_isCode_annulusLink (m : ℕ) :
    ∃ P : PD, IsCode (annulusLink m) P ∧ P.numCrossings = 0 ∧ P.numComponentsB = m := by
  have hb := isBandFamily_annulusBand m
  have hcore : coreLink (fun i : Fin m => Unlink.annulusBand i) hb = Knot.unlink m := by
    refine Knot.Link.ext fun i θ => ?_
    show Unlink.annulusBand i (θ / (2 * Real.pi), 0) = Knot.unlinkCurve i θ
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
      field_simp
    rw [annulusBand_apply, e]
    ext k
    fin_cases k <;> simp [Knot.unlinkCurve, unlinkCentre, annulusRadius]
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero m
  obtain ⟨P, o, hP⟩ := PD.exists_presents D
  exact ⟨P, ⟨m, _, hb, o, rfl, D, hP, hcore ▸ hD⟩, hP.numCrossings_eq.trans hc,
    hP.numComponents_eq⟩

/-! ### The flat annuli -/

variable {R : Type*} [CommRing R] (a x : Rˣ)

/-- **One flat annulus less.**  In the module of the skein and framing relations of `ℝ³` the class
of `m + 2` flat annuli is a multiple of the class of `m + 1` of them: a bump on the last annulus and
the loop of a curl beside it give a union with a trivial framed knot for which the relation removing
the trivial component holds, and this union has a code without crossings with `m + 2` components. -/
theorem mk_annulusLink_add_two_mem (m : ℕ) :
    KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x (annulusLink (m + 2)) ∈
      Submodule.span R {KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x
        (annulusLink (m + 1))} := by
  obtain ⟨L, L₂, h1, -, h12⟩ := exists_isFramingTwist_twist (0 : Fin (m + 1) → ℤ) 0
  have hLA : L.IsotopicB (annulusLink (m + 1)) :=
    Quotient.exact (h1.symm.trans (skeinClass_twist_zero_framedUnlink (m + 1)))
  obtain ⟨L₁, L₁', hiso1, hU, hrel⟩ :=
    KauffmanLinkModule.exists_isTrivialUnion_mk_eq (Manifold.Orientation.euclidean 3) h12
  obtain ⟨P, hP, hP0, hPc⟩ := exists_isCode_annulusLink (m + 1)
  have hL₁ : L₁.IsotopicB (annulusLink (m + 1)) := Relation.EqvGen.trans _ _ _ hiso1 hLA
  have hP1 : IsCode L₁' P.addLoop :=
    IsTrivialUnion.isCode_addLoop hU (hP.of_isotopic (Relation.EqvGen.symm _ _ hL₁))
  obtain ⟨b, hb, hset, hunl⟩ := IsCode.exists_isotopic_unlink hP1 hP0
  have hc : P.addLoop.numComponentsB = m + 2 :=
    (PD.numComponents_loops_add P 1).trans (by rw [hPc])
  have key := mem_iff_of_isotopic_unlink
    (KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x) a
    (Submodule.span R {KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x
      (annulusLink (m + 1))})
    (fun _ _ h => KauffmanLinkModule.mk_eq_mk_of_isotopic _ R a x h)
    (fun _ _ h => KauffmanLinkModule.mk_eq_smul_mk _ R a x h) hb hset hunl
  rw [hc] at key
  rw [← key, hrel R a x, KauffmanLinkModule.mk_eq_mk_of_isotopic _ R a x hL₁]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- In the module of the skein and framing relations of `ℝ³` the class of one or more flat annuli is
a multiple of the class of one flat annulus. -/
theorem mk_annulusLink_succ_mem (m : ℕ) :
    KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x (annulusLink (m + 1)) ∈
      Submodule.span R {KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x
        (annulusLink 1)} := by
  induction m with
  | zero => exact Submodule.mem_span_singleton_self _
  | succ m ih =>
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 ih) (mk_annulusLink_add_two_mem a x m)

/-- The flat annulus about the first circle of the standard unlink is a trivial framed knot. -/
theorem isTrivialKnot_annulusLink_one :
    IsTrivialKnot (Manifold.Orientation.euclidean 3) (annulusLink 1) := by
  have h := isTrivialUnion_annulusLink 0
  rw [annulusLink_zero] at h
  exact isTrivialUnion_empty_iff.1 h

/-! ### The module of the two relations -/

/-- **The empty link and the trivial framed knot span.**  In the module of the skein and framing
relations of `ℝ³` the class of every framed link is a combination of the classes of the empty link
and of one flat annulus. -/
theorem mk_mem_span_pair (L : FramedLink 𝓘(ℝ, E3) E3) :
    KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x L ∈
      Submodule.span R {KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x ∅,
        KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x (annulusLink 1)} := by
  refine mem_of_forall_isotopic_unlink
    (KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x) (x : R) _
    (fun _ _ h => KauffmanLinkModule.mk_eq_mk_of_isotopic _ R a x h)
    (fun _ _ _ _ h => KauffmanLinkModule.mk_add_mk_eq _ R a x h)
    (fun {n _} hb {_} hL h => ?_) L
  rw [mem_iff_of_isotopic_unlink
    (KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x) a _
    (fun _ _ h => KauffmanLinkModule.mk_eq_mk_of_isotopic _ R a x h)
    (fun _ _ h => KauffmanLinkModule.mk_eq_smul_mk _ R a x h) hb hL h]
  cases n with
  | zero =>
    rw [annulusLink_zero]
    exact Submodule.subset_span (Set.mem_insert _ _)
  | succ n =>
    exact Submodule.span_mono (Set.subset_insert _ _) (mk_annulusLink_succ_mem a x n)

variable {a x}

/-- **A nonempty framed link is its Kauffman polynomial times the trivial framed knot.**  In the
module of the skein and framing relations of `ℝ³` the class of a nonempty framed link `L` is `F(L)`
times the class of the flat annulus, for every Kauffman polynomial `F` of framed links. -/
theorem mk_eq_smul_mk_annulusLink_one {F : FramedLink 𝓘(ℝ, E3) E3 → R}
    (hF : IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F)
    {L : FramedLink 𝓘(ℝ, E3) E3} (hL : L ≠ ∅) :
    KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x L =
      F L • KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x (annulusLink 1) :=
  KauffmanLinkModule.mk_eq_smul_mk_of_mem_span_pair isTrivialKnot_annulusLink_one hF hL
    (mk_mem_span_pair a x L)

/-- **The Kauffman polynomial of framed links of `ℝ³` is unique on the nonempty links**, over
every commutative ring and at all units `a`, `x`. -/
theorem _root_.Skein.IsKauffmanPolynomial.eq_of_ne_empty_euclidean
    {F F' : FramedLink 𝓘(ℝ, E3) E3 → R}
    (hF : IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F)
    (hF' : IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F')
    {L : FramedLink 𝓘(ℝ, E3) E3} (hL : L ≠ ∅) : F L = F' L :=
  hF.eq_of_mem_span_pair hF' isTrivialKnot_annulusLink_one hL (mk_mem_span_pair a x L)

variable (a x)

/-- **A trivial component beside a nonempty link is removed by the two relations.**  In the
module of the skein and framing relations of `ℝ³` the union of a nonempty framed link `L` with a
trivial framed knot is `((a + a⁻¹) x⁻¹ - 1)` times `L`. -/
theorem mk_trivialUnion_of_nonempty {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (hL : (L : Set E3).Nonempty) (h : IsTrivialUnion (Manifold.Orientation.euclidean 3) L L') :
    KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x L' =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
        KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x L := by
  obtain ⟨F, hF, hloop⟩ := exists_isKauffmanPolynomial_euclidean a x
  exact KauffmanLinkModule.mk_trivialUnion_of_mem_span_pair isTrivialKnot_annulusLink_one hF
    hloop (mk_mem_span_pair a x) hL h

/-- **All trivial framed knots of `ℝ³` have the same class** in the module of the skein and framing
relations. -/
theorem mk_eq_mk_annulusLink_one_of_isTrivialKnot {T : FramedLink 𝓘(ℝ, E3) E3}
    (hT : IsTrivialKnot (Manifold.Orientation.euclidean 3) T) :
    KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x T =
      KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x (annulusLink 1) := by
  obtain ⟨F, hF, -⟩ := exists_isKauffmanPolynomial_euclidean a x
  exact KauffmanLinkModule.mk_eq_mk_of_isTrivialKnot isTrivialKnot_annulusLink_one hF hT
    (mk_mem_span_pair a x T)

/-- **The relations removing a trivial component are spanned by the one for the empty link.**  In
the module of the skein and framing relations of `ℝ³` the submodule of the relations
`L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` is spanned by the single element `T₁ - ((a + a⁻¹) x⁻¹ - 1) ∅`, for
the flat annulus `T₁`: the relations for the nonempty links hold already. -/
theorem trivialComponentRelations_eq_span :
    KauffmanLinkModule.trivialComponentRelations (Manifold.Orientation.euclidean 3) R a x =
      Submodule.span R {KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x
          (annulusLink 1) -
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
          KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x ∅} := by
  obtain ⟨F, hF, hloop⟩ := exists_isKauffmanPolynomial_euclidean a x
  exact KauffmanLinkModule.trivialComponentRelations_eq_span_of_mem_span_pair
    isTrivialKnot_annulusLink_one hF hloop (mk_mem_span_pair a x)

/-- **The module of the skein and framing relations of `ℝ³` is free of rank two**, on the
classes of the empty link and of the trivial framed knot, over every commutative ring and at all
units `a`, `x`. -/
theorem exists_basis_mk_empty_mk_annulusLink_one :
    ∃ b : Module.Basis (Fin 2) R
        (KauffmanLinkModule (Manifold.Orientation.euclidean 3) R a x),
      b 0 = KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x ∅ ∧
        b 1 = KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x (annulusLink 1) := by
  obtain ⟨F, hF, -⟩ := exists_isKauffmanPolynomial_euclidean a x
  exact KauffmanLinkModule.exists_basis_of_mem_span_pair isTrivialKnot_annulusLink_one hF
    (mk_mem_span_pair a x)

end KauffmanSphere

end Skein
