/-
Links in thickened surfaces of which one part passes over another: an invariant of isomorphisms
and of destabilisations along vertical annuli, with the virtual Hopf link as an example.
-/
import Canon.Virtual.StableEquivalence
import Canon.Knot.Complement
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Virtual.OverLinked
import Canon.Lemmas.Virtual.Pairs
import Canon.Lemmas.Virtual.SurfaceIsotopyExtension

/-!
# Links of which one part passes over another

A link in a thickened surface is over-linked when some union of its components is passed over by
the rest of the link, in the sense of `Virtual.IsOverLinked`: a continuous map from the complement
of these components to the punctured plane, equal to `1` on the lower boundary surface, has no
continuous logarithm on the other components.

* `Virtual.SurfaceLink.IsOverLinked`: the property;
* `Virtual.SurfaceLink.IsIsomorphic.isOverLinked`: isomorphic pairs share it;
* `Virtual.SurfaceLink.IsVerticalDestabilisation.isOverLinked_iff`: so do a pair and its
  destabilisation along a vertical annulus;
* `Virtual.SurfaceLink.IsIsotopic.isOverLinked_iff`: so do isotopic pairs, whose links are carried
  one onto the other by a homeomorphism of the thickened surface fixing both boundary surfaces;
* `Virtual.SurfaceLink.isOverLinked_hopfPair`: the virtual Hopf link has it, the meridian passing
  once over the longitude;
* `Virtual.SurfaceLink.not_isOverLinked_of_disjoint_proj`: a link whose components have disjoint
  projections to the surface does not have it.
-/

open scoped Manifold ContDiff
open Virtual.Witnesses

namespace Virtual.SurfaceLink

/-- Some union of components of the link of `P` is passed over by the rest of the link: there is
a continuous map from the complement of these components in the thickened surface to the
punctured plane, equal to `1` on the lower boundary surface, which has no continuous logarithm on
the other components. -/
def IsOverLinked (P : SurfaceLink) : Prop := Virtual.IsOverLinked P.link.carrier

/-- A link in a thickened surface does not meet the lower boundary surface. -/
theorem snd_ne_zero_of_mem_carrier (P : SurfaceLink) {p : P.S × unitInterval}
    (hp : p ∈ P.link.carrier) : p.2 ≠ 0 := by
  obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
  intro h0
  have h1 := (P.mem_interior i t).1
  rw [h0] at h1
  exact lt_irrefl _ h1

/-- Isomorphic pairs are over-linked together: the isomorphism carries the map that detects it
along, since it keeps the lower boundary surface below. -/
theorem IsIsomorphic.isOverLinked {P Q : SurfaceLink} (h : IsIsomorphic P Q)
    (hP : P.IsOverLinked) : Q.IsOverLinked := by
  obtain ⟨Φ, -, hbot, hlink⟩ := h
  have h1 := Virtual.IsOverLinked.image_homeomorph hP Φ.toHomeomorph hbot
  have h2 : (Φ.toHomeomorph : P.S × unitInterval → Q.S × unitInterval) '' P.link.carrier =
      Q.link.carrier := hlink
  rw [h2] at h1
  exact h1

/-- Isotopic pairs are over-linked together: a homeomorphism of the thickened surface which
fixes the two boundary surfaces carries the link of the one onto the link of the other, and it
carries along the map that detects a part of the link passing over the rest. -/
theorem IsIsotopic.isOverLinked_iff {P Q : SurfaceLink} (h : P.IsIsotopic Q) :
    P.IsOverLinked ↔ Q.IsOverLinked := by
  obtain ⟨L, h₁, h₂, hE, rfl⟩ := h
  obtain ⟨Φ, h0, -, hΦ⟩ := P.exists_homeomorph_of_equivalent L h₁ hE
  have hbot : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0 := by
    intro p
    constructor
    · intro hp
      have h2 : Φ p = Φ ((Φ p).1, 0) := by
        rw [h0]
        exact Prod.ext rfl hp
      rw [Φ.injective h2]
    · intro hp
      have h2 : p = (p.1, 0) := Prod.ext rfl hp
      rw [h2, h0]
  have hbot' : ∀ q, (Φ.symm q).2 = 0 ↔ q.2 = 0 := by
    intro q
    have h2 := hbot (Φ.symm q)
    rw [Φ.apply_symm_apply] at h2
    exact h2.symm
  constructor
  · intro hP
    have h3 := Virtual.IsOverLinked.image_homeomorph hP Φ hbot
    rw [hΦ] at h3
    exact h3
  · intro hQ
    have hQ' : Virtual.IsOverLinked L.carrier := hQ
    have h3 := Virtual.IsOverLinked.image_homeomorph hQ' Φ.symm hbot'
    have h4 : Φ.symm '' L.carrier = P.link.carrier := by
      rw [← hΦ, Set.image_image]
      simp
    rw [h4] at h3
    exact h3

/-- A destabilisation along a vertical annulus carries the link of `P` onto the link of `Q` by
the cut times the identity of the interval. -/
theorem IsVerticalDestabilisation.exists_carrier_eq {P Q : SurfaceLink}
    (h : IsVerticalDestabilisation P Q) :
    ∃ g : PartialDiffeomorph P.model Q.model P.S Q.S ∞,
      (∀ p ∈ P.link.carrier, p.1 ∈ g.source) ∧
        Q.link.carrier = (fun p : P.S × unitInterval => (g p.1, p.2)) '' P.link.carrier := by
  obtain ⟨c, g, hn, hcut, hmiss, hlink⟩ := h
  refine ⟨g, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    rw [hcut.1]
    exact hmiss i t
  · ext q
    constructor
    · intro hq
      obtain ⟨j, t, rfl⟩ := Knot.Link.mem_carrier.1 hq
      refine ⟨P.link (Fin.cast hn.symm j) t, Knot.Link.mem_carrier.2 ⟨_, t, rfl⟩, ?_⟩
      have h1 := hlink (Fin.cast hn.symm j) t
      rw [Fin.cast_cast, Fin.cast_eq_self] at h1
      exact h1.symm
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
      exact Knot.Link.mem_carrier.2 ⟨Fin.cast hn i, t, hlink i t⟩

/-- A pair and its destabilisation along a vertical annulus are over-linked together.  The map
that detects it is made equal to `1` near the annulus, or near the two caps, by lifting a
homotopy through the exponential map; then it passes through the cut. -/
theorem IsVerticalDestabilisation.isOverLinked_iff {P Q : SurfaceLink}
    (h : IsVerticalDestabilisation P Q) : P.IsOverLinked ↔ Q.IsOverLinked := by
  obtain ⟨g, hsrc, hQ⟩ := h.exists_carrier_eq
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  constructor
  · intro hP
    have h1 := Virtual.IsOverLinked.image_openPartialHomeomorph hP g.toOpenPartialHomeomorph hsrc
      (fun p hp => P.snd_ne_zero_of_mem_carrier hp)
    have h2 : (fun p : P.S × unitInterval => (g.toOpenPartialHomeomorph p.1, p.2)) ''
        P.link.carrier = Q.link.carrier := hQ.symm
    rw [h2] at h1
    exact h1
  · intro hQ'
    have htgt : ∀ q ∈ Q.link.carrier, q.1 ∈ g.toOpenPartialHomeomorph.symm.source := by
      intro q hq
      rw [hQ] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact g.map_source (hsrc p hp)
    have h1 := Virtual.IsOverLinked.image_openPartialHomeomorph hQ'
      g.toOpenPartialHomeomorph.symm htgt (fun q hq => Q.snd_ne_zero_of_mem_carrier hq)
    have h2 : (fun q : Q.S × unitInterval => (g.toOpenPartialHomeomorph.symm q.1, q.2)) ''
        Q.link.carrier = P.link.carrier := by
      rw [hQ, Set.image_image]
      have h3 : ∀ p ∈ P.link.carrier,
          (g.toOpenPartialHomeomorph.symm (g p.1), p.2) = id p := fun p hp =>
        Prod.ext (g.left_inv (hsrc p hp)) rfl
      rw [Set.image_congr h3, Set.image_id]
    rw [h2] at h1
    exact h1

/-- A link whose components have pairwise disjoint projections to the surface is not over-linked:
each union of components can be lowered to the lower boundary surface without meeting the
others. -/
theorem not_isOverLinked_of_disjoint_proj (P : SurfaceLink)
    (h : ∀ i j s t, i ≠ j → (P.link i s).1 ≠ (P.link j t).1) : ¬ P.IsOverLinked := by
  rintro ⟨A, f, hAL, hA, hLA, hf, hf0, hf1, hlog⟩
  refine hlog (Virtual.exists_log_of_disjoint_fst hf hf0 hf1 ?_)
  rintro p ⟨hpL, hpA⟩ q hqA hpq
  obtain ⟨i, s, rfl⟩ := Knot.Link.mem_carrier.1 hpL
  obtain ⟨j, t, rfl⟩ := Knot.Link.mem_carrier.1 (hAL hqA)
  by_cases hij : i = j
  · subst hij
    have hconn : IsPreconnected (Set.range (P.link i)) :=
      isPreconnected_range (P.link.contMDiff i).continuous
    have hsub : Set.range (P.link i) ⊆ A ∪ P.link.carrier \ A := by
      rintro x ⟨u, rfl⟩
      by_cases hxA : P.link i u ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨Knot.Link.mem_carrier.2 ⟨i, u, rfl⟩, hxA⟩
    have hdis : Set.range (P.link i) ∩ (A ∩ (P.link.carrier \ A)) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hx, -, hx'⟩
      exact hx' hx
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn A _ hA hLA hsub hdis with h1 | h1
    · exact hpA (h1 ⟨s, rfl⟩)
    · exact (h1 ⟨t, rfl⟩).2 hqA
  · exact h i j s t hij hpq

/-- The union of the circle `1 × S¹` at level one third and the circle `S¹ × 1` at level two
thirds in the thickened torus is over-linked: the map `1 - 3 s z`, in the coordinates
`((z, w), s)`, vanishes exactly on the first circle, is `1` on the lower boundary, and winds once
around the origin along the second circle. -/
theorem isOverLinked_hopfSet :
    Virtual.IsOverLinked ({p : (Circle × Circle) × unitInterval | p.1.1 = 1 ∧ p.2 = third} ∪
      {p : (Circle × Circle) × unitInterval | p.1.2 = 1 ∧ p.2 = twoThirds}) := by
  set A : Set ((Circle × Circle) × unitInterval) := {p | p.1.1 = 1 ∧ p.2 = third} with hA
  set B : Set ((Circle × Circle) × unitInterval) := {p | p.1.2 = 1 ∧ p.2 = twoThirds} with hB
  have hAc : IsClosed A :=
    (isClosed_eq (continuous_fst.comp continuous_fst) continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)
  have hBc : IsClosed B :=
    (isClosed_eq (continuous_snd.comp continuous_fst) continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)
  have hdiff : (A ∪ B) \ A = B := by
    ext p
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h1
      exact ⟨Or.inr h1, fun h2 => third_ne_twoThirds (h2.2.symm.trans h1.2)⟩
  have h3 : ((third : unitInterval) : ℝ) = 1 / 3 := rfl
  have h23 : ((twoThirds : unitInterval) : ℝ) = 2 / 3 := rfl
  refine ⟨A, fun p => 1 - 3 * ((p.2 : ℝ) : ℂ) * (p.1.1 : ℂ), Set.subset_union_left, hAc, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hdiff]
    exact hBc
  · refine Continuous.continuousOn ?_
    fun_prop
  · intro p hp h0
    have h1 : (3 : ℂ) * ((p.2 : ℝ) : ℂ) * (p.1.1 : ℂ) = 1 := by
      linear_combination -h0
    have h2 : (3 : ℝ) * (p.2 : ℝ) = 1 := by
      have h4 := congrArg norm h1
      rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, norm_one, mul_one,
        Real.norm_of_nonneg p.2.2.1] at h4
      simpa using h4
    have h5 : (p.2 : ℝ) = 1 / 3 := by linarith
    have h6 : (p.1.1 : ℂ) = 1 := by
      rw [h5] at h1
      push_cast at h1
      linear_combination h1
    exact hp ⟨Circle.ext h6, Subtype.ext (h5.trans h3.symm)⟩
  · intro x
    simp
  · rw [hdiff]
    rintro ⟨θ, hθ, hθe⟩
    have hmem : ∀ t : ℝ, ((Circle.exp t, (1 : Circle)), twoThirds) ∈ B := fun t => ⟨rfl, rfl⟩
    refine Virtual.not_continuous_log_of_re_neg
      (φ := fun t => θ ((Circle.exp t, (1 : Circle)), twoThirds)) ?_ ?_ ?_
    · refine hθ.comp_continuous ?_ hmem
      fun_prop
    · simp
    · intro t
      rw [← hθe _ (hmem t)]
      have hE : Complex.exp (t * Complex.I) * Complex.exp (-(t * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have h7 : (1 - 3 * (((twoThirds : unitInterval) : ℝ) : ℂ) * (Circle.exp t : ℂ)) *
          Complex.exp (-(t * Complex.I)) = Complex.exp (-(t * Complex.I)) - 2 := by
        rw [h23, Circle.coe_exp]
        push_cast
        linear_combination (-2 : ℂ) * hE
      rw [h7]
      have h8 : (Complex.exp (-(t * Complex.I))).re = Real.cos t := by
        have h9 : -(↑t * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h9, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rw [Complex.sub_re, h8]
      have h10 := Real.cos_le_one t
      norm_num
      linarith

/-- The virtual Hopf link is over-linked: its meridian, at the level two thirds, passes once over
its longitude, at the level one third. -/
theorem isOverLinked_hopfPair : hopfPair.IsOverLinked := by
  have h : hopfPair.link.carrier =
      {p : (Circle × Circle) × unitInterval | p.1.1 = 1 ∧ p.2 = third} ∪
        {p : (Circle × Circle) × unitInterval | p.1.2 = 1 ∧ p.2 = twoThirds} := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
      fin_cases i
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine Knot.Link.mem_carrier.2 ⟨(1 : Fin 2), Complex.arg (p.1.2 : ℂ), ?_⟩
        refine Prod.ext (Prod.ext h1.symm ?_) h2.symm
        exact Circle.exp_arg p.1.2
      · refine Knot.Link.mem_carrier.2 ⟨(0 : Fin 2), Complex.arg (p.1.1 : ℂ), ?_⟩
        refine Prod.ext (Prod.ext ?_ h1.symm) h2.symm
        exact Circle.exp_arg p.1.1
  have h' := isOverLinked_hopfSet
  rw [← h] at h'
  exact h'

end Virtual.SurfaceLink
