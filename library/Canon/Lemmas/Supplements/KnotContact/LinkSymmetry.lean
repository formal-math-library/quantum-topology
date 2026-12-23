/-
The action of an isometry between knots on the chords and discs of links with a fibre sphere.
-/
import Canon.KnotContact.Enhanced
import Canon.Lemmas.KnotContact.LinkArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Feet
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Discs

/-!
# Isometries between knots act on the discs of links

An isometry between two knots that carries the point `p` to `p'` carries the link of the first knot
and the fibre sphere over `p` to that of the second knot and the fibre sphere over `p'`.  So it
carries chords to chords of the same kind and degree, and discs to discs of the same shape.

## Main definitions

* `Supplements.LinkSymmetry.linkChord`, `Supplements.LinkSymmetry.linkDisc`: the action on the
  chords and discs of a link.

## Main results

* `Supplements.LinkSymmetry.degree_linkChord`: degrees of chords are kept.
* `Supplements.LinkSymmetry.isProductDisc_linkDisc`: so are the discs that the product counts.
* `Supplements.LinkSymmetry.arcClass_linkDisc`: the classes of the boundary arcs of an image.
-/

open Filter KnotContact Topology
open scoped RealInnerProductSpace

noncomputable section

namespace Supplements.LinkSymmetry

variable {K K' : SpaceKnot} (σ : KnotIsometry K K') {p p' : Space} (hp : σ.map p = p')

/-- The Reeb flow is kept. -/
private theorem reebFlow_lift (t : ℝ) (x : Phase) :
    reebFlow t (σ.lift x) = σ.lift (reebFlow t x) := by
  simp [reebFlow, KnotIsometry.lift_apply]

/-- The points of a conormal torus are those with images on the other one. -/
private theorem lift_mem_unitConormal {x : Phase} :
    σ.lift x ∈ unitConormal K' ↔ x ∈ unitConormal K :=
  ⟨fun h => by simpa [KnotIsometry.symm_lift] using σ.symm.lift_mem_unitConormal h,
    σ.lift_mem_unitConormal⟩

include hp

/-- The points of a fibre sphere are those with images on the sphere over the image. -/
private theorem lift_mem_unitFibre {x : Phase} : σ.lift x ∈ unitFibre p' ↔ x ∈ unitFibre p := by
  subst hp
  simp [unitFibre, KnotIsometry.lift_apply]

/-- The cone over a link is carried to the cone over the other one. -/
private theorem lift_mem_cone {x : Phase} (hx : x ∈ conormalCone K ∪ fibreCone p) :
    σ.lift x ∈ conormalCone K' ∪ fibreCone p' :=
  hx.imp σ.lift_mem_conormalCone fun h => ⟨(congrArg σ.map h.1).trans hp, σ.lift_snd_ne_zero.2 h.2⟩

/-- The second derivative of the distance to a point along a knot is that for the images. -/
private theorem footHessian_map {q : Space} (hq : ∃ s, K 0 s = q) :
    footHessian K' p' (σ.map q) = footHessian K p q := by
  obtain ⟨h1, h2⟩ := σ.deriv_parameter_map hq
  rw [footHessian, footHessian, h1, h2, ← hp, ← map_sub, σ.map.inner_map_map, real_inner_smul_left,
    real_inner_smul_right, σ.map.inner_map_map, ← mul_assoc, σ.slope_mul_slope, one_mul]

/-- The action on the chords of a link. -/
def linkChord (c : LinkChord K p) : LinkChord K' p' where
  start := σ.lift c.start
  length := c.length
  length_pos := c.length_pos
  start_mem := c.start_mem.imp (lift_mem_unitConormal σ).2 (lift_mem_unitFibre σ hp).2
  finish_mem := by
    rw [reebFlow_lift]
    exact c.finish_mem.imp (lift_mem_unitConormal σ).2 (lift_mem_unitFibre σ hp).2

theorem finish_linkChord (c : LinkChord K p) : (linkChord σ hp c).finish = σ.lift c.finish :=
  reebFlow_lift σ _ _

theorem isPure_linkChord {c : LinkChord K p} : (linkChord σ hp c).IsPure ↔ c.IsPure := by
  rw [LinkChord.IsPure, finish_linkChord, lift_mem_unitConormal]
  exact and_congr (lift_mem_unitConormal σ) Iff.rfl

theorem isToKnot_linkChord {c : LinkChord K p} : (linkChord σ hp c).IsToKnot ↔ c.IsToKnot := by
  rw [LinkChord.IsToKnot, finish_linkChord, lift_mem_unitConormal]
  exact and_congr (lift_mem_unitFibre σ hp) Iff.rfl

theorem isFromKnot_linkChord {c : LinkChord K p} :
    (linkChord σ hp c).IsFromKnot ↔ c.IsFromKnot := by
  rw [LinkChord.IsFromKnot, finish_linkChord, lift_mem_unitFibre σ hp]
  exact and_congr (lift_mem_unitConormal σ) Iff.rfl

/-- **Degrees of chords** are kept. -/
theorem degree_linkChord (c : LinkChord K p) : (linkChord σ hp c).degree = c.degree := by
  rw [LinkChord.degree, LinkChord.degree]
  by_cases h : c.IsPure
  · rw [dif_pos h, dif_pos ((isPure_linkChord σ hp).2 h)]
    exact σ.degree_chord (c.toReebChord h)
  rw [dif_neg h, dif_neg (mt (isPure_linkChord σ hp).1 h)]
  by_cases h' : c.IsFromKnot
  · obtain ⟨s, hs, -⟩ := h'.1
    rw [if_pos h', if_pos ((isFromKnot_linkChord σ hp).2 h'), ← footHessian_map σ hp ⟨s, hs⟩]
    rfl
  · obtain ⟨-, s, hs, -⟩ := (c.isPure_or.resolve_left h).resolve_right h'
    rw [if_neg h', if_neg (mt (isFromKnot_linkChord σ hp).1 h'), finish_linkChord,
      ← footHessian_map σ hp ⟨s, hs⟩]
    rfl

/-- The image of a map is asymptotic to the image of the chord. -/
private theorem isAsymptoticToCylinder_lift {u : ℂ → Phase} {x τ : ℝ} {c : LinkChord K p} {b : Bool}
    (h : IsAsymptoticToCylinder u x τ (c.cylinder b)) :
    IsAsymptoticToCylinder (fun z => σ.lift (u z)) x τ ((linkChord σ hp c).cylinder b) := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, ?_⟩
  convert h.equiv_comp σ.lift using 2 with w
  simp [LinkChord.cylinder, flowCylinder, linkChord, KnotIsometry.lift_apply, norm_smul]

variable {J J' : Phase → Phase →L[ℝ] Phase} (hJ : σ.carry J = J')

/-- The action on the discs of a link. -/
def linkDisc (D : LinkDisc K p J) : LinkDisc K' p' J' where
  arity := D.arity
  puncture := D.puncture
  puncture_strictMono := D.puncture_strictMono
  isPositive := D.isPositive
  toFun z := σ.lift (D.toFun z)
  top := linkChord σ hp D.top
  chord i := linkChord σ hp (D.chord i)
  shape := by simpa only [isPure_linkChord, isToKnot_linkChord, isFromKnot_linkChord] using D.shape
  contDiffOn := σ.lift.contDiff.comp_contDiffOn D.contDiffOn
  fibre_ne_zero z hz := σ.lift_snd_ne_zero.2 (D.fibre_ne_zero z hz)
  holomorphic z hz := by
    rw [σ.fderivWithin_lift _ hz.1, σ.fderivWithin_lift _ hz.1, ← hJ, σ.carry_lift, ← map_add,
      D.holomorphic z hz, map_zero]
  boundary s hs := lift_mem_cone σ hp (D.boundary s hs)
  asymptotic_top := isAsymptoticToCylinder_lift σ hp D.asymptotic_top
  asymptotic i := isAsymptoticToCylinder_lift σ hp (D.asymptotic i)
  cylindrical := hJ ▸ σ.isCylindrical_carry D.cylindrical

/-- Discs that are the same have images that are the same. -/
theorem isSame_linkDisc {D E : LinkDisc K p J} (h : D.IsSame E) :
    (linkDisc σ hp hJ D).IsSame (linkDisc σ hp hJ E) := by
  obtain ⟨a, ha, b, c, hc, e, ht, hi, hf⟩ := h
  refine ⟨a, ha, b, c, hc, e, congrArg (linkChord σ hp) ht,
    fun i => ⟨congrArg (linkChord σ hp) (hi i).1, (hi i).2⟩, fun z hz => ?_⟩
  refine (congrArg σ.lift (hf z hz)).trans ?_
  simp [KnotIsometry.lift_apply, linkDisc]

/-- **The discs that the product counts** are carried to such discs. -/
theorem isProductDisc_linkDisc {a c : LinkChord K p} {D : LinkDisc K p J}
    (h : IsProductDisc a c D) :
    IsProductDisc (linkChord σ hp a) (linkChord σ hp c) (linkDisc σ hp hJ D) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, rfl, h6, h7, h8⟩ := h
  refine ⟨⟨(isToKnot_linkChord σ hp).2 h1, h2, h3, (isFromKnot_linkChord σ hp).2 h4, h5⟩, rfl,
    fun i hi => congrArg (linkChord σ hp) (h6 i hi),
    fun i hi => (isPure_linkChord σ hp).2 (h7 i hi), ?_⟩
  rw [← h8, LinkDisc.dimension, LinkDisc.dimension]
  refine congrArg₂ (fun a b : ℤ => a + b) (congrArg _ (degree_linkChord σ hp _))
    (Finset.sum_congr rfl fun i _ => ?_)
  exact if_congr Iff.rfl (congrArg _ (degree_linkChord σ hp _))
    (congrArg (fun n : ℕ => -(n : ℤ)) (degree_linkChord σ hp _))

/-- **The classes of the boundary arcs of an image**, for an isometry that acts on the coordinates
of the conormal tori by the map `A`. -/
theorem arcClass_linkDisc {N N' : ℝ → Space} {A : ℝ × ℝ → ℝ × ℝ} (hA : Continuous A)
    (h : ∀ v, σ.lift (torusPoint K N v.1 v.2) = torusPoint K' N' (A v).1 (A v).2)
    {coord : LinkChord K p → Bool → ℝ × ℝ} {coord' : LinkChord K' p' → Bool → ℝ × ℝ}
    {D : LinkDisc K p J} {j : Fin (D.arity + 1)} {γ γ' : Multiplicative (ℤ × ℤ)}
    (hD : D.HasArcClass N coord j γ) (hE : (linkDisc σ hp hJ D).HasArcClass N' coord' j γ') :
    coord' (linkChord σ hp (D.arcTarget j).1) (D.arcTarget j).2 +
        (2 * Real.pi) • ((γ'.toAdd.1 : ℝ), (γ'.toAdd.2 : ℝ)) -
        coord' (linkChord σ hp (D.arcSource j).1) (D.arcSource j).2 =
      A (coord (D.arcTarget j).1 (D.arcTarget j).2 +
        (2 * Real.pi) • ((γ.toAdd.1 : ℝ), (γ.toAdd.2 : ℝ))) -
        A (coord (D.arcSource j).1 (D.arcSource j).2) := by
  have hsource : (linkDisc σ hp hJ D).arcSource j =
      (linkChord σ hp (D.arcSource j).1, (D.arcSource j).2) := by
    by_cases h0 : 0 < (j : ℕ) <;> simp [LinkDisc.arcSource, linkDisc, h0]
  have htarget : (linkDisc σ hp hJ D).arcTarget j =
      (linkChord σ hp (D.arcTarget j).1, (D.arcTarget j).2) := by
    by_cases h0 : (j : ℕ) < D.arity <;> simp [LinkDisc.arcTarget, linkDisc, h0]
  obtain ⟨-, -, f, hf, hfD, hf0, hf1⟩ := hD
  obtain ⟨hN, -, g, hg, hgE, hg0, hg1⟩ := hE
  rw [hsource] at hg0
  rw [htarget] at hg1
  have := D.arcBegin_neBot j
  have := D.arcEnd_neBot j
  obtain ⟨t, ht⟩ := Filter.nonempty_of_mem (D.arc_mem_arcBegin j)
  -- the image of the one lift and the other lift differ by a constant
  have h1 : ∀ s ∈ D.arc j, g s - A (f s) = g t - A (f t) := fun s hs =>
    lift_sub_const hN (D.isPreconnected_arc j) hg (hA.comp_continuousOn hf)
      (fun r hr => (hgE r hr).trans (Eq.trans (by
        rw [hfD r hr]
        simp [KnotIsometry.lift_apply, direction, linkDisc]) (h (f r)))) hs ht
  have h2 := tendsto_nhds_unique_of_eventuallyEq (l := D.arcBegin j)
    (hg0.sub ((hA.tendsto _).comp hf0)) tendsto_const_nhds
    (eventually_of_mem (D.arc_mem_arcBegin j) h1)
  have h3 := tendsto_nhds_unique_of_eventuallyEq (l := D.arcEnd j)
    (hg1.sub ((hA.tendsto _).comp hf1)) tendsto_const_nhds
    (eventually_of_mem (D.arc_mem_arcEnd j) h1)
  have h4 := h3.trans h2.symm
  rw [sub_eq_sub_iff_add_eq_add] at h4 ⊢
  rw [add_comm (A _), ← h4]

end Supplements.LinkSymmetry

end
