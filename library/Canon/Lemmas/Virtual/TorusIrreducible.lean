/-
Cuts of a surface which leave a part without link, and the virtual Hopf link of the thickened
torus, which admits no destabilisation.
-/
import Canon.Virtual.StableEquivalence
import Canon.Lemmas.Virtual.Pairs
import Canon.Lemmas.Virtual.StablePairs
import Canon.Lemmas.Virtual.TwoMeridians
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.MarkedSurface.TorusLoop.Classify
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Links in the thickened torus which admit no destabilisation  It shows that the virtual Hopf link, the meridian of the torus over
its longitude, is irreducible in the sense of `Virtual.SurfaceLink.IsIrreducible`: a link on a
surface of positive genus without any destabilisation.

## Cuts which leave a part without link

* `Virtual.exists_isClopen_of_compl_union_discs`: if the complement of two disjoint embedded
  closed discs in a Hausdorff space is the union of two disjoint open sets, an open and closed
  set of the space contains the one and misses the other.
* `Virtual.SurfaceLink.false_of_isCutAlong_of_disjoint`: a cut of the surface of a pair along a
  curve, after which the link misses a nonempty open set whose frontier lies on the curve, gives
  no pair: a component of the new thickened surface would not meet the link.

## Loops on the torus beside a simple closed curve

The class of a loop on the torus `Circle × Circle` is `Torus.loopClass`, the pair of the degrees
of its coordinates.

* `Virtual.loopClass_det_eq_zero_of_disjoint`: two loops which miss a simple closed curve that
  is not null-homotopic have linearly dependent classes.
* `Virtual.exists_isOpen_disjoint_of_nullhomotopic`: a null-homotopic simple closed curve bounds
  an open disc which no loop that misses the curve and is not null-homotopic enters.

Both rest on the classification of the simple closed curves of the torus in
`Canon.Lemmas.Jordan.TorusCoordinates`.

## Irreducible links

* `Virtual.Witnesses.isIrreducible_torusPair`: a link in the thickened torus, the projection of
  no component of which is null-homotopic and two components of which have projections with
  linearly independent classes, is irreducible.  The isotopy of a destabilisation does not change
  the classes of the projections.
* `Virtual.Witnesses.isIrreducible_hopfPair`, `Virtual.Witnesses.isIrreducible_twoMeridiansPair`:
  the virtual Hopf link and the two parallel circles over the longitude are irreducible.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Virtual

section Clopen

variable {X : Type*} [TopologicalSpace X]

/-- Two disjoint open sets which cover a punctured neighbourhood of an embedded closed disc, and
do not meet the disc, extend to two disjoint open sets which cover the disc as well: the
punctured neighbourhood is connected, so it lies in one of the two sets, and the disc is added
to that one. -/
theorem exists_isOpen_union_disc {d : EuclideanSpace ℝ (Fin 2) → X} (hd : Continuous d)
    (hopen : IsOpenMap d) {r : ℝ} {V₁ V₂ : Set X} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hV : Disjoint V₁ V₂) (hA : d '' (ball 0 r \ closedBall 0 1) ⊆ V₁ ∪ V₂)
    (hD : Disjoint (d '' closedBall 0 1) (V₁ ∪ V₂)) :
    ∃ W₁ W₂ : Set X, IsOpen W₁ ∧ IsOpen W₂ ∧ Disjoint W₁ W₂ ∧ V₁ ⊆ W₁ ∧ V₂ ⊆ W₂ ∧
      W₁ ∪ W₂ = V₁ ∪ V₂ ∪ d '' ball 0 r := by
  have hN : IsOpen (d '' ball 0 r) := hopen _ isOpen_ball
  have hNsub : d '' ball 0 r ⊆ d '' (ball 0 r \ closedBall 0 1) ∪ d '' closedBall 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    · exact Or.inr ⟨x, h, rfl⟩
    · exact Or.inl ⟨x, ⟨hx, h⟩, rfl⟩
  have hApre : IsPreconnected (d '' (ball 0 r \ closedBall 0 1)) :=
    (isPreconnected_annulus r).image d hd.continuousOn
  -- the case where the punctured neighbourhood lies in the first set
  have key : ∀ U₁ U₂ : Set X, IsOpen U₁ → Disjoint U₁ U₂ →
      Disjoint (d '' closedBall 0 1) (U₁ ∪ U₂) → d '' (ball 0 r \ closedBall 0 1) ⊆ U₁ →
      IsOpen (U₁ ∪ d '' ball 0 r) ∧ Disjoint (U₁ ∪ d '' ball 0 r) U₂ := by
    intro U₁ U₂ hU₁ hU hDU hAU
    refine ⟨hU₁.union hN, ?_⟩
    rw [Set.disjoint_left]
    rintro x (hx | hx) hx₂
    · exact Set.disjoint_left.1 hU hx hx₂
    · rcases hNsub hx with h | h
      · exact Set.disjoint_left.1 hU (hAU h) hx₂
      · exact Set.disjoint_left.1 hDU h (Or.inr hx₂)
  rcases hApre.subset_or_subset hV₁ hV₂ hV hA with h | h
  · obtain ⟨h1, h2⟩ := key V₁ V₂ hV₁ hV hD h
    exact ⟨V₁ ∪ d '' ball 0 r, V₂, h1, hV₂, h2, subset_union_left, subset_rfl,
      union_right_comm _ _ _⟩
  · obtain ⟨h1, h2⟩ := key V₂ V₁ hV₂ hV.symm (by rwa [union_comm]) h
    exact ⟨V₁, V₂ ∪ d '' ball 0 r, hV₁, h1, h2.symm, subset_rfl, subset_union_left,
      (union_assoc _ _ _).symm⟩

/-- If the complement of two disjoint embedded closed discs in a Hausdorff space is the union of
two disjoint open sets, then some open and closed set of the space contains the first of them and
does not meet the second: each disc has a connected punctured neighbourhood, which lies in one of
the two sets, and the disc is added to that one.  So no connected subset of the space meets both
sets. -/
theorem exists_isClopen_of_compl_union_discs [T2Space X]
    {d₁ d₂ : EuclideanSpace ℝ (Fin 2) → X} (h₁ : Continuous d₁) (h₁i : Function.Injective d₁)
    (h₁o : IsOpenMap d₁) (h₂ : Continuous d₂) (h₂i : Function.Injective d₂) (h₂o : IsOpenMap d₂)
    (hdisj : Disjoint (d₁ '' closedBall 0 1) (d₂ '' closedBall 0 1))
    {V₁ V₂ : Set X} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hV : Disjoint V₁ V₂)
    (hcov : V₁ ∪ V₂ = (d₁ '' closedBall 0 1 ∪ d₂ '' closedBall 0 1)ᶜ) :
    ∃ W : Set X, IsClopen W ∧ V₁ ⊆ W ∧ Disjoint W V₂ := by
  have hD₂c : IsClosed (d₂ '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image h₂).isClosed
  -- a neighbourhood of the first disc which does not meet the second
  have hopen : IsOpen (d₁ ⁻¹' (d₂ '' closedBall 0 1)ᶜ) := hD₂c.isOpen_compl.preimage h₁
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ d₁ ⁻¹' (d₂ '' closedBall 0 1)ᶜ :=
    fun x hx h => Set.disjoint_left.1 hdisj ⟨x, hx, rfl⟩ h
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_thickening_subset_open hopen hsub
  rw [thickening_closedBall hδ zero_le_one] at hthick
  have hA₁ : d₁ '' (ball 0 (δ + 1) \ closedBall 0 1) ⊆ V₁ ∪ V₂ := by
    rw [hcov]
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ (h | h)
    · obtain ⟨y, hy, hxy⟩ := h
      exact hx' (h₁i hxy ▸ hy)
    · exact hthick hx h
  have hD₁ : Disjoint (d₁ '' closedBall 0 1) (V₁ ∪ V₂) := by
    rw [hcov, Set.disjoint_left]
    exact fun x hx h => h (Or.inl hx)
  obtain ⟨W₁, W₂, hW₁, hW₂, hW, hVW₁, hVW₂, hcovW⟩ :=
    exists_isOpen_union_disc h₁ h₁o hV₁ hV₂ hV hA₁ hD₁
  -- the two sets now cover the complement of the second disc and do not meet that disc
  have hcovW' : (d₂ '' closedBall 0 1)ᶜ ⊆ W₁ ∪ W₂ := by
    intro x hx
    rw [hcovW]
    by_cases hx₁ : x ∈ d₁ '' closedBall 0 1
    · exact Or.inr (image_mono (closedBall_subset_ball (by linarith)) hx₁)
    · refine Or.inl ?_
      rw [hcov]
      rintro (h | h)
      · exact hx₁ h
      · exact hx h
  have hD₂ : Disjoint (d₂ '' closedBall 0 1) (W₁ ∪ W₂) := by
    rw [hcovW, Set.disjoint_left]
    rintro x hx (h | ⟨y, hy, rfl⟩)
    · rw [hcov] at h
      exact h (Or.inr hx)
    · exact hthick hy hx
  have hA₂ : d₂ '' (ball 0 2 \ closedBall 0 1) ⊆ W₁ ∪ W₂ := by
    rintro _ ⟨x, ⟨-, hx'⟩, rfl⟩
    refine hcovW' ?_
    rintro ⟨y, hy, hxy⟩
    exact hx' (h₂i hxy ▸ hy)
  obtain ⟨W₁', W₂', hW₁', hW₂', hW', hWW₁, hWW₂, hcovW''⟩ :=
    exists_isOpen_union_disc h₂ h₂o hW₁ hW₂ hW hA₂ hD₂
  have huniv : W₁' ∪ W₂' = univ := by
    rw [hcovW'']
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ d₂ '' closedBall 0 1
    · exact Or.inr (image_mono (closedBall_subset_ball one_lt_two) hx)
    · exact Or.inl (hcovW' hx)
  have hcompl : W₁' = W₂'ᶜ := by
    ext x
    constructor
    · exact fun h1 h2 => Set.disjoint_left.1 hW' h1 h2
    · intro h2
      have : x ∈ W₁' ∪ W₂' := by rw [huniv]; trivial
      exact this.resolve_right h2
  refine ⟨W₁', ⟨?_, hW₁'⟩, hVW₁.trans hWW₁, hW'.mono_right (hVW₂.trans hWW₂)⟩
  rw [hcompl]
  exact hW₂'.isClosed_compl

end Clopen

namespace SurfaceLink

/-- **Cutting off a part of the surface without link is no destabilisation.**  Let the surface
of `Q` be the surface of `P` cut along the curve `c` and capped, through `g`, and let the link
of `Q` be the image under `g × id` of a subset `K` of the thickened surface of `P` whose
projection misses the curve.  Then no nonempty open subset `U` of the surface of `P` whose
frontier lies on the curve, a union of components of the complement of the curve, is missed by
the projection of `K`: the image of `U` with the adjacent caps would be a union of components
of the surface of `Q` without link. -/
theorem false_of_isCutAlong_of_disjoint {P Q : SurfaceLink} {c : Knot.Link P.model P.S 1}
    {g : PartialDiffeomorph P.model Q.model P.S Q.S ∞} (hcut : IsCutAlong P Q c g)
    {K : Set (P.S × unitInterval)} (hKc : ∀ p ∈ K, p.1 ∉ c.carrier)
    (hK : (fun p : P.S × unitInterval => (g p.1, p.2)) '' K = Q.link.carrier)
    {U : Set P.S} (hUo : IsOpen U) (hUne : U.Nonempty) (hUc : Disjoint U c.carrier)
    (hUcl : closure U ⊆ U ∪ c.carrier) (hUK : ∀ p ∈ K, p.1 ∉ U) : False := by
  obtain ⟨hsrc, ⟨D₁, D₂, ⟨d₁, hd₁, hd₁i, -, rfl⟩, ⟨d₂, hd₂, hd₂i, -, rfl⟩, hD, htgt⟩, -⟩ := hcut
  set G : OpenPartialHomeomorph P.S Q.S := g.toOpenPartialHomeomorph with hG
  have hGsrc : G.source = c.carrierᶜ := hsrc
  have hGtgt : G.target = (d₁ '' closedBall 0 1 ∪ d₂ '' closedBall 0 1)ᶜ := htgt
  have hUsrc : U ⊆ G.source := by
    rw [hGsrc]
    exact fun x hx hxc => Set.disjoint_left.1 hUc hx hxc
  -- the two open pieces of the complement of the caps
  have hV₁ : IsOpen (G '' U) := G.isOpen_image_of_subset_source hUo hUsrc
  have hV₂ : IsOpen (G '' (G.source ∩ (closure U)ᶜ)) :=
    G.isOpen_image_of_subset_source (G.open_source.inter isClosed_closure.isOpen_compl)
      inter_subset_left
  have hV : Disjoint (G '' U) (G '' (G.source ∩ (closure U)ᶜ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, ⟨hv, hv'⟩, hvu⟩
    have : v = u := G.injOn hv (hUsrc hu) hvu
    exact hv' (subset_closure (this ▸ hu))
  have hcov : G '' U ∪ G '' (G.source ∩ (closure U)ᶜ) =
      (d₁ '' closedBall 0 1 ∪ d₂ '' closedBall 0 1)ᶜ := by
    rw [← hGtgt]
    apply Subset.antisymm
    · rintro _ (⟨u, hu, rfl⟩ | ⟨v, ⟨hv, -⟩, rfl⟩)
      · exact G.map_source (hUsrc hu)
      · exact G.map_source hv
    · intro y hy
      have hx : G.symm y ∈ G.source := G.map_target hy
      by_cases hxU : G.symm y ∈ U
      · exact Or.inl ⟨G.symm y, hxU, G.right_inv hy⟩
      · refine Or.inr ⟨G.symm y, ⟨hx, fun hcl => ?_⟩, G.right_inv hy⟩
        rcases hUcl hcl with h | h
        · exact hxU h
        · rw [hGsrc] at hx
          exact hx h
  obtain ⟨W, hW, hVW, hWV⟩ := exists_isClopen_of_compl_union_discs hd₁.continuous hd₁i
    (Q.isOpenMap_of_continuous_of_injective hd₁.continuous hd₁i) hd₂.continuous hd₂i
    (Q.isOpenMap_of_continuous_of_injective hd₂.continuous hd₂i) hD hV₁ hV₂ hV hcov
  -- a point of the part without link, and a point of the link in its component
  obtain ⟨u, hu⟩ := hUne
  obtain ⟨i, t, hit⟩ := Q.meets (G u, 0)
  have hfst : (Q.link i t).1 ∈ connectedComponent (G u) :=
    (continuous_fst.image_connectedComponent_subset (G u, (0 : unitInterval))) ⟨_, hit, rfl⟩
  have hmemW : (Q.link i t).1 ∈ W :=
    hW.connectedComponent_subset (hVW ⟨u, hu, rfl⟩) hfst
  have hcar : Q.link i t ∈ Q.link.carrier := Knot.Link.apply_mem_carrier _ i t
  rw [← hK] at hcar
  obtain ⟨p, hp, hpq⟩ := hcar
  have hp1 : (Q.link i t).1 = G p.1 := (congrArg Prod.fst hpq).symm
  refine Set.disjoint_left.1 hWV hmemW ?_
  rw [hp1]
  refine ⟨p.1, ⟨?_, fun hcl => ?_⟩, rfl⟩
  · rw [hGsrc]
    exact hKc p hp
  · rcases hUcl hcl with h | h
    · exact hUK p hp h
    · exact hKc p hp h

end SurfaceLink

section Torus

open Torus

/-- A continuous self-map of the circle which does not take the value `1` has degree zero: it
lifts to the real line through the angle in `(0, 2π)`. -/
theorem degree_eq_zero_of_forall_ne_one {f : C(Circle, Circle)} (h : ∀ z, f z ≠ 1) :
    Circle.degree f = 0 := by
  have hmem : ∀ z, ((f z * Circle.exp Real.pi : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro z
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h0 => ?_, Circle.coe_ne_zero _⟩
    have h3 : Circle.exp (Complex.arg ((f z * Circle.exp Real.pi : Circle) : ℂ)) =
        Circle.exp Real.pi := by rw [h0]
    rw [Circle.exp_arg] at h3
    exact h z (mul_right_cancel (h3.trans (one_mul _).symm))
  have hcoe : Continuous fun t : ℝ => ((f (Circle.exp t) * Circle.exp Real.pi : Circle) : ℂ) := by
    fun_prop
  have hF : Continuous fun t : ℝ =>
      Complex.arg ((f (Circle.exp t) * Circle.exp Real.pi : Circle) : ℂ) + Real.pi :=
    (continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := Complex.arg)
        (f := fun t : ℝ => ((f (Circle.exp t) * Circle.exp Real.pi : Circle) : ℂ))
        (Complex.continuousAt_arg (hmem _)) hcoe.continuousAt).add continuous_const
  refine Circle.degree_eq_of_lift hF (fun t => ?_) (t := 0) ?_
  · rw [Circle.exp_add, Circle.exp_arg, mul_assoc, ← Circle.exp_add, ← two_mul,
      Circle.exp_two_pi, mul_one]
  · simp only [Int.cast_zero, zero_mul, add_zero, zero_add]
    rw [Circle.exp_two_pi, Circle.exp_zero]

/-- **Loops beside an essential curve of the torus are parallel.**  Let `γ` be a simple closed
curve on the torus `Circle × Circle` which is not null-homotopic.  Two loops on the torus which
do not meet `γ` have linearly dependent classes in `ℤ²`: after a change of coordinates `γ` is the
circle `Circle × {1}`, and a loop in the complement of this circle is freely homotopic to a
multiple of a parallel circle. -/
theorem loopClass_det_eq_zero_of_disjoint {γ : C(Circle, Circle × Circle)}
    (hγ : Function.Injective γ) (hess : ¬ γ.Nullhomotopic) {q q' : C(Circle, Circle × Circle)}
    (hq : Disjoint (range q) (range γ)) (hq' : Disjoint (range q') (range γ)) :
    loopClass q 0 * loopClass q' 1 - loopClass q 1 * loopClass q' 0 = 0 := by
  obtain ⟨e, he⟩ := Jordan.exists_homeomorph_torus_meridian γ.continuous hγ hess
  have key : ∀ q : C(Circle, Circle × Circle), Disjoint (range q) (range γ) →
      ∃ a : ℤ, ∀ j, loopClass q j =
        loopClass ((e : C(Circle × Circle, Circle × Circle)).comp loopFst) j * a := by
    intro q hq
    set r : C(Circle, Circle × Circle) :=
      (e.symm : C(Circle × Circle, Circle × Circle)).comp q with hr
    have hr1 : ∀ ζ, (r ζ).2 ≠ 1 := by
      intro ζ h1
      refine Set.disjoint_left.1 hq (mem_range_self ζ) ⟨(r ζ).1, ?_⟩
      rw [← he, ← h1]
      exact e.apply_symm_apply (q ζ)
    have hr2 : loopClass r 1 = 0 := by
      rw [loopClass_one]
      exact degree_eq_zero_of_forall_ne_one hr1
    have hrc : loopClass r = ![loopClass r 0, 0] := by
      ext j
      fin_cases j
      · rfl
      · exact hr2
    have hhom : r.Homotopic (powerLoop (loopClass r 0) 0) := homotopic_powerLoop_iff.2 hrc
    have hqr : q = (e : C(Circle × Circle, Circle × Circle)).comp r := by
      ext1 ζ
      exact (e.apply_symm_apply (q ζ)).symm
    have hpow : (e : C(Circle × Circle, Circle × Circle)).comp (powerLoop (loopClass r 0) 0) =
        ((e : C(Circle × Circle, Circle × Circle)).comp loopFst).comp
          ⟨fun ζ : Circle => ζ ^ loopClass r 0, continuous_zpow _⟩ := by
      ext1 ζ
      show e (ζ ^ loopClass r 0, ζ ^ (0 : ℤ)) = e (ζ ^ loopClass r 0, 1)
      rw [zpow_zero]
    refine ⟨loopClass r 0, fun j => ?_⟩
    rw [hqr, loopClass_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl (e : C(Circle × Circle, Circle × Circle))).comp hhom),
      hpow, loopClass_comp_zpow]
  obtain ⟨a, ha⟩ := key q hq
  obtain ⟨a', ha'⟩ := key q' hq'
  rw [ha 0, ha 1, ha' 0, ha' 1]
  ring

/-- **Loops beside an inessential curve of the torus stay outside its disc.**  Let `γ` be a
null-homotopic simple closed curve on the torus `Circle × Circle`.  The open disc which `γ`
bounds is a nonempty open set whose frontier lies on `γ`, and a loop on the torus which does not
meet `γ` and is not null-homotopic does not enter it. -/
theorem exists_isOpen_disjoint_of_nullhomotopic {γ : C(Circle, Circle × Circle)}
    (hγ : Function.Injective γ) (hnull : γ.Nullhomotopic) :
    ∃ U : Set (Circle × Circle), IsOpen U ∧ U.Nonempty ∧ Disjoint U (range γ) ∧
      closure U ⊆ U ∪ range γ ∧
      ∀ q : C(Circle, Circle × Circle), Disjoint (range q) (range γ) → loopClass q ≠ 0 →
        Disjoint (range q) U := by
  obtain ⟨f, hf, himg⟩ := Jordan.exists_isEmbedding_closedBall_torus γ.continuous hγ hnull
  have hcomp : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hUo : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) := by
    refine Brouwer.isOpen_image_ball_of_continuous_of_injective (E := ℂ)
      (F := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) (ι := id) ?_
      continuous_id Function.injective_id
      (fun q => ⟨chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) q,
        mem_chart_source _ q⟩) hf.continuous hf.injective
    simp [Complex.finrank_real_complex]
  have hdisj : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (range γ) := by
    rw [← himg, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    rw [hf.injective hwz] at hw
    exact absurd hw (ne_of_lt hz)
  have hcl : closure (f '' {z | ‖(z : ℂ)‖ < 1}) ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∪ range γ := by
    have h1 : closure (f '' {z | ‖(z : ℂ)‖ < 1}) ⊆ range f :=
      closure_minimal (image_subset_range _ _) (isCompact_range hf.continuous).isClosed
    refine h1.trans ?_
    rintro _ ⟨z, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 z.2) with h | h
    · exact Or.inl ⟨z, h, rfl⟩
    · exact Or.inr (himg ▸ ⟨z, h, rfl⟩)
  refine ⟨f '' {z | ‖(z : ℂ)‖ < 1}, hUo, ⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩, hdisj, hcl,
    fun q hq hne => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨ζ₀, rfl⟩ hζ₀
  apply hne
  -- the loop lies in the open disc
  have hsub : range q ⊆ f '' {z | ‖(z : ℂ)‖ < 1} := by
    refine (isPreconnected_range q.continuous).subset_left_of_subset_union
      (v := (closure (f '' {z | ‖(z : ℂ)‖ < 1}))ᶜ) hUo
      isClosed_closure.isOpen_compl ?_ ?_ ⟨q ζ₀, mem_range_self ζ₀, hζ₀⟩
    · rw [Set.disjoint_left]
      exact fun x hx hx' => hx' (subset_closure hx)
    · intro x hx
      by_cases hxc : x ∈ closure (f '' {z | ‖(z : ℂ)‖ < 1})
      · rcases hcl hxc with h | h
        · exact Or.inl h
        · exact absurd h (Set.disjoint_left.1 hq hx)
      · exact Or.inr hxc
  -- so it factors through the closed disc, which is contractible
  have hmem : ∀ ζ, q ζ ∈ range f := fun ζ => image_subset_range _ _ (hsub (mem_range_self ζ))
  choose q' hq' using hmem
  have hq'c : Continuous q' := by
    rw [hf.continuous_iff]
    have : f ∘ q' = q := funext hq'
    rw [this]
    exact q.continuous
  have hcontr : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hq'null : (⟨q', hq'c⟩ : C(Circle, closedBall (0 : ℂ) 1)).Nullhomotopic := by
    have := (id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_left
      (⟨q', hq'c⟩ : C(Circle, closedBall (0 : ℂ) 1))
    simpa using this
  have hqf : q = (⟨f, hf.continuous⟩ : C(closedBall (0 : ℂ) 1, Circle × Circle)).comp
      ⟨q', hq'c⟩ := by
    ext1 ζ
    exact (hq' ζ).symm
  rw [loopClass_eq_zero_iff, hqf]
  exact hq'null.comp_right _

end Torus

/-- A continuous curve of period `2π` in a topological space is a loop, a continuous map of the
unit circle, read through `Circle.exp`. -/
theorem exists_loop_comp_exp {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) : ∃ c : C(Circle, X), ∀ t, c (Circle.exp t) = f t := by
  have hfac : Function.FactorsThrough (⟨f, hf⟩ : C(ℝ, X)) Circle.exp := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hab
    exact (hp.int_mul m) b
  exact ⟨Manifold.isQuotientMap_circleExp.lift ⟨f, hf⟩ hfac, fun t =>
    congrArg (fun k : C(ℝ, X) => k t)
      (Manifold.isQuotientMap_circleExp.lift_comp ⟨f, hf⟩ hfac)⟩

namespace Witnesses

open Torus

/-- **A criterion for irreducibility in the thickened torus.**  Let `L` be a link in the
interior of the thickened torus, and let the loop `q i` be the projection of its `i`-th
component to the torus.  If none of these loops is null-homotopic, and the classes in `ℤ²` of
two of them are linearly independent, then the pair admits no destabilisation.

A destabilisation would cut the torus along a simple closed curve which the projection of the
link misses, after an isotopy of the thickened torus; the isotopy does not change the classes of
the projections.  If the curve is not null-homotopic, all loops beside it have parallel classes.
If it is null-homotopic, it bounds a disc which no component of the link enters, and the cut
would leave a sphere without link. -/
theorem isIrreducible_torusPair {n : ℕ}
    (L : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) (n + 1))
    (h : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (q : Fin (n + 1) → C(Circle, Circle × Circle)) (hq : ∀ i t, q i (Circle.exp t) = (L i t).1)
    (hne : ∀ i, loopClass (q i) ≠ 0) (i j : Fin (n + 1))
    (hij : loopClass (q i) 0 * loopClass (q j) 1 - loopClass (q i) 1 * loopClass (q j) 0 ≠ 0) :
    (torusPair L h).IsIrreducible := by
  rintro ⟨Q, (c : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1),
    (ψ : ℝ → ((Circle × Circle) × unitInterval) ≃ₘ⟮((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1),
      ((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)⟯ ((Circle × Circle) × unitInterval)),
    (g : PartialDiffeomorph ((𝓡 1).prod (𝓡 1)) Q.model (Circle × Circle) Q.S ∞),
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)))
      (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ∞
      fun p : ℝ × ((Circle × Circle) × unitInterval) => ψ p.1 p.2),
    (hψ0 : ψ 0 = Diffeomorph.refl (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
      ((Circle × Circle) × unitInterval) ∞),
    (hdisj : Disjoint (ψ 1 '' (c.carrier ×ˢ univ)) L.carrier), hcut,
    (hlink : (fun p : (Circle × Circle) × unitInterval => (g p.1, p.2)) ''
      ((ψ 1).symm '' L.carrier) = Q.link.carrier)⟩
  -- the curve of the cut, as a loop
  obtain ⟨γ, hγ⟩ := exists_loop_comp_exp (c.contMDiff 0).continuous (c.periodic 0)
  have hγinj : Function.Injective γ := by
    intro z w hzw
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [hγ, hγ] at hzw
    obtain ⟨-, k, hk⟩ := c.injective hzw
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  have hγrange : range γ = c.carrier := by
    ext x
    rw [Knot.Link.mem_carrier]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨0, t, (hγ t).symm⟩
    · rintro ⟨k, t, rfl⟩
      rw [Subsingleton.elim k 0]
      exact ⟨Circle.exp t, hγ t⟩
  -- the link, moved back by the isotopy
  have hex : ∀ k, ∃ ℓ : C(Circle, (Circle × Circle) × unitInterval),
      ∀ t, ℓ (Circle.exp t) = (ψ 1).symm (L k t) := fun k =>
    exists_loop_comp_exp (f := fun t => (ψ 1).symm (L k t))
      ((ψ 1).symm.continuous.comp (L.contMDiff k).continuous)
      (fun t => congrArg (ψ 1).symm (L.periodic k t))
  choose ℓ hℓ using hex
  have hψℓ : ∀ k t, ψ 1 (ℓ k (Circle.exp t)) = L k t := fun k t => by
    rw [hℓ]
    exact (ψ 1).apply_symm_apply _
  have hp_disj : ∀ k, Disjoint (range (ContinuousMap.fst.comp (ℓ k))) (range γ) := by
    intro k
    rw [hγrange, Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hz
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine Set.disjoint_left.1 hdisj ⟨ℓ k (Circle.exp t), ⟨hz, mem_univ _⟩, hψℓ k t⟩ ?_
    exact Knot.Link.apply_mem_carrier L k t
  have hp_class : ∀ k, loopClass (ContinuousMap.fst.comp (ℓ k)) = loopClass (q k) := by
    intro k
    refine loopClass_eq_of_homotopic ⟨{
      toFun := fun p => (ψ (p.1 : ℝ) (ℓ k p.2)).1
      continuous_toFun := continuous_fst.comp (hψ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          ((ℓ k).continuous.comp continuous_snd)))
      map_zero_left := fun z => ?_
      map_one_left := fun z => ?_ }⟩
    · show (ψ ((0 : unitInterval) : ℝ) (ℓ k z)).1 = (ℓ k z).1
      rw [Set.Icc.coe_zero, hψ0]
      rfl
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      show (ψ ((1 : unitInterval) : ℝ) (ℓ k (Circle.exp t))).1 = q k (Circle.exp t)
      rw [Set.Icc.coe_one, hψℓ, hq]
  by_cases hnull : γ.Nullhomotopic
  · obtain ⟨U, hUo, hUne, hUγ, hUcl, hUq⟩ := exists_isOpen_disjoint_of_nullhomotopic hγinj hnull
    rw [hγrange] at hUγ hUcl
    refine SurfaceLink.false_of_isCutAlong_of_disjoint hcut
      (P := torusPair L h) (K := (ψ 1).symm '' L.carrier) ?_ hlink hUo hUne hUγ hUcl ?_
    · rintro _ ⟨y, hy, rfl⟩ hmem
      exact Set.disjoint_left.1 hdisj
        ⟨(ψ 1).symm y, ⟨hmem, mem_univ _⟩, (ψ 1).apply_symm_apply y⟩ hy
    · rintro _ ⟨y, hy, rfl⟩ hmem
      obtain ⟨k, t, rfl⟩ := Knot.Link.mem_carrier.1 hy
      refine Set.disjoint_left.1
        (hUq _ (hp_disj k) (by rw [hp_class]; exact hne k)) ⟨Circle.exp t, ?_⟩ hmem
      show (ℓ k (Circle.exp t)).1 = _
      rw [hℓ]
  · refine hij ?_
    rw [← hp_class i, ← hp_class j]
    exact loopClass_det_eq_zero_of_disjoint hγinj hnull (hp_disj i) (hp_disj j)

/-- The criterion `Virtual.Witnesses.isIrreducible_torusPair` in terms of homotopies: a link in
the interior of the thickened torus is irreducible if the projection of one component is freely
homotopic to the meridian `ζ ↦ (ζ, 1)`, the projection of another one is freely homotopic to the
longitude `ζ ↦ (1, ζ)`, and the projection of no component is null-homotopic. -/
theorem isIrreducible_torusPair_of_homotopic {n : ℕ}
    (L : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) (n + 1))
    (h : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (q : Fin (n + 1) → C(Circle, Circle × Circle)) (hq : ∀ i t, q i (Circle.exp t) = (L i t).1)
    (hnull : ∀ k, ¬ (q k).Nullhomotopic) (i j : Fin (n + 1)) (hi : (q i).Homotopic loopFst)
    (hj : (q j).Homotopic loopSnd) : (torusPair L h).IsIrreducible := by
  refine isIrreducible_torusPair L h q hq (fun k h0 => hnull k (loopClass_eq_zero_iff.1 h0)) i j ?_
  rw [loopClass_eq_of_homotopic hi, loopClass_eq_of_homotopic hj]
  simp [loopClass_loopFst, loopClass_loopSnd]

/-- The meridian `ζ ↦ (ζ, 1)` of the torus is not null-homotopic. -/
theorem not_nullhomotopic_loopFst : ¬ loopFst.Nullhomotopic := fun h => by
  have h1 := congrFun (loopClass_eq_zero_iff.2 h) 0
  simp [loopClass_loopFst] at h1

/-- The longitude `ζ ↦ (1, ζ)` of the torus is not null-homotopic. -/
theorem not_nullhomotopic_loopSnd : ¬ loopSnd.Nullhomotopic := fun h => by
  have h1 := congrFun (loopClass_eq_zero_iff.2 h) 1
  simp [loopClass_loopSnd] at h1

/-- **The virtual Hopf link is irreducible.**  The meridian and the longitude of the torus, at
two different levels of the interval, form a link which admits no destabilisation: the classes
`(1, 0)` and `(0, 1)` of the two projections are linearly independent. -/
theorem isIrreducible_hopfPairAt (a b : unitInterval) (hab : a ≠ b)
    (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1) (hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1) :
    (hopfPairAt a b hab ha hb).IsIrreducible := by
  refine isIrreducible_torusPair_of_homotopic (hopfAt a b hab) _ ![loopFst, loopSnd] ?_ ?_ 0 1
    (ContinuousMap.Homotopic.refl _) (ContinuousMap.Homotopic.refl _)
  · intro i t
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · exact not_nullhomotopic_loopFst
    · exact not_nullhomotopic_loopSnd

/-- The virtual Hopf link, with the meridian at level two thirds over the longitude at level one
third, is irreducible. -/
theorem isIrreducible_hopfPair : hopfPair.IsIrreducible :=
  isIrreducible_hopfPairAt _ _ _ _ _

/-- The circle `ζ ↦ (ζ, -1)` of the torus, parallel to the meridian. -/
def loopFstNeg : C(Circle, Circle × Circle) := ⟨fun z => (z, -1), by fun_prop⟩

/-- The circle `ζ ↦ (ζ, -1)` is freely homotopic to the meridian: it has the class `(1, 0)`. -/
theorem homotopic_loopFstNeg : loopFstNeg.Homotopic loopFst := by
  refine homotopic_of_loopClass_eq ?_
  have h1 : ContinuousMap.fst.comp loopFstNeg = ContinuousMap.id Circle := rfl
  have h2 : ContinuousMap.snd.comp loopFstNeg = ContinuousMap.const Circle (-1 : Circle) := rfl
  rw [loopClass_loopFst]
  unfold loopClass
  rw [h1, h2, Circle.degree_id, Circle.degree_const]

/-- The two parallel circles over the longitude of the torus form an irreducible link with three
components: the longitude and either of the two circles have linearly independent classes, and
no component is null-homotopic. -/
theorem isIrreducible_twoMeridiansPair : twoMeridiansPair.IsIrreducible := by
  refine isIrreducible_torusPair_of_homotopic twoMeridiansLink _
    ![loopSnd, loopFst, loopFstNeg] ?_ ?_ 1 0 (ContinuousMap.Homotopic.refl _)
    (ContinuousMap.Homotopic.refl _)
  · intro i t
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · exact not_nullhomotopic_loopSnd
    · exact not_nullhomotopic_loopFst
    · exact fun ⟨y, hy⟩ => not_nullhomotopic_loopFst ⟨y, homotopic_loopFstNeg.symm.trans hy⟩

end Witnesses

end Virtual
