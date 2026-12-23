/-
Plane diagrams with one component as vertical projections of knots in ℝ³.
-/
import Canon.Lemmas.SharedLemmasB.SmoothIsotopy
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.Knot.PlaneDiagramKnotType
import Canon.Topology.Knot.FiniteType.PlaneDiagram

/-!
# Plane diagrams of knots and vertical projections

The library draws a knot in two ways: as a plane diagram `Khovanov.PlaneDiagram` with one component,
which keeps the heights, and as a plane curve `Diagram.PlaneDiagram 1` with overcrossings, the
vertical projection of a knot of `ℝ³`.  Here the two are related.  A component of the first kind of
diagram is a knot of `ℝ³` in general position, and every such knot arises; diagrams isotopic in
space by homeomorphisms draw isotopic knots; and switching crossings exchanges the overcrossings.

## Main definitions and results

* `Khovanov.PlaneDiagram.spaceKnot`: the knot of `ℝ³` that a component draws.
* `Khovanov.PlaneDiagram.exists_isProjectionOf_spaceKnot`,
  `Khovanov.PlaneDiagram.exists_spaceKnot_eq`: these are the knots in general position for the
  vertical projection.
* `Khovanov.PlaneDiagram.isotopicB_spaceKnot_of_isotopicIn`: isotopic diagrams draw isotopic knots;
  `Khovanov.PlaneDiagram.ReidemeisterMove.isotopicIn_univ`: so do diagrams related by a Reidemeister
  move.
* `Khovanov.PlaneDiagram.isSwitchAt_iff`: switched crossings in terms of overcrossings.
-/

open scoped Manifold ContDiff
open Real (pi)
open Diagram (vertProj SameParam planeDet)

namespace Khovanov.PlaneDiagram

/-- The point of the Euclidean plane with the coordinates of a pair. -/
noncomputable def planePoint : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1, p.2]
      invFun := fun x => (x 0, x 1)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

/-- The vertical projection of a point of space is its position in the plane. -/
theorem vertProj_spacePoint (p : (ℝ × ℝ) × ℝ) : vertProj (spacePoint p) = planePoint p.1 := by
  ext i
  fin_cases i <;> simp [vertProj, spacePoint_apply, planePoint]

/-- The determinant of two vectors of the plane in coordinates. -/
theorem planeDet_planePoint (u w : ℝ × ℝ) :
    planeDet (planePoint u) (planePoint w) = u.1 * w.2 - u.2 * w.1 := by
  simp [planeDet, planePoint]

variable (D : PlaneDiagram)

/-- The component `i` of a plane diagram as a knot in `ℝ³`. -/
noncomputable def spaceKnot (i : Fin D.n) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => D.spaceCurve i) (fun _ => D.contDiff_spaceCurve i)
    (fun _ => D.periodic_spaceCurve i) (fun _ => D.deriv_spaceCurve_ne_zero i)
    fun _ _ s t h => ⟨Subsingleton.elim _ _, D.spaceCurve_injective i s t h⟩

/-- The knot of a component is the component, run with period `2π`. -/
theorem spaceKnot_apply (i : Fin D.n) (j : Fin 1) (t : ℝ) :
    D.spaceKnot i j t = spacePoint (D.toFun i (t / (2 * pi))) := rfl

/-- The vertical projection of the knot of a component. -/
theorem vertProj_spaceKnot (i : Fin D.n) (j : Fin 1) (t : ℝ) :
    vertProj (D.spaceKnot i j t) = planePoint (D.toFun i (t / (2 * pi))).1 := by
  rw [spaceKnot_apply, vertProj_spacePoint]

/-- The height of a point of the knot of a component. -/
theorem spaceKnot_apply_two (i : Fin D.n) (j : Fin 1) (t : ℝ) :
    D.spaceKnot i j t 2 = (D.toFun i (t / (2 * pi))).2 := by
  rw [spaceKnot_apply, spacePoint_apply]
  simp

/-- Two parameters of period `2π` are the same point of the circle exactly when they give the same
point of the component. -/
theorem sameParam_iff_toFun_eq (i : Fin D.n) (j j' : Fin 1) (s t : ℝ) :
    SameParam j j' s t ↔ D.toFun i (s / (2 * pi)) = D.toFun i (t / (2 * pi)) := by
  constructor
  · rintro ⟨-, k, hk⟩
    have : s / (2 * pi) = t / (2 * pi) + k := by
      field_simp
      linarith
    rw [this]
    simpa using (D.periodic i).int_mul k (t / (2 * pi))
  · intro h
    exact (D.spaceKnot i).injective (i := j) (j := j') (congrArg spacePoint h)

/-- The velocity of the vertical projection of the knot of a component. -/
theorem vertProj_deriv_spaceKnot (i : Fin D.n) (j : Fin 1) (t : ℝ) :
    vertProj (deriv (D.spaceKnot i j) t) =
      (1 / (2 * pi)) • planePoint (D.velocity i (t / (2 * pi))) := by
  rw [← Diagram.deriv_vertProj_comp (((D.spaceKnot i).contDiff j).differentiable (by simp) t)]
  have h1 : HasDerivAt (fun t : ℝ => t / (2 * pi)) (1 / (2 * pi)) t :=
    (hasDerivAt_id t).div_const _
  have hd : HasDerivAt (fun t => (D.toFun i t).1) (D.velocity i (t / (2 * pi))) (t / (2 * pi)) :=
    ((contDiff_fst.comp (D.smooth i)).differentiable (by simp) _).hasDerivAt
  have h2 := planePoint.hasFDerivAt.comp_hasDerivAt t (hd.scomp t h1)
  have h3 : (fun s => vertProj (D.spaceKnot i j s)) =
      planePoint ∘ (fun t => (D.toFun i t).1) ∘ fun t => t / (2 * pi) :=
    funext fun s => D.vertProj_spaceKnot i j s
  rw [h3, h2.deriv]
  exact map_smul planePoint _ _

/-- The knot of a component of a plane diagram is in general position for the vertical
projection. -/
theorem exists_isProjectionOf_spaceKnot (i : Fin D.n) :
    ∃ P : Diagram.PlaneDiagram 1, P.IsProjectionOf (D.spaceKnot i) := by
  have hpi : 1 / (2 * pi) ≠ 0 := by positivity
  refine ⟨_, Diagram.PlaneDiagram.isProjectionOf_ofLink (D.spaceKnot i) (fun j t h0 => ?_)
    (fun j j' s t hst hne => ?_) fun j j' j'' s t u hst htu => ?_⟩
  · rw [vertProj_deriv_spaceKnot, smul_eq_zero, or_iff_right hpi] at h0
    exact D.deriv_ne_zero i _ (planePoint.injective (h0.trans (map_zero _).symm))
  · rw [vertProj_spaceKnot, vertProj_spaceKnot] at hst
    apply Diagram.linearIndependent_of_planeDet_ne_zero
    have h1 := D.transverse i i _ _ (planePoint.injective hst)
      fun h' => hne ((D.sameParam_iff_toFun_eq i j j' s t).2 h')
    rw [vertProj_deriv_spaceKnot, vertProj_deriv_spaceKnot, ← map_smul, ← map_smul,
      planeDet_planePoint]
    have h2 : ((1 / (2 * pi)) • D.velocity i (s / (2 * pi))).1 *
        ((1 / (2 * pi)) • D.velocity i (t / (2 * pi))).2 -
        ((1 / (2 * pi)) • D.velocity i (s / (2 * pi))).2 *
        ((1 / (2 * pi)) • D.velocity i (t / (2 * pi))).1 =
        (1 / (2 * pi)) ^ 2 * ((D.velocity i (s / (2 * pi))).1 * (D.velocity i (t / (2 * pi))).2 -
          (D.velocity i (s / (2 * pi))).2 * (D.velocity i (t / (2 * pi))).1) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h2]
    exact mul_ne_zero (pow_ne_zero 2 hpi) h1
  · rw [vertProj_spaceKnot, vertProj_spaceKnot] at hst htu
    rw [D.sameParam_iff_toFun_eq i, D.sameParam_iff_toFun_eq i, D.sameParam_iff_toFun_eq i]
    have h1 := planePoint.injective hst
    have h2 := D.no_triple i i i _ _ _ h1 (h1.trans (planePoint.injective htu))
    tauto

/-- A knot of `ℝ³` in general position for the vertical projection is the knot of a plane diagram
with one component. -/
theorem exists_spaceKnot_eq
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {P : Diagram.PlaneDiagram 1} (hP : P.IsProjectionOf L) :
    ∃ D : PlaneDiagram, D.n = 1 ∧ ∀ i, D.spaceKnot i = L := by
  set c : ℝ → (ℝ × ℝ) × ℝ := fun s => spacePoint.symm (L 0 (2 * pi * s)) with hc_def
  have hpi : 2 * pi ≠ 0 := by positivity
  have hcL : ∀ s, spacePoint (c s) = L 0 (2 * pi * s) := fun s => spacePoint.apply_symm_apply _
  have hcP : ∀ s, planePoint (c s).1 = P 0 (2 * pi * s) := fun s => by
    rw [← vertProj_spacePoint, hcL, hP.1]
  have hc : ContDiff ℝ ∞ c :=
    spacePoint.symm.contDiff.comp ((L.contDiff 0).comp (contDiff_const.mul contDiff_id))
  have hsame : ∀ s t : ℝ, SameParam (0 : Fin 1) (0 : Fin 1) (2 * pi * s) (2 * pi * t) ↔
      c s = c t := fun s t => by
    constructor
    · rintro ⟨-, k, hk⟩
      have h1 : 2 * pi * s = 2 * pi * t + k * (2 * pi) := by linarith
      refine congrArg spacePoint.symm ?_
      rw [h1]
      exact (L.periodic 0).int_mul k _
    · exact fun h => L.injective (spacePoint.symm.injective h)
  have hd : ∀ s, planePoint (deriv (fun t => (c t).1) s) =
      (2 * pi) • deriv (P 0) (2 * pi * s) := fun s => by
    have h1 : HasDerivAt (fun t => (c t).1) (deriv (fun t => (c t).1) s) s :=
      ((contDiff_fst.comp hc).differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => 2 * pi * t) (2 * pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * pi)
    have h3 := ((P.contDiff 0).differentiable (by simp) (2 * pi * s)).hasDerivAt.scomp s h2
    refine (planePoint.hasFDerivAt.comp_hasDerivAt s h1).unique ?_
    have h4 : planePoint ∘ (fun t => (c t).1) = P 0 ∘ fun t => 2 * pi * t := funext hcP
    rw [h4]
    exact h3
  refine ⟨{ n := 1
            toFun := fun _ => c
            smooth := fun _ => hc
            periodic := fun _ s => ?_
            eq := fun i j s t h => ?_
            deriv_ne_zero := fun _ t h => ?_
            no_triple := fun _ _ _ s t u h h' => ?_
            transverse := fun _ _ s t h hne => ?_
            finite := ?_ }, rfl, fun i => ?_⟩
  · refine congrArg spacePoint.symm ?_
    rw [mul_add, mul_one]
    exact L.periodic 0 _
  · obtain ⟨-, k, hk⟩ := (hsame s t).2 h
    refine ⟨Subsingleton.elim _ _, -k, mul_left_cancel₀ hpi ?_⟩
    push_cast
    linear_combination -hk
  · have h1 := hd t
    rw [h, map_zero] at h1
    exact smul_ne_zero hpi (P.deriv_ne_zero 0 _) h1.symm
  · rw [← hsame, ← hsame, ← hsame]
    have h1 : P 0 (2 * pi * s) = P 0 (2 * pi * t) := by rw [← hcP, ← hcP, h]
    have h2 : P 0 (2 * pi * t) = P 0 (2 * pi * u) := by rw [← hcP, ← hcP, ← h, h']
    have h3 := P.no_triple h1 h2
    tauto
  · have h1 : P 0 (2 * pi * s) = P 0 (2 * pi * t) := by rw [← hcP, ← hcP, h]
    rw [← planeDet_planePoint, hd, hd]
    have h2 : planeDet ((2 * pi) • deriv (P 0) (2 * pi * s)) ((2 * pi) • deriv (P 0) (2 * pi * t)) =
        (2 * pi) ^ 2 * planeDet (deriv (P 0) (2 * pi * s)) (deriv (P 0) (2 * pi * t)) := by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h2]
    exact mul_ne_zero (pow_ne_zero 2 hpi) (P.planeDet_deriv_ne_zero h1 fun h' =>
      hne ((hsame s t).1 h'))
  · refine (P.finite_crossings.preimage planePoint.injective.injOn).subset ?_
    rintro x ⟨-, -, s, t, rfl, hst, hne⟩
    exact ⟨0, 0, 2 * pi * s, 2 * pi * t, (hcP s).symm, by rw [← hcP, hst],
      fun h => hne ((hsame s t).1 h)⟩
  · refine Knot.Link.ext fun j t => ?_
    rw [spaceKnot_apply, Subsingleton.elim j 0]
    show spacePoint (c (t / (2 * pi))) = _
    rw [hcL, mul_div_cancel₀ _ hpi]

variable {D} {D' : PlaneDiagram}

/-- Diagrams with one component that are isotopic in space, by homeomorphisms, draw isotopic
knots. -/
theorem isotopicB_spaceKnot_of_isotopicIn (h : D.IsotopicIn Set.univ D') (h' : D'.n = 1)
    (i : Fin D.n) (j : Fin D'.n) : (D.spaceKnot i).IsotopicB (D'.spaceKnot j) := by
  obtain ⟨H, hH, hH0, -, σ, hσ⟩ := h
  obtain ⟨φ, hφ, hφ1, hφD⟩ := hσ i
  have : Subsingleton (Fin D'.n) := by rw [h']; infer_instance
  have hpi : 0 < 2 * pi := by positivity
  let g : unitInterval → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := fun t =>
    (spacePoint.symm.toHomeomorph.trans (H t)).trans spacePoint.toHomeomorph
  let θ : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun t => 2 * pi * φ (t / (2 * pi)))
    (fun a b hab => mul_lt_mul_of_pos_left (hφ (div_lt_div_of_pos_right hab hpi)) hpi)
    fun y => ⟨2 * pi * φ.symm (y / (2 * pi)), by
      simp only [mul_div_cancel_left₀ _ hpi.ne', φ.apply_symm_apply, mul_div_cancel₀ _ hpi.ne']⟩
  refine Knot.Link.isotopicB_of_orientedLinkAmbientIsotopic
    ⟨g 1, Equiv.refl _, fun _ => θ, ⟨⟨⟨⟨fun p => g p.1 p.2, ?_⟩, fun x => ?_, fun x => rfl⟩,
      fun t => (g t).isHomeomorph⟩⟩, fun _ t => ?_, fun k t => ?_⟩
  · exact spacePoint.continuous.comp (hH.comp (continuous_fst.prodMk
      (spacePoint.symm.continuous.comp continuous_snd)))
  · show spacePoint (H 0 (spacePoint.symm x)) = x
    rw [hH0]
    exact spacePoint.apply_symm_apply x
  · show 2 * pi * φ ((t + 2 * pi) / (2 * pi)) = 2 * pi * φ (t / (2 * pi)) + 2 * pi
    rw [add_div, div_self hpi.ne', hφ1]
    ring
  · show spacePoint (H 1 (spacePoint.symm (spacePoint (D.toFun i (t / (2 * pi)))))) =
      spacePoint (D'.toFun j (2 * pi * φ (t / (2 * pi)) / (2 * pi)))
    rw [spacePoint.symm_apply_apply, hφD, mul_div_cancel_left₀ _ hpi.ne', Subsingleton.elim (σ i) j]

/-- Isotopic diagrams are isotopic in space. -/
theorem Isotopic.isotopicIn_univ (h : D.Isotopic D') : D.IsotopicIn Set.univ D' := by
  obtain ⟨H, hH, hH0, -, hσ⟩ := h
  exact ⟨H, hH, hH0, fun t y hy => absurd (by rw [interior_univ]; trivial) hy, hσ⟩

/-- Diagrams isotopic inside a cylinder are isotopic in space. -/
theorem IsotopicIn.univ {K : Set (ℝ × ℝ)} (h : D.IsotopicIn K D') : D.IsotopicIn Set.univ D' := by
  obtain ⟨H, hH, hH0, -, hσ⟩ := h
  exact ⟨H, hH, hH0, fun t y hy => absurd (by rw [interior_univ]; trivial) hy, hσ⟩

/-- Diagrams related by a Reidemeister move are isotopic in space, in one of the two orders. -/
theorem ReidemeisterMove.isotopicIn_univ (h : D.ReidemeisterMove D') :
    D.IsotopicIn Set.univ D' ∨ D'.IsotopicIn Set.univ D := by
  obtain ⟨K, h | h | h | h | h | h | h⟩ := h
  · exact Or.inl h.2.1.univ
  · exact Or.inr h.2.1.univ
  · exact Or.inl h.2.1.univ
  · exact Or.inr h.2.1.univ
  · exact Or.inl h.2.1.univ
  · exact Or.inr h.2.1.univ
  · exact h.2.1.imp IsotopicIn.univ IsotopicIn.univ

/-- For diagrams with one component, one is the other with the crossings over `X` switched exactly
when their vertical projections have one curve and the overcrossings are exchanged over `X`. -/
theorem isSwitchAt_iff (h : D.n = 1) (h' : D'.n = 1) (i : Fin D.n) (j : Fin D'.n)
    {P P' : Diagram.PlaneDiagram 1} (hP : P.IsProjectionOf (D.spaceKnot i))
    (hP' : P'.IsProjectionOf (D'.spaceKnot j)) (X : Set (ℝ × ℝ)) :
    D.IsSwitchAt X D' ↔ (∀ t, P' 0 t = P 0 t) ∧ ∀ s t, P 0 s = P 0 t →
      ¬ SameParam (0 : Fin 1) (0 : Fin 1) s t →
        (P'.IsOver 0 s ↔ (P.IsOver 0 s ↔ planePoint.symm (P 0 s) ∉ X)) := by
  have : Subsingleton (Fin D.n) := by rw [h]; infer_instance
  have : Subsingleton (Fin D'.n) := by rw [h']; infer_instance
  have hpi : 2 * pi ≠ 0 := by positivity
  have e : ∀ t, P 0 t = planePoint (D.toFun i (t / (2 * pi))).1 := fun t => by
    rw [hP.1, vertProj_spaceKnot]
  have e' : ∀ t, P' 0 t = planePoint (D'.toFun j (t / (2 * pi))).1 := fun t => by
    rw [hP'.1, vertProj_spaceKnot]
  have o : ∀ s t, P 0 s = P 0 t → ¬ SameParam (0 : Fin 1) (0 : Fin 1) s t → (P.IsOver 0 s ↔
      (D.toFun i (t / (2 * pi))).2 < (D.toFun i (s / (2 * pi))).2) := fun s t hst hne => by
    rw [hP.2 0 0 s t hst hne, spaceKnot_apply_two, spaceKnot_apply_two]
  have o' : ∀ s t, P' 0 s = P' 0 t → ¬ SameParam (0 : Fin 1) (0 : Fin 1) s t → (P'.IsOver 0 s ↔
      (D'.toFun j (t / (2 * pi))).2 < (D'.toFun j (s / (2 * pi))).2) := fun s t hst hne => by
    rw [hP'.2 0 0 s t hst hne, spaceKnot_apply_two, spaceKnot_apply_two]
  constructor
  · rintro ⟨hn, h1, h2⟩
    have hc : ∀ t, P' 0 t = P 0 t := fun t => by
      rw [e, e', ← h1 i, Subsingleton.elim (Fin.cast hn i) j]
    refine ⟨hc, fun s t hst hne => ?_⟩
    have h3 := h2 i (s / (2 * pi)) i (t / (2 * pi)) (planePoint.injective (by rw [← e, ← e, hst]))
      fun h => hne ((D.sameParam_iff_toFun_eq i 0 0 s t).2 h)
    rw [Subsingleton.elim (Fin.cast hn i) j] at h3
    rw [o s t hst hne, o' s t (by rw [hc, hc, hst]) hne, h3, e, planePoint.symm_apply_apply]
  · rintro ⟨h1, h2⟩
    refine ⟨h.trans h'.symm, fun i' t => ?_, fun i₁ p i₂ q hpq hne => ?_⟩
    · rw [Subsingleton.elim (Fin.cast _ i') j, Subsingleton.elim i' i]
      have h3 := h1 (2 * pi * t)
      rw [e, e', mul_div_cancel_left₀ _ hpi] at h3
      exact planePoint.injective h3
    · rw [Subsingleton.elim (Fin.cast _ i₂) j, Subsingleton.elim (Fin.cast _ i₁) j,
        Subsingleton.elim i₁ i, Subsingleton.elim i₂ i]
      rw [Subsingleton.elim i₁ i, Subsingleton.elim i₂ i] at hpq hne
      have hst : P 0 (2 * pi * p) = P 0 (2 * pi * q) := by
        rw [e, e, mul_div_cancel_left₀ _ hpi, mul_div_cancel_left₀ _ hpi, hpq]
      have hne' : ¬ SameParam (0 : Fin 1) (0 : Fin 1) (2 * pi * p) (2 * pi * q) := fun h => hne (by
        have h4 := (D.sameParam_iff_toFun_eq i 0 0 _ _).1 h
        rwa [mul_div_cancel_left₀ _ hpi, mul_div_cancel_left₀ _ hpi] at h4)
      have h3 := h2 _ _ hst hne'
      rw [o _ _ hst hne', o' _ _ (by rw [h1, h1, hst]) hne', e, planePoint.symm_apply_apply,
        mul_div_cancel_left₀ _ hpi, mul_div_cancel_left₀ _ hpi] at h3
      exact h3

/-- Diagrams isotopic in space have equally many components. -/
theorem IsotopicIn.n_eq {K : Set (ℝ × ℝ)} (h : D.IsotopicIn K D') : D.n = D'.n := by
  obtain ⟨-, -, -, -, σ, -⟩ := h
  simpa using Fintype.card_congr σ

end Khovanov.PlaneDiagram
