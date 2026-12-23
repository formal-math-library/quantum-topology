import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.DrawnLink
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.UpperBands

/-!
# The bands of the components present the manifold

The circle of a component on the surface runs like the component of the drawn closed braid through
its strand. So bands with these circles as cores, pushed off the surface, give the closed braid
framed by the blackboard, component by component, and present the same manifolds as it.

## Main results

* `Canon.SurgeryDiagram.exists_componentCurve_eq_curve`: a circle as a component of the drawn
  closed braid;
* `Canon.SurgeryDiagram.isIsotopicVia_surfaceLink_closedLink`;
* `Canon.SurgeryDiagram.isSurgeryPresentation_surfaceLink`.
-/

noncomputable section

open Set Function
open scoped ContDiff Manifold

namespace Canon.SurgeryDiagram

open BraidSurgery (colourAt colourAt_flow flow)
open RegularFunction (incl)

variable {n : ℕ} (w : BraidWord (n + 1)) [NeZero w.length]

/-- The colour does not change along a strand. -/
theorem colourAt_placeAt {m : ℕ} {c : Fin (n + 1) → Fin m}
    (hc : BraidWord.topColours c (codeWord w) = c) (p : Fin (n + 1)) :
    ∀ k : ℕ, colourAt (codeWord w) c (placeAt w p k) = c p.rev
  | 0 => by
    simp only [Nat.cast_zero, placeAt_zero]
    simp [colourAt]
    rfl
  | k + 1 => by
    rw [Nat.cast_succ, placeAt_add_one, colourAt_flow hc]
    exact colourAt_placeAt hc p k

/-- The circle of the component through a place is the component of the drawn closed braid
through its strand, from some point of it. -/
theorem exists_componentCurve_eq_curve {x : BraidSurgery.Place (codeWord w)}
    (hx : x ∈ (flow (codeWord w)).support) :
    ∃ a : ℝ, ∀ θ, incl (componentCurve w x hx θ) =
      (strandsOf w).toLink.curve ((strandsOf w).componentOf (strandAt w x)) (θ + a) := by
  set P := strandsOf w
  set p := strandAt w x
  set C : P.Component := Quotient.mk _ p
  obtain ⟨i, hi⟩ : P.perm.SameCycle C.out p := Quotient.exact (Quotient.out_eq C)
  have hN : (0 : ℝ) < P.turnCount C := by exact_mod_cast P.turnCount_pos C
  have hL : (0 : ℝ) < w.length := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hT : (0 : ℝ) < trackPeriod w x := by
    exact_mod_cast Equiv.Perm.length_toList_pos_of_mem_support _ _ hx
  set q : ℝ := trackPeriod w x / w.length / P.turnCount C with hq
  set a : ℝ := (((x.1 : ℕ) : ℝ) / w.length + i) / P.turnCount C with ha
  -- the circle runs on the component at some speed
  have key : ∀ θ, incl (componentCurve w x hx θ) = P.sweptCurve C (q * θ + a) := fun θ => by
    set s := (((x.1 : ℕ) : ℝ) + trackPeriod w x * θ) / w.length
    have e : (P.turnCount C : ℝ) * (q * θ + a) = s + i := by
      simp only [hq, ha, s]
      field_simp
      ring
    show stripPoint w (trackLoop w x (trackPeriod w x * θ)) = _
    rw [StrandSystem.sweptCurve, e, P.point_add_intCast, hi, StrandSystem.sweep_add_int]
    rfl
  -- which is one, as both go round once
  obtain ⟨-, j, hj⟩ := P.sweptCurve_eq (s := a) (t := q + a)
    (by
      have h1 := congrArg incl ((componentCurve w x hx).periodic 0)
      simp only [key, zero_add, mul_one, mul_zero] at h1
      exact h1.symm)
  have hq0 : 0 < q := by positivity
  obtain ⟨k, hk⟩ := (componentCurve w x hx).injective_mod 0 (1 / q)
    (RegularFunction.isEmbedding_incl.injective (by
      rw [key, key, mul_zero, zero_add, mul_one_div_cancel hq0.ne', add_comm 1 a]
      exact (P.sweptCurve_periodic C a).symm))
  have hq1 : q = 1 := by
    have hj' : q = j := by linarith
    rw [zero_add] at hk
    have h1 : (k : ℝ) * j = 1 := by rw [← hk, ← hj', one_div, inv_mul_cancel₀ hq0.ne']
    have h2 : k * j = 1 := by exact_mod_cast h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact_mod_cast hj'
    · norm_num [hj'] at hq0
  refine ⟨a, fun θ => ?_⟩
  rw [key, hq1, one_mul]
  exact (congrFun (P.curve_componentEquiv C) _).symm

variable (hg : ∀ i t, deriv (w.closedLink.shadow i) t ≠ 0)
  {c : Fin (n + 1) → Fin w.closedLink.numComponents}
  (hc : BraidWord.topColours c (codeWord w) = c) (hcw : c = w.componentAt ∘ Fin.rev)
  (C : (surfaceFunction w).LevelCollar)
  {x : Fin w.closedLink.numComponents → BraidSurgery.Place (codeWord w)}
  (hx : ∀ l, x l ∈ (flow (codeWord w)).support)
  (hxc : ∀ l, colourAt (codeWord w) c (x l) = l)
  {b : Fin w.closedLink.numComponents → SignedBand (surfaceFunction w).ZeroSet}
  {t₀ : Fin w.closedLink.numComponents → ℝ}
  (hcore : ∀ l t, (b l).band (t, 0) = componentCurve w (x l) (hx l) (t + t₀ l))
  (hb : Pairwise (Disjoint on fun l => range (b l).band))

include hc hcw hxc hcore in
/-- **The bands of the components pushed off the surface** give the closed braid with the
blackboard framing, each its own component. -/
theorem isIsotopicVia_surfaceLink_closedLink :
    (surfaceLink C.layerCollar b hb).IsIsotopicVia (w.closedLink.blackboard hg)
      (Equiv.refl (Fin w.closedLink.numComponents)) := by
  set P := strandsOf w
  obtain ⟨e, he, hec⟩ := exists_isIsotopicVia_blackboard_drawn isLift_laneHeight w
    (L := (w.length : ℝ)) le_rfl (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))) hg
  choose a ha using fun l => exists_componentCurve_eq_curve w (hx l)
  have hl : ∀ l, P.componentOf (strandAt w (x l)) = e.symm l := fun l => by
    refine e.eq_symm_apply.2 ((hec _).trans ?_)
    have h := hxc l
    rw [← placeAt_strandAt w (x l), colourAt_placeAt w hc, hcw] at h
    simp only [comp_apply, Fin.rev_rev] at h
    exact h
  have hlevel : ∀ l t, C.layerCollar.levelCore (b l) 0 t =
      incl (componentCurve w (x l) (hx l) (t + t₀ l)) := fun l t => by
    rw [LayerCollar.levelCore_apply]
    exact (C.apply_zero _).trans (congrArg incl (hcore l t))
  have hiso := isIsotopicVia_surfaceLink_blackboard C.layerCollar b hb (K := P.toLink)
    P.deriv_shadow_toLink_ne_zero e.symm (fun l => CircleReparam.shift (t₀ l + a l))
    (fun l t => by rw [hlevel, ha, hl, add_assoc]; rfl)
    fun l t => C.inner_across_blackboardField_ne_zero (b l) t (by
      rw [show (b l).core t = componentCurve w (x l) (hx l) (t + t₀ l) from hcore l t]
      exact fderiv_componentCurve_vertical_ne_zero w (hx l) _)
  have h := hiso.trans he
  exact (show e.symm.trans e = Equiv.refl _ from e.symm_trans_self) ▸ h

include hc hcw hxc hcore in
/-- They present what the closed braid presents. -/
theorem isSurgeryPresentation_surfaceLink {N : ClosedOrientedManifold 3}
    (hN : (w.closedLink.blackboard hg).IsSurgeryPresentation N.orientation) :
    (surfaceLink C.layerCollar b hb).IsSurgeryPresentation N.orientation :=
  hN.of_isIsotopicUnoriented
    (SpatialFramedLink.IsIsotopicVia.isIsotopic
      (isIsotopicVia_surfaceLink_closedLink w hg hc hcw C hx hxc hcore hb)).isIsotopicUnoriented

end Canon.SurgeryDiagram
