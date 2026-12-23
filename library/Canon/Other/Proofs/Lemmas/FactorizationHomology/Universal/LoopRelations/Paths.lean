import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.LoopRelations.Placement
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The elementary motions next to a puncture, in parameters

The motion of two halves to the marked disc and its push, the half turn of the halves and the two
loops round the puncture, inner and outer, as paths of parameters of two placed discs.

## Main definitions

* `Canon.PairPlace.turned`: two halves at given angles of the pair and of the line through them.
* `Canon.PairPlace.halvesAt`, `Canon.PairPlace.pushedHalvesAt`, `Canon.PairPlace.stackAt`: the
  corners of the motion.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace Canon

namespace PairPlace

/-- The centre of a half of a pair about `1/4`, turned by an angle. -/
def turnedCentre (χ : ℝ) : ℂ := 1 / 4 + Complex.exp ((χ : ℂ) * Complex.I) / 16

theorem norm_turnedCentre (χ : ℝ) : 3 / 16 ≤ ‖turnedCentre χ‖ ∧ ‖turnedCentre χ‖ ≤ 5 / 16 := by
  have h : ‖Complex.exp ((χ : ℂ) * Complex.I) / 16‖ = 1 / 16 := by
    rw [norm_div, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h1 := norm_add_le (1 / 4 : ℂ) (Complex.exp ((χ : ℂ) * Complex.I) / 16)
  have h2 := norm_sub_le_norm_add (1 / 4 : ℂ) (Complex.exp ((χ : ℂ) * Complex.I) / 16)
  rw [h] at h1 h2
  norm_num at h1 h2
  exact ⟨by unfold turnedCentre; norm_num; linarith, by unfold turnedCentre; norm_num; linarith⟩

theorem turnedCentre_mem_slitPlane (χ : ℝ) : turnedCentre χ ∈ Complex.slitPlane := by
  refine .inl ?_
  simp only [turnedCentre, Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.exp_ofReal_mul_I_re]
  linarith [Real.neg_one_le_cos χ]

theorem continuous_turnedCentre : Continuous turnedCentre := by
  unfold turnedCentre
  fun_prop

/-- One half of a pair at the angle `φ`, turned by `χ` against the radius. -/
def turnedDisc (φ χ : ℝ) : DiscPlace :=
  (‖turnedCentre χ‖, φ + (turnedCentre χ).arg, 1 / 16, 0)

theorem centre_turnedDisc (φ χ : ℝ) :
    (turnedDisc φ χ).centre = -(Complex.exp ((φ : ℂ) * Complex.I) * turnedCentre χ) := by
  simp only [DiscPlace.centre, turnedDisc, DiscPlace.dist, DiscPlace.angle, Complex.ofReal_add,
    add_mul, Complex.exp_add]
  rw [mul_left_comm, Complex.norm_mul_exp_arg_mul_I]

theorem size_turnedDisc (φ χ : ℝ) : (turnedDisc φ χ).size = 1 / 16 :=
  rfl

theorem isPlaced_turnedDisc (φ χ : ℝ) : (turnedDisc φ χ).IsPlaced := by
  have h := norm_turnedCentre χ
  refine ⟨?_, ?_, ?_, le_rfl, zero_le_one⟩ <;>
    simp only [turnedDisc, DiscPlace.size, DiscPlace.dist] <;> linarith [h.1, h.2]

/-- Two halves of a disc at the angle `p.1`, on a line at the angle `p.2`, beside a resting
family. -/
def turned : C(ℝ × ℝ, PairPlace) where
  toFun p := ((turnedDisc p.1 (p.2 - p.1), turnedDisc p.1 (p.2 - p.1 + π)), 0)
  continuous_toFun := by
    have hc : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Continuous fun p => turnedDisc p.1 (f p) :=
      fun {f} hf => by
        have ha : Continuous fun p => (turnedCentre (f p)).arg :=
          continuous_iff_continuousAt.2 fun p =>
            (Complex.continuousAt_arg (turnedCentre_mem_slitPlane _)).comp
              (g := Complex.arg) (f := turnedCentre ∘ f)
              (continuous_turnedCentre.comp hf).continuousAt
        exact ((continuous_turnedCentre.comp hf).norm).prodMk
          ((continuous_fst.add ha).prodMk (continuous_const.prodMk continuous_const))
    exact ((hc (by fun_prop)).prodMk (hc (by fun_prop))).prodMk continuous_const

theorem turned_apply (p : ℝ × ℝ) :
    turned p = ((turnedDisc p.1 (p.2 - p.1), turnedDisc p.1 (p.2 - p.1 + π)), 0) :=
  rfl

theorem isPlaced_turned (p : ℝ × ℝ) : (turned p).IsPlaced :=
  ⟨isPlaced_turnedDisc _ _, isPlaced_turnedDisc _ _, le_rfl, le_rfl, zero_le_one⟩

theorem turnedCentre_add_pi (χ : ℝ) :
    turnedCentre (χ + π) = 1 / 4 - Complex.exp ((χ : ℂ) * Complex.I) / 16 := by
  rw [turnedCentre, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem apart_turned (p : ℝ × ℝ) : (turned p).Apart := by
  rw [turned_apply, Apart, DiscPlace.pushedCentre, DiscPlace.pushedCentre]
  simp only [show ∀ φ χ, (turnedDisc φ χ).time = 0 from fun _ _ => rfl, radialPush_zero,
    centre_turnedDisc, ne_eq, neg_inj, mul_right_inj' (Complex.exp_ne_zero _)]
  intro h
  rw [turnedCentre_add_pi, turnedCentre] at h
  exact Complex.exp_ne_zero (((p.2 - p.1 : ℝ) : ℂ) * Complex.I) (by linear_combination 8 * h)

theorem turned_add_pi (φ ψ : ℝ) : turned (φ, ψ + π) = swap (turned (φ, ψ)) := by
  have h : ∀ χ : ℝ, turnedDisc φ (χ + π + π) = turnedDisc φ χ := fun χ => by
    have : turnedCentre (χ + π + π) = turnedCentre χ := by
      rw [turnedCentre_add_pi, turnedCentre, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I]
      ring
    simp [turnedDisc, this]
  simp only [turned_apply, swap_apply, show ψ + π - φ = ψ - φ + π by ring, h]

/-- The two halves on one radius, at given angles. -/
def halvesAt (θ θ' : ℝ) : PairPlace := (((5 / 16, θ, 1 / 16, 0), (3 / 16, θ', 1 / 16, 0)), 0)

/-- The outer half and the family pushed. -/
def pushedHalvesAt (θ θ' : ℝ) : PairPlace :=
  (((5 / 16, θ, 1 / 16, 1), (3 / 16, θ', 1 / 16, 0)), 1)

/-- A pushed disc and a marked disc inside it, at given angles. -/
def stackAt (θ θ' : ℝ) : PairPlace := (((1 / 4, θ, 1 / 8, 1), (1 / 4, θ', 1 / 8, 0)), 1)

theorem turned_eq_halvesAt {φ ψ : ℝ} (h : Complex.exp (((ψ - φ : ℝ) : ℂ) * Complex.I) = 1) :
    turned (φ, ψ) = halvesAt φ φ := by
  have h₁ : turnedCentre (ψ - φ) = ((5 / 16 : ℝ) : ℂ) := by
    rw [turnedCentre, h]
    push_cast
    norm_num
  have h₂ : turnedCentre (ψ - φ + π) = ((3 / 16 : ℝ) : ℂ) := by
    rw [turnedCentre_add_pi, h]
    push_cast
    norm_num
  simp only [turned_apply, turnedDisc, halvesAt, h₁, h₂, Complex.norm_real, Real.norm_eq_abs,
    Complex.arg_ofReal_of_nonneg (show (0 : ℝ) ≤ 5 / 16 by norm_num),
    Complex.arg_ofReal_of_nonneg (show (0 : ℝ) ≤ 3 / 16 by norm_num), add_zero]
  norm_num

theorem turned_zero : turned (0, 0) = halvesAt 0 0 :=
  turned_eq_halvesAt (by simp)

theorem isPlaced_halvesAt (θ θ' : ℝ) : (halvesAt θ θ').IsPlaced := by
  norm_num [halvesAt, IsPlaced, DiscPlace.IsPlaced]

theorem isPlaced_pushedHalvesAt (θ θ' : ℝ) : (pushedHalvesAt θ θ').IsPlaced := by
  norm_num [pushedHalvesAt, IsPlaced, DiscPlace.IsPlaced]

theorem isPlaced_stackAt (θ θ' : ℝ) : (stackAt θ θ').IsPlaced := by
  norm_num [stackAt, IsPlaced, DiscPlace.IsPlaced]

theorem segment_eq (v w : PairPlace) (t : I) :
    Path.segment v w t = (1 - (t : ℝ)) • v + (t : ℝ) • w :=
  AffineMap.lineMap_apply_module _ _ _

theorem isPlaced_segment {v w : PairPlace} (hv : v.IsPlaced) (hw : w.IsPlaced) (t : I) :
    (Path.segment v w t).IsPlaced := by
  rw [segment_eq]
  exact convex_setOf_isPlaced hv hw (by linarith [t.2.2]) t.2.1 (sub_add_cancel _ _)

end PairPlace

namespace DiscEmbeddings

open PairPlace

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1) {r : ℕ}
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)

theorem placedMap_zero (v : {v : PairPlace // v.IsPlaced}) (z : PlaneDisc) :
    d.placedMap e (v, (0, z)) = d.placedPoint (first v, z) :=
  rfl

theorem placedMap_one (v : {v : PairPlace // v.IsPlaced}) (z : PlaneDisc) :
    d.placedMap e (v, (Fin.succ 0, z)) = d.placedPoint (second v, z) :=
  rfl

theorem placedMap_succ_succ (v : {v : PairPlace // v.IsPlaced}) (i : Fin r) (z : PlaneDisc) :
    d.placedMap e (v, (i.succ.succ, z)) =
      d.puncturePush (familyTime v, d.punctureInterval.push (e.1 (i, z))) :=
  rfl

theorem placedPoint_eq_pushed (P : {P : DiscPlace // P.IsPlaced}) (z : PlaneDisc) {t : I}
    {w : ({d.centrePoint}ᶜ : Set S)} (ht : P.1.time = t)
    (hw : d.coord.symm (P.1.centre + (P.1.size : ℂ) * z) = w) :
    d.placedPoint (P, z) = d.puncturePush (t, w) :=
  congrArg d.puncturePush (Prod.ext (Subtype.ext ht) (Subtype.ext hw))

theorem placedPoint_eq_unpushed (P : {P : DiscPlace // P.IsPlaced}) (z : PlaneDisc)
    {w : ({d.centrePoint}ᶜ : Set S)} (ht : P.1.time = 0)
    (hw : d.coord.symm (P.1.centre + (P.1.size : ℂ) * z) = w) :
    d.placedPoint (P, z) = w :=
  (d.placedPoint_eq_pushed P z (t := 0) ht hw).trans (d.puncturePush_zero w)

/-- Pushing the outer half and the family is a segment of parameters. -/
theorem places_halfPushPath {θ θ' : ℝ} (hθ : Complex.exp ((θ : ℂ) * Complex.I) = 1)
    (hθ' : Complex.exp ((θ' : ℂ) * Complex.I) = 1) :
    d.Places e (Path.segment (halvesAt θ θ') (pushedHalvesAt θ θ'))
      (d.punctureInterval.halfPushPath e) := by
  refine ⟨isPlaced_segment (isPlaced_halvesAt _ _) (isPlaced_pushedHalvesAt _ _), fun t => ?_⟩
  rintro ⟨i, z⟩
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
  · rw [placedMap_zero]
    refine d.placedPoint_eq_pushed _ z ?_ (congrArg d.coord.symm ?_)
    · simp only [first, ContinuousMap.coe_mk, segment_eq]
      simp [halvesAt, pushedHalvesAt, DiscPlace.time, MarkedInterval.halfTime]
    · simp only [first, ContinuousMap.coe_mk, segment_eq]
      simp [halvesAt, pushedHalvesAt, DiscPlace.size, DiscPlace.centre, DiscPlace.dist,
        DiscPlace.angle, DiscConfiguration.toFun, DiscConfiguration.pair, ← add_mul, hθ]
      ring
  · rw [placedMap_one]
    refine d.placedPoint_eq_pushed _ z ?_ (congrArg d.coord.symm ?_)
    · simp only [second, ContinuousMap.coe_mk, segment_eq]
      simp [halvesAt, pushedHalvesAt, DiscPlace.time, MarkedInterval.halfTime]
    · simp only [second, ContinuousMap.coe_mk, segment_eq]
      simp [halvesAt, pushedHalvesAt, DiscPlace.size, DiscPlace.centre, DiscPlace.dist,
        DiscPlace.angle, DiscConfiguration.toFun, DiscConfiguration.pair, ← add_mul, hθ']
      ring
  · rw [placedMap_succ_succ]
    refine congrArg d.puncturePush (Prod.ext (Subtype.ext ?_) (congrArg d.punctureInterval.push
      (congrArg e.1 (Prod.ext rfl (Subtype.ext ?_)))))
    · simp only [familyTime, ContinuousMap.coe_mk, segment_eq]
      simp [halvesAt, pushedHalvesAt, MarkedInterval.halfTime]
    · simp [DiscConfiguration.toFun, DiscConfiguration.pair]

/-- Growing the two halves is a segment of parameters. -/
theorem places_growHalves {θ θ' : ℝ} (hθ : Complex.exp ((θ : ℂ) * Complex.I) = 1)
    (hθ' : Complex.exp ((θ' : ℂ) * Complex.I) = 1) {x y : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 2)}
    (hx : ((MarkedInterval.growHalves r).config 0).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp
        (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))) = x)
    (hy : ((MarkedInterval.growHalves r).config 1).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp
        (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))) = y) :
    d.Places e (Path.segment (pushedHalvesAt θ θ') (stackAt θ θ'))
      ((MarkedInterval.growHalves r).path _ hx hy) := by
  refine ⟨isPlaced_segment (isPlaced_pushedHalvesAt _ _) (isPlaced_stackAt _ _), fun t => ?_⟩
  rintro ⟨i, z⟩
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
  · rw [placedMap_zero]
    refine d.placedPoint_eq_pushed _ z ?_ (congrArg d.coord.symm ?_)
    · simp only [first, ContinuousMap.coe_mk, segment_eq]
      simp [pushedHalvesAt, stackAt, DiscPlace.time]
    · simp only [first, ContinuousMap.coe_mk, segment_eq]
      simp [pushedHalvesAt, stackAt, DiscPlace.size, DiscPlace.centre, DiscPlace.dist,
        DiscPlace.angle, DiscConfiguration.toFun, DiscConfiguration.relabel,
        MarkedInterval.growHalves,
        ← add_mul, hθ]
      ring
  · rw [placedMap_one]
    refine d.placedPoint_eq_unpushed _ z ?_ (congrArg d.coord.symm ?_)
    · simp only [second, ContinuousMap.coe_mk, segment_eq]
      simp [pushedHalvesAt, stackAt, DiscPlace.time]
    · simp only [second, ContinuousMap.coe_mk, segment_eq]
      simp [pushedHalvesAt, stackAt, DiscPlace.size, DiscPlace.centre, DiscPlace.dist,
        DiscPlace.angle, DiscConfiguration.toFun, DiscConfiguration.relabel,
        MarkedInterval.growHalves,
        ← add_mul, hθ']
      ring
  · rw [placedMap_succ_succ]
    refine congrArg d.puncturePush (Prod.ext (Subtype.ext ?_) (congrArg d.punctureInterval.push
      (congrArg e.1 (Prod.ext rfl (Subtype.ext ?_)))))
    · simp only [familyTime, ContinuousMap.coe_mk, segment_eq]
      simp [pushedHalvesAt, stackAt]
    · simp [DiscConfiguration.toFun, DiscConfiguration.relabel, MarkedInterval.growHalves]

/-- The motion of two halves to the marked disc and its push, in parameters. -/
theorem places_motionAt {θ θ' : ℝ} (hθ : Complex.exp ((θ : ℂ) * Complex.I) = 1)
    (hθ' : Complex.exp ((θ' : ℂ) * Complex.I) = 1) :
    d.Places e ((Path.segment (halvesAt θ θ') (pushedHalvesAt θ θ')).trans
        (Path.segment (pushedHalvesAt θ θ') (stackAt θ θ')))
      (d.punctureInterval.motionAt e) :=
  (d.places_halfPushPath e hθ hθ').trans (d.places_growHalves e hθ hθ' _ _)

/-- The half turn of the two halves, in parameters. -/
theorem places_halfTurn {x y : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 2)}
    (hx : ((DiscMotion.halfTurn r).config 0).precomp (d.punctureInterval.join r e) = x)
    (hy : ((DiscMotion.halfTurn r).config 1).precomp (d.punctureInterval.join r e) = y) :
    d.Places e (fun t => turned (0, π * (t : ℝ))) ((DiscMotion.halfTurn r).path _ hx hy) := by
  refine ⟨fun t => isPlaced_turned _, fun t => ?_⟩
  rintro ⟨i, z⟩
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
  · rw [placedMap_zero]
    refine d.placedPoint_eq_unpushed _ z rfl (congrArg d.coord.symm ?_)
    simp only [first, turned_apply, ContinuousMap.coe_mk, centre_turnedDisc, size_turnedDisc,
      sub_zero, turnedCentre, DiscConfiguration.toFun, DiscMotion.halfTurn,
      Fin.cons_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    push_cast
    ring
  · rw [placedMap_one]
    refine d.placedPoint_eq_unpushed _ z rfl (congrArg d.coord.symm ?_)
    simp only [second, turned_apply, ContinuousMap.coe_mk, centre_turnedDisc, size_turnedDisc,
      sub_zero, turnedCentre_add_pi, DiscConfiguration.toFun, DiscMotion.halfTurn,
      Fin.cons_zero, Fin.cons_succ, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    push_cast
    ring
  · rw [placedMap_succ_succ]
    refine Eq.trans (congrArg d.puncturePush (Prod.ext (Subtype.ext ?_) rfl : _ = ((0 : I), _)))
      ((d.puncturePush_zero _).trans (congrArg d.punctureInterval.push
        (congrArg e.1 (Prod.ext rfl (Subtype.ext ?_)))))
    · rfl
    · simp [DiscConfiguration.toFun, DiscMotion.halfTurn]

/-- The inner loop round the puncture, in parameters. -/
theorem places_innerLoop {θ θ' : ℝ} (hθ : Complex.exp ((θ : ℂ) * Complex.I) = 1)
    (hθ' : Complex.exp ((θ' : ℂ) * Complex.I) = 1) :
    d.Places e (swap ∘ Path.segment (stackAt θ θ') (stackAt θ (θ' + 2 * π)))
      (d.punctureLoop (d.punctureInterval.join r e)) := by
  refine ⟨fun t => (isPlaced_segment (isPlaced_stackAt _ _) (isPlaced_stackAt _ _) t).swap,
    fun t => ?_⟩
  rintro ⟨i, z⟩
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
  · rw [placedMap_zero]
    refine d.placedPoint_eq_unpushed _ z ?_ (congrArg d.coord.symm ?_)
    · simp only [first, Function.comp_apply, ContinuousMap.coe_mk, segment_eq]
      simp [swap_apply, stackAt, DiscPlace.time]
    · simp only [first, Function.comp_apply, ContinuousMap.coe_mk, segment_eq]
      simp [swap_apply, stackAt, DiscPlace.size, DiscPlace.centre, DiscPlace.dist,
        DiscPlace.angle]
      rw [show ((1 - (t : ℝ) : ℂ)) * θ' + (t : ℂ) * (θ' + 2 * π) = θ' + 2 * π * t by ring,
        show (θ' + 2 * π * t : ℂ) * Complex.I = θ' * Complex.I + 2 * π * t * Complex.I by ring,
        Complex.exp_add, hθ']
      ring
  · rw [placedMap_one]
    refine d.placedPoint_eq_pushed _ z ?_ (congrArg d.coord.symm ?_)
    · simp only [second, Function.comp_apply, ContinuousMap.coe_mk, segment_eq]
      simp [swap_apply, stackAt, DiscPlace.time]
    · simp only [second, Function.comp_apply, ContinuousMap.coe_mk, segment_eq]
      simp [swap_apply, stackAt, DiscPlace.size, DiscPlace.centre, DiscPlace.dist,
        DiscPlace.angle, ← add_mul, hθ]
  · rw [placedMap_succ_succ]
    refine congrArg d.puncturePush (Prod.ext (Subtype.ext ?_) rfl)
    simp only [familyTime, ContinuousMap.coe_mk, Function.comp_apply, segment_eq]
    simp [swap_apply, stackAt]

/-- The outer loop round the puncture beside a marked disc, in parameters. -/
theorem places_outerLoop {θ θ' : ℝ} (hθ : Complex.exp ((θ : ℂ) * Complex.I) = 1)
    (hθ' : Complex.exp ((θ' : ℂ) * Complex.I) = 1) :
    d.Places e (swap ∘ Path.segment (stackAt θ θ') (stackAt (θ + 2 * π) θ'))
      ((d.punctureLoop e).map (d.punctureInterval.join (r + 1)).continuous) := by
  refine ⟨fun t => (isPlaced_segment (isPlaced_stackAt _ _) (isPlaced_stackAt _ _) t).swap,
    fun t => ?_⟩
  rintro ⟨i, z⟩
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
  · rw [placedMap_zero]
    refine d.placedPoint_eq_unpushed _ z ?_ (congrArg d.coord.symm ?_)
    · simp only [first, Function.comp_apply, ContinuousMap.coe_mk, segment_eq]
      simp [swap_apply, stackAt, DiscPlace.time]
    · simp only [first, Function.comp_apply, ContinuousMap.coe_mk, segment_eq]
      simp [swap_apply, stackAt, DiscPlace.size, DiscPlace.centre, DiscPlace.dist,
        DiscPlace.angle, ← add_mul, hθ']
  · rw [placedMap_one]
    refine d.placedPoint_eq_pushed _ z ?_ (congrArg d.coord.symm ?_)
    · simp only [second, Function.comp_apply, ContinuousMap.coe_mk, segment_eq]
      simp [swap_apply, stackAt, DiscPlace.time]
    · simp only [second, Function.comp_apply, ContinuousMap.coe_mk, segment_eq]
      simp [swap_apply, stackAt, DiscPlace.size, DiscPlace.centre, DiscPlace.dist,
        DiscPlace.angle]
      rw [show ((1 - (t : ℝ) : ℂ)) * θ + (t : ℂ) * (θ + 2 * π) = θ + 2 * π * t by ring,
        show (θ + 2 * π * t : ℂ) * Complex.I = θ * Complex.I + 2 * π * t * Complex.I by ring,
        Complex.exp_add, hθ]
      ring
  · rw [placedMap_succ_succ]
    refine congrArg d.puncturePush (Prod.ext (Subtype.ext ?_) rfl)
    simp only [familyTime, ContinuousMap.coe_mk, Function.comp_apply, segment_eq]
    simp [swap_apply, stackAt]

/-- The loop of a disc holding two halves, in parameters. -/
theorem places_pairLoop :
    d.Places e (fun t => turned (2 * π * (t : ℝ), 0))
      ((d.punctureLoop e).map (DiscConfiguration.pair r).precomp.continuous) := by
  refine ⟨fun t => isPlaced_turned _, fun t => ?_⟩
  rintro ⟨i, z⟩
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
  · rw [placedMap_zero]
    refine d.placedPoint_eq_unpushed _ z rfl (congrArg d.coord.symm ?_)
    simp only [first, turned_apply, ContinuousMap.coe_mk, centre_turnedDisc, size_turnedDisc,
      turnedCentre, DiscConfiguration.toFun, DiscConfiguration.pair,
      Fin.cons_zero, zero_sub, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    push_cast
    field_simp
    ring
  · rw [placedMap_one]
    refine d.placedPoint_eq_unpushed _ z rfl (congrArg d.coord.symm ?_)
    simp only [second, turned_apply, ContinuousMap.coe_mk, centre_turnedDisc, size_turnedDisc,
      turnedCentre_add_pi, DiscConfiguration.toFun, DiscConfiguration.pair,
      Fin.cons_zero, Fin.cons_succ, zero_sub, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    push_cast
    field_simp
    ring
  · rw [placedMap_succ_succ]
    refine Eq.trans (congrArg d.puncturePush (Prod.ext (Subtype.ext ?_) rfl : _ = ((0 : I), _)))
      ((d.puncturePush_zero _).trans (congrArg d.punctureInterval.push
        (congrArg e.1 (Prod.ext rfl (Subtype.ext ?_)))))
    · rfl
    · simp [DiscConfiguration.toFun, DiscConfiguration.pair]

end DiscEmbeddings

end Canon

end
