/-
Link diagrams with no crossings: the empty one, families of concentric circles, and the blackboard
cables these circles give.
-/
import Canon.Lemmas.CurveDiagram.ComponentCount
import Canon.Topology.Knot.Khovanov.BlackboardCable
import Canon.Topology.Knot.Polynomial.Jones
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Crossingless model diagrams

## Main definitions

* `CableModels.emptyDiagram`: the diagram with no component at all.
* `CableModels.rings`: round circles about the origin, at height `0`, whose radii are prescribed
  and pairwise distinct.
* `CableModels.roundDiagram`, `CableModels.roundCable`: the unit circle, and `N` circles parallel
  to it.

## Main results

* `CableModels.kauffmanBracket_of_crossings_eq_empty`: if there are no crossings, the bracket is
  `(-A² - A⁻²) ^ c`, where `c` counts the components of the plane picture.
* `CableModels.rings_ncomp`: the picture of `N` concentric circles has `N` components.
* `CableModels.isBlackboardCable_of_circ`, `CableModels.roundCable_isBlackboardCable`: circles
  together with their parallel copies form blackboard cables.
-/

noncomputable section

open Set LaurentPolynomial Real
open scoped ContDiff

namespace CableModels

open Khovanov
open Khovanov.PlaneDiagram

/-! ### When there are no crossings -/

variable (P : PlaneDiagram)

/-- A point lies in `crossingFinset` exactly when it is a crossing. -/
theorem mem_crossingFinset {p : ℝ × ℝ} : p ∈ P.crossingFinset ↔ p ∈ P.crossings :=
  Set.Finite.mem_toFinset P.finite

/-- If the set of crossings is empty, so is its `Finset` version. -/
theorem crossingFinset_eq_empty (hP : P.crossings = ∅) : P.crossingFinset = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
  have hp' := (mem_crossingFinset P).1 hp
  rw [hP] at hp'
  exact Set.notMem_empty p hp'

/-- With nothing to resolve, the picture is its own unique resolution. -/
theorem isResolution_of_crossings_eq_empty (hP : P.crossings = ∅) (S : Set (ℝ × ℝ)) :
    P.IsResolution ∅ S ↔ S = P.image := by
  simp [hP, IsResolution]

/-- With nothing to resolve, counting circles means counting components of the picture. -/
theorem numCircles_of_crossings_eq_empty (hP : P.crossings = ∅) :
    P.numCircles ∅ = CurveDiagram.ncomp P.image := by
  have hex : ∃ S, P.IsResolution ∅ S :=
    ⟨P.image, (isResolution_of_crossings_eq_empty P hP _).2 rfl⟩
  have heps := (isResolution_of_crossings_eq_empty P hP _).1 (Classical.epsilon_spec hex)
  rw [numCircles, heps]

/-- A crossingless diagram whose picture has `c` components has bracket `(-A² - A⁻²) ^ c`. -/
theorem kauffmanBracket_of_crossings_eq_empty (hP : P.crossings = ∅) :
    P.kauffmanBracket =
      (-T 2 - T (-2)) ^ CurveDiagram.ncomp P.image := by
  have hfin := crossingFinset_eq_empty P hP
  have hnum := numCircles_of_crossings_eq_empty P hP
  simp [kauffmanBracket, hfin, hnum]

/-- The number of positive crossings vanishes if there are no crossings. -/
theorem numPos_of_crossings_eq_empty (hP : P.crossings = ∅) : P.numPos = 0 := by
  have hfin := crossingFinset_eq_empty P hP
  simp [numPos, hfin]

/-- The number of negative crossings vanishes if there are no crossings. -/
theorem numNeg_of_crossings_eq_empty (hP : P.crossings = ∅) : P.numNeg = 0 := by
  have hfin := crossingFinset_eq_empty P hP
  simp [numNeg, hfin]

/-- The diagram with no components, which presents the empty link. -/
def emptyDiagram : PlaneDiagram :=
  { n := 0
    toFun := Fin.elim0
    smooth := fun i => Fin.elim0 i
    periodic := fun i => Fin.elim0 i
    eq := fun i => Fin.elim0 i
    deriv_ne_zero := fun i => Fin.elim0 i
    no_triple := fun i => Fin.elim0 i
    transverse := fun i => Fin.elim0 i
    finite := Set.finite_empty.subset fun _ ⟨k, _⟩ => Fin.elim0 k }

/-- There are no crossings in the empty diagram. -/
theorem emptyDiagram_crossings : emptyDiagram.crossings = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨i, -⟩
  exact Fin.elim0 i

/-- The empty diagram draws nothing in the plane. -/
theorem emptyDiagram_image :
    emptyDiagram.image = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨i, -⟩ := mem_iUnion.1 hp
  exact Fin.elim0 i

/-- The empty link has bracket `1`. -/
theorem emptyDiagram_kauffmanBracket :
    emptyDiagram.kauffmanBracket = 1 := by
  have hE : IsEmpty (ConnectedComponents (∅ : Set (ℝ × ℝ))) := Quotient.instIsEmpty
  have hc : CurveDiagram.ncomp (∅ : Set (ℝ × ℝ)) = 0 := by
    simp [CurveDiagram.ncomp]
  rw [kauffmanBracket_of_crossings_eq_empty _ emptyDiagram_crossings, emptyDiagram_image, hc,
    pow_zero]

/-! ### Circles with a common centre -/

/-- The round circle of radius `a` centred at the origin, run through once per unit of time and
kept at height `0`. -/
def circ (a u : ℝ) : (ℝ × ℝ) × ℝ :=
  ((a * cos (2 * π * u), a * sin (2 * π * u)), 0)

/-- The derivative of the plane projection of `circ a`. -/
theorem circ_velocity (a u : ℝ) :
    deriv (fun v => (circ a v).1) u =
      (a * (-sin (2 * π * u) * (2 * π)),
        a * (cos (2 * π * u) * (2 * π))) := by
  have harg : HasDerivAt (fun v : ℝ => 2 * π * v) (2 * π) u :=
    ((hasDerivAt_id u).const_mul (2 * π)).congr_deriv (mul_one _)
  have hx : HasDerivAt (fun v : ℝ => a * cos (2 * π * v))
      (a * (-sin (2 * π * u) * (2 * π))) u := harg.cos.const_mul a
  have hy : HasDerivAt (fun v : ℝ => a * sin (2 * π * v))
      (a * (cos (2 * π * u) * (2 * π))) u := harg.sin.const_mul a
  exact (hx.prodMk hy).deriv

/-- `circ a` is a smooth curve. -/
theorem contDiff_circ (a : ℝ) :
    ContDiff ℝ ∞ (circ a) := by
  unfold circ
  fun_prop

/-- `circ a` closes up after time `1`. -/
theorem circ_periodic (a : ℝ) : Function.Periodic (circ a) 1 := by
  intro u
  simp [circ, mul_add]

/-- If two circles of positive radii share a point of the plane, then their radii agree and the two
parameters of that point differ by an integer. -/
theorem circ_eq {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : (circ a u).1 = (circ b v).1) : a = b ∧ ∃ k : ℤ, v = u + k := by
  have hxy : a * cos (2 * π * u) = b * cos (2 * π * v) ∧
      a * sin (2 * π * u) = b * sin (2 * π * v) := by
    simpa only [circ, Prod.mk.injEq] using hab
  obtain ⟨hx, hy⟩ := hxy
  have hsq : a ^ 2 = b ^ 2 := by
    linear_combination (a * cos (2 * π * u) + b * cos (2 * π * v)) * hx
      + (a * sin (2 * π * u) + b * sin (2 * π * v)) * hy
      - a ^ 2 * sin_sq_add_cos_sq (2 * π * u) + b ^ 2 * sin_sq_add_cos_sq (2 * π * v)
  obtain rfl : a = b := (pow_left_inj₀ ha.le hb.le two_ne_zero).1 hsq
  have hcos : cos (2 * π * v) = cos (2 * π * u) := (mul_left_cancel₀ ha.ne' hx).symm
  have hsin : sin (2 * π * v) = sin (2 * π * u) := (mul_left_cancel₀ ha.ne' hy).symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  have hturn : 2 * π * v = 2 * π * (u + k) := by linear_combination hk
  exact ⟨rfl, k, mul_left_cancel₀ two_pi_pos.ne' hturn⟩

/-- The diagram made of circles about the origin at height `0`, one for each of the given distinct
positive radii. -/
def rings (N : ℕ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i) (hRinj : Function.Injective R) :
    PlaneDiagram where
  n := N
  toFun i := circ (R i)
  smooth i := contDiff_circ (R i)
  periodic i := circ_periodic (R i)
  eq i j u v h := by
    have hc := circ_eq (hR i) (hR j) (congrArg Prod.fst h)
    exact ⟨hRinj hc.1, hc.2⟩
  deriv_ne_zero i u h := by
    simp only [circ_velocity, (hR i).ne', Prod.mk_eq_zero, mul_eq_zero, neg_eq_zero,
      pi_ne_zero, two_ne_zero, false_or, or_false] at h
    have hone := sin_sq_add_cos_sq (2 * π * u)
    rw [h.1, h.2] at hone
    norm_num at hone
  no_triple _ _ _ _ _ _ hp _ := .inl (Prod.ext hp rfl)
  transverse _ _ _ _ hp hne := (hne (Prod.ext hp rfl)).elim
  finite :=
    Set.Finite.subset finite_empty fun _ ⟨_, _, _, _, hu, hv, huv⟩ =>
      (huv (Prod.ext (hu.trans hv.symm) rfl)).elim

variable (N : ℕ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i) (hRinj : Function.Injective R)

/-- Circles about a common centre do not cross. -/
theorem rings_crossings : (rings N R hR hRinj).crossings = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro p ⟨i, j, u, v, hu, hv, huv⟩
  exact huv (Prod.ext (hu.trans hv.symm) rfl)

/-- The components of the picture are the circles themselves, so there are `N` of them. -/
theorem rings_ncomp : CurveDiagram.ncomp (rings N R hR hRinj).image = N := by
  have hcts (i : Fin N) : Continuous fun u => (circ (R i) u).1 :=
    (contDiff_circ (R i)).continuous.fst
  have hcl (i : Fin N) : IsClosed (range fun u => (circ (R i) u).1) := by
    have hper : Function.Periodic (fun u => (circ (R i) u).1) 1 := fun u =>
      congrArg Prod.fst (circ_periodic (R i) u)
    exact (hper.compact_of_continuous one_ne_zero (hcts i)).isClosed
  have hcard := CurveDiagram.ncomp_iUnion_eq_card
    (fun i : Fin N => range fun u => (circ (R i) u).1)
    (fun i => isConnected_range (hcts i))
    fun i j hij => by
      simp only [disjoint_left, (hcl i).closure_eq]
      intro p hp hq
      obtain ⟨u, hu⟩ := hp
      obtain ⟨v, hv⟩ := hq
      exact hij (hRinj (circ_eq (hR i) (hR j) (hu.trans hv.symm)).1)
  exact hcard.trans (Nat.card_fin N)

/-- The standard parametrisation of the unit circle, placed at height `0`. -/
def roundFun (u : ℝ) : (ℝ × ℝ) × ℝ :=
  ((cos (2 * π * u), sin (2 * π * u)), 0)

/-- `roundFun` is the case `a = 1` of `circ a`. -/
theorem roundFun_eq_circ : roundFun = circ 1 :=
  funext fun u => by simp [roundFun, circ]

/-- The unknot drawn as the unit circle. -/
def roundDiagram : PlaneDiagram :=
  { n := 1
    toFun _ := roundFun
    smooth _ := by
      rw [roundFun_eq_circ]
      exact contDiff_circ 1
    periodic _ := by
      rw [roundFun_eq_circ]
      exact circ_periodic 1
    eq i j u v h := by
      rw [roundFun_eq_circ] at h
      have hc := circ_eq one_pos one_pos (congrArg Prod.fst h)
      exact ⟨Subsingleton.elim i j, hc.2⟩
    deriv_ne_zero i u := by
      rw [roundFun_eq_circ]
      exact (rings 1 (fun _ => 1) (fun _ => one_pos)
        (Function.injective_of_subsingleton _)).deriv_ne_zero i u
    no_triple _ _ _ _ _ _ hp _ := .inl (Prod.ext hp rfl)
    transverse _ _ _ _ hp hne := (hne (Prod.ext hp rfl)).elim
    finite :=
      Set.Finite.subset finite_empty fun _ ⟨_, _, _, _, hu, hv, huv⟩ =>
        (huv (Prod.ext (hu.trans hv.symm) rfl)).elim }

/-- Every component of the round diagram is `circ 1`. -/
theorem roundDiagram_toFun (k : Fin roundDiagram.n) :
    roundDiagram.toFun k = circ 1 :=
  roundFun_eq_circ

/-- The unit circle does not cross itself. -/
theorem roundDiagram_crossings : roundDiagram.crossings = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro p ⟨i, j, u, v, hu, hv, huv⟩
  exact huv (Prod.ext (hu.trans hv.symm) rfl)

/-- The round diagram has `0` positive crossings. -/
theorem roundDiagram_numPos :
    roundDiagram.numPos = 0 :=
  numPos_of_crossings_eq_empty roundDiagram roundDiagram_crossings

/-- The round diagram has `0` negative crossings. -/
theorem roundDiagram_numNeg :
    roundDiagram.numNeg = 0 :=
  numNeg_of_crossings_eq_empty roundDiagram roundDiagram_crossings

/-! ### Cables of circles -/

/-- The width `1 / (2π (N + 1))` by which successive parallel copies of the unit circle are pushed
when there are `N` of them. -/
def cableEps : ℝ := (2 * π * (N + 1))⁻¹

/-- `cableEps N` is a positive number. -/
theorem cableEps_pos : 0 < cableEps N := by
  change 0 < (2 * π * ((N : ℝ) + 1))⁻¹
  positivity

/-- As long as the step is at most `cableEps N`, none of the `N` parallel copies shrinks to radius
`0` or below. -/
theorem cableRadius_pos {d : ℝ} (hd : d ≤ cableEps N) (i : Fin N) :
    0 < 1 - 2 * π * (d * (i : ℕ)) := by
  have hne : 2 * π * ((N : ℝ) + 1) ≠ 0 := by positivity
  have hfull : 2 * π * (cableEps N * ((N : ℝ) + 1)) = 1 := by
    unfold cableEps
    linear_combination mul_inv_cancel₀ hne
  have hiN : ((i : ℕ) : ℝ) < N := Nat.cast_lt.2 i.isLt
  have hi : ((i : ℕ) : ℝ) < (N : ℝ) + 1 := by linarith
  have hshrink : d * (i : ℕ) ≤ cableEps N * (i : ℕ) :=
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
  have hgrow : cableEps N * (i : ℕ) < cableEps N * ((N : ℝ) + 1) :=
    mul_lt_mul_of_pos_left hi (cableEps_pos N)
  have hturn : 2 * π * (d * (i : ℕ)) < 2 * π * (cableEps N * ((N : ℝ) + 1)) :=
    mul_lt_mul_of_pos_left (hshrink.trans_lt hgrow) two_pi_pos
  exact sub_pos.2 (hturn.trans_eq hfull)

/-- For a positive step the radii of the parallel copies are pairwise distinct. -/
theorem cableRadius_injective {d : ℝ} (hd : 0 < d) :
    Function.Injective fun i : Fin N => 1 - 2 * π * (d * (i : ℕ)) := by
  intro i j hij
  have hij' : 1 - 2 * π * (d * (i : ℕ)) = 1 - 2 * π * (d * (j : ℕ)) := hij
  have hmul : 2 * π * (d * (i : ℕ)) = 2 * π * (d * (j : ℕ)) := by
    linear_combination (-1 : ℝ) * hij'
  have hcast : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) :=
    mul_left_cancel₀ hd.ne' (mul_left_cancel₀ two_pi_pos.ne' hmul)
  exact Fin.ext (Nat.cast_injective hcast)

/-- The unit circle together with its parallel copies towards the centre, `N` circles in all. -/
def roundCable : PlaneDiagram :=
  rings N (fun i => 1 - 2 * π * (cableEps N * (i : ℕ)))
    (cableRadius_pos N le_rfl) (cableRadius_injective N (cableEps_pos N))

/-- The `N`-strand cable of the round diagram has bracket `(-A² - A⁻²) ^ N`. -/
theorem roundCable_kauffmanBracket : (roundCable N).kauffmanBracket = (-T 2 - T (-2)) ^ N := by
  unfold roundCable
  rw [kauffmanBracket_of_crossings_eq_empty _ (rings_crossings _ _ _ _), rings_ncomp]

/-- Moving each point of a circle by `c` times the velocity turned a quarter to the left yields
another circle with the same centre. -/
theorem push_eq (k : Fin P.n) (a c u : ℝ) (hk : P.toFun k = circ a) :
    ((P.toFun k u).1 + c • (-(P.velocity k u).2, (P.velocity k u).1),
      (P.toFun k u).2) = circ (a * (1 - 2 * π * c)) u := by
  have hv : P.velocity k u =
      (a * (-sin (2 * π * u) * (2 * π)), a * (cos (2 * π * u) * (2 * π))) := by
    rw [velocity, hk, circ_velocity]
  rw [hv, hk]
  ext <;> simp [circ] <;> ring

/-- Suppose `E` consists of circles and `F` of their parallel copies at step `w`. If for every
positive step up to `w` the radii are positive and distinct, then `F` is a blackboard cable
of `E`. -/
theorem isBlackboardCable_of_circ {m : ℕ} (E F : PlaneDiagram) (rad : Fin E.n → ℝ)
    (hE : ∀ i, E.toFun i = circ (rad i)) (w : ℝ) (hw : 0 < w)
    (σ : Fin F.n ≃ Fin E.n × Fin m)
    (hF : ∀ i, F.toFun i = circ (rad (σ i).1 * (1 - 2 * π * (w * ((σ i).2 : ℕ)))))
    (hrad : ∀ d : ℝ, 0 < d → d ≤ w →
      (∀ i, 0 < rad (σ i).1 * (1 - 2 * π * (d * ((σ i).2 : ℕ)))) ∧
        Function.Injective fun i => rad (σ i).1 * (1 - 2 * π * (d * ((σ i).2 : ℕ)))) :
    E.IsBlackboardCable m F := by
  refine ⟨w, hw, σ, fun i u => ?_, fun d hd hdw => ?_⟩
  · exact (congrFun (hF i) u).trans (push_eq E _ _ _ u (hE _)).symm
  · obtain ⟨hpos, hinj⟩ := hrad d hd hdw
    exact ⟨rings _ _ hpos hinj, rfl, fun _ u => (push_eq E _ _ _ u (hE _)).symm⟩

/-- A one-strand blackboard cable of `P` is the same as `P` up to renumbering the components. -/
theorem isBlackboardCable_one_iff (Q : PlaneDiagram) :
    P.IsBlackboardCable 1 Q ↔
      ∃ τ : Fin Q.n ≃ Fin P.n, ∀ i, Q.toFun i = P.toFun (τ i) := by
  constructor
  · rintro ⟨w, -, σ, hQ, -⟩
    refine ⟨σ.trans (Equiv.prodUnique _ _), fun i => ?_⟩
    funext u
    simp [hQ i u]
  · rintro ⟨τ, hτ⟩
    refine ⟨1, one_pos, τ.trans (Equiv.prodUnique _ _).symm, fun i u => ?_,
      fun d _ _ => ⟨Q, rfl, fun i u => ?_⟩⟩
    · simp [hτ i]
    · simp [hτ]

/-- Cabling with zero strands leaves the empty diagram. -/
theorem isBlackboardCable_zero : P.IsBlackboardCable 0 emptyDiagram :=
  ⟨1, one_pos, Equiv.equivOfIsEmpty (Fin 0) _, fun i => Fin.elim0 i,
    fun _ _ _ => ⟨emptyDiagram, rfl, fun i => Fin.elim0 i⟩⟩

/-- Every diagram is a one-strand cable of itself. -/
theorem isBlackboardCable_one : P.IsBlackboardCable 1 P :=
  (isBlackboardCable_one_iff P P).mpr ⟨Equiv.refl _, fun _ => rfl⟩

/-- `roundCable N` is an `N`-strand blackboard cable of the round diagram. -/
theorem roundCable_isBlackboardCable : roundDiagram.IsBlackboardCable N (roundCable N) := by
  refine isBlackboardCable_of_circ
    roundDiagram (roundCable N) (fun _ => 1) roundDiagram_toFun (cableEps N)
    (cableEps_pos N) (Equiv.uniqueProd (Fin N) (Fin 1)).symm
    (fun i => ?_) fun d hd hle => ⟨fun i => ?_, fun i j hij => ?_⟩
  · show circ _ = circ (1 * _)
    rw [one_mul]
    rfl
  · rw [one_mul]
    exact cableRadius_pos N hle i
  · simp only [one_mul] at hij
    exact cableRadius_injective N hd hij

end CableModels

end
