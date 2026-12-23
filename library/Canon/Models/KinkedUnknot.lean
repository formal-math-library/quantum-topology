import Canon.Topology.Knot.Polynomial.Jones
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

namespace KinkedUnknotModel

open Set LaurentPolynomial
open Real Khovanov

/-- The parametrised figure-eight curve with one kink, whose height is scaled by `a`: the time `u`
is sent to `((sin 2πu cos 2πu, sin 2πu), a cos 2πu)`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def kinkFun (a u : ℝ) : (ℝ × ℝ) × ℝ :=
  ((sin (2 * π * u) * cos (2 * π * u),
      sin (2 * π * u)),
    a * cos (2 * π * u))

/-- The angle function `u ↦ 2πu` has constant derivative `2π`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem hasDerivAt_twoPi (u : ℝ) : HasDerivAt (fun r => 2 * π * r) (2 * π) u :=
  ((hasDerivAt_id' u).const_mul (2 * π)).congr_deriv (mul_one _)

/-- The plane projection of the kink moves with velocity
`2π (cos² 2πu - sin² 2πu, cos 2πu)`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkFun_velocity (a u : ℝ) :
    deriv (fun r => (kinkFun a r).1) u =
      (2 * π * (cos (2 * π * u) ^ 2 - sin (2 * π * u) ^ 2),
        2 * π * cos (2 * π * u)) := by
  have hsin := (hasDerivAt_twoPi u).sin
  have hcos := (hasDerivAt_twoPi u).cos
  have key : HasDerivAt (fun r => (kinkFun a r).1)
      (cos (2 * π * u) * (2 * π) * cos (2 * π * u)
          + sin (2 * π * u) * (-sin (2 * π * u) * (2 * π)),
        cos (2 * π * u) * (2 * π)) u :=
    (hsin.mul hcos).prodMk hsin
  exact key.deriv.trans (congrArg₂ Prod.mk (by ring) (by ring))

/-- If the angles `2πu` and `2πv` agree in both sine and cosine, then `u` and `v` differ by an
integer.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem exists_int_of_sin_cos {u v : ℝ}
    (hsin : sin (2 * π * u) = sin (2 * π * v))
    (hcos : cos (2 * π * u) = cos (2 * π * v)) :
    ∃ m : ℤ, v = u + m := by
  -- the difference of the two angles has cosine `1`
  have hone : cos (2 * π * v - 2 * π * u) = 1 := by
    rw [Real.cos_sub, hsin, hcos]
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * v)]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hone
  refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  linarith

/-- When two different points of the kink project to the same point of the plane, their angles are
`0` and `π`, in one order or the other.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkFun_double {c u v : ℝ}
    (hplane : (kinkFun c u).1 = (kinkFun c v).1) (hdiff : kinkFun c u ≠ kinkFun c v) :
    sin (2 * π * u) = 0 ∧
      sin (2 * π * v) = 0 ∧
      cos (2 * π * v) = -cos (2 * π * u) ∧
      (cos (2 * π * u) = 1 ∨
        cos (2 * π * u) = -1) := by
  have hprod : sin (2 * π * u) * cos (2 * π * u) = sin (2 * π * v) * cos (2 * π * v) :=
    congrArg Prod.fst hplane
  have hsin : sin (2 * π * u) = sin (2 * π * v) := congrArg Prod.snd hplane
  have hcos : cos (2 * π * v) ≠ cos (2 * π * u) :=
    fun e => hdiff (by simp only [kinkFun, hsin, e])
  have hmul : sin (2 * π * u) * (cos (2 * π * v) - cos (2 * π * u)) = 0 := by
    rw [mul_sub, hprod, hsin, sub_self]
  have hu0 : sin (2 * π * u) = 0 := (mul_eq_zero.1 hmul).resolve_right (sub_ne_zero.2 hcos)
  have hv0 : sin (2 * π * v) = 0 := hsin.symm.trans hu0
  have hu1 := Real.sin_eq_zero_iff_cos_eq.1 hu0
  have hv1 := Real.sin_eq_zero_iff_cos_eq.1 hv0
  refine ⟨hu0, hv0, ?_, hu1⟩
  rcases hu1 with eu | eu
  · rcases hv1 with ev | ev
    · exact absurd (ev.trans eu.symm) hcos
    · rw [eu, ev]
  · rcases hv1 with ev | ev
    · rw [eu, ev, neg_neg]
    · exact absurd (ev.trans eu.symm) hcos

/-- The plane diagram given by the kink with height factor `a ≠ 0`. It has a single component and
a single crossing, which is the origin (`kinkDiagram_crossings`); the upper strand passes there at
time `0` if `0 < a`, and at time `1/2` if `a < 0`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def kinkDiagram (a : ℝ) (ha : a ≠ 0) :
    PlaneDiagram where
  n := 1
  toFun _ := kinkFun a
  smooth _ := by
    unfold kinkFun
    fun_prop
  periodic _ u := by
    simp only [kinkFun, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]
  eq _ _ _ _ e :=
    ⟨Subsingleton.elim _ _,
      exists_int_of_sin_cos (congrArg (·.1.2) e) <|
        mul_left_cancel₀ ha <| congrArg (·.2) e⟩
  deriv_ne_zero _ u := by
    show deriv (fun r => (kinkFun a r).1) u ≠ 0
    rw [kinkFun_velocity]
    intro hv
    have hx := congrArg Prod.fst hv
    have hy := congrArg Prod.snd hv
    simp only [Prod.fst_zero, Prod.snd_zero] at hx hy
    have hcos : cos (2 * π * u) = 0 := (mul_eq_zero.1 hy).resolve_left Real.two_pi_pos.ne'
    have hdiff := (mul_eq_zero.1 hx).resolve_left Real.two_pi_pos.ne'
    have hsum := sin_sq_add_cos_sq (2 * π * u)
    rw [hcos] at hdiff hsum
    nlinarith
  no_triple _ _ _ p q w e e' := by
    by_contra hn
    push Not at hn
    obtain ⟨n1, n2, n3⟩ := hn
    obtain ⟨-, hq0, hq, -⟩ := kinkFun_double e n1
    obtain ⟨-, hw0, hw, -⟩ := kinkFun_double e' n2
    apply n3
    simp only [kinkFun, hq0, hw0, hq, hw]
  transverse _ _ p q e hne := by
    show (deriv (fun r => (kinkFun a r).1) p).1 * (deriv (fun r => (kinkFun a r).1) q).2 -
      (deriv (fun r => (kinkFun a r).1) p).2 * (deriv (fun r => (kinkFun a r).1) q).1 ≠ 0
    obtain ⟨hp0, hq0, hopp, hunit⟩ := kinkFun_double e hne
    rw [kinkFun_velocity, kinkFun_velocity, hp0, hq0, hopp]
    rcases hunit with h1 | h1
    · rw [h1]
      exact LT.lt.ne (by nlinarith [pi_pos])
    · rw [h1]
      exact LT.lt.ne' (by nlinarith [pi_pos])
  finite := (Set.finite_singleton ((0 : ℝ), (0 : ℝ))).subset fun z ⟨_, _, p, q, hp, hq, hpq⟩ => by
    have hzero := (kinkFun_double (hp.trans hq.symm) hpq).1
    rw [← hp]
    simp only [kinkFun, hzero, zero_mul, mem_singleton_iff]

/-- The kink with height factor `-1`; its crossing is positive.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def posKink : PlaneDiagram :=
  kinkDiagram (-1) <| by norm_num

/-- The kink with height factor `1`; its crossing is negative.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def negKink : PlaneDiagram :=
  kinkDiagram 1 one_ne_zero

/-- At the times `0` and `1/2` the kink is above the origin of the plane, with heights `a` and
`-a` respectively.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkFun_zero_half (a : ℝ) :
    kinkFun a 0 = (((0 : ℝ), (0 : ℝ)), a) ∧
      kinkFun a (1 / 2) = (((0 : ℝ), (0 : ℝ)), -a) := by
  constructor
  · simp [kinkFun]
  · have half : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [kinkFun, half]
    simp only [cos_pi, sin_pi, mul_neg, mul_one, neg_zero]

/-- The origin is a crossing of the kink, and the only one.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_crossings (a : ℝ) (ha : a ≠ 0) :
    (kinkDiagram a ha).crossings =
      {((0 : ℝ), (0 : ℝ))} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun z ⟨_, _, p, q, hp, hq, hpq⟩ => ?_⟩
  · obtain ⟨start, half⟩ := kinkFun_zero_half a
    have apart : kinkFun a 0 ≠ kinkFun a (1 / 2) := by
      intro e
      have heights : a = -a := congrArg Prod.snd (start.symm.trans (e.trans half))
      exact ha (by linarith)
    exact ⟨(0 : Fin 1), (0 : Fin 1), 0, 1 / 2,
      congrArg Prod.fst start, congrArg Prod.fst half, apart⟩
  · have hzero := (kinkFun_double (hp.trans hq.symm) hpq).1
    rw [← hp]
    simp only [kinkDiagram, kinkFun, hzero, zero_mul]

/-- As a finite set, too, the crossings of the kink consist of just the origin.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_crossingFinset (a : ℝ) (ha : a ≠ 0) :
    (kinkDiagram a ha).crossingFinset =
      {((0 : ℝ), (0 : ℝ))} := by
  ext z
  have hz : z ∈ (kinkDiagram a ha).crossingFinset ↔ z ∈ (kinkDiagram a ha).crossings :=
    Set.Finite.mem_toFinset (s := (kinkDiagram a ha).crossings) (kinkDiagram a ha).finite
  rw [hz, kinkDiagram_crossings, mem_singleton_iff, Finset.mem_singleton]

/-- The bracket of the kink, written out over the two smoothings of its only crossing:
`⟨kink⟩ = A (-A² - A⁻²)^{c(∅)} + A⁻¹ (-A² - A⁻²)^{c({0})}`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_kauffmanBracket (a : ℝ) (ha : a ≠ 0) :
    (kinkDiagram a ha).kauffmanBracket
      = T 1 * (-T 2 - T (-2)) ^ (kinkDiagram a ha).numCircles ∅
        + T (-1) * (-T 2 - T (-2)) ^
          (kinkDiagram a ha).numCircles {((0 : ℝ), (0 : ℝ))} := by
  rw [PlaneDiagram.kauffmanBracket, kinkDiagram_crossingFinset]
  rw [← Finset.insert_empty, Finset.sum_powerset_insert (Finset.notMem_empty _)]
  simp

/-- The two strands at a crossing of the kink have opposite cosines, each `1` or `-1`. Since the
over strand `u` is above the under strand `v`, that is `a cos 2πv < a cos 2πu`, the height
`a cos 2πu` is positive.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_crossing_branches {a : ℝ} {ha : a ≠ 0}
    {z : ℝ × ℝ} {k l : Fin (kinkDiagram a ha).n} {u v : ℝ}
    (hz : (kinkDiagram a ha).IsCrossing z k u l v) :
    sin (2 * π * u) = 0 ∧
      sin (2 * π * v) = 0 ∧
      cos (2 * π * v) = -cos (2 * π * u) ∧
      (cos (2 * π * u) = 1 ∨ cos (2 * π * u) = -1) ∧
      0 < a * cos (2 * π * u) := by
  obtain ⟨hu, hv, hlt⟩ := hz
  change (kinkFun a u).1 = z at hu
  change (kinkFun a v).1 = z at hv
  replace hlt : a * cos (2 * π * v) < a * cos (2 * π * u) := hlt
  have hne : kinkFun a u ≠ kinkFun a v := by
    intro e
    have heights : a * cos (2 * π * u) = a * cos (2 * π * v) := congrArg Prod.snd e
    exact hlt.ne' heights
  obtain ⟨hu0, hv0, hopp, hunit⟩ := kinkFun_double (hu.trans hv.symm) hne
  rw [hopp, mul_neg] at hlt
  exact ⟨hu0, hv0, hopp, hunit, by linarith⟩

/-- However the crossing of the kink is presented, its sign is `-sign a`. Indeed the over and under
velocities have determinant `-8π² cos 2πu`, while `a cos 2πu > 0`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_crossingSign {a : ℝ} {ha : a ≠ 0}
    {z : ℝ × ℝ} {k l : Fin (kinkDiagram a ha).n} {u v : ℝ}
    (hz : (kinkDiagram a ha).IsCrossing z k u l v) :
    (kinkDiagram a ha).crossingSign k u l v =
      -SignType.sign a := by
  obtain ⟨hu0, hv0, hopp, hunit, hpos⟩ := kinkDiagram_crossing_branches hz
  have same : ∀ r, (kinkDiagram a ha).velocity k r = (kinkDiagram a ha).velocity l r :=
    fun _ => rfl
  unfold PlaneDiagram.crossingSign
  rw [same u]
  change SignType.sign ((deriv (fun r => (kinkFun a r).1) u).1 *
      (deriv (fun r => (kinkFun a r).1) v).2 - (deriv (fun r => (kinkFun a r).1) u).2 *
      (deriv (fun r => (kinkFun a r).1) v).1) = -SignType.sign a
  rw [kinkFun_velocity, kinkFun_velocity, hu0, hv0, hopp]
  have hπ := pi_pos
  rcases hunit with e | e
  · rw [e] at hpos ⊢
    have apos : 0 < a := by linarith
    rw [sign_pos apos, sign_neg (by nlinarith)]
  · rw [e] at hpos ⊢
    have aneg : a < 0 := by linarith
    rw [sign_neg aneg, sign_pos (by nlinarith)]
    rfl

/-- For `0 < a` the kink crosses itself at the origin, the strand at time `0` being the upper one.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_isCrossing_of_pos {a : ℝ} (ha : 0 < a) :
    (kinkDiagram a ha.ne').IsCrossing
      (0, 0) (0 : Fin 1) 0 (0 : Fin 1) (1 / 2) := by
  obtain ⟨start, half⟩ := kinkFun_zero_half a
  have hlt : (kinkFun a (1 / 2)).2 < (kinkFun a 0).2 := by
    rw [start, half]
    show -a < a
    linarith
  exact ⟨congrArg Prod.fst start, congrArg Prod.fst half, hlt⟩

/-- For `a < 0` the kink crosses itself at the origin, the strand at time `1/2` being the upper one.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_isCrossing_of_neg {a : ℝ} (ha : a < 0) :
    (kinkDiagram a ha.ne).IsCrossing
      (0, 0) (0 : Fin 1) (1 / 2) (0 : Fin 1) 0 := by
  obtain ⟨start, half⟩ := kinkFun_zero_half a
  have hlt : (kinkFun a 0).2 < (kinkFun a (1 / 2)).2 := by
    rw [start, half]
    show a < -a
    linarith
  exact ⟨congrArg Prod.fst half, congrArg Prod.fst start, hlt⟩

/-- The origin, as a crossing of the kink, carries the sign `-sign a` and no other.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkDiagram_hasSign_iff (a : ℝ) (ha : a ≠ 0) (σ : SignType) :
    (kinkDiagram a ha).HasSign (0, 0) σ ↔
      σ = -SignType.sign a := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, _, _, hz, rfl⟩
    exact kinkDiagram_crossingSign hz
  · rintro rfl
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · have hz := kinkDiagram_isCrossing_of_neg hlt
      exact ⟨(0 : Fin 1), 1 / 2, (0 : Fin 1), 0, hz, kinkDiagram_crossingSign hz⟩
    · have hz := kinkDiagram_isCrossing_of_pos hgt
      exact ⟨(0 : Fin 1), 0, (0 : Fin 1), 1 / 2, hz, kinkDiagram_crossingSign hz⟩

/-- Counting the crossings of the positive kink by sign gives one positive and zero negative, so
the writhe is `1`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem posKink_numPos_numNeg :
    posKink.numPos = 1 ∧
      posKink.numNeg = 0 := by
  have below : (-1 : ℝ) < 0 := by norm_num
  have hsign : -SignType.sign (-1 : ℝ) = 1 := by
    rw [sign_neg below]
    rfl
  refine ⟨?_, ?_⟩
  · rw [PlaneDiagram.numPos, posKink,
      kinkDiagram_crossingFinset,
      Finset.filter_singleton,
      if_pos ((kinkDiagram_hasSign_iff _ _ _).2 hsign.symm)]
    exact Finset.card_singleton _
  · rw [PlaneDiagram.numNeg, posKink,
      kinkDiagram_crossingFinset,
      Finset.filter_singleton,
      if_neg (fun hneg =>
        absurd (((kinkDiagram_hasSign_iff _ _ _).1 hneg).trans hsign) (by decide))]
    rfl

/-- The negative kink has writhe `-1`: its only crossing is negative, and none is positive.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem negKink_numPos_numNeg :
    negKink.numPos = 0 ∧
      negKink.numNeg = 1 := by
  have hsign : -SignType.sign (1 : ℝ) = -1 := by
    rw [sign_pos (zero_lt_one : (0 : ℝ) < 1)]
  have key : ∀ σ : SignType, (kinkDiagram 1 one_ne_zero).HasSign (0, 0) σ ↔ σ = -1 :=
    fun σ => (kinkDiagram_hasSign_iff 1 one_ne_zero σ).trans (by rw [hsign])
  have isNeg : (kinkDiagram 1 one_ne_zero).HasSign (0, 0) (-1) := (key (-1)).2 rfl
  have notPos : ¬ (kinkDiagram 1 one_ne_zero).HasSign (0, 0) 1 :=
    fun e => absurd ((key 1).1 e) (by decide)
  constructor
  · rw [PlaneDiagram.numPos, negKink,
      kinkDiagram_crossingFinset,
      Finset.filter_singleton,
      if_neg notPos]
    rfl
  · rw [PlaneDiagram.numNeg, negKink,
      kinkDiagram_crossingFinset,
      Finset.filter_singleton,
      if_pos isNeg]
    exact Finset.card_singleton _

/-- The two smoothings of the positive kink combine by `A (-A² - A⁻²) + A⁻¹ = -A³`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_identity_pos :
    (T 1 * (-T 2 - T (-2)) + T (-1) : ℤ[T;T⁻¹]) =
      -T 3 := by
  have up : (T 1 * T 2 : ℤ[T;T⁻¹]) = T 3 := by
    rw [← T_add] <;> norm_num
  have down : (T 1 * T (-2) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [← T_add] <;> norm_num
  linear_combination -up - down

/-- The two smoothings of the negative kink combine by `A + A⁻¹ (-A² - A⁻²) = -A⁻³`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kink_identity_neg :
    (T 1 + T (-1) * (-T 2 - T (-2)) : ℤ[T;T⁻¹]) =
      -T (-3) := by
  have up : (T (-1) * T 2 : ℤ[T;T⁻¹]) = T 1 := by
    rw [← T_add] <;> norm_num
  have down : (T (-1) * T (-2) : ℤ[T;T⁻¹]) = T (-3) := by
    rw [← T_add] <;> norm_num
  linear_combination -up - down

/-- If the state `∅` has `2` circles and the state of the crossing has `1`, then the bracket of the
kink is `-A³ (-A² - A⁻²)`, that is, `-A³` times the value of the unknot.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kauffmanBracket_of_counts_two_one
    (a : ℝ) (ha : a ≠ 0)
    (hnone :
      (kinkDiagram a ha).numCircles ∅ = 2)
    (hall :
      (kinkDiagram a ha).numCircles
        {((0 : ℝ), (0 : ℝ))} = 1) :
    (kinkDiagram a ha).kauffmanBracket =
      -T 3 * (-T 2 - T (-2)) := by
  rw [kinkDiagram_kauffmanBracket, hnone, hall]
  linear_combination (-T 2 - T (-2) : ℤ[T;T⁻¹]) * kink_identity_pos

/-- If the state `∅` has `1` circle and the state of the crossing has `2`, then the bracket of the
kink is `-A⁻³ (-A² - A⁻²)`, that is, `-A⁻³` times the value of the unknot.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kauffmanBracket_of_counts_one_two
    (a : ℝ) (ha : a ≠ 0)
    (hnone :
      (kinkDiagram a ha).numCircles ∅ = 1)
    (hall :
      (kinkDiagram a ha).numCircles
        {((0 : ℝ), (0 : ℝ))} = 2) :
    (kinkDiagram a ha).kauffmanBracket =
      -T (-3) * (-T 2 - T (-2)) := by
  rw [kinkDiagram_kauffmanBracket, hnone, hall]
  linear_combination (-T 2 - T (-2) : ℤ[T;T⁻¹]) * kink_identity_neg

end KinkedUnknotModel
