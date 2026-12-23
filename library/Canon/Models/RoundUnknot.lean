import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Canon.Topology.Knot.Polynomial.Jones
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

open Real unitInterval
open LaurentPolynomial Set

namespace RoundUnknotModel

/-- The round circle in the plane `z = 0`, centred at the origin and of radius `R`, run through
once as `x` goes from `0` to `1`: `x ↦ ((R cos 2πx, R sin 2πx), 0)`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def circleFun (R x : ℝ) : (ℝ × ℝ) × ℝ :=
  ((R * (2 * π * x).cos, R * (2 * π * x).sin), 0)

/-- Differentiating the planar part of `circleFun` gives `2πR (-sin 2πx, cos 2πx)`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem hasDerivAt_circleFun (R x : ℝ) :
    HasDerivAt (fun y => (circleFun R y).1)
      (R * (-(2 * π * x).sin * (2 * π)), R * ((2 * π * x).cos * (2 * π))) x := by
  have turn : HasDerivAt (fun y : ℝ => 2 * π * y) (2 * π) x :=
    ((hasDerivAt_id' x).const_mul (2 * π)).congr_deriv (mul_one _)
  have both := (turn.cos.const_mul R).prodMk (turn.sin.const_mul R)
  exact both

/-- If the angles `2πa` and `2πb` share their sine and their cosine, then `b` is `a` plus an
integer: the cosine of the difference of the angles is `1`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem exists_int_of_sin_cos {a b : ℝ}
    (hsin : (2 * π * a).sin = (2 * π * b).sin)
    (hcos : (2 * π * a).cos = (2 * π * b).cos) :
    ∃ n : ℤ, b = a + n := by
  have hdiff : cos (2 * π * b - 2 * π * a) = 1 := by
    rw [Real.cos_sub, hsin, hcos]
    linarith [Real.sin_sq_add_cos_sq (2 * π * b)]
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hdiff
  refine ⟨n, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  linear_combination -hn

/-- The plane diagram given by the circle of radius `R > 0`; it has a single component and does
not cross itself.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def circleDiagram (R : ℝ) (hR : 0 < R) :
    Khovanov.PlaneDiagram where
  n := 1
  toFun _ := circleFun R
  smooth _ := by
    unfold circleFun
    fun_prop
  periodic _ y := by
    simp only [circleFun, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]
  eq _ _ a b hab :=
    ⟨Subsingleton.elim _ _,
      exists_int_of_sin_cos
        (mul_left_cancel₀ hR.ne' (congrArg (·.1.2) hab))
        (mul_left_cancel₀ hR.ne' (congrArg (·.1.1) hab))⟩
  deriv_ne_zero _ x := by
    change deriv (fun y => (circleFun R y).1) x ≠ 0
    intro hstop
    have hvel := (hasDerivAt_circleFun R x).deriv.symm.trans hstop
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hvel
    simp only [Prod.fst_zero, Prod.snd_zero] at h₁ h₂
    have hspeed : R * (2 * π) ≠ 0 := mul_ne_zero hR.ne' Real.two_pi_pos.ne'
    -- the squared speed `(2πR)²` would have to vanish
    refine pow_ne_zero 2 hspeed ?_
    linear_combination (-(R * (2 * π) * sin (2 * π * x))) * h₁ +
      (R * (2 * π) * cos (2 * π * x)) * h₂ -
      (R * (2 * π)) ^ 2 * sin_sq_add_cos_sq (2 * π * x)
  no_triple := fun _ _ _ _ _ _ hplane _ => Or.inl <| Prod.ext hplane rfl
  transverse _ _ _ _ hplane hoff := absurd (Prod.ext hplane rfl) hoff
  finite := Set.finite_empty.subset fun _ ⟨_, _, _, _, e₁, e₂, hoff⟩ =>
    hoff (Prod.ext (e₁.trans e₂.symm) rfl)

/-- The set of crossings of the circle diagram is empty.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem circleDiagram_crossings (R : ℝ) (hR : 0 < R) :
    (circleDiagram R hR).crossings = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨_, _, _, _, e₁, e₂, hoff⟩
  exact hoff (Prod.ext (e₁.trans e₂.symm) rfl)

/-- The circle diagram moves with velocity `2πR (-sin 2πx, cos 2πx)`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem circleDiagram_velocity (R : ℝ) (hR : 0 < R)
    (j : Fin (circleDiagram R hR).n) (x : ℝ) :
    (circleDiagram R hR).velocity j x
      = (R * (-(2 * π * x).sin * (2 * π)), R * ((2 * π * x).cos * (2 * π))) :=
  (hasDerivAt_circleFun R x).deriv

/-- The circle diagram has Kauffman bracket `-A² - A⁻²`. The state sum has just one term, since
there is nothing to resolve, and the corresponding resolution is the connected circle itself.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem circleDiagram_kauffmanBracket (R : ℝ) (hR : 0 < R) :
    (circleDiagram R hR).kauffmanBracket
      = -T 2 - T (-2) := by
  set P := circleDiagram R hR
  have hnone : P.crossings = ∅ := circleDiagram_crossings R hR
  -- the image is a connected curve
  have himage : P.image = range fun y => (circleFun R y).1 := by
    refine Set.ext fun z => ⟨fun hz => ?_, fun hz => mem_iUnion.2 ⟨(0 : Fin 1), hz⟩⟩
    exact (mem_iUnion.1 hz).elim fun _ h => h
  have hcont : Continuous fun y => (circleFun R y).1 :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_circleFun R y).continuousAt
  have hconn : IsConnected P.image := by
    rw [himage]
    exact isConnected_range hcont
  -- the image is the one and only resolution
  have hres : P.IsResolution ∅ P.image := by
    refine ⟨?_, fun _ => ∅, ?_, rfl, fun z hz => ?_⟩
    · simp only [Finset.coe_empty, empty_subset]
    · rw [hnone]
      exact pairwiseDisjoint_empty
    · rw [hnone] at hz
      exact absurd hz (Set.notMem_empty z)
  have honly : ∀ C, P.IsResolution ∅ C → C = P.image := by
    rintro C ⟨-, N, -, hrest, -⟩
    simp only [hnone, mem_empty_iff_false, iUnion_of_empty, iUnion_empty, sdiff_empty] at hrest
    exact hrest
  have hcount : P.numCircles ∅ = 1 := by
    have hchosen := honly _ (Classical.epsilon_spec (p := P.IsResolution ∅) ⟨_, hres⟩)
    rw [Khovanov.PlaneDiagram.numCircles, hchosen]
    have hspace := isConnected_iff_connectedSpace.1 hconn
    have hpoint : Nonempty P.image := hconn.nonempty.to_subtype
    exact Nat.card_unique
  have hfin : P.crossingFinset = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    have hmem : z ∈ P.crossings := (Set.Finite.mem_toFinset (s := P.crossings) P.finite).1 hz
    rw [hnone] at hmem
    exact Set.notMem_empty z hmem
  rw [Khovanov.PlaneDiagram.kauffmanBracket, hfin]
  simp only [hcount, T_zero, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    Nat.cast_zero, mul_zero, sub_zero, one_mul, pow_one]

/-- The unknot with flat framing, as in the second Kauffman relation. It is a single thickened
annulus, `(θ, s, u) ↦ ((s/2 + 1/8) θ, (u - 1/2)/8)`. The core is the circle of radius `3/8`, and
the ribbon, cut out by `1/4 ≤ s ≤ 3/4` and `u = 1/2`, is the annulus `1/4 ≤ r ≤ 1/2` in the plane
`z = 0` (see `flatUnknot_ribbon`).
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def flatUnknot :
    FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ :=
    ⟨fun p =>
      (((p.2.1 : ℝ) / 2 + 1 / 8) * (p.1 : ℂ).re,
        ((p.2.1 : ℝ) / 2 + 1 / 8) * (p.1 : ℂ).im,
        ((p.2.2 : ℝ) - 1 / 2) / 8),
      by fun_prop⟩
  injective := by
    -- polar coordinates with positive radius are unique
    have polar : ∀ (p q : ℝ) (c d : Circle), 0 < p → 0 < q →
        p * (c : ℂ).re = q * (d : ℂ).re → p * (c : ℂ).im = q * (d : ℂ).im →
        p = q ∧ c = d := by
      intro p q c d hp hq hre him
      have hc := Circle.normSq_coe c
      have hd := Circle.normSq_coe d
      rw [Complex.normSq_apply] at hc hd
      have hprod : (p - q) * (p + q) = 0 := by
        linear_combination (p * (c : ℂ).re + q * (d : ℂ).re) * hre +
          (p * (c : ℂ).im + q * (d : ℂ).im) * him - p ^ 2 * hc + q ^ 2 * hd
      have hpq : p = q :=
        sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right (add_pos hp hq).ne')
      refine ⟨hpq, Circle.ext (Complex.ext ?_ ?_)⟩
      · exact mul_left_cancel₀ hp.ne' (by rw [hre, hpq])
      · exact mul_left_cancel₀ hp.ne' (by rw [him, hpq])
    have hpos : ∀ v : I, (0 : ℝ) < (v : ℝ) / 2 + 1 / 8 := fun v => by linarith [v.2.1]
    rintro ⟨⟨⟩, c, v, a⟩ ⟨⟨⟩, d, w, b⟩ hsame
    obtain ⟨e₁, hrest⟩ := Prod.mk.inj hsame
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj hrest
    have hheight : ((a : ℝ) - 1 / 2) / 8 = ((b : ℝ) - 1 / 2) / 8 := e₃
    obtain ⟨hrad, hcd⟩ := polar _ _ c d (hpos v) (hpos w) e₁ e₂
    have hvw : v = w := Subtype.ext (by linarith)
    have hab : a = b := Subtype.ext (by linarith)
    subst hvw
    subst hab
    subst hcd
    rfl

/-- Under the chart `euclideanChart`, the flat annulus of the second Kauffman relation becomes
the ribbon of `flatUnknot`, that is, `euclideanChart '' Kauffman.unknotRibbon`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem flatUnknot_ribbon :
    flatUnknot.ribbon = euclideanChart '' Kauffman.unknotRibbon := by
  ext p
  constructor
  · rintro ⟨j, c, v, rfl⟩
    have hc : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
      have hunit := Circle.normSq_coe c
      rw [Complex.normSq_apply] at hunit
      linear_combination hunit
    have hv0 := v.2.1
    have hv1 := v.2.2
    have hband : ((FramedLink.band v : I) : ℝ) = (1 + 2 * (v : ℝ)) / 4 := rfl
    -- `d` is the distance of the point from the axis
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((FramedLink.band v : I) : ℝ) / 2 + 1 / 8 := ⟨_, rfl⟩
    have hd0 : 1 / 4 ≤ d := by rw [hd, hband]; linarith
    have hd1 : d ≤ 1 / 2 := by rw [hd, hband]; linarith
    have hlo : 1 / 16 ≤ d ^ 2 := by nlinarith
    have hhi : d ^ 2 ≤ 1 / 4 := by nlinarith
    have hnorm : (d * (c : ℂ).re) ^ 2 + (d * (c : ℂ).im) ^ 2 = d ^ 2 := by
      linear_combination d ^ 2 * hc
    have hx0 : -1 ≤ d * (c : ℂ).re := by
      nlinarith [sq_nonneg (d * (c : ℂ).re + 1), sq_nonneg (d * (c : ℂ).im)]
    have hx1 : d * (c : ℂ).re ≤ 1 := by
      nlinarith [sq_nonneg (d * (c : ℂ).re - 1), sq_nonneg (d * (c : ℂ).im)]
    have hy0 : -1 ≤ d * (c : ℂ).im := by
      nlinarith [sq_nonneg (d * (c : ℂ).im + 1), sq_nonneg (d * (c : ℂ).re)]
    have hy1 : d * (c : ℂ).im ≤ 1 := by
      nlinarith [sq_nonneg (d * (c : ℂ).im - 1), sq_nonneg (d * (c : ℂ).re)]
    refine ⟨⟨(d * (c : ℂ).re, d * (c : ℂ).im, 0), ?_⟩, ?_, ?_⟩
    · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      all_goals
        simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] <;> linarith
    · refine ⟨rfl, ?_, ?_⟩
      · change 1 / 16 ≤ (d * (c : ℂ).re) ^ 2 + (d * (c : ℂ).im) ^ 2
        rw [hnorm]
        exact hlo
      · change (d * (c : ℂ).re) ^ 2 + (d * (c : ℂ).im) ^ 2 ≤ 1 / 4
        rw [hnorm]
        exact hhi
    · change (d * (c : ℂ).re, d * (c : ℂ).im, (0 : ℝ)) =
        ((((FramedLink.band v : I) : ℝ) / 2 + 1 / 8) * (c : ℂ).re,
          (((FramedLink.band v : I) : ℝ) / 2 + 1 / 8) * (c : ℂ).im,
          (((1 / 2 : ℝ)) - 1 / 2) / 8)
      rw [← hd]
      norm_num
  · rintro ⟨q, ⟨hflat, hlo, hhi⟩, rfl⟩
    -- read the horizontal part of the point as a complex number, in polar form
    set z : ℂ := ⟨q.1.1, q.1.2.1⟩
    have hsq : ‖z‖ ^ 2 = q.1.1 ^ 2 + q.1.2.1 ^ 2 := calc
      ‖z‖ ^ 2 = Complex.normSq z := by rw [Complex.normSq_eq_norm_sq]
      _ = q.1.1 * q.1.1 + q.1.2.1 * q.1.2.1 := Complex.normSq_apply z
      _ = q.1.1 ^ 2 + q.1.2.1 ^ 2 := by ring
    have hlo' : 1 / 16 ≤ ‖z‖ ^ 2 := by rw [hsq]; exact hlo
    have hhi' : ‖z‖ ^ 2 ≤ 1 / 4 := by rw [hsq]; exact hhi
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    have hinner : 1 / 4 ≤ ‖z‖ := by nlinarith
    have houter : ‖z‖ ≤ 1 / 2 := by nlinarith
    obtain ⟨v, hv⟩ : ∃ v : I, (v : ℝ) = 4 * ‖z‖ - 1 :=
      ⟨⟨4 * ‖z‖ - 1, ⟨by linarith, by linarith⟩⟩, rfl⟩
    have hrad : ((FramedLink.band v : I) : ℝ) / 2 + 1 / 8 = ‖z‖ := by
      change (1 + 2 * (v : ℝ)) / 4 / 2 + 1 / 8 = ‖z‖
      rw [hv]
      ring
    have hre := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
    have him := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      zero_mul, add_zero, sub_zero] at hre him
    refine ⟨(), Circle.exp (Complex.arg z), v, ?_⟩
    change ((((FramedLink.band v : I) : ℝ) / 2 + 1 / 8) *
          ((Circle.exp (Complex.arg z) : Circle) : ℂ).re,
        (((FramedLink.band v : I) : ℝ) / 2 + 1 / 8) *
          ((Circle.exp (Complex.arg z) : Circle) : ℂ).im,
        (((1 / 2 : ℝ)) - 1 / 2) / 8) = q.1
    rw [hrad, Circle.coe_exp]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact hre
    · exact him
    · simp only [sub_self, zero_div]
      exact hflat.symm

/-- The same round unknot, of radius `3/8` at height `0`, but with its band standing VERTICALLY.
It is a single thickened annulus, `(θ, s, u) ↦ ((3/8 + (u - 1/2)/16) θ, s - 1/2)`. It shares its
core with `flatUnknot`, while its framing annulus is the cylinder `r = 3/8`, `-1/4 ≤ z ≤ 1/4`.
Since this is no blackboard band of the circle diagram, it serves to test the framing clause.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def verticalUnknot :
    FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ :=
    ⟨fun p =>
      ((3 / 8 + ((p.2.2 : ℝ) - 1 / 2) / 16) * (p.1 : ℂ).re,
        (3 / 8 + ((p.2.2 : ℝ) - 1 / 2) / 16) * (p.1 : ℂ).im,
        (p.2.1 : ℝ) - 1 / 2),
      by fun_prop⟩
  injective := by
    -- polar coordinates with positive radius are unique
    have polar : ∀ (p q : ℝ) (c d : Circle), 0 < p → 0 < q →
        p * (c : ℂ).re = q * (d : ℂ).re → p * (c : ℂ).im = q * (d : ℂ).im →
        p = q ∧ c = d := by
      intro p q c d hp hq hre him
      have hc := Circle.normSq_coe c
      have hd := Circle.normSq_coe d
      rw [Complex.normSq_apply] at hc hd
      have hprod : (p - q) * (p + q) = 0 := by
        linear_combination (p * (c : ℂ).re + q * (d : ℂ).re) * hre +
          (p * (c : ℂ).im + q * (d : ℂ).im) * him - p ^ 2 * hc + q ^ 2 * hd
      have hpq : p = q :=
        sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right (add_pos hp hq).ne')
      refine ⟨hpq, Circle.ext (Complex.ext ?_ ?_)⟩
      · exact mul_left_cancel₀ hp.ne' (by rw [hre, hpq])
      · exact mul_left_cancel₀ hp.ne' (by rw [him, hpq])
    have hpos : ∀ a : I, (0 : ℝ) < 3 / 8 + ((a : ℝ) - 1 / 2) / 16 :=
      fun a => by linarith [a.2.1]
    rintro ⟨⟨⟩, c, v, a⟩ ⟨⟨⟩, d, w, b⟩ hsame
    obtain ⟨e₁, hrest⟩ := Prod.mk.inj hsame
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj hrest
    have hheight : (v : ℝ) - 1 / 2 = (w : ℝ) - 1 / 2 := e₃
    obtain ⟨hrad, hcd⟩ := polar _ _ c d (hpos a) (hpos b) e₁ e₂
    have hvw : v = w := Subtype.ext (by linarith)
    have hab : a = b := Subtype.ext (by linarith)
    subst hvw
    subst hab
    subst hcd
    rfl

end RoundUnknotModel
