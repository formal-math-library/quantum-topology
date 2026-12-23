/-
A twist supported in an annulus embedded in the torus: its action on the classes of loops.
-/
import Canon.Lemmas.Topology.TorusLoop
import Canon.Lemmas.Surface.AnnulusTwist

/-!
# Twists along an annulus embedded in the torus

Let `e` be an injective continuous map of the closed annulus `Circle × [0, 1]` into the torus
`Circle × Circle` which covers a neighbourhood of the circle `Circle × {1}` and carries exactly
its core circle `Circle × {1 / 2}` into this circle.  Let `f` be a continuous self-map of the
torus which is the identity outside the image of `e` and which, read through `e`, is the twist
of the annulus by `n` turns.  This file computes the action of `f` on the classes of loops of
the torus: a loop of class `(a, b)` goes to a loop of class `(a + n * δ * ε * b, b)`, where `δ`
is the degree of the core circle of the annulus onto `Circle × {1}` and `ε = ±1` records on
which side of this circle the upper half of the annulus lies.  No smoothness is used.

The proof treats the two coordinates separately.  The second coordinate of `f ∘ γ` is homotopic
to that of `γ`, because the second coordinate of `e` lifts to the real line along the annulus.
For the first coordinate, the twist displaces the first coordinate of `e` by a map of the
annulus to the circle which is trivial on the lower boundary circle and winds `n * δ` times
along the segments joining the two boundary circles; the lift to the real line of the second
coordinate of `e` interpolates this displacement over the torus, as a map of the form
`(z, w) ↦ w ^ (n * δ * ε)` up to homotopy.

## Main results

* `Circle.angle`: the angle in `(0, 2π]` of a point of the circle, continuous away from `1`.
* `Circle.exists_lift_homotopy_of_zero_eq_one`: a homotopy of maps to the circle starting at the
  constant map `1` lifts to the real line.
* `Torus.exists_paste`: a continuous map defined on the image of a compact space under an
  injective continuous map and constant near its frontier extends by the constant.
* `Torus.loopClass_comp_of_twist`: the action of the twist on the classes of loops.
-/

open Set Topology unitInterval
open Surface.AnnulusTwist

noncomputable section

namespace Circle

/-- The angle in `(0, 2π]` of a point of the circle. -/
def angle (w : Circle) : ℝ := Complex.arg ((w * Circle.exp Real.pi : Circle) : ℂ) + Real.pi

/-- The angle of a point of the circle is one of its arguments. -/
theorem exp_angle (w : Circle) : Circle.exp (angle w) = w := by
  rw [angle, Circle.exp_add, Circle.exp_arg, mul_assoc, ← Circle.exp_add, ← two_mul,
    Circle.exp_two_pi, mul_one]

/-- The angle of a point of the circle is at most `2π`. -/
theorem angle_le (w : Circle) : angle w ≤ 2 * Real.pi := by
  have := Complex.arg_le_pi ((w * Circle.exp Real.pi : Circle) : ℂ)
  unfold angle
  linarith

/-- The angle of `exp a` is `a` when `0 < a < 2π`. -/
theorem angle_eq {a : ℝ} {w : Circle} (h : Circle.exp a = w) (h0 : 0 < a)
    (h1 : a < 2 * Real.pi) : angle w = a := by
  subst h
  have h2 : Circle.exp a * Circle.exp Real.pi = Circle.exp (a - Real.pi) := by
    rw [← Circle.exp_add, ← Circle.exp_sub_two_pi]
    congr 1
    ring
  rw [angle, h2, Circle.arg_exp (by linarith) (by linarith)]
  ring

/-- The angle is continuous away from the point `1`. -/
theorem continuousOn_angle : ContinuousOn angle {w : Circle | w ≠ 1} := by
  intro w hw
  have hw' : ((w * Circle.exp Real.pi : Circle) : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    constructor
    · intro h
      have h3 : Circle.exp (Complex.arg ((w * Circle.exp Real.pi : Circle) : ℂ)) =
          Circle.exp Real.pi := by rw [h]
      rw [Circle.exp_arg] at h3
      exact hw (mul_right_cancel (h3.trans (one_mul _).symm))
    · exact Circle.coe_ne_zero _
  have hc : ContinuousAt (fun w : Circle => ((w * Circle.exp Real.pi : Circle) : ℂ)) w := by
    fun_prop
  have hc' : ContinuousAt
      (fun w : Circle => Complex.arg ((w * Circle.exp Real.pi : Circle) : ℂ)) w :=
    ContinuousAt.comp (g := Complex.arg)
      (f := fun w : Circle => ((w * Circle.exp Real.pi : Circle) : ℂ))
      (Complex.continuousAt_arg hw') hc
  exact (hc'.add continuousAt_const).continuousWithinAt

/-- The composite of the exponential with a real function on the circle has degree `0`. -/
theorem degree_exp_comp (φ : C(Circle, ℝ)) :
    degree ⟨fun z => Circle.exp (φ z), by fun_prop⟩ = 0 := by
  refine degree_eq_of_lift (F := fun t => φ (Circle.exp t)) (by fun_prop) (fun t => rfl)
    (t := 0) ?_
  simp

/-- A homotopy into the circle that starts at the constant map `1` lifts to the real line,
starting at `0`. -/
theorem exists_lift_homotopy_of_zero_eq_one {B : Type*} [TopologicalSpace B] (K : C(I × B, Circle))
    (hK : ∀ b, K (0, b) = 1) :
    ∃ L : C(I × B, ℝ), (∀ p, Circle.exp (L p) = K p) ∧ ∀ b, L (0, b) = 0 := by
  have K0 : ∀ b, K (0, b) = Circle.exp ((ContinuousMap.const B (0 : ℝ)) b) := fun b => by
    simp [hK]
  refine ⟨Circle.isCoveringMap_exp.liftHomotopy K _ K0, fun p => ?_, fun b => ?_⟩
  · exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K _ K0) p
  · exact Circle.isCoveringMap_exp.liftHomotopy_zero K _ K0 b

end Circle

namespace Torus

/-- The middle height of the annulus `Circle × [0, 1]`. -/
def half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] theorem coe_half : (half : ℝ) = 1 / 2 := rfl

/-- The point dividing the segment from `a` to `b` of `[0, 1]` in the ratio `s`. -/
def seg (a b : Icc (0 : ℝ) 1) (s : I) : Icc (0 : ℝ) 1 :=
  ⟨(1 - (s : ℝ)) * a + s * b, by
    have := s.2.1; have := s.2.2; have := a.2.1; have := a.2.2; have := b.2.1; have := b.2.2
    constructor <;> nlinarith⟩

@[simp] theorem seg_zero (a b : Icc (0 : ℝ) 1) : seg a b 0 = a := by
  apply Subtype.ext; simp [seg]

@[simp] theorem seg_one (a b : Icc (0 : ℝ) 1) : seg a b 1 = b := by
  apply Subtype.ext; simp [seg]

@[simp] theorem seg_self (a : Icc (0 : ℝ) 1) (s : I) : seg a a s = a := by
  apply Subtype.ext; simp [seg]; ring

/-- The point of the segment from `a` to `b` at time `s` depends continuously on `a`, `b`
and `s`. -/
theorem continuous_seg : Continuous fun q : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × I =>
    seg q.1.1 q.1.2 q.2 := by
  unfold seg
  fun_prop

/-- Continuity of `seg` in families. -/
theorem _root_.Continuous.seg {X : Type*} [TopologicalSpace X] {a b : X → Icc (0 : ℝ) 1}
    {s : X → I} (ha : Continuous a) (hb : Continuous b) (hs : Continuous s) :
    Continuous fun x => seg (a x) (b x) (s x) :=
  continuous_seg.comp ((ha.prodMk hb).prodMk hs)

section Lifts

variable (g : C(Circle × Icc (0 : ℝ) 1, Circle))

/-- The restriction of a map of the annulus to the circle at height `t`. -/
def slice (t : Icc (0 : ℝ) 1) : C(Circle, Circle) := ⟨fun z => g (z, t), by fun_prop⟩

@[simp] theorem slice_apply (t : Icc (0 : ℝ) 1) (z : Circle) : slice g t z = g (z, t) := rfl

/-- The degree of a map of the annulus to the circle is the same at all heights. -/
theorem degree_slice (t t' : Icc (0 : ℝ) 1) :
    Circle.degree (slice g t) = Circle.degree (slice g t') := by
  refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => g (q.2, seg t t' q.1), ?_⟩, ?_, ?_⟩⟩
  · exact g.continuous.comp
      (continuous_snd.prodMk (Continuous.seg continuous_const continuous_const continuous_fst))
  · intro z; simp
  · intro z; simp

/-- A map of the annulus to the circle which is constant on the core circle lifts to the real
line, with the value `0` on the core. -/
theorem exists_lift_of_core (hg : ∀ z, g (z, half) = 1) :
    ∃ Y : C(Circle × Icc (0 : ℝ) 1, ℝ), (∀ p, Circle.exp (Y p) = g p) ∧ ∀ z, Y (z, half) = 0 := by
  let K : C(I × (Circle × Icc (0 : ℝ) 1), Circle) :=
    ⟨fun q => g (q.2.1, seg half q.2.2 q.1), g.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk (Continuous.seg continuous_const
        (continuous_snd.comp continuous_snd) continuous_fst))⟩
  obtain ⟨L, hL, hL0⟩ := Circle.exists_lift_homotopy_of_zero_eq_one K fun b => by simp [K, hg]
  refine ⟨⟨fun p => L (1, p), by fun_prop⟩, fun p => ?_, fun z => ?_⟩
  · change Circle.exp (L (1, p)) = g p
    rw [hL]
    simp [K]
  · change L (1, (z, half)) = 0
    have h := Circle.eq_of_exp_eq (A := I) (F := fun s => L (s, (z, half))) (G := fun _ => 0)
      (by fun_prop) continuous_const (fun s => by rw [hL]; simp [K, hg]) 0 (hL0 _)
    exact congrFun h 1

/-- The displacement of a map `g` of the annulus to the circle under the twist by `n` turns:
a real function `D` with `exp (D p) = g (twist n p) / g p`, which vanishes on the lower third of
the annulus and is `n` times the degree of `g` times `2π` on the upper third. -/
theorem exists_twist_displacement (n : ℤ) :
    ∃ D : C(Circle × Icc (0 : ℝ) 1, ℝ), (∀ p, Circle.exp (D p) = g (twist n p) / g p) ∧
      (∀ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) ≤ 1 / 3 → D p = 0) ∧
      ∀ p : Circle × Icc (0 : ℝ) 1, 2 / 3 ≤ (p.2 : ℝ) →
        D p = n * Circle.degree (slice g half) * (2 * Real.pi) := by
  have hprof := contDiff_profile.continuous
  let K : C(I × (Circle × Icc (0 : ℝ) 1), Circle) :=
    ⟨fun q => g (twist (n * (q.1 : ℝ)) q.2) / g q.2, by
      simp only [twist_apply]
      fun_prop⟩
  obtain ⟨L, hL, hL0⟩ := Circle.exists_lift_homotopy_of_zero_eq_one K fun b => by
    simp [K, twist_zero]
  refine ⟨⟨fun p => L (1, p), by fun_prop⟩, fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · change Circle.exp (L (1, p)) = _
    rw [hL]
    simp [K]
  · change L (1, p) = 0
    have h := Circle.eq_of_exp_eq (A := I) (F := fun s => L (s, p)) (G := fun _ => 0)
      (by fun_prop) continuous_const (fun s => by
        rw [hL]
        simp [K, twist_apply, profile_of_le hp]) 0 (hL0 _)
    exact congrFun h 1
  · change L (1, p) = _
    obtain ⟨G, hG⟩ := Circle.exists_lift (slice g p.2)
    obtain ⟨x₀, hx₀⟩ := Circle.exp_surjective p.1
    have h := Circle.eq_of_exp_eq (A := I) (F := fun s => L (s, p))
      (G := fun s => G (x₀ + n * (s : ℝ) * (2 * Real.pi)) - G x₀)
      (by fun_prop) (by fun_prop) (fun s => by
        rw [hL, Circle.exp_sub, hG, hG, Circle.exp_add, hx₀]
        simp only [K, ContinuousMap.coe_mk, twist_apply, profile_of_ge hp, slice_apply, mul_one]
        congr 4
        rw [mul_comm]) 0 (by simp [hL0])
    have h1 := congrFun h 1
    simp only [Icc.coe_one, mul_one] at h1
    rw [h1, Circle.lift_add_int_mul G.continuous hG, degree_slice g p.2 half]
    ring

end Lifts

/-- Pasting: a continuous real function `a` on a compact space, carried into a Hausdorff space
`T` by an injective continuous map `e`, extends by a function `b` which is continuous on a
closed set `K` containing the complement of the image of `e`, when the two agree on `K`. -/
theorem exists_paste {A T : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace T]
    [T2Space T] (e : C(A, T)) (he : Function.Injective e) (a : C(A, ℝ)) (b : T → ℝ) {K : Set T}
    (hK : IsClosed K) (hb : ContinuousOn b K) (hcov : ∀ x, x ∈ range e ∨ x ∈ K)
    (hab : ∀ p, e p ∈ K → a p = b (e p)) :
    ∃ Ψ : C(T, ℝ), (∀ p, Ψ (e p) = a p) ∧ ∀ x, x ∉ range e → Ψ x = b x := by
  classical
  let Ψ : T → ℝ := fun x => if h : x ∈ range e then a h.choose else b x
  have hΨe : ∀ p, Ψ (e p) = a p := fun p => by
    have h : e p ∈ range e := mem_range_self p
    simp only [Ψ, dif_pos h]
    exact congrArg a (he h.choose_spec)
  have hΨb : ∀ x ∈ K, Ψ x = b x := fun x hx => by
    by_cases h : x ∈ range e
    · obtain ⟨p, rfl⟩ := h
      rw [hΨe, hab p hx]
    · simp only [Ψ, dif_neg h]
  have hemb : IsClosedEmbedding e := e.continuous.isClosedEmbedding he
  have h1 : ContinuousOn Ψ (range e) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let φ := hemb.isEmbedding.toHomeomorph
    have h : (range e).domRestrict Ψ = a ∘ φ.symm := by
      funext x
      have hx : (φ (φ.symm x) : T) = e (φ.symm x) := rfl
      rw [φ.apply_symm_apply] at hx
      change Ψ (x : T) = a (φ.symm x)
      rw [hx, hΨe]
    rw [h]
    exact a.continuous.comp φ.symm.continuous
  have h3 : ContinuousOn Ψ (range e ∪ K) :=
    h1.union_of_isClosed (hb.congr hΨb) hemb.isClosed_range hK
  have h4 : range e ∪ K = univ := eq_univ_of_forall hcov
  rw [h4, continuousOn_univ] at h3
  exact ⟨⟨Ψ, h3⟩, hΨe, fun x hx => by simp only [ContinuousMap.coe_mk, Ψ, dif_neg hx]⟩

section Main

variable {e : C(Circle × Icc (0 : ℝ) 1, Circle × Circle)} {f : C(Circle × Circle, Circle × Circle)}
  {n : ℤ}

/-- The complement of the image of the open middle third of the annulus meets the image of the
annulus only in the images of the lower and upper thirds. -/
theorem le_or_le_of_mem_compl {p : Circle × Icc (0 : ℝ) 1}
    (hp : e p ∈ (e '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3})ᶜ) :
    (p.2 : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (p.2 : ℝ) := by
  by_contra h
  push Not at h
  exact hp ⟨p, h, rfl⟩

/-- A twist along an annulus embedded in the torus around the circle `Circle × {1}` changes the
second coordinate by the exponential of a real function. -/
theorem exists_snd_twist (he : Function.Injective e)
    (hopen : IsOpen (e '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}))
    (hcore : ∀ p, (e p).2 = 1 ↔ p.2 = half)
    (hf : ∀ p, f (e p) = e (twist n p)) (hf' : ∀ x, x ∉ range e → f x = x) :
    ∃ Ψ : C(Circle × Circle, ℝ), ∀ x, (f x).2 = x.2 * Circle.exp (Ψ x) := by
  let g : C(Circle × Icc (0 : ℝ) 1, Circle) := ⟨fun p => (e p).2, by fun_prop⟩
  obtain ⟨D, hD, hD0, hD1⟩ := exists_twist_displacement g n
  have hdeg : Circle.degree (slice g half) = 0 := by
    have h : slice g half = ContinuousMap.const Circle 1 := by
      ext z : 1
      exact (hcore (z, half)).2 rfl
    rw [h, Circle.degree_const]
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_paste e he D (fun _ => 0) hopen.isClosed_compl
    continuousOn_const (fun x => by
      by_cases hx : x ∈ e '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}
      · exact Or.inl (image_subset_range _ _ hx)
      · exact Or.inr hx) (fun p hp => by
      rcases le_or_le_of_mem_compl hp with h | h
      · exact hD0 p h
      · rw [hD1 p h, hdeg]
        simp)
  refine ⟨Ψ, fun x => ?_⟩
  by_cases hx : x ∈ range e
  · obtain ⟨p, rfl⟩ := hx
    rw [hf, hΨ, hD]
    change g (twist n p) = g p * (g (twist n p) / g p)
    rw [mul_div_cancel]
  · rw [hf' x hx, hΨ' x hx]
    simp

variable {Y : C(Circle × Icc (0 : ℝ) 1, ℝ)} {ε : ℤ}

/-- The lift of the second coordinate, normalised on the core, never takes the values `±2π`. -/
theorem mul_lift_ne (hcore : ∀ p, (e p).2 = 1 ↔ p.2 = half)
    (hY : ∀ p, Circle.exp (Y p) = (e p).2) (hY0 : ∀ z, Y (z, half) = 0)
    (hε : ε = 1 ∨ ε = -1) (c : ℝ) (hc : c = 2 * Real.pi ∨ c = -(2 * Real.pi))
    (p : Circle × Icc (0 : ℝ) 1) : (ε : ℝ) * Y p ≠ c := by
  intro h
  have h1 : Circle.exp ((ε : ℝ) * Y p) = 1 := by
    rw [h]
    rcases hc with rfl | rfl
    · exact Circle.exp_two_pi
    · rw [Circle.exp_neg, Circle.exp_two_pi, inv_one]
  rw [Circle.exp_intCast_mul, hY] at h1
  have h2 : (e p).2 = 1 := by
    rcases hε with rfl | rfl
    · simpa using h1
    · simpa using h1
  have h3 : p = (p.1, half) := Prod.ext rfl ((hcore p).1 h2)
  rw [h3, hY0, mul_zero] at h
  rcases hc with rfl | rfl
  · exact Real.two_pi_pos.ne h
  · have := Real.two_pi_pos
    linarith

/-- The lift of the second coordinate, normalised on the core, stays between `-2π` and `2π`. -/
theorem abs_mul_lift_lt (hcore : ∀ p, (e p).2 = 1 ↔ p.2 = half)
    (hY : ∀ p, Circle.exp (Y p) = (e p).2) (hY0 : ∀ z, Y (z, half) = 0)
    (hε : ε = 1 ∨ ε = -1) (p : Circle × Icc (0 : ℝ) 1) : |(ε : ℝ) * Y p| < 2 * Real.pi := by
  by_contra hlt
  rw [not_lt, le_abs] at hlt
  have hφ : Continuous fun s : I => (ε : ℝ) * Y (p.1, seg half p.2 s) :=
    continuous_const.mul (Y.continuous.comp (continuous_const.prodMk
      (Continuous.seg continuous_const continuous_const continuous_id)))
  have h0 : (ε : ℝ) * Y (p.1, seg half p.2 0) = 0 := by rw [seg_zero, hY0, mul_zero]
  have h1 : (ε : ℝ) * Y (p.1, seg half p.2 1) = (ε : ℝ) * Y p := by rw [seg_one]
  rcases hlt with h | h
  · have hmem : 2 * Real.pi ∈ Icc ((fun s : I => (ε : ℝ) * Y (p.1, seg half p.2 s)) 0)
        ((fun s : I => (ε : ℝ) * Y (p.1, seg half p.2 s)) 1) := by
      simp only [h0, h1]
      exact ⟨Real.two_pi_pos.le, h⟩
    obtain ⟨s, hs⟩ := intermediate_value_univ (0 : I) 1 hφ hmem
    exact mul_lift_ne hcore hY hY0 hε _ (Or.inl rfl) _ hs
  · have hmem : -(2 * Real.pi) ∈ Icc ((fun s : I => (ε : ℝ) * Y (p.1, seg half p.2 s)) 1)
        ((fun s : I => (ε : ℝ) * Y (p.1, seg half p.2 s)) 0) := by
      simp only [h0, h1]
      exact ⟨by linarith, by linarith [Real.two_pi_pos]⟩
    obtain ⟨s, hs⟩ := intermediate_value_univ (1 : I) 0 hφ hmem
    exact mul_lift_ne hcore hY hY0 hε _ (Or.inr rfl) _ hs

/-- A twist by `n` turns along an annulus embedded in the torus around the circle
`Circle × {1}` changes the first coordinate by the exponential of a real function and by a power
of the second coordinate: the power `ε * (n * δ)`, where `δ` is the degree of the core circle of
the annulus and `ε` is the sign of the side of the circle `Circle × {1}` on which the upper half
of the annulus lies. -/
theorem exists_fst_twist (he : Function.Injective e)
    (hopen : IsOpen (e '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}))
    (hcore : ∀ p, (e p).2 = 1 ↔ p.2 = half) (hsurj : ∀ x : Circle × Circle, x.2 = 1 → x ∈ range e)
    (hf : ∀ p, f (e p) = e (twist n p)) (hf' : ∀ x, x ∉ range e → f x = x)
    (hY : ∀ p, Circle.exp (Y p) = (e p).2) (hY0 : ∀ z, Y (z, half) = 0)
    (hε : ε = 1 ∨ ε = -1)
    (hpos : ∀ p : Circle × Icc (0 : ℝ) 1, 1 / 2 < (p.2 : ℝ) → 0 < (ε : ℝ) * Y p)
    (hneg : ∀ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) < 1 / 2 → (ε : ℝ) * Y p < 0) :
    ∃ Ψ : C(Circle × Circle, ℝ), ∀ x, (f x).1 = x.1 * Circle.exp (Ψ x) *
      (x.2 ^ ε) ^ (n * Circle.degree (slice ⟨fun p => (e p).1, by fun_prop⟩ half)) := by
  let g : C(Circle × Icc (0 : ℝ) 1, Circle) := ⟨fun p => (e p).1, by fun_prop⟩
  obtain ⟨D, hD, hD0, hD1⟩ := exists_twist_displacement g n
  set m : ℤ := n * Circle.degree (slice g half) with hm
  have hK : ∀ x : Circle × Circle,
      x ∈ (e '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3})ᶜ → x.2 ^ ε ≠ 1 := by
    intro x hx h1
    have h2 : x.2 = 1 := by
      rcases hε with rfl | rfl
      · simpa using h1
      · simpa using h1
    obtain ⟨p, rfl⟩ := hsurj x h2
    have h3 : (p.2 : ℝ) = 1 / 2 := by rw [(hcore p).1 h2]; rfl
    exact hx ⟨p, by constructor <;> rw [h3] <;> norm_num, rfl⟩
  have hexp : ∀ p, Circle.exp ((ε : ℝ) * Y p) = (e p).2 ^ ε := fun p => by
    rw [Circle.exp_intCast_mul, hY]
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_paste e he
    (⟨fun p => D p - (m : ℝ) * ((ε : ℝ) * Y p), by fun_prop⟩ : C(Circle × Icc (0 : ℝ) 1, ℝ))
    (fun x => -(m : ℝ) * Circle.angle (x.2 ^ ε) + (m : ℝ) * (2 * Real.pi)) hopen.isClosed_compl
    (by
      refine ContinuousOn.add (continuousOn_const.mul ?_) continuousOn_const
      exact Circle.continuousOn_angle.comp (by fun_prop : Continuous fun x : Circle × Circle =>
        x.2 ^ ε).continuousOn hK)
    (fun x => by
      by_cases hx : x ∈ e '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}
      · exact Or.inl (image_subset_range _ _ hx)
      · exact Or.inr hx) (fun p hp => by
      have habs := abs_lt.1 (abs_mul_lift_lt hcore hY hY0 hε p)
      change D p - (m : ℝ) * ((ε : ℝ) * Y p) = _
      rcases le_or_le_of_mem_compl hp with h | h
      · have hu := hneg p (by linarith)
        have ha : Circle.angle ((e p).2 ^ ε) = (ε : ℝ) * Y p + 2 * Real.pi :=
          Circle.angle_eq (by rw [Circle.exp_add, hexp, Circle.exp_two_pi, mul_one])
            (by linarith) (by linarith)
        rw [hD0 p h, ha]
        ring
      · have hu := hpos p (by linarith)
        have ha : Circle.angle ((e p).2 ^ ε) = (ε : ℝ) * Y p :=
          Circle.angle_eq (hexp p) hu habs.2
        rw [hD1 p h, ha, hm]
        push_cast
        ring)
  refine ⟨Ψ, fun x => ?_⟩
  by_cases hx : x ∈ range e
  · obtain ⟨p, rfl⟩ := hx
    rw [hf, hΨ]
    change g (twist n p) = g p * Circle.exp (D p - (m : ℝ) * ((ε : ℝ) * Y p)) * ((e p).2 ^ ε) ^ m
    rw [Circle.exp_sub, hD, Circle.exp_intCast_mul, hexp]
    rw [mul_assoc, div_mul_cancel, mul_div_cancel]
  · rw [hf' x hx, hΨ' x hx, Circle.exp_add, neg_mul, Circle.exp_neg, Circle.exp_intCast_mul,
      Circle.exp_angle, Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow, mul_one, mul_assoc,
      inv_mul_cancel, mul_one]

/-- **Picard–Lefschetz formula on the torus.**  Let `e` be an injective continuous map of the
annulus `Circle × [0, 1]` into the torus which is open on the open middle third of the annulus,
carries the core circle onto the circle `Circle × {1}` with degree `δ`, and whose upper half
lies on the side `ε` of this circle.  A continuous self-map `f` of the torus which is the twist
by `n` turns in this annulus and the identity outside acts on the classes of loops by
`(a, b) ↦ (a + n * δ * ε * b, b)`. -/
theorem loopClass_comp_of_twist (he : Function.Injective e)
    (hopen : IsOpen (e '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}))
    (hcore : ∀ p, (e p).2 = 1 ↔ p.2 = half) (hsurj : ∀ x : Circle × Circle, x.2 = 1 → x ∈ range e)
    (hf : ∀ p, f (e p) = e (twist n p)) (hf' : ∀ x, x ∉ range e → f x = x)
    (hY : ∀ p, Circle.exp (Y p) = (e p).2) (hY0 : ∀ z, Y (z, half) = 0)
    (hε : ε = 1 ∨ ε = -1)
    (hpos : ∀ p : Circle × Icc (0 : ℝ) 1, 1 / 2 < (p.2 : ℝ) → 0 < (ε : ℝ) * Y p)
    (hneg : ∀ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) < 1 / 2 → (ε : ℝ) * Y p < 0)
    (γ : C(Circle, Circle × Circle)) :
    loopClass (f.comp γ) = ![loopClass γ 0 +
      n * Circle.degree (slice ⟨fun p => (e p).1, by fun_prop⟩ half) * ε * loopClass γ 1,
      loopClass γ 1] := by
  obtain ⟨Ψ₁, hΨ₁⟩ := exists_fst_twist he hopen hcore hsurj hf hf' hY hY0 hε hpos hneg
  obtain ⟨Ψ₂, hΨ₂⟩ := exists_snd_twist he hopen hcore hf hf'
  set m : ℤ := n * Circle.degree (slice ⟨fun p => (e p).1, by fun_prop⟩ half) with hm
  let a : C(Circle, Circle) := ContinuousMap.fst.comp γ
  let c : C(Circle, Circle) := ContinuousMap.snd.comp γ
  let E₁ : C(Circle, Circle) := ⟨fun z => Circle.exp (Ψ₁ (γ z)), by fun_prop⟩
  let E₂ : C(Circle, Circle) := ⟨fun z => Circle.exp (Ψ₂ (γ z)), by fun_prop⟩
  have hE₁ : Circle.degree E₁ = 0 := Circle.degree_exp_comp (Ψ₁.comp γ)
  have hE₂ : Circle.degree E₂ = 0 := Circle.degree_exp_comp (Ψ₂.comp γ)
  let R : C(Circle, Circle) := ⟨fun z => E₁ z ^ (1 : ℤ) * c z ^ (ε * m), by fun_prop⟩
  have hR : Circle.degree R = ε * m * Circle.degree c :=
    (Circle.degree_zpow_mul_zpow E₁ c 1 (ε * m)).trans (by rw [hE₁]; ring)
  have h1 : ContinuousMap.fst.comp (f.comp γ) =
      ⟨fun z => a z ^ (1 : ℤ) * R z ^ (1 : ℤ), by fun_prop⟩ := by
    ext z : 1
    change (f (γ z)).1 = (γ z).1 ^ (1 : ℤ) *
      (Circle.exp (Ψ₁ (γ z)) ^ (1 : ℤ) * (γ z).2 ^ (ε * m)) ^ (1 : ℤ)
    rw [hΨ₁, zpow_one, zpow_one, zpow_one, ← zpow_mul, mul_assoc]
  have h2 : ContinuousMap.snd.comp (f.comp γ) =
      ⟨fun z => c z ^ (1 : ℤ) * E₂ z ^ (1 : ℤ), by fun_prop⟩ := by
    ext z : 1
    change (f (γ z)).2 = (γ z).2 ^ (1 : ℤ) * Circle.exp (Ψ₂ (γ z)) ^ (1 : ℤ)
    rw [hΨ₂, zpow_one, zpow_one]
  have hd1 : Circle.degree (ContinuousMap.fst.comp (f.comp γ)) =
      Circle.degree a + m * ε * Circle.degree c := by
    rw [h1]
    exact (Circle.degree_zpow_mul_zpow a R 1 1).trans (by rw [hR]; ring)
  have hd2 : Circle.degree (ContinuousMap.snd.comp (f.comp γ)) = Circle.degree c := by
    rw [h2]
    exact (Circle.degree_zpow_mul_zpow c E₂ 1 1).trans (by rw [hE₂]; ring)
  unfold loopClass
  rw [hd1, hd2]
  rfl

end Main

end Torus
