/-
The model of a once punctured torus around two curves crossing once.
-/
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.DiscShrink
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Surface.TypeUnion
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# The once punctured torus around the two axes

The function `(z, w) ↦ (1 - re z) (1 - re w)` of the torus vanishes exactly on the two axes
`Circle × {1}` and `{1} × Circle`.  Its part `≤ 1` is the torus without an open disc around
`(-1, -1)`, a surface of genus one with one boundary circle, where it equals `1`.

* `TopologicalFour.Skyscraper.puncturedTorus`, `TopologicalFour.Skyscraper.axesFunction`.
* `TopologicalFour.Skyscraper.exists_puncturedTorus_disc`: the complementary disc.
* `TopologicalFour.Skyscraper.isOfType_puncturedTorus`: the type.
* `TopologicalFour.Skyscraper.exists_puncturedTorus_bound`: the boundary circle.
-/

open Metric Set Function Surface
open scoped Real

noncomputable section

namespace TopologicalFour.Skyscraper

/-- The function of the torus which vanishes on the two axes. -/
def axesFunction (p : Circle × Circle) : ℝ := (1 - (p.1 : ℂ).re) * (1 - (p.2 : ℂ).re)

/-- The torus without an open disc opposite to the crossing of the axes. -/
def puncturedTorus : Set (Circle × Circle) := {p | axesFunction p ≤ 1}

@[fun_prop]
theorem continuous_axesFunction : Continuous axesFunction := by
  unfold axesFunction
  fun_prop

theorem axesFunction_nonneg (p : Circle × Circle) : 0 ≤ axesFunction p :=
  mul_nonneg (sub_nonneg.2 (circle_re_mem p.1).2) (sub_nonneg.2 (circle_re_mem p.2).2)

theorem axesFunction_mk_one_right (z : Circle) : axesFunction (z, 1) = 0 := by
  simp [axesFunction]

theorem axesFunction_mk_one_left (z : Circle) : axesFunction (1, z) = 0 := by
  simp [axesFunction]

theorem isClosed_puncturedTorus : IsClosed puncturedTorus :=
  isClosed_le continuous_axesFunction continuous_const

/-- The covering centred opposite to the crossing. -/
def oppositeCover (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (Circle.exp (π + v 0), Circle.exp (π + v 1))

/-- The open square on which the covering is injective. -/
def oppositeSquare : Set (EuclideanSpace ℝ (Fin 2)) := {v | ∀ i, |v i| < π}

theorem isOpen_oppositeSquare : IsOpen oppositeSquare := by
  have : oppositeSquare = ⋂ i, {v : EuclideanSpace ℝ (Fin 2) | |v i| < π} := by
    ext v; simp [oppositeSquare]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem axesFunction_oppositeCover (v : EuclideanSpace ℝ (Fin 2)) :
    axesFunction (oppositeCover v) =
      (Real.cos ((v 0 + v 1) / 2) + Real.cos ((v 0 - v 1) / 2)) ^ 2 := by
  simp only [axesFunction, oppositeCover, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Real.cos_add, Real.cos_pi, Real.sin_pi]
  have h : ∀ x : ℝ, Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := fun x => by
    rw [← Real.cos_two_mul]; ring_nf
  rw [h (v 0), h (v 1), show (v 0 + v 1) / 2 = v 0 / 2 + v 1 / 2 by ring,
    show (v 0 - v 1) / 2 = v 0 / 2 - v 1 / 2 by ring, Real.cos_add, Real.cos_sub]
  ring

theorem cos_nonneg_of_mem_oppositeSquare {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ oppositeSquare) :
    0 ≤ Real.cos ((v 0 + v 1) / 2) + Real.cos ((v 0 - v 1) / 2) := by
  rw [Real.cos_add_cos, show ((v 0 + v 1) / 2 + (v 0 - v 1) / 2) / 2 = v 0 / 2 by ring,
    show ((v 0 + v 1) / 2 - (v 0 - v 1) / 2) / 2 = v 1 / 2 by ring]
  have h : ∀ i, 0 ≤ Real.cos (v i / 2) := fun i => Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [abs_lt.1 (hv i)], by linarith [abs_lt.1 (hv i)]⟩
  have := h 0
  have := h 1
  positivity

/-- The covering is a chart of the torus over the open square. -/
def oppositeChart (p : Circle × Circle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Complex.arg (-(p.1 : ℂ)), Complex.arg (-(p.2 : ℂ))]

theorem oppositeChart_oppositeCover {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ oppositeSquare) :
    oppositeChart (oppositeCover v) = v := by
  have h : ∀ x : ℝ, |x| < π → Complex.arg (-(Circle.exp (π + x) : ℂ)) = x := fun x hx => by
    have : -(Circle.exp (π + x) : ℂ) = Circle.exp x := by
      simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    rw [this, Circle.arg_exp (abs_lt.1 hx).1 (abs_lt.1 hx).2.le]
  ext i
  fin_cases i
  · simpa [oppositeChart, oppositeCover] using h _ (hv 0)
  · simpa [oppositeChart, oppositeCover] using h _ (hv 1)

theorem oppositeCover_oppositeChart (p : Circle × Circle) :
    oppositeCover (oppositeChart p) = p := by
  have h : ∀ z : Circle, Circle.exp (π + Complex.arg (-(z : ℂ))) = z := fun z => by
    apply Subtype.ext
    have := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at this
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, this,
      Complex.exp_pi_mul_I]
    ring
  ext <;> simp [oppositeChart, oppositeCover, h]

theorem continuous_oppositeCover : Continuous oppositeCover := by
  unfold oppositeCover
  fun_prop

theorem isOpenMap_oppositeCover : IsOpenMap oppositeCover := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    ((PiLp.homeomorph 2 _).trans (Homeomorph.piFinTwo fun _ => ℝ)).trans
      ((Homeomorph.addLeft π).prodCongr (Homeomorph.addLeft π))
  have h : oppositeCover = Prod.map Circle.exp Circle.exp ∘ e := by
    ext v <;> rfl
  rw [h]
  have := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  exact (this.prodMap this).comp e.isOpenMap

/-- The disc left out by the punctured torus, in the coordinates of the covering. -/
def oppositeDisc : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | |v 0 + v 1| ≤ π ∧ |v 0 - v 1| ≤ π ∧
    1 ≤ Real.cos ((v 0 + v 1) / 2) + Real.cos ((v 0 - v 1) / 2)}

theorem oppositeDisc_subset : oppositeDisc ⊆ oppositeSquare := by
  rintro v ⟨h₀, h₁, h⟩ i
  have h₀' := abs_le.1 h₀
  have h₁' := abs_le.1 h₁
  have hsum : Real.cos ((v 0 + v 1) / 2) + Real.cos ((v 0 - v 1) / 2) =
      2 * Real.cos (v 0 / 2) * Real.cos (v 1 / 2) := by
    rw [Real.cos_add_cos]; ring_nf
  refine abs_lt.2 ⟨?_, ?_⟩ <;> by_contra! hlt
  all_goals fin_cases i <;> simp at hlt
  all_goals
    first
    | (have : v 0 = -π := by linarith
       rw [hsum, this, neg_div, Real.cos_neg, Real.cos_pi_div_two] at h; linarith)
    | (have : v 0 = π := by linarith
       rw [hsum, this, Real.cos_pi_div_two] at h; linarith)
    | (have : v 1 = -π := by linarith
       rw [hsum, this, neg_div, Real.cos_neg, Real.cos_pi_div_two] at h; linarith)
    | (have : v 1 = π := by linarith
       rw [hsum, this, Real.cos_pi_div_two] at h; linarith)

theorem mem_oppositeDisc_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ oppositeDisc ↔ v ∈ oppositeSquare ∧ 1 ≤ axesFunction (oppositeCover v) := by
  constructor
  · intro h
    refine ⟨oppositeDisc_subset h, ?_⟩
    rw [axesFunction_oppositeCover]
    nlinarith [h.2.2]
  · rintro ⟨hv, h⟩
    rw [axesFunction_oppositeCover] at h
    have hn := cos_nonneg_of_mem_oppositeSquare hv
    have h1 : 1 ≤ Real.cos ((v 0 + v 1) / 2) + Real.cos ((v 0 - v 1) / 2) := by nlinarith
    have h0 := abs_lt.1 (hv 0)
    have h2 := abs_lt.1 (hv 1)
    refine ⟨?_, ?_, h1⟩
    · by_contra! hlt
      rcases lt_abs.1 hlt with h' | h'
      · linarith [Real.cos_le_one ((v 0 - v 1) / 2), Real.cos_neg_of_pi_div_two_lt_of_lt
          (x := (v 0 + v 1) / 2) (by linarith) (by linarith)]
      · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -((v 0 + v 1) / 2)) (by linarith)
          (by linarith)
        rw [Real.cos_neg] at this
        linarith [Real.cos_le_one ((v 0 - v 1) / 2)]
    · by_contra! hlt
      rcases lt_abs.1 hlt with h' | h'
      · linarith [Real.cos_le_one ((v 0 + v 1) / 2), Real.cos_neg_of_pi_div_two_lt_of_lt
          (x := (v 0 - v 1) / 2) (by linarith) (by linarith)]
      · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -((v 0 - v 1) / 2)) (by linarith)
          (by linarith)
        rw [Real.cos_neg] at this
        linarith [Real.cos_le_one ((v 0 + v 1) / 2)]

theorem convex_oppositeDisc : Convex ℝ oppositeDisc := by
  rintro v ⟨hv₀, hv₁, hv⟩ w ⟨hw₀, hw₁, hw⟩ a b ha hb hab
  rw [abs_le] at hv₀ hv₁ hw₀ hw₁
  have hc := strictConcaveOn_cos_Icc.concaveOn
  have e₀ := hc.2 (x := (v 0 + v 1) / 2) ⟨by linarith, by linarith⟩
    (y := (w 0 + w 1) / 2) ⟨by linarith, by linarith⟩ ha hb hab
  have e₁ := hc.2 (x := (v 0 - v 1) / 2) ⟨by linarith, by linarith⟩
    (y := (w 0 - w 1) / 2) ⟨by linarith, by linarith⟩ ha hb hab
  simp only [smul_eq_mul] at e₀ e₁
  have hB : b = 1 - a := by linarith
  simp only [oppositeDisc, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  rotate_left 4
  · rw [show (a * v 0 + b * w 0 + (a * v 1 + b * w 1)) / 2 =
        a * ((v 0 + v 1) / 2) + b * ((w 0 + w 1) / 2) by ring,
      show (a * v 0 + b * w 0 - (a * v 1 + b * w 1)) / 2 =
        a * ((v 0 - v 1) / 2) + b * ((w 0 - w 1) / 2) by ring]
    nlinarith
  all_goals (subst hB; nlinarith)

theorem one_lt_axesFunction_of_mem_interior {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ interior oppositeDisc) : 1 < axesFunction (oppositeCover v) := by
  have hvs := oppositeDisc_subset (interior_subset hv)
  have hv1 := (mem_oppositeDisc_iff.1 (interior_subset hv)).2
  refine hv1.lt_of_ne fun heq => ?_
  -- pushed away from the centre, the value drops
  have h0 : v ≠ 0 := by
    rintro rfl
    rw [axesFunction_oppositeCover] at heq
    norm_num at heq
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v hv
  have hsmall : δ / 2 / ‖v‖ * ‖v‖ = δ / 2 := div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)
  set t := 1 + δ / 2 / ‖v‖ with ht
  have ht1 : 1 < t := lt_add_of_pos_right _ (by positivity)
  have hw : t • v ∈ interior oppositeDisc := hball (by
    rw [mem_ball, dist_eq_norm, show t • v - v = (δ / 2 / ‖v‖) • v by rw [ht]; module,
      norm_smul, Real.norm_of_nonneg (by positivity), hsmall]
    linarith)
  obtain ⟨h₀, h₁, hsum⟩ := interior_subset hw
  have hlt : ∀ x : ℝ, |t * x| ≤ π → Real.cos (t * x / 2) ≤ Real.cos (x / 2) ∧
      (x ≠ 0 → Real.cos (t * x / 2) < Real.cos (x / 2)) := fun x hx => by
    rw [← Real.cos_abs (t * x / 2), ← Real.cos_abs (x / 2), abs_div, abs_div, abs_mul,
      abs_two, abs_of_pos (by linarith : (0 : ℝ) < t)] at *
    constructor
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]) (by nlinarith [abs_nonneg x])
    · intro hx0
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]) (by nlinarith [abs_pos.2 hx0])
  simp only [PiLp.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub] at h₀ h₁ hsum
  obtain ⟨l₀, s₀⟩ := hlt _ h₀
  obtain ⟨l₁, s₁⟩ := hlt _ h₁
  rw [axesFunction_oppositeCover] at heq
  have hS : Real.cos ((v 0 + v 1) / 2) + Real.cos ((v 0 - v 1) / 2) = 1 := by
    nlinarith [cos_nonneg_of_mem_oppositeSquare hvs]
  rw [mul_div_assoc, mul_div_assoc] at *
  rcases eq_or_ne (v 0 + v 1) 0 with hA | hA
  · rcases eq_or_ne (v 0 - v 1) 0 with hB | hB
    · exact h0 (by ext i; fin_cases i <;> simp <;> linarith)
    · linarith [s₁ hB]
  · linarith [s₀ hA]

theorem mem_interior_oppositeDisc_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ interior oppositeDisc ↔ v ∈ oppositeSquare ∧ 1 < axesFunction (oppositeCover v) := by
  refine ⟨fun hv => ⟨oppositeDisc_subset (interior_subset hv),
    one_lt_axesFunction_of_mem_interior hv⟩, fun hv => ?_⟩
  refine interior_maximal (fun w hw => mem_oppositeDisc_iff.2 ⟨hw.1, hw.2.le⟩)
    (isOpen_oppositeSquare.inter (isOpen_lt continuous_const
      (continuous_axesFunction.comp continuous_oppositeCover))) hv

/-- The open disc opposite to the crossing: an open embedding of the plane whose open unit disc is
the part `> 1`, closed unit disc the part `≥ 1`, and unit circle the level `1`. -/
theorem exists_puncturedTorus_disc :
    ∃ D : EuclideanSpace ℝ (Fin 2) → Circle × Circle, Topology.IsOpenEmbedding D ∧
      D '' ball 0 1 = {p | 1 < axesFunction p} ∧ D '' closedBall 0 1 = {p | 1 ≤ axesFunction p} ∧
      D '' sphere 0 1 = {p | axesFunction p = 1} := by
  have hne : (interior oppositeDisc).Nonempty := by
    refine ⟨0, mem_interior_oppositeDisc_iff.2 ⟨fun i => by simpa using Real.pi_pos, ?_⟩⟩
    rw [axesFunction_oppositeCover]
    norm_num
  have hb : Bornology.IsBounded oppositeDisc := by
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := 2 * π)).subset fun v hv => ?_
    have h0 := abs_lt.1 (oppositeDisc_subset hv 0)
    have h1 := abs_lt.1 (oppositeDisc_subset hv 1)
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity),
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [Real.pi_pos]
  obtain ⟨h, hi, hcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex_oppositeDisc hne hb
  have hclosed : IsClosed oppositeDisc := by
    unfold oppositeDisc
    exact (isClosed_le (f := fun v : EuclideanSpace ℝ (Fin 2) => |v 0 + v 1|) (by fun_prop)
      continuous_const).inter ((isClosed_le (f := fun v : EuclideanSpace ℝ (Fin 2) =>
        |v 0 - v 1|) (by fun_prop) continuous_const).inter (isClosed_le continuous_const
        (g := fun v : EuclideanSpace ℝ (Fin 2) =>
          Real.cos ((v 0 + v 1) / 2) + Real.cos ((v 0 - v 1) / 2)) (by fun_prop)))
  rw [hclosed.closure_eq] at hcl
  have hi' : h.symm '' ball 0 1 = interior oppositeDisc := by
    rw [← hi, ← image_comp]; simp
  have hcl' : h.symm '' closedBall 0 1 = oppositeDisc := by
    rw [← hcl, ← image_comp]; simp
  obtain ⟨D', hD', hDr, -, hDb, hDc, -⟩ := exists_isOpenEmbedding_range_subset
    h.symm.isOpenEmbedding isOpen_oppositeSquare (hcl' ▸ oppositeDisc_subset)
  have hinj : Injective (oppositeCover ∘ D') := fun x y e => hD'.injective (by
    rw [← oppositeChart_oppositeCover (hDr (mem_range_self x)),
      ← oppositeChart_oppositeCover (hDr (mem_range_self y))]
    exact congrArg oppositeChart e)
  have hlift : ∀ {p : Circle × Circle}, 1 ≤ axesFunction p → oppositeChart p ∈ oppositeSquare :=
    fun {p} hp i => by
      obtain ⟨h1, h2⟩ : (p.1 : ℂ).re ≠ 1 ∧ (p.2 : ℂ).re ≠ 1 := by
        constructor <;> intro e <;>
          (simp only [axesFunction, e, sub_self, zero_mul, mul_zero] at hp; linarith)
      fin_cases i <;> simp [oppositeChart, abs_lt, Complex.neg_pi_lt_arg] <;>
        refine (Complex.arg_le_pi _).lt_of_ne fun e => ?_ <;>
        rw [Complex.arg_eq_pi_iff] at e
      · exact h1 (by
          have := Circle.norm_coe p.1
          rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one] at this
          simp at e
          nlinarith)
      · exact h2 (by
          have := Circle.norm_coe p.2
          rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one] at this
          simp at e
          nlinarith)
  have himgc : (oppositeCover ∘ D') '' closedBall 0 1 = {p | 1 ≤ axesFunction p} := by
    rw [image_comp, hDc, hcl']
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (mem_oppositeDisc_iff.1 hv).2
    · intro hp
      exact ⟨_, mem_oppositeDisc_iff.2 ⟨hlift hp, by rw [oppositeCover_oppositeChart]; exact hp⟩,
        oppositeCover_oppositeChart p⟩
  have himgb : (oppositeCover ∘ D') '' ball 0 1 = {p | 1 < axesFunction p} := by
    rw [image_comp, hDb, hi']
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (mem_interior_oppositeDisc_iff.1 hv).2
    · intro (hp : 1 < axesFunction p)
      exact ⟨_, mem_interior_oppositeDisc_iff.2
        ⟨hlift hp.le, by rw [oppositeCover_oppositeChart]; exact hp⟩,
        oppositeCover_oppositeChart p⟩
  refine ⟨oppositeCover ∘ D', .of_continuous_injective_isOpenMap
    (continuous_oppositeCover.comp hD'.continuous) hinj
    (isOpenMap_oppositeCover.comp hD'.isOpenMap), himgb, himgc, ?_⟩
  rw [← closedBall_sdiff_ball, image_sdiff hinj, himgc, himgb]
  ext p
  simp [le_antisymm_iff, and_comm]

/-- The punctured torus is a surface of genus one with one boundary circle. -/
theorem isOfType_puncturedTorus : IsOfType puncturedTorus 1 1 0 := by
  obtain ⟨D, hD, hDb, -, -⟩ := exists_puncturedTorus_disc
  let e := torusHomeomorphStandard
  refine ⟨fun _ => e ∘ D, ∅, fun _ => e.isOpenEmbedding.comp hD,
    fun i j h => absurd (Subsingleton.elim i j) h, fun _ => by simp, rfl, ⟨?_⟩⟩
  refine (e.image puncturedTorus).trans (Homeomorph.setCongr ?_)
  rw [Finset.coe_empty, union_empty, iUnion_const, image_comp, hDb, ← image_compl_eq e.bijective]
  congr 1
  ext p
  simp [puncturedTorus]

/-- The boundary circle of the punctured torus, at whose points it is not planar. -/
theorem exists_puncturedTorus_bound :
    ∃ γ : Circle → Circle × Circle, Continuous γ ∧ Injective γ ∧
      range γ = {p | axesFunction p = 1} ∧
      ∀ x : puncturedTorus, axesFunction x = 1 → ¬ IsPlanarAt x := by
  obtain ⟨D, hD, -, -, hDs⟩ := exists_puncturedTorus_disc
  have hrange : range (D ∘ circlePlane) = {p | axesFunction p = 1} := by
    rw [range_comp, range_circlePlane, hDs]
  refine ⟨D ∘ circlePlane, hD.continuous.comp continuous_circlePlane,
    hD.injective.comp injective_circlePlane, hrange, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ : (x : Circle × Circle) ∈ range (D ∘ circlePlane) := by rwa [hrange]
  have hsub : range (D ∘ circlePlane) ⊆ puncturedTorus :=
    hrange ▸ fun p (hp : axesFunction p = 1) => hp.le
  have hplanar : ∀ p : Circle × Circle, IsPlanarAt p := isOfType_torus.isPlanarAt_of_closed
  have := isOfType_puncturedTorus.not_isPlanarAt_of_isOpen_diff hplanar
    (hD.continuous.comp continuous_circlePlane) (hD.injective.comp injective_circlePlane) hsub
    (by
      have : puncturedTorus \ range (D ∘ circlePlane) = {p | axesFunction p < 1} := by
        rw [hrange]; ext p; exact ⟨fun h => lt_of_le_of_ne h.1 h.2,
          fun (h : axesFunction p < 1) => ⟨h.le, h.ne⟩⟩
      rw [this]
      exact isOpen_lt continuous_axesFunction continuous_const) z
  rwa [show (⟨(D ∘ circlePlane) z, _⟩ : puncturedTorus) = x from Subtype.ext hz] at this

end TopologicalFour.Skyscraper
