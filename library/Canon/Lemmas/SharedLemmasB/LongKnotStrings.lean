import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Vassiliev.SingularValue
import Canon.Tangle.FiniteType
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Vassiliev invariants of long knots from those of string links

A map of Euclidean space onto the interior of a box takes the line of long knots to a vertical
segment that joins the top face to the bottom face.  So a long knot becomes a string link on one
string, and singular long knots, the families that unfold them and their resolutions become those
of string links.  Hence a Vassiliev invariant of string links on one string is one of long knots of
the same order.  The long knots are also compared with knots in the 3-sphere, in
`Canon/Lemmas/SharedLemmasB/LongKnotClosures.lean`.

## Main definitions

* `SharedLemmasB.LongKnotStrings.string`: the string link on one string of a long knot.
* `SharedLemmasB.LongKnotStrings.singularString`: the singular string link of a singular long knot.

## Main results

* `SharedLemmasB.LongKnotStrings.isVassilievOfOrderLE`: Vassiliev invariants of string links on one
  string are Vassiliev invariants of long knots.
-/

open Filter Knot Real Set
open scoped ContDiff Topology

namespace SharedLemmasB.LongKnotStrings

variable {c h : ℝ}

/-- The map that squeezes Euclidean space into a box of width one and height `h`.  The first axis
goes to a vertical segment, which is run through downwards. -/
noncomputable def squeeze (c h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (sigmoid (x 2 + c), 2 * sigmoid (x 1) - 1, h * (1 - sigmoid (x 0)))

/-- The squeezed space lies in the open box. -/
theorem squeeze_mem_openBox (hh : 0 < h) (x : EuclideanSpace ℝ (Fin 3)) :
    squeeze c h x ∈ TangleB.openBox 1 h := by
  have h0 := sigmoid_pos (x 0)
  have h1 := sigmoid_lt_one (x 0)
  have h2 := sigmoid_pos (x 1)
  have h3 := sigmoid_lt_one (x 1)
  exact ⟨sigmoid_pos _, sigmoid_lt_one _, by simp only [squeeze]; linarith,
    by simp only [squeeze]; linarith, mul_pos hh (by linarith), by
      simp only [squeeze]; nlinarith⟩

/-- Different points are squeezed to different points. -/
theorem squeeze_injective (hh : 0 < h) : Function.Injective (squeeze c h) := by
  intro x y hxy
  simp only [squeeze, Prod.mk.injEq, sigmoid_inj, add_left_inj, sub_left_inj,
    mul_right_inj' hh.ne', sub_right_inj] at hxy
  ext i
  fin_cases i
  · exact hxy.2.2
  · simpa using hxy.2.1
  · exact hxy.1

/-- The line of long knots is squeezed to a vertical segment. -/
theorem squeeze_line (t : ℝ) :
    squeeze c h (LongKnot.line t) = (sigmoid c, 0, h * (1 - sigmoid t)) := by
  simp [squeeze, LongKnot.line]

/-- The parameter `t` of a long knot that belongs to the parameter `s` in the open unit interval of
the string: `s` is the sigmoid function of `t`. -/
noncomputable def parameter (s : ℝ) : ℝ := -log (s⁻¹ - 1)

/-- The logarithm in the definition of the parameter has a positive argument. -/
theorem inv_sub_one_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < s⁻¹ - 1 := by
  rw [sub_pos, one_lt_inv_iff₀]
  exact hs

/-- The sigmoid function of the parameter of the long knot is that of the string. -/
theorem sigmoid_parameter {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : sigmoid (parameter s) = s := by
  simp [parameter, sigmoid_def, exp_log (inv_sub_one_pos hs)]

/-- The two parameters determine each other. -/
theorem parameter_sigmoid (t : ℝ) : parameter (sigmoid t) = t :=
  sigmoid_injective (sigmoid_parameter ⟨sigmoid_pos t, sigmoid_lt_one t⟩)

/-- The derivative of one parameter in the other. -/
theorem hasDerivAt_parameter {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt parameter (s * (1 - s))⁻¹ s := by
  have h0 : s ≠ 0 := hs.1.ne'
  have h1 : 1 - s ≠ 0 := by linarith [hs.2]
  refine ((((hasDerivAt_inv h0).sub_const 1).log (inv_sub_one_pos hs).ne').neg).congr_deriv ?_
  field_simp

/-- The parameter of the long knot depends smoothly on that of the string. -/
theorem contDiffAt_parameter {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ parameter s :=
  (((contDiffAt_inv ℝ hs.1.ne').sub contDiffAt_const).log (inv_sub_one_pos hs).ne').neg

/-- The string that follows the curve `γ` from the top face of the box to the bottom face. -/
noncomputable def strand (c h : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ × ℝ × ℝ :=
  open Classical in
  if s ∈ Ioo (0 : ℝ) 1 then squeeze c h (γ (parameter s)) else (sigmoid c, 0, h * (1 - s))

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {R s : ℝ}

/-- In the interior the string is the squeezed curve. -/
theorem strand_of_mem (hs : s ∈ Ioo (0 : ℝ) 1) :
    strand c h γ s = squeeze c h (γ (parameter s)) :=
  if_pos hs

/-- The interior of the string lies in the open box. -/
theorem strand_mem_openBox (hh : 0 < h) (hs : s ∈ Ioo (0 : ℝ) 1) :
    strand c h γ s ∈ TangleB.openBox 1 h := by
  rw [strand_of_mem hs]
  exact squeeze_mem_openBox hh _

/-- The point of the string that belongs to the parameter `t` of the curve. -/
theorem strand_sigmoid (t : ℝ) : strand c h γ (sigmoid t) = squeeze c h (γ t) := by
  rw [strand_of_mem ⟨sigmoid_pos t, sigmoid_lt_one t⟩, parameter_sigmoid]

/-- At the ends and beyond them the string is vertical. -/
theorem strand_of_not_mem (hs : s ∉ Ioo (0 : ℝ) 1) :
    strand c h γ s = (sigmoid c, 0, h * (1 - s)) :=
  if_neg hs

/-- Where the curve follows the line, the string is vertical. -/
theorem strand_of_far (hγ : ∀ t, R ≤ |t| → γ t = LongKnot.line t)
    (hs : s < sigmoid (-R) ∨ sigmoid R < s) : strand c h γ s = (sigmoid c, 0, h * (1 - s)) := by
  by_cases h0 : s ∈ Ioo (0 : ℝ) 1
  · have h1 : R ≤ |parameter s| := by
      rw [← sigmoid_parameter h0, sigmoid_lt_iff, sigmoid_lt_iff] at hs
      rcases hs with h | h
      · exact (le_neg.2 h.le).trans (neg_le_abs _)
      · exact h.le.trans (le_abs_self _)
    rw [strand_of_mem h0, hγ _ h1, squeeze_line, sigmoid_parameter h0]
  · exact strand_of_not_mem h0

/-- Near an end of the string the parameter of the curve is large. -/
theorem eventually_far (R : ℝ) (hs : s ∉ Ioo (0 : ℝ) 1) :
    ∀ᶠ t in 𝓝 s, t < sigmoid (-R) ∨ sigmoid R < t := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
  rcases hs with h | h
  · exact (eventually_lt_nhds (h.trans_lt (sigmoid_pos _))).mono fun _ => .inl
  · exact (eventually_gt_nhds ((sigmoid_lt_one _).trans_le h)).mono fun _ => .inr

/-- The squeezing map is smooth. -/
theorem contDiff_squeeze (c h : ℝ) : ContDiff ℝ ∞ (squeeze c h) := by
  have hs : ContDiff ℝ ∞ sigmoid := contDiff_sigmoid.of_le le_top
  have hx (i : Fin 3) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i :=
    contDiff_euclidean.1 contDiff_id i
  exact (hs.comp ((hx 2).add contDiff_const)).prodMk
    (((contDiff_const.mul (hs.comp (hx 1))).sub contDiff_const).prodMk
      (contDiff_const.mul (contDiff_const.sub (hs.comp (hx 0)))))

/-- A smooth family of curves that follow the line outside one ball has a smooth family of
strings. -/
theorem contDiff_strand_uncurry {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ ∞ fun x : P × ℝ => F x.1 x.2)
    (hR : ∀ u t, R ≤ |t| → F u t = LongKnot.line t) :
    ContDiff ℝ ∞ fun x : P × ℝ => strand c h (F x.1) x.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u, s⟩
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · have h1 : ∀ᶠ x : P × ℝ in 𝓝 (u, s), x.2 ∈ Ioo (0 : ℝ) 1 :=
      (continuous_snd.tendsto (u, s)).eventually (isOpen_Ioo.mem_nhds hs)
    have h2 : ContDiffAt ℝ ∞ (fun x : P × ℝ => parameter x.2) (u, s) :=
      ContDiffAt.comp (g := parameter) (u, s) (contDiffAt_parameter hs) contDiffAt_snd
    have h3 : ContDiffAt ℝ ∞ (fun x : P × ℝ => F x.1 (parameter x.2)) (u, s) :=
      ContDiffAt.comp (g := fun x : P × ℝ => F x.1 x.2) (u, s) hF.contDiffAt
        (contDiffAt_fst.prodMk h2)
    exact (ContDiffAt.comp (u, s) (contDiff_squeeze c h).contDiffAt h3).congr_of_eventuallyEq
      (h1.mono fun x hx => strand_of_mem hx)
  · have h1 : ∀ᶠ x : P × ℝ in 𝓝 (u, s), x.2 < sigmoid (-R) ∨ sigmoid R < x.2 :=
      (continuous_snd.tendsto (u, s)).eventually (eventually_far R hs)
    have h2 : ContDiff ℝ ∞ fun x : P × ℝ => ((sigmoid c, 0, h * (1 - x.2)) : ℝ × ℝ × ℝ) := by
      fun_prop
    exact h2.contDiffAt.congr_of_eventuallyEq
      (h1.mono fun x hx => strand_of_far (hR x.1) hx)

/-- The string of a smooth curve is smooth if the curve follows the line outside a ball. -/
theorem contDiff_strand (hγ : ContDiff ℝ ∞ γ) (hR : ∀ t, R ≤ |t| → γ t = LongKnot.line t) :
    ContDiff ℝ ∞ (strand c h γ) :=
  (contDiff_strand_uncurry (F := fun _ : ℝ => γ) (hγ.comp contDiff_snd) fun _ => hR).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- The derivative of the sigmoid function. -/
noncomputable def slope (t : ℝ) : ℝ := sigmoid t * (1 - sigmoid t)

/-- The sigmoid function has a positive derivative. -/
theorem slope_pos (t : ℝ) : 0 < slope t :=
  mul_pos (sigmoid_pos t) (sub_pos.2 (sigmoid_lt_one t))

/-- The derivative of the squeezing map at the point `x`. -/
noncomputable def squeezeDeriv (c h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun v := (slope (x 2 + c) * v 2, 2 * (slope (x 1) * v 1), -(h * (slope (x 0) * v 0)))
  map_add' v w := by
    simp only [PiLp.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  map_smul' a v := by
    simp only [PiLp.smul_apply, smul_eq_mul, Prod.smul_mk, Prod.mk.injEq, RingHom.id_apply]
    exact ⟨by ring, by ring, by ring⟩

/-- The derivative of the squeezing map in coordinates. -/
theorem squeezeDeriv_apply (x v : EuclideanSpace ℝ (Fin 3)) : squeezeDeriv c h x v =
    (slope (x 2 + c) * v 2, 2 * (slope (x 1) * v 1), -(h * (slope (x 0) * v 0))) :=
  rfl

/-- The squeezing map is an immersion. -/
theorem squeezeDeriv_injective (hh : 0 < h) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (squeezeDeriv c h x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 := (slope_pos (x 0)).ne'
  have h1 := (slope_pos (x 1)).ne'
  have h2 := (slope_pos (x 2 + c)).ne'
  simp only [squeezeDeriv_apply, Prod.mk_eq_zero, mul_eq_zero, neg_eq_zero, h0, h1, h2, hh.ne',
    two_ne_zero, false_or] at hv
  ext i
  fin_cases i
  · exact hv.2.2
  · exact hv.2.1
  · exact hv.1

/-- The velocity of a squeezed curve. -/
theorem hasDerivAt_squeeze {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => squeeze c h (γ s)) (squeezeDeriv c h (γ t) v) t := by
  have hi (i : Fin 3) : HasDerivAt (fun s => γ s i) (v i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ
  have h0 : HasDerivAt (fun s => sigmoid (γ s 0)) (slope (γ t 0) * v 0) t :=
    HasDerivAt.comp (h₂ := sigmoid) t (hasDerivAt_sigmoid _) (hi 0)
  have h1 : HasDerivAt (fun s => sigmoid (γ s 1)) (slope (γ t 1) * v 1) t :=
    HasDerivAt.comp (h₂ := sigmoid) t (hasDerivAt_sigmoid _) (hi 1)
  have h2 : HasDerivAt (fun s => sigmoid (γ s 2 + c)) (slope (γ t 2 + c) * v 2) t :=
    HasDerivAt.comp (h₂ := sigmoid) t (hasDerivAt_sigmoid _) ((hi 2).add_const c)
  refine (HasDerivAt.prodMk h2 (HasDerivAt.prodMk ((h1.const_mul 2).sub_const 1)
    ((h0.const_sub 1).const_mul h))).congr_deriv ?_
  simp [squeezeDeriv_apply]

/-- The velocity of the string at the point that belongs to the parameter `t` of the curve. -/
theorem hasDerivAt_strand (hγ : ContDiff ℝ ∞ γ) (t : ℝ) : HasDerivAt (strand c h γ)
    ((slope t)⁻¹ • squeezeDeriv c h (γ t) (deriv γ t)) (sigmoid t) := by
  have h0 : sigmoid t ∈ Ioo (0 : ℝ) 1 := ⟨sigmoid_pos t, sigmoid_lt_one t⟩
  have h1 : HasDerivAt (fun t => squeeze c h (γ t)) (squeezeDeriv c h (γ t) (deriv γ t))
      (parameter (sigmoid t)) := by
    rw [parameter_sigmoid]
    exact hasDerivAt_squeeze (hγ.differentiable (by simp) t).hasDerivAt
  exact (HasDerivAt.scomp _ h1 (hasDerivAt_parameter h0)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds h0) fun s hs => strand_of_mem hs)

/-- The string of an immersed curve is immersed. -/
theorem deriv_strand_ne_zero (hh : 0 < h) (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (hR : ∀ t, R ≤ |t| → γ t = LongKnot.line t) (s : ℝ) : deriv (strand c h γ) s ≠ 0 := by
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · rw [← sigmoid_parameter hs, (hasDerivAt_strand hγ _).deriv]
    exact smul_ne_zero (inv_ne_zero (slope_pos _).ne')
      ((map_ne_zero_iff _ (squeezeDeriv_injective hh _)).2 (h0 _))
  · have h1 : HasDerivAt (fun s : ℝ => ((sigmoid c, 0, h * (1 - s)) : ℝ × ℝ × ℝ))
        (0, 0, h * -1) s :=
      (hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk
        (((hasDerivAt_id s).const_sub 1).const_mul h))
    rw [(h1.congr_of_eventuallyEq ((eventually_far R hs).mono fun t ht =>
      strand_of_far hR ht)).deriv]
    simp [hh.ne']

/-- Two parameters have the same image on the string exactly when they agree or belong to two
parameters with the same image on the curve. -/
theorem strand_eq_iff (hh : 0 < h) {s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    strand c h γ s = strand c h γ s' ↔ s = s' ∨
      s ∈ Ioo (0 : ℝ) 1 ∧ s' ∈ Ioo (0 : ℝ) 1 ∧ γ (parameter s) = γ (parameter s') := by
  have key {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
      (h0 : s' ∉ Ioo (0 : ℝ) 1) : strand c h γ s ≠ strand c h γ s' := by
    intro h1
    have h2 := squeeze_mem_openBox (c := c) hh (γ (parameter s))
    rw [← strand_of_mem hs, h1, strand_of_not_mem h0] at h2
    obtain ⟨-, -, -, -, h3, h4⟩ := h2
    exact h0 ⟨by nlinarith, by nlinarith⟩
  by_cases h1 : s ∈ Ioo (0 : ℝ) 1 <;> by_cases h2 : s' ∈ Ioo (0 : ℝ) 1
  · rw [strand_of_mem h1, strand_of_mem h2, (squeeze_injective hh).eq_iff]
    exact ⟨fun h => .inr ⟨h1, h2, h⟩, fun h => h.elim (fun h => by rw [h]) fun h => h.2.2⟩
  · simp only [key h1 hs' h2, h2, false_and, and_false, or_false, false_iff]
    exact fun h => h2 (h ▸ h1)
  · simp only [(key h2 hs h1).symm, h1, false_and, or_false, false_iff]
    exact fun h => h1 (h ▸ h2)
  · rw [strand_of_not_mem h1, strand_of_not_mem h2]
    simp [h1, hh.ne']

/-! ### The string link of a long knot -/

/-- The string link on one string that a long knot becomes in the box of height `h`. -/
noncomputable def string (c : ℝ) (hh : 0 < h) (K : LongKnot) : TangleB 1 0 where
  width := 1
  height := h
  width_pos := one_pos
  height_pos := hh
  arc _ := strand c h K
  circle j := j.elim0
  arc_contDiff _ := contDiff_strand K.contDiff' K.eq_line'.choose_spec
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero _ s _ :=
    deriv_strand_ne_zero hh K.contDiff' K.deriv_ne_zero' K.eq_line'.choose_spec s
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' s hs s' hs' e := by
    refine ⟨Subsingleton.elim _ _, ((strand_eq_iff hh hs hs').1 e).elim id fun h => ?_⟩
    rw [← sigmoid_parameter h.1, K.injective' h.2.2, sigmoid_parameter h.2.1]
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox _ _ := strand_mem_openBox hh
  circle_mem_openBox j := j.elim0
  arc_zero_mem _ := by
    rw [strand_of_not_mem (by simp)]
    exact ⟨sigmoid_pos c, sigmoid_lt_one c, rfl, .inr (by simp)⟩
  arc_one_mem _ := by
    rw [strand_of_not_mem (by simp)]
    exact ⟨sigmoid_pos c, sigmoid_lt_one c, rfl, .inl (by simp)⟩

/-- The string joins a point of the top face to the point of the bottom face below it. -/
theorem isStringLink_string (c : ℝ) (hh : 0 < h) (K : LongKnot) :
    (string c hh K).IsStringLink fun _ => sigmoid c :=
  ⟨rfl, fun _ => ⟨(strand_of_not_mem (by simp)).trans (by simp [string]),
    (strand_of_not_mem (by simp)).trans (by simp)⟩⟩

/-- Isotopic long knots become isotopic string links. -/
theorem fixedEndIsotopic_string (c : ℝ) (hh : 0 < h) {K K' : LongKnot} (e : K.Isotopic K') :
    (string c hh K).FixedEndIsotopic (string c hh K') := by
  obtain ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩ := e
  refine ⟨fun u => string c hh (F u), ⟨fun _ => rfl, fun _ => rfl,
    fun _ => contDiff_strand_uncurry (F := fun u => F u) hF hR, fun j => j.elim0⟩,
    fun u i => ?_, .refl _, .refl _⟩
  have h1 := (isStringLink_string c hh (F u)).2 i
  have h2 := (isStringLink_string c hh (F 0)).2 i
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-! ### The singular string link of a singular long knot -/

/-- The parameters of the string that belong to the parameter `a` of the curve. -/
theorem eq_sigmoid_iff {a : ℝ} : s = sigmoid a ↔ s ∈ Ioo (0 : ℝ) 1 ∧ parameter s = a := by
  constructor
  · rintro rfl
    exact ⟨⟨sigmoid_pos a, sigmoid_lt_one a⟩, parameter_sigmoid a⟩
  · rintro ⟨hs, rfl⟩
    exact (sigmoid_parameter hs).symm

variable {k : ℕ}

/-- The string has the double points of the curve. -/
theorem strand_eq_iff_branch (hh : 0 < h) {P : Fin k → Prop} {br : Fin k → Bool → ℝ}
    (e : ∀ s t, γ s = γ t ↔ s = t ∨ ∃ j b, P j ∧ s = br j b ∧ t = br j !b) (q q' : Fin 1 × ℝ)
    (hq : q.2 ∈ Icc (0 : ℝ) 1) (hq' : q'.2 ∈ Icc (0 : ℝ) 1) :
    strand c h γ q.2 = strand c h γ q'.2 ↔ q = q' ∨
      ∃ j b, P j ∧ q = (0, sigmoid (br j b)) ∧ q' = (0, sigmoid (br j !b)) := by
  rw [strand_eq_iff hh hq hq', e]
  simp only [Prod.ext_iff, Subsingleton.elim _ (0 : Fin 1), true_and, eq_sigmoid_iff]
  constructor
  · rintro (h1 | ⟨h1, h2, h3 | ⟨j, b, h3, h4, h5⟩⟩)
    · exact .inl h1
    · exact .inl (by rw [← sigmoid_parameter h1, h3, sigmoid_parameter h2])
    · exact .inr ⟨j, b, h3, ⟨h1, h4⟩, h2, h5⟩
  · rintro (h1 | ⟨j, b, h3, ⟨h1, h4⟩, h2, h5⟩)
    · exact .inl h1
    · exact .inr ⟨h1, h2, .inr ⟨j, b, h3, h4, h5⟩⟩

/-- The singular string link on one string that a singular long knot becomes in the box of
height `h`. -/
noncomputable def singularString (c : ℝ) (hh : 0 < h) (K : SingularLongKnot k) :
    TangleB.SingularStringLink (fun _ : Fin 1 => sigmoid c) k where
  height := h
  strand _ := strand c h K.toFun
  branch j b := (0, sigmoid (K.branch j b))
  height_pos := hh
  strand_zero _ := (strand_of_not_mem (by simp)).trans (by simp)
  strand_one _ := (strand_of_not_mem (by simp)).trans (by simp)
  point_mem _ := ⟨sigmoid_pos c, sigmoid_lt_one c⟩
  strand_contDiff _ := contDiff_strand K.contDiff' K.eq_line'.choose_spec
  strand_deriv_ne_zero _ s _ :=
    deriv_strand_ne_zero hh K.contDiff' K.deriv_ne_zero' K.eq_line'.choose_spec s
  strand_mem_openBox _ _ := SharedLemmasB.LongKnotStrings.strand_mem_openBox hh
  branch_mem _ _ := ⟨sigmoid_pos _, sigmoid_lt_one _⟩
  strand_eq_iff q q' hq hq' := by
    simpa using strand_eq_iff_branch hh (P := fun _ => True) (by simpa using K.eq_iff') q q' hq hq'
  branch_injective j b j' b' e :=
    K.branch_injective' j b j' b' (sigmoid_injective (congrArg Prod.snd e))
  transversal j := by
    have hx : K.toFun (K.branch j true) = K.toFun (K.branch j false) :=
      (K.eq_iff' _ _).2 (.inr ⟨j, true, rfl, rfl⟩)
    have h1 := LinearIndependent.pair_iff.1 (K.transversal' j)
    rw [(hasDerivAt_strand K.contDiff' _).deriv, (hasDerivAt_strand K.contDiff' _).deriv, hx,
      LinearIndependent.pair_iff]
    intro a b hab
    rw [smul_smul, smul_smul, ← map_smul, ← map_smul, ← map_add] at hab
    have h2 := h1 _ _ (squeezeDeriv_injective hh _ (hab.trans (map_zero _).symm))
    simpa [(slope_pos _).ne'] using h2

/-- The squeezing map preserves the orientation: it multiplies triple products by a positive
number. -/
theorem tripleProduct_squeezeDeriv (x u v w : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    TangleB.tripleProduct (a • squeezeDeriv c h x u) (b • squeezeDeriv c h x v)
        (squeezeDeriv c h x w) =
      a * b * (2 * h * slope (x 0) * slope (x 1) * slope (x 2 + c)) * tripleProduct u v w := by
  simp only [TangleB.tripleProduct, tripleProduct, Matrix.det_fin_three, squeezeDeriv_apply,
    Prod.smul_mk, smul_eq_mul]
  simp
  ring

/-- The strings of the curves of an unfolding unfold the singular string link. -/
theorem isUnfolding_singularString (c : ℝ) (hh : 0 < h) {K : SingularLongKnot k}
    {F : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} (hF : K.IsUnfolding F) :
    (singularString c hh K).IsUnfolding fun u _ => strand c h (F u) := by
  obtain ⟨h1, h2, h3, ⟨R, hR⟩, h5, h6⟩ := hF
  have hs (u : Fin k → ℝ) : ContDiff ℝ ∞ (F u) := h1.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun _ => contDiff_strand_uncurry h1 hR,
    fun _ t _ => congrArg (fun γ => strand c h γ t) (funext h2),
    fun u _ s _ => deriv_strand_ne_zero hh (hs u) (h3 u) (hR u) s,
    fun u _ => ⟨(strand_of_not_mem (by simp)).trans (by simp [singularString]),
      (strand_of_not_mem (by simp)).trans (by simp)⟩,
    fun _ _ _ => strand_mem_openBox hh, fun u => strand_eq_iff_branch hh (h5 u), fun u j hu => ?_⟩
  have hx : F u (K.branch j true) = F u (K.branch j false) :=
    (h5 u _ _).2 (.inr ⟨j, true, hu, rfl, rfl⟩)
  have hv {a : ℝ} (ha : F u a = F u (K.branch j false)) :
      deriv (fun s => strand c h (F (Function.update u j s)) (sigmoid a)) 0 =
        squeezeDeriv c h (F u (K.branch j false))
          (deriv (fun s => F (Function.update u j s) a) 0) := by
    have hd : ContDiff ℝ ∞ fun s => F (Function.update u j s) a :=
      h1.comp ((Vassiliev.contDiff_update u j).prodMk contDiff_const)
    have h0 : Function.update u j 0 = u := by rw [← hu, Function.update_eq_self]
    simp only [strand_sigmoid]
    have h7 := (hasDerivAt_squeeze (c := c) (h := h)
      (hd.differentiable (by simp) 0).hasDerivAt).deriv
    rwa [h0, ha] at h7
  show 0 < TangleB.tripleProduct (deriv (strand c h (F u)) (sigmoid (K.branch j true)))
    (deriv (strand c h (F u)) (sigmoid (K.branch j false)))
    (deriv (fun s => strand c h (F (Function.update u j s)) (sigmoid (K.branch j true))) 0 -
      deriv (fun s => strand c h (F (Function.update u j s)) (sigmoid (K.branch j false))) 0)
  rw [(hasDerivAt_strand (hs u) _).deriv, (hasDerivAt_strand (hs u) _).deriv, hv hx, hv rfl, hx,
    ← map_sub, tripleProduct_squeezeDeriv]
  exact mul_pos (mul_pos (mul_pos (inv_pos.2 (slope_pos _)) (inv_pos.2 (slope_pos _)))
    (mul_pos (mul_pos (mul_pos (mul_pos two_pos hh) (slope_pos _)) (slope_pos _)) (slope_pos _)))
    (h6 u j hu)

/-- The string links of a complete resolution of a singular long knot resolve its singular string
link. -/
theorem isResolution_singularString (c : ℝ) (hh : 0 < h) {K : SingularLongKnot k}
    {T : (Fin k → Bool) → LongKnot} (hT : K.IsResolution T) :
    (singularString c hh K).IsResolution fun ε => string c hh (T ε) := by
  obtain ⟨F, hF, e⟩ := hT
  exact ⟨_, isUnfolding_singularString c hh hF, fun ε => ⟨isStringLink_string c hh _, rfl,
    fun _ t _ => congrArg (fun γ => strand c h γ t) (funext (e ε))⟩⟩

/-- **Vassiliev invariants of long knots from those of string links.**  If `v` is a Vassiliev
invariant of order at most `d` of the string links on one string in the box of height `h`, over the
point `sigmoid c`, then its value on the string link of a long knot is a Vassiliev invariant of
order at most `d` of long knots. -/
theorem isVassilievOfOrderLE (c : ℝ) (hh : 0 < h) {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : TangleB 1 0 → A}
    (hv : TangleB.IsVassilievStringLinkInvariant (fun _ => sigmoid c) h d v) :
    LongKnot.IsVassilievOfOrderLE d fun K => v (string c hh K) :=
  ⟨fun K K' e => hv.1 _ _ (isStringLink_string c hh K) (isStringLink_string c hh K') rfl
    (fixedEndIsotopic_string c hh e), fun k K _ hk hT =>
    hv.2 k (singularString c hh K) _ hk rfl (isResolution_singularString c hh hT)⟩

end SharedLemmasB.LongKnotStrings
