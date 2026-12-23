/-
Link diagrams on a surface: a flat strand pushed across the neck of two arcs.
-/
import Canon.Lemmas.SurfaceDiagram.ArcsSteep
import Canon.Lemmas.SurfaceDiagram.BigonPicture
import Canon.Lemmas.SurfaceDiagram.GraphOrdered

/-!
# A flat strand pushed across the neck of two arcs

In plane coordinates `(x, y)` let two arcs be the graphs `y = -roundedAbsAt μ x` and
`y = roundedAbsAt μ x`: away from the origin they are the lines `y = ∓|x|`, and they stay at
distance `1 / μ` from the `x`-axis.  A strand `y = κ x` of slope between `0` and `1` which stays
outside the disc of radius `3 / μ` about the origin and passes below the origin meets the lower
arc twice, once on either side of the neck, and does not meet the upper arc; a second
Reidemeister move pulls it off the lower arc (`Skein.LoopSkein.exists_mk_eq_of_strand_of_arc`).
A strand which passes above the origin is pulled off the upper arc in the same way.  Hence two
such strands on the two sides of the neck which agree away from it give link diagrams of the
same class.

## Main results

* `Skein.SurfaceDiagram.exists_sign_flat_of_neg_zero`,
  `Skein.SurfaceDiagram.exists_sign_flat_of_pos_zero`: the two abscissae over which a flat
  strand meets an arc, with the signs of the differences and the slopes of the arc there.
* `Skein.LoopSkein.mk_eq_of_flat_of_arcs`: the graph pictures of the two arcs and of a flat
  strand on either side of the neck have the same class.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-- **A flat strand below the origin meets the lower arc on both sides of the neck.**  Let `κ`
have derivative between `0` and `1` everywhere, with `κ 0 < 0`, `-r < κ (-r)` and `0 < κ r`, and
let its graph stay outside the disc of radius `3 / μ` about the origin.  Then the graph is below
the upper arc `y = roundedAbsAt μ x` everywhere and meets the lower arc `y = -roundedAbsAt μ x`
over exactly two abscissae `x₁ < 0 < x₂`: the sum `κ x + roundedAbsAt μ x` is negative strictly
between them and positive outside; the strand is negative up to its zero `x₀`, with
`-r < x₁` and `x₂ < x₀ < r`; near `x₁` and `x₂` the arcs are lines of slope `∓1`. -/
theorem exists_sign_flat_of_neg_zero {μ r : ℝ} (hμ : 0 < μ) {κ : ℝ → ℝ}
    (hκd : ∀ x, 0 < deriv κ x ∧ deriv κ x < 1) (hκ0 : κ 0 < 0) (hκr : -r < κ (-r))
    (hκpos : 0 < κ r) (hκ : ∀ x, 9 < (μ * x) ^ 2 + (μ * κ x) ^ 2) :
    ∃ x₁ x₂ x₀ : ℝ, -r < x₁ ∧ x₁ < 0 ∧ 0 < x₂ ∧ x₂ < x₀ ∧ x₀ < r ∧
      (∀ x, SignType.sign (κ x + roundedAbsAt μ x) = SignType.sign ((x₁ - x) * (x₂ - x))) ∧
      (∀ x, κ x < roundedAbsAt μ x) ∧
      (∀ x, SignType.sign (κ x) = SignType.sign (x - x₀)) ∧
      deriv (roundedAbsAt μ) x₁ = -1 ∧ deriv (roundedAbsAt μ) x₂ = 1 := by
  have hdiff : Differentiable ℝ κ := fun x =>
    differentiableAt_of_deriv_ne_zero (hκd x).1.ne'
  have hcont : Continuous κ := hdiff.continuous
  have hmono : StrictMono κ := strictMono_of_deriv_pos fun x => (hκd x).1
  have hP : StrictMono fun x => κ x + x := hmono.add_monotone monotone_id
  have hQ : StrictAnti fun x => κ x - x := by
    refine strictAnti_of_deriv_neg fun x => ?_
    have h1 : deriv (fun x => κ x - x) x = deriv κ x - 1 :=
      ((hdiff x).hasDerivAt.sub (hasDerivAt_id x)).deriv
    rw [h1]
    linarith [(hκd x).2]
  have hr : 0 < r := by
    by_contra hcon
    push Not at hcon
    have h6 : κ (-r) - -r ≤ κ 0 - 0 := hQ.antitone (by linarith)
    linarith
  -- in the neck the strand is below the axis
  have hneck0 : ∀ x, (μ * x) ^ 2 < 2 → κ x < 0 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    rcases le_or_gt x 0 with h0 | h0
    · linarith [hmono.monotone h0]
    · obtain ⟨t, ht, hκt⟩ := intermediate_value_Icc h0.le hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (κ 0) (κ x) from ⟨hκ0.le, hcon⟩)
      have h1 := hκ t
      rw [hκt] at h1
      have a : μ * t ≤ μ * x := mul_le_mul_of_nonneg_left ht.2 hμ.le
      have b : 0 ≤ μ * t := mul_nonneg hμ.le ht.1
      nlinarith
  have hρsq : ∀ x, (μ * roundedAbsAt μ x) ^ 2 ≤ (μ * x) ^ 2 + 1 := by
    intro x
    have h := roundedAbsAt_sq_le hμ x
    have hμ2 : 0 < μ ^ 2 := by positivity
    have h1 : μ ^ 2 * roundedAbsAt μ x ^ 2 ≤ μ ^ 2 * (x ^ 2 + 1 / μ ^ 2) :=
      mul_le_mul_of_nonneg_left h hμ2.le
    have h2 : μ ^ 2 * (x ^ 2 + 1 / μ ^ 2) = (μ * x) ^ 2 + 1 := by
      field_simp
    rw [h2] at h1
    calc (μ * roundedAbsAt μ x) ^ 2 = μ ^ 2 * roundedAbsAt μ x ^ 2 := by ring
      _ ≤ _ := h1
  -- in the neck the strand is below both arcs
  have hneck : ∀ x, (μ * x) ^ 2 < 2 → κ x + roundedAbsAt μ x < 0 := by
    intro x hx
    have h1 := hneck0 x hx
    have h2 := hκ x
    have h3 := hρsq x
    by_contra hcon
    push Not at hcon
    have h5 : (μ * -κ x) ^ 2 ≤ (μ * roundedAbsAt μ x) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hμ.le (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) hμ.le) 2
    have e : (μ * -κ x) ^ 2 = (μ * κ x) ^ 2 := by ring
    rw [e] at h5
    linarith
  have hout : ∀ x, 2 ≤ (μ * x) ^ 2 → roundedAbsAt μ x = |x| := fun x hx =>
    roundedAbsAt_eq_abs hμ (by rw [← sq]; exact hx)
  -- the strand is below the upper arc everywhere
  have hlt : ∀ x, κ x < roundedAbsAt μ x := by
    intro x
    have h4 := roundedAbsAt_pos hμ x
    rcases le_or_gt x 0 with h0 | h0
    · linarith [hmono.monotone h0]
    · have h6 : κ x - x < κ 0 - 0 := hQ h0
      have h7 := abs_le_roundedAbsAt hμ x
      rw [abs_of_pos h0] at h7
      linarith
  -- the zero of the strand and the two abscissae
  obtain ⟨x₀, hx₀, hκx₀⟩ := intermediate_value_Ioo (f := κ) hr.le hcont.continuousOn
    (show (0 : ℝ) ∈ Ioo (κ 0) (κ r) from ⟨hκ0, hκpos⟩)
  obtain ⟨x₂, hx₂, hPx₂⟩ := intermediate_value_Ioo (f := fun x => κ x + x) hx₀.1.le
    (hcont.add continuous_id).continuousOn
    (show (0 : ℝ) ∈ Ioo (κ 0 + 0) (κ x₀ + x₀) from ⟨by linarith, by linarith [hx₀.1]⟩)
  obtain ⟨x₁, hx₁, hQx₁⟩ := intermediate_value_Ioo' (f := fun x => κ x - x)
    (by linarith : -r ≤ 0) (hcont.sub continuous_id).continuousOn
    (show (0 : ℝ) ∈ Ioo (κ 0 - 0) (κ (-r) - -r) from ⟨by linarith, by linarith⟩)
  have hκx₁ : κ x₁ = x₁ := by
    have h : κ x₁ - x₁ = 0 := hQx₁
    linarith
  have hκx₂ : κ x₂ = -x₂ := by
    have h : κ x₂ + x₂ = 0 := hPx₂
    linarith
  have h2x₁ : 4 < (μ * x₁) ^ 2 := by
    have h := hκ x₁
    rw [hκx₁] at h
    linarith
  have h2x₂ : 4 < (μ * x₂) ^ 2 := by
    have h := hκ x₂
    have e : (μ * -x₂) ^ 2 = (μ * x₂) ^ 2 := by ring
    rw [hκx₂, e] at h
    linarith
  -- the slopes of the arcs on both sides of the neck
  have hc : Continuous fun x : ℝ => (μ * x) ^ 2 := by fun_prop
  have hderivn : ∀ t, t < 0 → 2 < (μ * t) ^ 2 → deriv (roundedAbsAt μ) t = -1 := by
    intro t ht h2
    have hev : roundedAbsAt μ =ᶠ[𝓝 t] fun x => -x := by
      have hopen : IsOpen {x : ℝ | x < 0 ∧ 2 < (μ * x) ^ 2} :=
        (isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const hc)
      filter_upwards [hopen.mem_nhds ⟨ht, h2⟩] with x hx
      rw [hout x hx.2.le, abs_of_neg hx.1]
    rw [hev.deriv_eq]
    exact (hasDerivAt_neg t).deriv
  have hderivp : ∀ t, 0 < t → 2 < (μ * t) ^ 2 → deriv (roundedAbsAt μ) t = 1 := by
    intro t ht h2
    have hev : roundedAbsAt μ =ᶠ[𝓝 t] fun x => x := by
      have hopen : IsOpen {x : ℝ | 0 < x ∧ 2 < (μ * x) ^ 2} :=
        (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_const hc)
      filter_upwards [hopen.mem_nhds ⟨ht, h2⟩] with x hx
      rw [hout x hx.2.le, abs_of_pos hx.1]
    rw [hev.deriv_eq]
    exact (hasDerivAt_id t).deriv
  refine ⟨x₁, x₂, x₀, hx₁.1, hx₁.2, hx₂.1, hx₂.2, hx₀.2, fun x => ?_, hlt, fun x => ?_,
    hderivn x₁ hx₁.2 (by linarith), hderivp x₂ hx₂.1 (by linarith)⟩
  · rcases lt_or_ge ((μ * x) ^ 2) 2 with h | h
    · have h1 := hneck x h
      have h3 : x₁ < x := by
        by_contra hcon
        push Not at hcon
        have a : μ * x ≤ μ * x₁ := mul_le_mul_of_nonneg_left hcon hμ.le
        have b : μ * x₁ < 0 := mul_neg_of_pos_of_neg hμ hx₁.2
        nlinarith
      have h4 : x < x₂ := by
        by_contra hcon
        push Not at hcon
        have a : μ * x₂ ≤ μ * x := mul_le_mul_of_nonneg_left hcon hμ.le
        have b : 0 < μ * x₂ := mul_pos hμ hx₂.1
        nlinarith
      rw [sign_neg h1, sign_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith))]
    · rcases le_or_gt 0 x with h0 | h0
      · rw [hout x h, abs_of_nonneg h0]
        have h5 : x₁ - x < 0 := by linarith [hx₁.2]
        rcases lt_trichotomy x x₂ with h6 | h6 | h6
        · have h7 : κ x + x < κ x₂ + x₂ := hP h6
          rw [sign_neg (by linarith), sign_neg (mul_neg_of_neg_of_pos h5 (by linarith))]
        · rw [h6, hκx₂, neg_add_cancel, sub_self, mul_zero]
        · have h7 : κ x₂ + x₂ < κ x + x := hP h6
          rw [sign_pos (by linarith), sign_pos (mul_pos_of_neg_of_neg h5 (by linarith))]
      · rw [hout x h, abs_of_neg h0]
        have h5 : 0 < x₂ - x := by linarith [hx₂.1]
        rcases lt_trichotomy x x₁ with h6 | h6 | h6
        · have h7 : κ x₁ - x₁ < κ x - x := hQ h6
          rw [sign_pos (by linarith), sign_pos (mul_pos (by linarith) h5)]
        · rw [h6, hκx₁, add_neg_cancel, sub_self, zero_mul]
        · have h7 : κ x - x < κ x₁ - x₁ := hQ h6
          rw [sign_neg (by linarith), sign_neg (mul_neg_of_neg_of_pos (by linarith) h5)]
  · have h1 := sign_sub_of_strictMono hmono x x₀
    rw [hκx₀, sub_zero] at h1
    exact h1

/-- **A flat strand above the origin meets the upper arc on both sides of the neck.**  Let `κ`
have derivative between `0` and `1` everywhere, with `0 < κ 0`, `κ r < r` and `κ (-r) < 0`, and
let its graph stay outside the disc of radius `3 / μ` about the origin.  Then the graph is above
the lower arc `y = -roundedAbsAt μ x` everywhere and meets the upper arc `y = roundedAbsAt μ x`
over exactly two abscissae `x₁ < 0 < x₂`: the difference `κ x - roundedAbsAt μ x` is positive
strictly between them and negative outside; the strand is positive from its zero `x₀` on, with
`-r < x₀ < x₁` and `x₂ < r`; near `x₁` and `x₂` the arcs are lines of slope `∓1`. -/
theorem exists_sign_flat_of_pos_zero {μ r : ℝ} (hμ : 0 < μ) {κ : ℝ → ℝ}
    (hκd : ∀ x, 0 < deriv κ x ∧ deriv κ x < 1) (hκ0 : 0 < κ 0) (hκr : κ r < r)
    (hκneg : κ (-r) < 0) (hκ : ∀ x, 9 < (μ * x) ^ 2 + (μ * κ x) ^ 2) :
    ∃ x₁ x₂ x₀ : ℝ, -r < x₀ ∧ x₀ < x₁ ∧ x₁ < 0 ∧ 0 < x₂ ∧ x₂ < r ∧
      (∀ x, SignType.sign (κ x - roundedAbsAt μ x) = SignType.sign ((x - x₁) * (x₂ - x))) ∧
      (∀ x, -roundedAbsAt μ x < κ x) ∧
      (∀ x, SignType.sign (κ x) = SignType.sign (x - x₀)) ∧
      deriv (roundedAbsAt μ) x₁ = -1 ∧ deriv (roundedAbsAt μ) x₂ = 1 := by
  -- the strand turned by half a turn about the origin
  have hκd' : ∀ x, 0 < deriv (fun x => -κ (-x)) x ∧ deriv (fun x => -κ (-x)) x < 1 := by
    intro x
    have h1 : deriv (fun x => -κ (-x)) x = deriv κ (-x) := by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    rw [h1]
    exact hκd _
  obtain ⟨u₁, u₂, u₀, h1, h10, h20, h2, h0r, hs, hlt, hs0, hd1, hd2⟩ :=
    exists_sign_flat_of_neg_zero (r := r) hμ hκd' (by rw [neg_zero]; linarith)
      (by rw [neg_neg]; linarith) (by linarith) fun x => by
        have h := hκ (-x)
        have e : (μ * -κ (-x)) ^ 2 = (μ * κ (-x)) ^ 2 := by ring
        have e' : (μ * -x) ^ 2 = (μ * x) ^ 2 := by ring
        rw [e]
        rw [e'] at h
        exact h
  have hdn : ∀ t, deriv (roundedAbsAt μ) (-t) = -deriv (roundedAbsAt μ) t := by
    intro t
    have h := deriv_comp_neg (roundedAbsAt μ) (-t)
    have e : (fun x => roundedAbsAt μ (-x)) = roundedAbsAt μ :=
      funext fun x => roundedAbsAt_neg μ x
    rw [e, neg_neg] at h
    exact h
  refine ⟨-u₂, -u₁, -u₀, by linarith, by linarith, by linarith, by linarith, by linarith,
    fun x => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · have h := hs (-x)
    rw [neg_neg, roundedAbsAt_neg] at h
    have e : κ x - roundedAbsAt μ x = -(-κ x + roundedAbsAt μ x) := by ring
    have e' : (x - -u₂) * (-u₁ - x) = -((u₁ - -x) * (u₂ - -x)) := by ring
    rw [e, e', Left.sign_neg, Left.sign_neg, h]
  · have h := hlt (-x)
    rw [neg_neg, roundedAbsAt_neg] at h
    linarith
  · have h := hs0 (-x)
    rw [neg_neg, Left.sign_neg] at h
    have e' : x - -u₀ = -(-x - u₀) := by ring
    rw [e', Left.sign_neg, ← h, neg_neg]
  · rw [hdn, hd2]
  · rw [hdn, hd1, neg_neg]

end SurfaceDiagram

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {T : Set F → Prop} (R : Type*) [CommRing R] (A : Rˣ)

/-- **A flat strand pushed across the neck of two arcs.**  In a window of smooth plane
coordinates `(x, y)` centred at the origin let `D` be the graph picture of the two arcs
`y = -roundedAbsAt μ x`, `y = roundedAbsAt μ x` and of a flat strand `y = κ x`, and `D'` the
graph picture of the same arcs and of a flat strand `y = κ' x`, with the same signs; the two
strands have derivative between `0` and `1`, agree for `r ≤ |x|`, stay outside the disc of
radius `3 / μ` about the origin and pass below and above the origin: the first meets the lower
arc twice and the second the upper arc twice, each time with opposite signs at the two common
points (the strand is over the arc at both, or under it at both).  If `D` and `D'` agree outside
the open window, they have the same class. -/
theorem LoopSkein.mk_eq_of_flat_of_arcs [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {μ r r₁ r₂ : ℝ} (hμ : 0 < μ) (hr₁ : r < r₁)
    (hW : {z | |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ r₁ ∧
      |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ r₂} ⊆ e.target)
    {κ κ' : ℝ → ℝ} (hκd : ∀ x, 0 < deriv κ x ∧ deriv κ x < 1)
    (hκd' : ∀ x, 0 < deriv κ' x ∧ deriv κ' x < 1)
    (hside : ∀ x, r ≤ |x| → κ x = κ' x) (hκ0 : κ 0 < 0) (hκ0' : 0 < κ' 0)
    (hκr : -r < κ (-r)) (hκr' : κ' r < r)
    (hκ : ∀ x, 9 < (μ * x) ^ 2 + (μ * κ x) ^ 2) (hκ' : ∀ x, 9 < (μ * x) ^ 2 + (μ * κ' x) ^ 2)
    {d : ℝ} (hd : d = 1 ∨ d = -1) {δ : Fin 3 → Fin 3 → ℝ → ℝ}
    (hδ₀ : ∀ x, δ 0 2 x = if x < 0 then d else -d)
    (hδ₁ : ∀ x, δ 1 2 x = if x < 0 then -d else d)
    {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e 0 r₁ r₂ ![fun x => -roundedAbsAt μ x, roundedAbsAt μ, κ] δ D)
    (hD' : IsGraphPicture e 0 r₁ r₂ ![fun x => -roundedAbsAt μ x, roundedAbsAt μ, κ'] δ D')
    (hoff : AgreeOff e 0 r₁ r₂ D D') :
    LoopSkein.mk T R A D = LoopSkein.mk T R A D' := by
  have hmono : StrictMono κ := strictMono_of_deriv_pos fun x => (hκd x).1
  have hmono' : StrictMono κ' := strictMono_of_deriv_pos fun x => (hκd' x).1
  have hQ : StrictAnti fun x => κ x - x := by
    refine strictAnti_of_deriv_neg fun x => ?_
    have h1 : deriv (fun x => κ x - x) x = deriv κ x - 1 :=
      ((differentiableAt_of_deriv_ne_zero (hκd x).1.ne').hasDerivAt.sub (hasDerivAt_id x)).deriv
    rw [h1]
    linarith [(hκd x).2]
  have hr : 0 < r := by
    by_contra hcon
    push Not at hcon
    have h1 := hQ.antitone (show (0 : ℝ) ≤ -r by linarith)
    simp only [sub_zero] at h1
    linarith
  have hκrr : κ r = κ' r := hside r (le_abs_self r)
  have hκmr : κ (-r) = κ' (-r) := hside (-r) (by rw [abs_neg]; exact le_abs_self r)
  have hκpos : 0 < κ r := by
    rw [hκrr]
    linarith [hmono' hr]
  have hκneg' : κ' (-r) < 0 := by
    rw [← hκmr]
    linarith [hmono (show -r < 0 by linarith)]
  obtain ⟨x₁, x₂, x₀, hx₁r, hx₁0, hx₂0, hx₂₀, hx₀r, hsgn, hlt, hsgn0, hdρ₁, hdρ₂⟩ :=
    exists_sign_flat_of_neg_zero hμ hκd hκ0 hκr hκpos hκ
  obtain ⟨y₁, y₂, y₀, hy₀r, hy₀₁, hy₁0, hy₂0, hy₂r, hsgn', hlt', hsgn0', hdρ₁', hdρ₂'⟩ :=
    exists_sign_flat_of_pos_zero hμ hκd' hκ0' hκr' hκneg' hκ'
  -- the first strand: below the axis up to `x₀`, above the lower arc outside `[x₁, x₂]`
  have hκneg : ∀ x, x < x₀ → κ x < 0 := fun x hx =>
    sign_eq_neg_one_iff.1 (by rw [hsgn0 x]; exact sign_neg (sub_neg.2 hx))
  have hsum : ∀ x, x < x₁ ∨ x₂ < x → 0 < κ x + roundedAbsAt μ x := by
    intro x hx
    refine sign_eq_one_iff.1 ?_
    rw [hsgn x]
    rcases hx with hx | hx
    · exact sign_pos (mul_pos (by linarith) (by linarith))
    · exact sign_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  have hzero : ∀ x, -roundedAbsAt μ x = κ x ↔ x = x₁ ∨ x = x₂ := by
    intro x
    have h1 : κ x + roundedAbsAt μ x = 0 ↔ (x₁ - x) * (x₂ - x) = 0 := by
      rw [← sign_eq_zero_iff, ← sign_eq_zero_iff (a := (x₁ - x) * (x₂ - x)), hsgn x]
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero] at h1
    constructor
    · intro h
      rcases h1.1 (by linarith) with h2 | h2
      · exact Or.inl h2.symm
      · exact Or.inr h2.symm
    · intro h
      have h2 := h1.2 (h.imp Eq.symm Eq.symm)
      linarith
  -- the second strand: above the axis from `y₀` on, below the upper arc outside `[y₁, y₂]`
  have hκpos' : ∀ x, y₀ < x → 0 < κ' x := fun x hx =>
    sign_eq_one_iff.1 (by rw [hsgn0' x]; exact sign_pos (sub_pos.2 hx))
  have hdif : ∀ x, x < y₁ ∨ y₂ < x → κ' x - roundedAbsAt μ x < 0 := by
    intro x hx
    refine sign_eq_neg_one_iff.1 ?_
    rw [hsgn' x]
    rcases hx with hx | hx
    · exact sign_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    · exact sign_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  have hzero' : ∀ x, roundedAbsAt μ x = κ' x ↔ x = y₁ ∨ x = y₂ := by
    intro x
    have h1 : κ' x - roundedAbsAt μ x = 0 ↔ (x - y₁) * (y₂ - x) = 0 := by
      rw [← sign_eq_zero_iff, ← sign_eq_zero_iff (a := (x - y₁) * (y₂ - x)), hsgn' x]
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at h1
    constructor
    · intro h
      rcases h1.1 h.symm with h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2.symm
    · intro h
      exact (h1.2 (h.imp id Eq.symm)).symm
  have hρ := roundedAbsAt_pos hμ
  have hdL : ∀ x, deriv (fun x => -roundedAbsAt μ x) x = -deriv (roundedAbsAt μ) x :=
    fun x => deriv.fun_neg
  -- the first strand pulled off the lower arc
  obtain ⟨g, E, -, hgl, hgh, hgin, hmkE, hE, hoffE⟩ :=
    LoopSkein.exists_mk_eq_of_strand_of_arc (T := T) R A hB hT he hW hD (i := 0) (j := 2)
      (by decide) (σ := -1) (Or.inr rfl) (xl := (-r + x₁) / 2) (x₁ := x₁) (x₂ := x₂)
      (xh := (x₂ + x₀) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
      (fun x hx => by
        show 0 < -1 * -roundedAbsAt μ x ∧ 0 < -1 * κ x
        exact ⟨by linarith [hρ x], by linarith [hκneg x (by linarith [hx.2])]⟩)
      (fun l hl0 hl2 x _ => by
        fin_cases l
        · exact absurd rfl hl0
        · show -1 * roundedAbsAt μ x < 0
          linarith [hρ x]
        · exact absurd rfl hl2)
      (fun x _ => hzero x)
      (fun x hx hx' => by
        show -1 * κ x < -1 * -roundedAbsAt μ x
        linarith [hsum x hx'])
      (by
        show deriv (fun x => -roundedAbsAt μ x) x₁ ≠ deriv κ x₁
        rw [hdL, hdρ₁, neg_neg]
        exact (hκd x₁).2.ne')
      (by
        show deriv (fun x => -roundedAbsAt μ x) x₂ ≠ deriv κ x₂
        rw [hdL, hdρ₂]
        exact (by linarith [(hκd x₂).1] : (-1 : ℝ) < deriv κ x₂).ne)
      hd (by rw [hδ₀, if_pos hx₁0]) (by rw [hδ₀, if_neg (not_lt.2 hx₂0.le)])
  -- the second strand pulled off the upper arc
  obtain ⟨g', E', -, hgl', hgh', hgin', hmkE', hE', hoffE'⟩ :=
    LoopSkein.exists_mk_eq_of_strand_of_arc (T := T) R A hB hT he hW hD' (i := 1) (j := 2)
      (by decide) (σ := 1) (Or.inl rfl) (xl := (y₀ + y₁) / 2) (x₁ := y₁) (x₂ := y₂)
      (xh := (y₂ + r) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
      (fun x hx => by
        show 0 < 1 * roundedAbsAt μ x ∧ 0 < 1 * κ' x
        exact ⟨by linarith [hρ x], by linarith [hκpos' x (by linarith [hx.1])]⟩)
      (fun l hl1 hl2 x _ => by
        fin_cases l
        · show 1 * -roundedAbsAt μ x < 0
          linarith [hρ x]
        · exact absurd rfl hl1
        · exact absurd rfl hl2)
      (fun x _ => hzero' x)
      (fun x hx hx' => by
        show 1 * κ' x < 1 * roundedAbsAt μ x
        linarith [hdif x hx'])
      (by
        show deriv (roundedAbsAt μ) y₁ ≠ deriv κ' y₁
        rw [hdρ₁']
        exact (by linarith [(hκd' y₁).1] : (-1 : ℝ) < deriv κ' y₁).ne)
      (by
        show deriv (roundedAbsAt μ) y₂ ≠ deriv κ' y₂
        rw [hdρ₂']
        exact (hκd' y₂).2.ne')
      (d := -d) (by rcases hd with h | h <;> simp [h])
      (by rw [hδ₁, if_pos hy₁0]) (by rw [hδ₁, if_neg (not_lt.2 hy₂0.le), neg_neg])
  -- the two pulled strands lie between the arcs
  have hgl₂ : ∀ x, x ≤ (-r + x₁) / 2 → g x = κ x := hgl
  have hgh₂ : ∀ x, (x₂ + x₀) / 2 ≤ x → g x = κ x := hgh
  have hgin₂ : ∀ x ∈ Icc ((-r + x₁) / 2) ((x₂ + x₀) / 2),
      0 < -1 * g x ∧ -1 * g x < -1 * -roundedAbsAt μ x := hgin
  have hgl₂' : ∀ x, x ≤ (y₀ + y₁) / 2 → g' x = κ' x := hgl'
  have hgh₂' : ∀ x, (y₂ + r) / 2 ≤ x → g' x = κ' x := hgh'
  have hgin₂' : ∀ x ∈ Icc ((y₀ + y₁) / 2) ((y₂ + r) / 2),
      0 < 1 * g' x ∧ 1 * g' x < 1 * roundedAbsAt μ x := hgin'
  have hLg : ∀ x, -roundedAbsAt μ x < g x := by
    intro x
    rcases lt_or_ge x ((-r + x₁) / 2) with h1 | h1
    · rw [hgl₂ x h1.le]
      linarith [hsum x (Or.inl (by linarith))]
    · rcases le_or_gt x ((x₂ + x₀) / 2) with h2 | h2
      · linarith [(hgin₂ x ⟨h1, h2⟩).2]
      · rw [hgh₂ x h2.le]
        linarith [hsum x (Or.inr (by linarith))]
  have hgU : ∀ x, g x < roundedAbsAt μ x := by
    intro x
    rcases lt_or_ge x ((-r + x₁) / 2) with h1 | h1
    · rw [hgl₂ x h1.le]
      exact hlt x
    · rcases le_or_gt x ((x₂ + x₀) / 2) with h2 | h2
      · linarith [(hgin₂ x ⟨h1, h2⟩).1, hρ x]
      · rw [hgh₂ x h2.le]
        exact hlt x
  have hLg' : ∀ x, -roundedAbsAt μ x < g' x := by
    intro x
    rcases lt_or_ge x ((y₀ + y₁) / 2) with h1 | h1
    · rw [hgl₂' x h1.le]
      exact hlt' x
    · rcases le_or_gt x ((y₂ + r) / 2) with h2 | h2
      · linarith [(hgin₂' x ⟨h1, h2⟩).1, hρ x]
      · rw [hgh₂' x h2.le]
        exact hlt' x
  have hgU' : ∀ x, g' x < roundedAbsAt μ x := by
    intro x
    rcases lt_or_ge x ((y₀ + y₁) / 2) with h1 | h1
    · rw [hgl₂' x h1.le]
      linarith [hdif x (Or.inl (by linarith))]
    · rcases le_or_gt x ((y₂ + r) / 2) with h2 | h2
      · linarith [(hgin₂' x ⟨h1, h2⟩).2]
      · rw [hgh₂' x h2.le]
        linarith [hdif x (Or.inr (by linarith))]
  have hgg' : ∀ x, r ≤ |x - (0 : EuclideanSpace ℝ (Fin 2)) 0| → g x = g' x := by
    intro x hx
    simp only [PiLp.zero_apply, sub_zero] at hx
    rcases le_abs.1 hx with h | h
    · rw [hgh₂ x (by linarith), hgh₂' x (by linarith)]
      exact hside x hx
    · rw [hgl₂ x (by linarith), hgl₂' x (by linarith)]
      exact hside x hx
  have hup : ∀ k k' : ℝ → ℝ, Function.update
      (![fun x => -roundedAbsAt μ x, roundedAbsAt μ, k] : Fin 3 → ℝ → ℝ) 2 k' =
      ![fun x => -roundedAbsAt μ x, roundedAbsAt μ, k'] := by
    intro k k'
    funext i
    fin_cases i <;> rfl
  -- the two pictures are crossing-free and agree near the sides of the window
  have hne : ∀ k : ℝ → ℝ, (∀ x, -roundedAbsAt μ x < k x) → (∀ x, k x < roundedAbsAt μ x) →
      ∀ i j : Fin 3, i ≠ j → ∀ x,
        (![fun x => -roundedAbsAt μ x, roundedAbsAt μ, k] : Fin 3 → ℝ → ℝ) i x ≠
          (![fun x => -roundedAbsAt μ x, roundedAbsAt μ, k] : Fin 3 → ℝ → ℝ) j x := by
    intro k h1 h2 i j hij x
    have h3 : -roundedAbsAt μ x < roundedAbsAt μ x := (h1 x).trans (h2 x)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h3.ne
    · exact (h1 x).ne
    · exact h3.ne'
    · exact absurd rfl hij
    · exact (h2 x).ne'
    · exact (h1 x).ne'
    · exact (h2 x).ne
    · exact absurd rfl hij
  rw [hup] at hE hE'
  rw [hmkE, hmkE']
  refine LoopSkein.mk_eq_of_isotopic T R A (hE.isotopic_of_forall_ne hB he hW hE'
    (hoffE.symm.trans (hoff.trans hoffE')) hr₁ (fun i x hx _ => ?_)
    (fun i j hij x _ => hne g hLg hgU i j hij x)
    (fun i j hij x _ => hne g' hLg' hgU' i j hij x))
  fin_cases i
  · rfl
  · rfl
  · exact hgg' x hx

end Skein
