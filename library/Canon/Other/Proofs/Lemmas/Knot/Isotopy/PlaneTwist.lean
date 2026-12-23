import Canon.Other.Proofs.Lemmas.Braid.Braiding.Origin
import Canon.Other.Proofs.Lemmas.Knot.PlaneIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Twisting the plane in small discs

An isotopy of the plane that turns each of finitely many disjoint small discs about its centre,
fully at the centre and not at all at the rim.
-/

noncomputable section

open scoped ContDiff Topology
open Filter Function Real

namespace Canon

open Braiding (planeDot)

/-- The vector `x` turned anticlockwise by the angle `α`. -/
def rotatePlane (α : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (cos α * x.1 - sin α * x.2, sin α * x.1 + cos α * x.2)

@[simp] lemma rotatePlane_zero (x : ℝ × ℝ) : rotatePlane 0 x = x := by simp [rotatePlane]

@[simp] lemma rotatePlane_apply_zero (α : ℝ) : rotatePlane α 0 = 0 := by simp [rotatePlane]

lemma rotatePlane_neg_rotatePlane (α : ℝ) (x : ℝ × ℝ) :
    rotatePlane (-α) (rotatePlane α x) = x := by
  refine Prod.ext ?_ ?_ <;> simp only [rotatePlane, cos_neg, sin_neg]
  · linear_combination x.1 * sin_sq_add_cos_sq α
  · linear_combination x.2 * sin_sq_add_cos_sq α

lemma planeDot_rotatePlane (α : ℝ) (x : ℝ × ℝ) :
    planeDot (rotatePlane α x) (rotatePlane α x) = planeDot x x := by
  simp only [rotatePlane, planeDot]
  linear_combination (x.1 * x.1 + x.2 * x.2) * sin_sq_add_cos_sq α

/-- Turning two vectors keeps their cross product. -/
lemma planeCross_rotatePlane (α : ℝ) (x y : ℝ × ℝ) :
    Link.planeCross (rotatePlane α x) (rotatePlane α y) = Link.planeCross x y := by
  simp only [rotatePlane, Link.planeCross]
  linear_combination (x.1 * y.2 - x.2 * y.1) * sin_sq_add_cos_sq α

/-- Some turn makes two independent vectors cross a given one positively. -/
lemma exists_rotatePlane_pos {u v w : ℝ × ℝ} (h : 0 < Link.planeCross u v) (hw : w ≠ 0) :
    ∃ α : ℝ, 0 < Link.planeCross w (rotatePlane α u) ∧
      0 < Link.planeCross w (rotatePlane α v) := by
  set d := u - v with hd
  set ζ : ℂ := ⟨planeDot d w, Link.planeCross d w⟩ with hζ
  have hww := Braiding.planeDot_self_pos hw
  have key : ∀ x, ‖ζ‖ * Link.planeCross w (rotatePlane (Complex.arg ζ) x) =
      planeDot w w * Link.planeCross d x := fun x => by
    have h₁ : ‖ζ‖ * cos (Complex.arg ζ) = planeDot d w := by
      rw [Complex.norm_mul_cos_arg]
    have h₂ : ‖ζ‖ * sin (Complex.arg ζ) = Link.planeCross d w := by
      rw [Complex.norm_mul_sin_arg]
    simp only [Link.planeCross, planeDot, rotatePlane] at h₁ h₂ ⊢
    linear_combination (w.1 * x.2 - w.2 * x.1) * h₁ + (w.1 * x.1 + w.2 * x.2) * h₂
  have pos : ∀ x, Link.planeCross d x = Link.planeCross u v →
      0 < Link.planeCross w (rotatePlane (Complex.arg ζ) x) := fun x hx =>
    pos_of_mul_pos_right (by rw [key, hx]; positivity) (norm_nonneg ζ)
  exact ⟨_, pos u (by simp [hd, Link.planeCross]; ring), pos v (by simp [hd, Link.planeCross]; ring)⟩

namespace PlaneTwist

variable {κ : Type*} [Fintype κ] (c : κ → ℝ × ℝ) (r : ℝ)

/-- The share of the turn at `x` in the disc about `c p`. -/
def weight (p : κ) (x : ℝ × ℝ) : ℝ :=
  smoothTransition (1 - planeDot (x - c p) (x - c p) / r ^ 2)

/-- Each disc turned about its centre by its share of the angle. -/
def map (θ : κ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  x + ∑ p, (rotatePlane (θ p * weight c r p x) (x - c p) - (x - c p))

/-- The discs are disjoint. -/
def Separated : Prop := ∀ p q x, p ≠ q → weight c r p x ≠ 0 → weight c r q x = 0

omit [Fintype κ] in
lemma weight_eq_one (p : κ) : weight c r p (c p) = 1 := by
  simp [weight, planeDot, smoothTransition.one]

omit [Fintype κ] in
lemma contDiff_weight (p : κ) : ContDiff ℝ ∞ (weight c r p) := by
  refine smoothTransition.contDiff.comp ?_
  simp only [planeDot]
  fun_prop

variable {c r}

lemma map_eq_of_forall {θ : κ → ℝ} {x : ℝ × ℝ} (h : ∀ q, weight c r q x = 0) :
    map c r θ x = x := by
  simp [map, h]

lemma map_eq_of_weight_ne_zero (hs : Separated c r) {θ : κ → ℝ} {p : κ} {x : ℝ × ℝ}
    (h : weight c r p x ≠ 0) :
    map c r θ x = c p + rotatePlane (θ p * weight c r p x) (x - c p) := by
  rw [map, Finset.sum_eq_single p (fun q _ hqp => by simp [hs p q x hqp.symm h]) (by simp)]
  abel

lemma map_neg_map (hs : Separated c r) (θ : κ → ℝ) (x : ℝ × ℝ) :
    map c r (-θ) (map c r θ x) = x := by
  by_cases h : ∃ p, weight c r p x ≠ 0
  · obtain ⟨p, hp⟩ := h
    rw [map_eq_of_weight_ne_zero hs hp]
    set y := c p + rotatePlane (θ p * weight c r p x) (x - c p)
    have hy : weight c r p y = weight c r p x := by
      simp only [weight, y, add_sub_cancel_left, planeDot_rotatePlane]
    rw [map_eq_of_weight_ne_zero hs (hy ▸ hp : weight c r p y ≠ 0), hy, Pi.neg_apply, neg_mul]
    simp only [y, add_sub_cancel_left, rotatePlane_neg_rotatePlane, add_sub_cancel]
  · push Not at h
    rw [map_eq_of_forall h, map_eq_of_forall h]

lemma contDiff_map (θ : κ → ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => map c r (z.1 • θ) z.2 := by
  refine contDiff_snd.add (ContDiff.sum fun p _ => ?_)
  have hw := (contDiff_weight c r p).comp (contDiff_snd (E := ℝ))
  have hα : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => z.1 * θ p * weight c r p z.2 :=
    (contDiff_fst.mul contDiff_const).mul hw
  simp only [rotatePlane, Pi.smul_apply, smul_eq_mul]
  fun_prop

/-- The isotopy of the plane that turns the disc about `c p` by the angle `θ p` at its centre. -/
def isotopy (hs : Separated c r) (θ : κ → ℝ) : PlaneIsotopy where
  toFun s := map c r (s • θ)
  invFun s := map c r (s • -θ)
  smooth := contDiff_map θ
  smooth_inv := contDiff_map (-θ)
  left_inv s x := by rw [smul_neg, map_neg_map hs]
  right_inv s x := by
    have := map_neg_map hs (s • -θ) x
    rwa [smul_neg, neg_neg, ← smul_neg] at this
  map_zero x := by simp [map]

lemma isotopy_apply_center (hs : Separated c r) (θ : κ → ℝ) (s : ℝ) (p : κ) :
    (isotopy hs θ).toFun s (c p) = c p := by
  show map c r (s • θ) (c p) = c p
  rw [map_eq_of_weight_ne_zero hs (p := p) (by simp [weight_eq_one])]
  simp

/-- Through a centre the final map turns velocities by the full angle. -/
lemma hasDerivAt_isotopy (hs : Separated c r) (θ : κ → ℝ) {p : κ} {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ}
    {a : ℝ} (hγ : HasDerivAt γ γ' a) (ha : γ a = c p) :
    HasDerivAt (fun t => (isotopy hs θ).toFun 1 (γ t)) (rotatePlane (θ p) γ') a := by
  have hw : HasDerivAt (fun t => θ p * weight c r p (γ t))
      (θ p * fderiv ℝ (weight c r p) (γ a) γ') a :=
    (((contDiff_weight c r p).differentiable (by simp) (γ a)).hasFDerivAt.comp_hasDerivAt a
      hγ).const_mul _
  have h₀ : weight c r p (γ a) = 1 := by rw [ha, weight_eq_one]
  have hev : ∀ᶠ t in 𝓝 a, (isotopy hs θ).toFun 1 (γ t) =
      c p + rotatePlane (θ p * weight c r p (γ t)) (γ t - c p) := by
    refine ((((contDiff_weight c r p).continuous.continuousAt).comp
      hγ.continuousAt).eventually_ne (show weight c r p (γ a) ≠ 0 by simp [h₀])).mono fun t ht => ?_
    show map c r ((1 : ℝ) • θ) (γ t) = _
    rw [one_smul, map_eq_of_weight_ne_zero hs ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt a (hγ.sub_const (c p))
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt a (hγ.sub_const (c p))
  have h₀' : γ a - c p = 0 := sub_eq_zero.2 ha
  refine ((((hw.cos.mul h₁).sub (hw.sin.mul h₂)).prodMk
    ((hw.sin.mul h₁).add (hw.cos.mul h₂))).const_add (c p)).congr_deriv ?_
  simp [rotatePlane, h₀, h₀']

omit [Fintype κ] in
lemma exists_separated [Finite κ] (hc : Injective c) : ∃ r > 0, Separated c r := by
  obtain ⟨r, hr, hsep⟩ : ∃ r > 0, ∀ p q, p ≠ q → 2 * r ≤ ‖c p - c q‖ := by
    refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (eventually_all.2 fun p => eventually_all.2 fun q => ?_)).exists
    rcases eq_or_ne p q with rfl | hne
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · exact eventually_of_mem (Ioc_mem_nhdsGT (half_pos
        (norm_pos_iff.2 (sub_ne_zero.2 fun e => hne (hc e))))) fun x hx _ => by linarith [hx.2]
  refine ⟨r, hr, fun p q x hpq hp => by_contra fun hq => ?_⟩
  have key : ∀ p, weight c r p x ≠ 0 → ‖x - c p‖ < r := fun p h => by
    have h' : planeDot (x - c p) (x - c p) / r ^ 2 < 1 :=
      not_le.1 fun h₁ => h (smoothTransition.zero_of_nonpos (by linarith))
    rw [div_lt_one (by positivity), planeDot] at h'
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor <;> refine abs_lt_of_sq_lt_sq ?_ hr.le <;>
      nlinarith [sq_nonneg (x - c p).1, sq_nonneg (x - c p).2]
  have := norm_sub_le_norm_sub_add_norm_sub (c p) x (c q)
  rw [norm_sub_rev (c p) x] at this
  linarith [key p hp, key q hq, hsep p q hpq]

end PlaneTwist

lemma Link.shadow_move_lift (L : Link) (ψ : PlaneIsotopy) (i : Fin L.numComponents) (t : ℝ) :
    (L.move ψ.lift).shadow i t = ψ.toFun 1 (L.shadow i t) := by
  simp [Link.shadow, Link.move, PlaneIsotopy.lift]

/-- Moving horizontal planes by a plane isotopy keeps a link in general position. -/
theorem Link.IsGeneric.move_lift {L : Link} (hL : L.IsGeneric) (ψ : PlaneIsotopy) :
    (L.move ψ.lift).IsGeneric := by
  have hd : ∀ i t, deriv ((L.move ψ.lift).shadow i) t =
      fderiv ℝ (ψ.toFun 1) (L.shadow i t) (deriv (L.shadow i) t) := fun i t => by
    rw [funext (L.shadow_move_lift ψ i)]
    exact (((ψ.smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (L.hasDerivAt_shadow i t)).deriv
  refine ⟨fun i t h => hL.immersed i t ?_, fun p q r hp hq hr h₁ h₂ => ?_,
    fun p q hp hq hne h => ?_⟩
  · rw [hd] at h
    have key : ∀ w, Link.planeCross (deriv (L.shadow i) t) w = 0 := fun w => by
      have := planeCross_map (fderiv ℝ (ψ.toFun 1) (L.shadow i t)) (deriv (L.shadow i) t) w
      rw [h] at this
      refine (mul_eq_zero.1 ((Eq.trans ?_ this).symm)).resolve_left (ψ.jacobian_ne_zero 1 _)
      simp [Link.planeCross]
    exact Prod.ext (by simpa [Link.planeCross] using key (0, 1))
      (by simpa [Link.planeCross] using key (-1, 0))
  · exact hL.double p q r hp hq hr
      (ψ.injective_at 1 ((L.shadow_move_lift ψ _ _).symm.trans
        (h₁.trans (L.shadow_move_lift ψ _ _))))
      (ψ.injective_at 1 ((L.shadow_move_lift ψ _ _).symm.trans
        (h₂.trans (L.shadow_move_lift ψ _ _))))
  · have h' := ψ.injective_at 1 ((L.shadow_move_lift ψ _ _).symm.trans
      (h.trans (L.shadow_move_lift ψ _ _)))
    rw [hd, hd, ← h', planeCross_map]
    exact mul_ne_zero (ψ.jacobian_ne_zero 1 _) (hL.transverse p q hp hq hne h')

end Canon

end
