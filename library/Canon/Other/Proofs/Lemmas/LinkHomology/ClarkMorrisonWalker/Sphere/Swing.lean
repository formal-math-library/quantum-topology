import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Functor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The swing of a far arc

A link has a far arc when, outside of a ball about the origin, it is one arc in the half plane
`z = 0`, `y ≥ 0`, on the axis near the ball and straight above it. Turned about the axis, the arc
reaches the opposite side of the ball either over all of the rest of the link or under all of it.
That these two isotopies have the same class, for arcs that turn twice along the axis, is what
remains of the isotopies across infinity.

## Main definitions

* `Link.FarArc`, `Link.FarArc.swung`, `Link.FarArc.swing`;
* `Link.FarArc.IsTurnPair`, `Link.FarArc.HasTwoTurns`;
* `ClarkMorrisonWalker.SwingsAgree`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (smoothTransition)

namespace Canon

namespace Link

/-- The rotation of space by the angle `θ` about the first axis. -/
def roll (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, Real.cos θ * x 1 - Real.sin θ * x 2, Real.sin θ * x 1 + Real.cos θ * x 2]

theorem norm_roll (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖roll θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, roll, sq_abs]
  linear_combination ((x 1) ^ 2 + (x 2) ^ 2) * Real.sin_sq_add_cos_sq θ

theorem roll_zero (x : EuclideanSpace ℝ (Fin 3)) : roll 0 x = x := by
  ext j
  fin_cases j <;> simp [roll]

theorem roll_neg_roll (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : roll (-θ) (roll θ x) = x := by
  have h := Real.sin_sq_add_cos_sq θ
  ext j
  fin_cases j <;> simp [roll]
  · linear_combination (x 1) * h
  · linear_combination (x 2) * h

theorem roll_eq_self {x : EuclideanSpace ℝ (Fin 3)} (h₁ : x 1 = 0) (h₂ : x 2 = 0) (θ : ℝ) :
    roll θ x = x := by
  ext j
  fin_cases j <;> simp [roll, h₁, h₂]

theorem contDiff_roll : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => roll z.1 z.2 := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [roll] <;> fun_prop

/-- An arc of the link that carries all of it outside of a ball about the origin, lies in the
half plane `z = 0`, `y ≥ 0`, on the axis near the ball and straight at the given height over it. -/
structure FarArc (L : Link) where
  /-- The component of the arc. -/
  component : Fin L.numComponents
  /-- The parameter at which the arc leaves the ball. -/
  first : ℝ
  /-- The parameter at which the arc comes back to the ball. -/
  last : ℝ
  /-- The radius of the ball. -/
  radius : ℝ
  /-- The height of the arc over the ball. -/
  height : ℝ
  first_lt_last : first < last
  last_lt : last < first + 1
  radius_pos : 0 < radius
  radius_lt_height : radius < height
  norm_le : ∀ i (t : ℝ), (∀ k : ℤ, i = component → t + k ∉ Ioo first last) → ‖L.curve i t‖ ≤ radius
  lt_norm : ∀ t ∈ Ioo first last, radius < ‖L.curve component t‖
  apply_two : ∀ t ∈ Ioo first last, L.curve component t 2 = 0
  apply_one_nonneg : ∀ t ∈ Ioo first last, 0 ≤ L.curve component t 1
  eventually_on_axis : ∀ t ∈ ({first, last} : Set ℝ),
    ∀ᶠ t' in 𝓝 t, L.curve component t' 1 = 0 ∧ L.curve component t' 2 = 0
  straight : ∀ t ∈ Ioo first last, |L.curve component t 0| ≤ radius →
    L.curve component t 1 = height ∧ deriv (fun t' => L.curve component t' 0) t ≠ 0

namespace FarArc

variable {L : Link} (F : L.FarArc)

/-- Along the axis the arc turns at the parameters `a` and `b` only, and simply. -/
structure IsTurnPair (a b : ℝ) : Prop where
  first_lt : F.first < a
  lt : a < b
  lt_last : b < F.last
  deriv_eq_zero_iff : ∀ t ∈ Ioo F.first F.last,
    deriv (fun t' => L.curve F.component t' 0) t = 0 ↔ t = a ∨ t = b
  second_left : deriv (deriv fun t' => L.curve F.component t' 0) a ≠ 0
  second_right : deriv (deriv fun t' => L.curve F.component t' 0) b ≠ 0

/-- The arc is high over the ball and turns twice along the axis, so the projections of its bent
turns fold at two parameters alone. -/
def HasTwoTurns : Prop :=
  2 * F.radius < F.height ∧ ∃ a b, F.IsTurnPair a b

/-- The parameter lies on the arc. -/
def OnArc (i : Fin L.numComponents) (t : ℝ) : Prop :=
  i = F.component ∧ ∃ k : ℤ, t + k ∈ Ioo F.first F.last

open Classical in
/-- The link with its far arc turned by the angle `θ`. -/
def swungCurve (i : Fin L.numComponents) (θ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if F.OnArc i t then roll θ (L.curve i t) else L.curve i t

theorem onArc_add_one (i : Fin L.numComponents) (t : ℝ) : F.OnArc i (t + 1) ↔ F.OnArc i t := by
  refine and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨k + 1, ?_⟩, fun ⟨k, hk⟩ => ⟨k - 1, ?_⟩⟩
  · convert hk using 1
    push_cast
    ring
  · convert hk using 1
    push_cast
    ring

theorem periodic_swungCurve (i : Fin L.numComponents) (θ : ℝ) :
    Periodic (F.swungCurve i θ) 1 := fun t => by
  classical
  simp only [swungCurve, F.onArc_add_one, L.periodic i t]

theorem norm_le_of_not_onArc {i : Fin L.numComponents} {t : ℝ} (h : ¬F.OnArc i t) :
    ‖L.curve i t‖ ≤ F.radius :=
  F.norm_le i t fun k hi hk => h ⟨hi, k, hk⟩

theorem lt_norm_of_onArc {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) :
    F.radius < ‖L.curve i t‖ := by
  obtain ⟨rfl, k, hk⟩ := h
  simpa [L.curve_add_int] using F.lt_norm _ hk

theorem norm_swungCurve (i : Fin L.numComponents) (θ t : ℝ) :
    ‖F.swungCurve i θ t‖ = ‖L.curve i t‖ := by
  classical
  unfold swungCurve
  split_ifs <;> simp [norm_roll]

open Classical in
/-- Near every parameter a change of the arc that fixes the axis is no change or a change
throughout. -/
theorem eventually_ite_onArc {β : Type*} {K K' : EuclideanSpace ℝ (Fin 3) → β}
    {i : Fin L.numComponents} (t : ℝ) (h : ∀ x, x 1 = 0 → x 2 = 0 → F.radius ≤ ‖x‖ → K' x = K x) :
    (∀ᶠ t' in 𝓝 t, (if F.OnArc i t' then K' (L.curve i t') else K (L.curve i t')) =
      K (L.curve i t')) ∨ ∀ᶠ t' in 𝓝 t, F.OnArc i t' := by
  by_cases hi : i = F.component
  swap
  · exact .inl (.of_forall fun t' => if_neg fun h => hi h.1)
  subst hi
  set k : ℤ := -⌊t - F.first⌋
  have hk : t + k ∈ Ico F.first (F.first + 1) := by
    constructor <;> simp [k] <;>
      linarith [Int.floor_le (t - F.first), Int.lt_floor_add_one (t - F.first)]
  have hshift : ∀ t', L.curve F.component (t' + k) = L.curve F.component t' :=
    fun t' => L.curve_add_int _ _ _
  -- on the axis the two agree
  have haxis : t + k ∈ ({F.first, F.last} : Set ℝ) → ∀ᶠ t' in 𝓝 t,
      (if F.OnArc F.component t' then K' (L.curve F.component t') else K (L.curve F.component t'))
        = K (L.curve F.component t') := fun hend => by
    filter_upwards [((continuous_add_const (k : ℝ)).tendsto' t _ rfl).eventually
      (F.eventually_on_axis _ hend)] with t' ht'
    simp only [hshift] at ht'
    split_ifs with harc
    · exact h _ ht'.1 ht'.2 (F.lt_norm_of_onArc harc).le
    · rfl
  rcases lt_trichotomy (t + k) F.last with hlt | heq | hgt
  · rcases hk.1.lt_or_eq with hfirst | hfirst
    · refine .inr ?_
      filter_upwards [(continuous_add_const (k : ℝ)).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds hfirst hlt)] with t' ht'
      exact ⟨rfl, k, ht'⟩
    · exact .inl (haxis (.inl hfirst.symm))
  · exact .inl (haxis (.inr heq))
  · refine .inl ?_
    filter_upwards [(continuous_add_const (k : ℝ)).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds hgt hk.2)] with t' ⟨h₁, h₂⟩
    refine if_neg fun ⟨_, m, hm₁, hm₂⟩ => ?_
    have hlo : ((k : ℝ) - 1) < m := by
      linarith [F.last_lt]
    have hhi : (m : ℝ) < k := by linarith
    have h1 : k - 1 < m := by exact_mod_cast hlo
    have h2 : m < k := by exact_mod_cast hhi
    omega

/-- Near every parameter the turned curve is the curve or the turned curve throughout. -/
theorem eventually_swungCurve_eq (i : Fin L.numComponents) (t : ℝ) :
    (∀ᶠ t' in 𝓝 t, ∀ θ, F.swungCurve i θ t' = L.curve i t') ∨
      ∀ᶠ t' in 𝓝 t, ∀ θ, F.swungCurve i θ t' = roll θ (L.curve i t') := by
  classical
  rcases F.eventually_ite_onArc (K := fun x (_ : ℝ) => x) (K' := fun x θ => roll θ x) (i := i) t
    fun x h₁ h₂ _ => funext (roll_eq_self h₁ h₂) with h | h
  · refine .inl (h.mono fun t' ht' θ => ?_)
    rw [swungCurve]
    exact (ite_apply _ _ _ θ).symm.trans (congrFun ht' θ)
  · exact .inr (h.mono fun t' ht' θ => if_pos ht')

theorem contDiff_swungCurve (i : Fin L.numComponents) :
    ContDiff ℝ ∞ (uncurry (F.swungCurve i)) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases F.eventually_swungCurve_eq i z.2 with h | h
  · refine ((L.smooth i).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually h] with w hw
    exact hw w.1
  · refine (contDiff_roll.comp (contDiff_fst.prodMk
      ((L.smooth i).comp contDiff_snd))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually h] with w hw
    exact hw w.1

theorem deriv_swungCurve_ne_zero (i : Fin L.numComponents) (θ t : ℝ) :
    deriv (F.swungCurve i θ) t ≠ 0 := by
  rcases F.eventually_swungCurve_eq i t with h | h
  · rw [EventuallyEq.deriv_eq (show F.swungCurve i θ =ᶠ[𝓝 t] L.curve i from
      h.mono fun t' ht' => ht' θ)]
    exact L.deriv_ne_zero i t
  · rw [EventuallyEq.deriv_eq (show F.swungCurve i θ =ᶠ[𝓝 t] fun t' => roll θ (L.curve i t') from
      h.mono fun t' ht' => ht' θ)]
    intro h0
    refine L.deriv_ne_zero i t ?_
    have hc : HasDerivAt (fun t' => roll θ (L.curve i t')) 0 t := h0 ▸
      ((contDiff_roll.comp (contDiff_const.prodMk (L.smooth i))).differentiable
        (by simp) t).hasDerivAt
    have hu : Differentiable ℝ fun p => roll (-θ) p :=
      (contDiff_roll.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have := (hu (roll θ (L.curve i t))).hasFDerivAt.comp_hasDerivAt t hc
    rw [map_zero, show ((fun p => roll (-θ) p) ∘ fun t' => roll θ (L.curve i t')) = L.curve i from
      funext fun t' => roll_neg_roll θ _] at this
    exact this.deriv

theorem swungCurve_eq_imp (i j : Fin L.numComponents) (θ s t : ℝ)
    (h : F.swungCurve i θ s = F.swungCurve j θ t) : i = j ∧ ∃ k : ℤ, t = s + k := by
  classical
  refine L.eq_imp i j s t ?_
  have hn : ‖L.curve i s‖ = ‖L.curve j t‖ := by
    rw [← F.norm_swungCurve i θ, h, F.norm_swungCurve]
  unfold swungCurve at h
  split_ifs at h with h₁ h₂ h₂
  · simpa [roll_neg_roll] using congrArg (roll (-θ)) h
  · linarith [F.lt_norm_of_onArc h₁, F.norm_le_of_not_onArc h₂]
  · linarith [F.lt_norm_of_onArc h₂, F.norm_le_of_not_onArc h₁]
  · exact h

/-- The link with the far arc turned by an angle. -/
def swung (θ : ℝ) : Link where
  numComponents := L.numComponents
  curve i := F.swungCurve i θ
  smooth i := (F.contDiff_swungCurve i).comp (contDiff_const.prodMk contDiff_id)
  periodic i := F.periodic_swungCurve i θ
  deriv_ne_zero i := F.deriv_swungCurve_ne_zero i θ
  eq_imp i j := F.swungCurve_eq_imp i j θ

theorem swungCurve_zero (i : Fin L.numComponents) : F.swungCurve i 0 = L.curve i := by
  classical
  funext t
  simp [swungCurve, roll_zero]

theorem swungCurve_congr {θ φ : ℝ} (hc : Real.cos θ = Real.cos φ) (hs : Real.sin θ = Real.sin φ)
    (i : Fin L.numComponents) : F.swungCurve i θ = F.swungCurve i φ := by
  classical
  funext t
  simp [swungCurve, roll, hc, hs]

/-- The isotopy that swings the far arc by the angle `β` to its place at the angle `α`. -/
def swing (β α : ℝ) (hc : Real.cos β = Real.cos α) (hs : Real.sin β = Real.sin α) :
    SphereIsotopy L.toSphereLink (F.swung α).toSphereLink where
  curve i s t := (toSphereThree (F.swungCurve i (β * smoothTransition s) t)).1
  norm_curve i s t := mem_sphere_zero_iff_norm.1 (toSphereThree _).2
  smooth i := contDiff_coe_toSphereThree.comp ((F.contDiff_swungCurve i).comp
    ((contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd))
  periodic i s t := by
    dsimp only
    rw [F.periodic_swungCurve i _ t]
  deriv_ne_zero i s t := deriv_coe_toSphereThree_comp_ne_zero
    ((((F.contDiff_swungCurve i).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)) t) (F.deriv_swungCurve_ne_zero i _ t)
  eq_imp i j s t t' h :=
    F.swungCurve_eq_imp i j _ t t' (toSphereThree_injective (Subtype.ext h))
  start_eq i s hs' := by
    funext t
    rw [smoothTransition.zero_of_nonpos hs', mul_zero]
    exact congrArg (fun x => (toSphereThree x).1) (congrFun (F.swungCurve_zero i) t)
  component := Equiv.refl _
  reparam _ := .id
  final_eq i s t hs' := by
    rw [smoothTransition.one_of_one_le hs', mul_one]
    exact congrArg (fun x => (toSphereThree x).1) (congrFun (F.swungCurve_congr hc hs i) t)

theorem avoidsPole_swing (β α : ℝ) (hc : Real.cos β = Real.cos α)
    (hs : Real.sin β = Real.sin α) : (F.swing β α hc hs).AvoidsPole :=
  fun _ _ _ => SphereTurn.toSphereThree_ne_pole _

/-- The swing of the far arc over the rest of the link. -/
def swingOver : SphereIsotopy L.toSphereLink (F.swung Real.pi).toSphereLink :=
  F.swing Real.pi Real.pi rfl rfl

/-- The swing of the far arc under the rest of the link. -/
def swingUnder : SphereIsotopy L.toSphereLink (F.swung Real.pi).toSphereLink :=
  F.swing (-Real.pi) Real.pi (Real.cos_neg _) (by simp)

end FarArc

end Link

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}

/-- The swings of a far arc with two turns over and under the rest of a drawn link have the same
class. -/
def SwingsAgree (cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))) : Prop :=
  ∀ (X : DrawnDiagram) (F : X.link.FarArc), F.HasTwoTurns →
    ∀ (D : LinkDiagram) (V : D.Drawing (F.swung Real.pi)),
    cls X ⟨F.swung Real.pi, D, V⟩
        (SphereIsotopy.trackHom F.swingOver (F.avoidsPole_swing _ _ _ _)) =
      cls X ⟨F.swung Real.pi, D, V⟩
        (SphereIsotopy.trackHom F.swingUnder (F.avoidsPole_swing _ _ _ _))

end ClarkMorrisonWalker

end Canon

end
