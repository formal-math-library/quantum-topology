import Canon.Other.Proofs.Lemmas.Knot.Framing.Turns
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.GenericTimes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CircleWinding
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Framed tangles in the slab

A framing of a tangle is a field along its components that is nowhere tangent and points along the
line of sight, towards the eye, near the ends of the arcs. Over a generic projection it turns some
number of times against the blackboard field: each arc is closed up by the vertical of the
projection, so that the turns of every component are whole numbers.
-/

noncomputable section

open scoped ContDiff Real
open Set Filter Topology Complex Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The unit vector towards the eye of the projection of tangles. -/
def sightVector : E := !₂[0, -1, 0]

/-- The coordinates in which the front projection of tangles is the vertical projection of links,
the eye above. -/
def frontToVertical : E →L[ℝ] E :=
  ((EuclideanSpace.proj (0 : Fin 3)).smulRight !₂[(1 : ℝ), 0, 0]) +
    ((EuclideanSpace.proj (2 : Fin 3)).smulRight !₂[(0 : ℝ), 1, 0]) -
      (EuclideanSpace.proj (1 : Fin 3)).smulRight !₂[(0 : ℝ), 0, 1]

@[simp] lemma frontToVertical_apply (v : E) : frontToVertical v = !₂[v 0, v 2, -v 1] := by
  ext j
  fin_cases j <;> simp [frontToVertical]

/-- The vector `w` modulo the velocity `v`, in coordinates along the blackboard direction of the
front projection and the line of sight. -/
def frontNormalCoord (v w : E) : ℂ :=
  shadowNormalCoord (frontToVertical v) (frontToVertical w) / ((v 0 ^ 2 + v 2 ^ 2 : ℝ) : ℂ)

lemma frontNormalCoord_ne_zero {v w : E} (hv : frontProjection v ≠ 0) (h : ∀ c : ℝ, w ≠ c • v) :
    frontNormalCoord v w ≠ 0 := by
  have hp : 0 < v 0 ^ 2 + v 2 ^ 2 := by
    by_contra hc
    refine hv (Prod.ext ?_ ?_) <;> simp [frontProjection_apply] <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  refine div_ne_zero (shadowNormalCoord_ne_zero (by simpa using hp) fun c e => h c ?_)
    (ofReal_ne_zero.2 hp.ne')
  ext j
  have e0 := congrArg (fun x : E => x 0) e
  have e1 := congrArg (fun x : E => x 1) e
  have e2 := congrArg (fun x : E => x 2) e
  simp at e0 e1 e2 ⊢
  fin_cases j <;> simp <;> assumption

/-- Over a vertical velocity the line of sight is the second coordinate direction. -/
lemma frontNormalCoord_sightVector {v : E} (h0 : v 0 = 0) (h2 : v 2 ≠ 0) :
    frontNormalCoord v sightVector = I := by
  rw [frontNormalCoord, div_eq_iff (ofReal_ne_zero.2 (by rw [h0]; positivity))]
  apply Complex.ext <;> simp [sightVector, h0, -ofReal_pow]

namespace Tangle

variable {n m : ℕ} {T : Tangle n m}

/-- The field `W` frames the curves `γ` of the components of `T` and is the line of sight within
`η` of the ends. -/
structure IsEndFramed (T : Tangle n m) (γ : T.Component → ℝ → E) (η : ℝ)
    (W : T.Component → ℝ → E) : Prop where
  contDiff : ∀ c, ContDiff ℝ ∞ (W c)
  periodic : ∀ i, Periodic (W (.inr i)) 1
  ne_smul : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, W c t ≠ a • deriv (γ c) t
  end_eq : ∀ i (b : Fin 2) t, |t - ((b : ℕ) : ℝ)| < η → W (.inl i) t = sightVector

/-- A smooth family of fields that frames every member of a motion. -/
structure Motion.IsFramed (G : T.Motion) (η : ℝ) (W : T.Component → ℝ × ℝ → E) : Prop where
  contDiff : ∀ c, ContDiff ℝ ∞ (W c)
  member : ∀ u ∈ Icc (0 : ℝ) 1,
    T.IsEndFramed (fun c t => G.curve c (u, t)) η fun c t => W c (u, t)

/-- A component as a loop of normal coordinates: an arc runs through the first half of the period
and the line of sight through the second. -/
def turnLoop (γ W : T.Component → ℝ → E) : T.Component → ℝ → ℂ
  | .inl i, t => if Int.fract t ≤ 1 / 2
      then frontNormalCoord (deriv (γ (.inl i)) (2 * Int.fract t)) (W (.inl i) (2 * Int.fract t))
      else I
  | .inr i, t => frontNormalCoord (deriv (γ (.inr i)) t) (W (.inr i) t)

/-- The turns of the field against the blackboard field of the front projection, summed over the
components, are `F`. -/
def HasTurns (γ W : T.Component → ℝ → E) (F : ℤ) : Prop :=
  ∃ f : T.Component → ℤ, (∀ c, HasLogShift (turnLoop γ W c) (f c)) ∧ ∑ c, f c = F

/-- The turns are unique. -/
lemma HasTurns.unique {γ W : T.Component → ℝ → E} {F F' : ℤ} (h : HasTurns γ W F)
    (h' : HasTurns γ W F') : F = F' := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨f', hf', rfl⟩ := h'
  exact Finset.sum_congr rfl fun c _ => (hf c).unique (hf' c)

variable {γ W : T.Component → ℝ → E} {η : ℝ}

/-- At the ends the velocity of an admitted arc is vertical. -/
lemma Admits.deriv_end_eq_zero (h : T.Admits γ) (i : Fin T.numArcs) (b : Fin 2) :
    deriv (γ (.inl i)) ((b : ℕ) : ℝ) 0 = 0 ∧ deriv (γ (.inl i)) ((b : ℕ) : ℝ) 2 ≠ 0 := by
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  obtain ⟨ε, hε, hv⟩ := h.vertical i b
  have hg := ((h.contDiff (.inl i)).differentiable (by simp) ((b : ℕ) : ℝ)).hasDerivAt
  have hcoord : ∀ j : Fin 3, j ≠ 2 → deriv (γ (.inl i)) ((b : ℕ) : ℝ) j = 0 := by
    intro j hj
    refine (uniqueDiffOn_Icc_zero_one _ hb).eq_deriv _
      (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt _ hg).hasDerivWithinAt) ?_
    refine (hasDerivWithinAt_const _ _ (γ (.inl i) ((b : ℕ) : ℝ) j)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)] with u hu hu'
    have := hv u hu (by simpa [Real.dist_eq] using hu')
    fin_cases j
    exacts [this.1, this.2, absurd rfl hj]
  refine ⟨hcoord 0 (by decide), fun h2 => h.deriv_ne_zero (.inl i) _ hb ?_⟩
  ext j
  by_cases hj : j = 2
  · subst hj; simpa using h2
  · simpa using hcoord j hj

/-- The loop of an arc takes the value `i` at both ends. -/
lemma IsEndFramed.frontNormalCoord_end (hW : T.IsEndFramed γ η W) (hη : 0 < η) (h : T.Admits γ)
    (i : Fin T.numArcs) (b : Fin 2) :
    frontNormalCoord (deriv (γ (.inl i)) ((b : ℕ) : ℝ)) (W (.inl i) ((b : ℕ) : ℝ)) = I := by
  rw [hW.end_eq i b _ (by simpa using hη)]
  exact frontNormalCoord_sightVector (h.deriv_end_eq_zero i b).1 (h.deriv_end_eq_zero i b).2

/-- The loops are nowhere zero over an immersed projection, closed and continuous. -/
lemma IsEndFramed.turnLoop_properties (hW : T.IsEndFramed γ η W) (hη : 0 < η) (h : T.Admits γ)
    (himm : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (deriv (γ c) t) ≠ 0) (c : T.Component) :
    Continuous (turnLoop γ W c) ∧ Periodic (turnLoop γ W c) 1 ∧ ∀ t, turnLoop γ W c t ≠ 0 := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, frontNormalCoord (deriv (γ c) t) (W c t) ≠ 0 := fun t ht =>
    frontNormalCoord_ne_zero (himm c t ht) (hW.ne_smul c t ht)
  have hcont : ∀ s : Set ℝ, (∀ t ∈ s, frontProjection (deriv (γ c) t) ≠ 0) →
      ContinuousOn (fun t => frontNormalCoord (deriv (γ c) t) (W c t)) s := by
    intro s hs
    have hd : Continuous (deriv (γ c)) := (h.contDiff c).continuous_deriv (by simp)
    refine (continuous_shadowNormalCoord.comp ((frontToVertical.continuous.comp hd).prodMk
      (frontToVertical.continuous.comp (hW.contDiff c).continuous))).continuousOn.div
      (continuous_ofReal.comp ?_).continuousOn fun t ht e => hs t ht ?_
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hd).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hd).pow 2)
    · rw [ofReal_eq_zero] at e
      refine Prod.ext ?_ ?_ <;> simp [frontProjection_apply] <;>
        nlinarith [sq_nonneg (deriv (γ c) t 0), sq_nonneg (deriv (γ c) t 2)]
  rcases c with i | i
  · have h0 := hW.frontNormalCoord_end hη h i 0
    have h1 := hW.frontNormalCoord_end hη h i 1
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at h0 h1
    refine ⟨?_, fun t => ?_, fun t => ?_⟩
    · refine ContinuousOn.comp_fract'' (f := fun s : ℝ => if s ≤ 1 / 2
        then frontNormalCoord (deriv (γ (.inl i)) (2 * s)) (W (.inl i) (2 * s)) else I) ?_ ?_
      · refine ContinuousOn.if ?_ ?_ continuousOn_const
        · rintro s ⟨-, hs⟩
          rw [show {a : ℝ | a ≤ 1 / 2} = Iic (1 / 2) from rfl, frontier_Iic] at hs
          rw [mem_singleton_iff.1 hs, show (2 : ℝ) * (1 / 2) = 1 by norm_num, h1]
        · refine (hcont (Icc 0 1) (himm _)).comp (by fun_prop) fun s hs => ?_
          rw [show {a : ℝ | a ≤ 1 / 2} = Iic (1 / 2) from rfl, closure_Iic] at hs
          exact ⟨by linarith [hs.1.1], by linarith [hs.2.out]⟩
      · norm_num [h0]
    · simp [turnLoop, Int.fract_add_one]
    · simp only [turnLoop]
      split_ifs with hle
      · exact hne _ ⟨by linarith [Int.fract_nonneg t], by linarith⟩
      · exact I_ne_zero
  · have hp : ∀ (k : ℤ) t, turnLoop γ W (.inr i) (t + k) = turnLoop γ W (.inr i) t := fun k t => by
      simp only [turnLoop, ← deriv_comp_add_const,
        show (fun x => γ (.inr i) (x + k)) = γ (.inr i) from
          funext fun x => h.add_period (c := .inr i) (k := k) trivial x]
      rw [show W (.inr i) (t + k) = W (.inr i) t by simpa using (hW.periodic i).int_mul k t]
    have hfr : ∀ t, turnLoop γ W (.inr i) t = turnLoop γ W (.inr i) (Int.fract t) := fun t => by
      rw [← hp ⌊t⌋ (Int.fract t), Int.fract_add_floor]
    refine ⟨?_, fun t => by simpa using hp 1 t, fun t => ?_⟩
    · refine continuousOn_univ.1 (hcont univ fun t _ => ?_)
      have := h.add_period (c := .inr i) (k := ⌊t⌋) trivial
      rw [← Int.fract_add_floor t, ← deriv_comp_add_const,
        show (fun x => γ (.inr i) (x + ⌊t⌋)) = γ (.inr i) from funext this]
      exact himm _ _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    · rw [hfr]
      exact hne _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- Over an immersed projection a framing turns some number of times. -/
theorem IsEndFramed.exists_hasTurns (hW : T.IsEndFramed γ η W) (hη : 0 < η) (h : T.Admits γ)
    (himm : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (deriv (γ c) t) ≠ 0) :
    ∃ F, HasTurns γ W F := by
  choose f hf using fun c => exists_hasLogShift
    (hW.turnLoop_properties hη h himm c).1 (hW.turnLoop_properties hη h himm c).2.1
    (hW.turnLoop_properties hη h himm c).2.2
  exact ⟨_, f, hf, rfl⟩

end Tangle

end Canon
