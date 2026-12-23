/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InstantonFloer.Closed.HessianCovariance
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformDecay

/-!
# Bounds in one gauge from bounds in local gauges

The interior estimate bounds all derivatives of a solution near each time in a gauge that may
depend on the time.  A gauge transformation is one order smoother than the connections it relates.
So on a half line on which the solution, in one gauge, stays near a connection with a gap, the
square mean of the velocity falls exponentially and each order of bounds in that gauge gives the
exponential decay of the velocity in the next one, which in turn bounds the connections there.

## Main results

* `FarTopology.InstantonClosed.exists_norm_iteratedDeriv_gauge_le`: the gain of an order.
* `FarTopology.InstantonClosed.exists_velocity_decay_atTop`, `exists_velocity_decay_atBot`: the
  decay of all derivatives of the velocity in one gauge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The derivatives along the frame are additive in differences. -/
theorem iteratedDeriv_sub_apply (e : OrientedFrame o) (w : List (Fin 3)) {f g : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (x : M) :
    e.iteratedDeriv w (f - g) x = e.iteratedDeriv w f x - e.iteratedDeriv w g x := by
  have h := congrFun (iteratedDeriv_add e w (f := f - g) (g := g) (hf.sub hg) hg) x
  simp only [Pi.sub_apply, sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- The derivatives along the frame commute with conjugation. -/
theorem iteratedDeriv_star (e : OrientedFrame o) (w : List (Fin 3)) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    e.iteratedDeriv w (fun x => star (f x)) = fun x => star (e.iteratedDeriv w f x) := by
  induction w with
  | nil => rfl
  | cons a v ih =>
    show e.deriv a (e.iteratedDeriv v _) = _
    rw [ih]
    funext x
    exact e.deriv_star a ((e.contMDiff_iteratedDeriv v hf x).mdifferentiableAt (by simp))

/-- The derivatives of a product of two functions bounded with their derivatives up to an
order. -/
theorem norm_iteratedDeriv_mul_le (e : OrientedFrame o) (n : ℕ) :
    ∀ {f g : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      ∀ {R S : ℝ}, (∀ v : List (Fin 3), v.length ≤ n → ∀ x, ‖e.iteratedDeriv v f x‖ ≤ R) →
        (∀ v : List (Fin 3), v.length ≤ n → ∀ x, ‖e.iteratedDeriv v g x‖ ≤ S) →
          ∀ w : List (Fin 3), w.length ≤ n → ∀ x,
            ‖e.iteratedDeriv w (fun y => f y * g y) x‖ ≤ 2 ^ n * (R * S) := by
  induction n with
  | zero =>
    intro f g _ _ R S hR hS w hw x
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    show ‖f x * g x‖ ≤ _
    rw [norm_mul, pow_zero, one_mul]
    exact mul_le_mul (hR [] le_rfl x) (hS [] le_rfl x) (norm_nonneg _)
      ((norm_nonneg _).trans (hR [] le_rfl x))
  | succ n ih =>
    intro f g hf hg R S hR hS w hw x
    have hR' : ∀ v : List (Fin 3), v.length ≤ n → ∀ y, ‖e.iteratedDeriv v f y‖ ≤ R :=
      fun v hv => hR v (hv.trans n.le_succ)
    have hS' : ∀ v : List (Fin 3), v.length ≤ n → ∀ y, ‖e.iteratedDeriv v g y‖ ≤ S :=
      fun v hv => hS v (hv.trans n.le_succ)
    have h0 : 0 ≤ 2 ^ n * (R * S) :=
      (norm_nonneg _).trans (ih hf hg hR' hS' [] (Nat.zero_le n) x)
    rcases List.eq_nil_or_concat w with rfl | ⟨v, i, rfl⟩
    · refine (ih hf hg hR' hS' [] (Nat.zero_le n) x).trans ?_
      rw [pow_succ', mul_assoc]
      linarith
    have hv : v.length ≤ n := by simpa [List.concat_eq_append] using hw
    have hd : (e.deriv i fun y => f y * g y) =
        fun y => e.deriv i f y * g y + f y * e.deriv i g y := funext fun y =>
      (e.deriv_fun_mul i ((hf y).mdifferentiableAt (by simp))
        ((hg y).mdifferentiableAt (by simp))).trans (add_comm _ _)
    rw [List.concat_eq_append, iteratedDeriv_append_singleton, hd, iteratedDeriv_add e v
      (contMDiff_mul_quaternion (e.contMDiff_deriv i hf) hg)
      (contMDiff_mul_quaternion hf (e.contMDiff_deriv i hg))]
    refine (norm_add_le _ _).trans ((add_le_add
      (ih (e.contMDiff_deriv i hf) hg (R := R) (fun u hu y => ?_) hS' v hv x)
      (ih hf (e.contMDiff_deriv i hg) (S := S) hR' (fun u hu y => ?_) v hv x)).trans_eq
        (by ring)) <;>
      rw [← iteratedDeriv_append_singleton]
    exacts [hR (u ++ [i]) (by simp; omega) y, hS (u ++ [i]) (by simp; omega) y]

/-- **A gauge transformation gains an order**: its derivatives up to one more than a given order
are bounded in terms of those up to that order of a connection and of its transform. -/
theorem exists_norm_iteratedDeriv_gauge_le (e : OrientedFrame o) (n : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ gaugeGroup M, ∀ A : Form M, IsConnection A →
      (∀ v : List (Fin 3), v.length ≤ n → ∀ i x, ‖e.iteratedDeriv v (A i) x‖ ≤ R) →
      (∀ v : List (Fin 3), v.length ≤ n → ∀ i x,
        ‖e.iteratedDeriv v (gaugeTransform e g A i) x‖ ≤ R) →
        ∀ w : List (Fin 3), w.length ≤ n + 1 → ∀ x, ‖e.iteratedDeriv w g x‖ ≤ C := by
  induction n with
  | zero =>
    refine ⟨max 1 (2 * R), le_max_of_le_left zero_le_one, fun g hg A hA hA0 hg0 w hw x => ?_⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨v, i, rfl⟩
    · exact (hg.2 x).trans_le (le_max_left _ _)
    obtain rfl : v = [] :=
      List.length_eq_zero_iff.1 (Nat.le_zero.1 (by simpa [List.concat_eq_append] using hw))
    show ‖e.deriv i g x‖ ≤ _
    rw [deriv_eq_of_gaugeTransform hg A]
    refine (norm_sub_le _ _).trans (le_trans ?_ (le_max_right _ _))
    rw [norm_mul, norm_mul, hg.2 x, one_mul, mul_one, two_mul]
    exact add_le_add (hg0 [] le_rfl i x) (hA0 [] le_rfl i x)
  | succ n ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨max C (2 ^ (n + 1) * (C * R) + 2 ^ (n + 1) * (R * C)), le_max_of_le_left hC,
      fun g hg A hA hA0 hg0 w hw x => ?_⟩
    have hgC := ih g hg A hA (fun v hv => hA0 v (hv.trans n.le_succ))
      (fun v hv => hg0 v (hv.trans n.le_succ))
    rcases List.eq_nil_or_concat w with rfl | ⟨v, i, rfl⟩
    · exact (hgC [] (Nat.zero_le _) x).trans (le_max_left _ _)
    have hv : v.length ≤ n + 1 := by simpa [List.concat_eq_append] using hw
    have hgA := isConnection_gaugeTransform e hg hA
    have hd : e.deriv i g = (fun y => g y * gaugeTransform e g A i y) - fun y => A i y * g y :=
      funext fun y => deriv_eq_of_gaugeTransform hg A i y
    rw [List.concat_eq_append, iteratedDeriv_append_singleton, hd, iteratedDeriv_sub_apply e v
      (contMDiff_mul_quaternion hg.1 (hgA i).1) (contMDiff_mul_quaternion (hA i).1 hg.1)]
    refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans (le_max_right _ _))
    · exact norm_iteratedDeriv_mul_le e _ hg.1 (hgA i).1 hgC (fun u hu => hg0 u hu i) v hv x
    · exact norm_iteratedDeriv_mul_le e _ (hA i).1 hg.1 (fun u hu => hA0 u hu i) hgC v hv x

/-- The gauge transform of a smooth path is smooth, with the conjugate velocity. -/
theorem isSmoothPath_gaugeTransform {e : OrientedFrame o} {A : ℝ → Form M} (hA : IsSmoothPath A)
    {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) :
    IsSmoothPath (fun t => gaugeTransform e g (A t)) ∧
      ∀ t i x, formVelocity (fun t => gaugeTransform e g (A t)) t i x =
        star (g x) * formVelocity A t i x * g x := by
  have hinv := inv_eq_star_of_mem_gaugeGroup hg
  have hsg := (star_mem_gaugeGroup hg).1
  have hc : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      IsSmoothFamily fun (_ : ℝ) (x : M) => f x := fun hf => hf.comp contMDiff_snd
  refine ⟨fun a => ?_, fun t i x => ?_⟩
  · have h' : IsSmoothFamily fun t x =>
        star (g x) * A t a x * g x + star (g x) * e.deriv a g x :=
      (contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
        ((hc hsg).prodMk_space (hA a))).prodMk_space (hc hg.1))).add
          (hc (contMDiff_mul_quaternion hsg (e.contMDiff_deriv a hg.1)))
    show ContMDiff _ _ _ fun p : ℝ × M =>
      (g p.2)⁻¹ * A p.1 a p.2 * g p.2 + (g p.2)⁻¹ * e.deriv a g p.2
    simp only [hinv]
    exact h'
  · have h := ((((contDiff_time (hA i) x).differentiable (by simp) t).hasDerivAt.const_mul
      (g x)⁻¹).mul_const (g x)).add_const ((g x)⁻¹ * e.deriv i g x)
    rw [← hinv x]
    exact h.deriv

/-- The iterated velocities of a path in a fixed gauge are the conjugates. -/
theorem formVelocity_iterate_gaugeTransform {e : OrientedFrame o} {A : ℝ → Form M}
    (hA : IsSmoothPath A) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (k : ℕ) :
    formVelocity^[k + 1] (fun t => gaugeTransform e g (A t)) =
      fun t i x => star (g x) * formVelocity^[k + 1] A t i x * g x := by
  induction k with
  | zero =>
    funext t i x
    exact (isSmoothPath_gaugeTransform hA hg).2 t i x
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t i x
    rw [Function.iterate_succ_apply' formVelocity (k + 1) A]
    exact ((hasDerivAt_formVelocity (isSmoothPath_formVelocity_iterate hA (k + 1)) t i
      x).const_mul (star (g x))).mul_const (g x) |>.deriv

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- **The velocity in a gauge one order up from the connection.**  If near a time all derivatives
are bounded in some gauge and the square mean of the velocity is small, then in any gauge in which
the derivatives of the connection up to an order are bounded at that time, those of each velocity
up to one order more are small. -/
theorem exists_norm_iteratedDeriv_velocity_gauge_le (e : OrientedFrame o)
    (B : ℕ → List (Fin 3) → ℝ) (n : ℕ) (R : ℝ) {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, ∀ t E : ℝ, 0 < E → E ≤ K →
        (∀ v : List (Fin 3), v.length ≤ n → ∀ i x,
          ‖e.iteratedDeriv v (gaugeTransform e g (A t) i) x‖ ≤ R) →
        (∀ s ∈ Icc t (t + 1), ∀ k u i x,
          ‖e.iteratedDeriv u (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤
            B k u) →
        (∀ s ∈ Icc t (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ H * E ^ 24) →
          ∀ w : List (Fin 3), w.length ≤ n + 1 → ∀ i x, ‖e.iteratedDeriv w
            (formVelocity^[k + 1] (fun r => gaugeTransform e g (A r)) t i) x‖ ≤ C * E := by
  choose D hD hD' using fun w =>
    exists_norm_iteratedDeriv_velocity_le e (fun j => B (j + 1)) k w hH hK
  set W := (List.finite_length_le (Fin 3) (n + 1)).toFinset
  have hW : ∀ {f : List (Fin 3) → ℝ} (v : List (Fin 3)), v.length ≤ n + 1 →
      f v ≤ ∑ u ∈ W, |f u| := fun {f} v hv => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun u => |f u|) (fun u _ => abs_nonneg _)
      ((List.finite_length_le (Fin 3) (n + 1)).mem_toFinset.2 hv))
  set D' := ∑ w ∈ W, |D w|
  obtain ⟨U, hU, hU'⟩ := exists_norm_iteratedDeriv_gauge_le e n (max R (∑ w ∈ W, |B 0 w|))
  refine ⟨2 ^ (n + 1) * (2 ^ (n + 1) * (U * D') * U), by positivity,
    fun A hA hA' g hg h hh t E hE hEK hR hB hmean w hw i x => ?_⟩
  set A' := fun r => gaugeTransform e h (A r) with hA'def
  have hs : IsSmoothPath A' := (isSmoothPath_gaugeTransform hA hh).1
  have hv := formVelocity_iterate_gaugeTransform (e := e) hA hh
  have hl2 : ∀ s, l2Inner e (formVelocity A' s) (formVelocity A' s) =
      l2Inner e (formVelocity A s) (formVelocity A s) := fun s => by
    refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun a _ => ?_)
    have h1 := congrFun (congrFun (congrFun (hv 0) s) a) y
    simp only [zero_add, Function.iterate_one] at h1
    rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_star_mul_mul hh]
  -- the transition between the two gauges
  set u := fun y => star (h y) * g y
  have hu : u ∈ gaugeGroup M := mul_mem_gaugeGroup (star_mem_gaugeGroup hh) hg
  have hgu : ∀ r, gaugeTransform e g (A r) = gaugeTransform e u (A' r) := fun r => by
    rw [hA'def, ← gaugeTransform_mul e hh hu]
    congr 1
    funext y
    simp only [u, ← mul_assoc, mul_star_of_mem_gaugeGroup hh, one_mul]
  have huw := hU' u hu (A' t) (isConnection_gaugeTransform e hh (hA' t))
    (fun v hv a y => ((hB t ⟨le_rfl, (lt_add_one t).le⟩ 0 v a y).trans
      (hW (f := B 0) v (hv.trans n.le_succ))).trans (le_max_right _ _))
    (fun v hv a y => by
      rw [← hgu t]
      exact (hR v hv a y).trans (le_max_left _ _))
  have hvA' : ∀ v : List (Fin 3), v.length ≤ n + 1 → ∀ y,
      ‖e.iteratedDeriv v (formVelocity^[k + 1] A' t i) y‖ ≤ D' * E := fun v hv y =>
    (hD' v A' hs t E hE hEK (fun s hs' j => hB s hs' (j + 1))
      (fun s hs' => (hl2 s).trans_le (hmean s hs')) i y).trans
      (mul_le_mul_of_nonneg_right (hW (f := D) v hv) hE.le)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (formVelocity^[k + 1] A' t i) :=
    contMDiff_slice (isSmoothPath_formVelocity_iterate hs (k + 1) i) t
  have hsu := (star_mem_gaugeGroup hu).1
  have hrw : formVelocity^[k + 1] (fun r => gaugeTransform e g (A r)) t i =
      fun y => star (u y) * formVelocity^[k + 1] A' t i y * u y := by
    rw [funext hgu, formVelocity_iterate_gaugeTransform hs hu]
  rw [hrw]
  refine (norm_iteratedDeriv_mul_le e _ (contMDiff_mul_quaternion hsu hf) hu.1
    (norm_iteratedDeriv_mul_le e _ hsu hf (R := U) (fun v hv y => ?_) hvA') huw w hw
      x).trans_eq (by ring)
  rw [iteratedDeriv_star e v hu.1, Quaternion.norm_star]
  exact huw v hv y

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A curve with exponentially small speed moves by the difference of the antiderivatives. -/
theorem norm_sub_le_of_exp_speed {c c' : ℝ → ℍ[ℝ]} {p q κ s₀ C : ℝ} (hκ : κ ≠ 0) (hpq : p ≤ q)
    (hc : ∀ t ∈ Icc p q, HasDerivAt c (c' t) t)
    (hb : ∀ t ∈ Icc p q, ‖c' t‖ ≤ C * Real.exp (κ * (t - s₀))) :
    ‖c q - c p‖ ≤ C / κ * (Real.exp (κ * (q - s₀)) - Real.exp (κ * (p - s₀))) := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => c t - c p) (f' := c')
    (B := fun t => C / κ * (Real.exp (κ * (t - s₀)) - Real.exp (κ * (p - s₀))))
    (B' := fun t => C * Real.exp (κ * (t - s₀)))
    (fun t ht => ((hc t ht).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun t ht => ((hc t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt) (by simp)
    (fun t => ?_) (fun t ht => hb t (Ico_subset_Icc_self ht)) (right_mem_Icc.2 hpq)
  refine ((((((hasDerivAt_id t).sub_const s₀).const_mul κ).exp).sub_const _).const_mul
    (C / κ)).congr_deriv ?_
  simp only [id_eq]
  field_simp

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **Bootstrap over a family of paths**: if bounds of each velocity by a weight bound the
connections in the same order, and the velocity in each order is small by the weight wherever the
connections are bounded in the order below, then all orders of the connections are bounded and
those of the velocities small, with bounds that do not depend on the path. -/
theorem exists_jets_bound_of_step {ι : Type*} {e : OrientedFrame o} {A : ι → ℝ → Form M}
    {S : ι → Set ℝ} {E : ι → ℝ → ℝ} {R : ℝ}
    (hbase : ∀ a, ∀ t ∈ S a, ∀ i x, ‖A a t i x‖ ≤ R)
    (hint : ∀ (w : List (Fin 3)) (C : ℝ), ∃ G : ℝ, ∀ a,
      (∀ t ∈ S a, ∀ i x, ‖e.iteratedDeriv w (formVelocity (A a) t i) x‖ ≤ C * E a t) →
        ∀ t ∈ S a, ∀ i x, ‖e.iteratedDeriv w (A a t i) x‖ ≤ G)
    (hstep : ∀ (n : ℕ) (R : ℝ) (k : ℕ), ∃ C : ℝ, ∀ a, ∀ t ∈ S a,
      (∀ v : List (Fin 3), v.length ≤ n → ∀ i x, ‖e.iteratedDeriv v (A a t i) x‖ ≤ R) →
        ∀ w : List (Fin 3), w.length ≤ n + 1 → ∀ i x,
          ‖e.iteratedDeriv w (formVelocity^[k + 1] (A a) t i) x‖ ≤ C * E a t) :
    (∀ w, ∃ C : ℝ, ∀ a, ∀ t ∈ S a, ∀ i x, ‖e.iteratedDeriv w (A a t i) x‖ ≤ C) ∧
      ∀ j w, ∃ C : ℝ, ∀ a, ∀ t ∈ S a, ∀ i x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] (A a) t i) x‖ ≤ C * E a t := by
  have key : ∀ n : ℕ, ∃ R', ∀ a, ∀ t ∈ S a, ∀ v : List (Fin 3), v.length ≤ n → ∀ i x,
      ‖e.iteratedDeriv v (A a t i) x‖ ≤ R' := by
    intro n
    induction n with
    | zero =>
      exact ⟨R, fun a t ht v hv i x => by
        obtain rfl : v = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hv)
        exact hbase a t ht i x⟩
    | succ n ih =>
      obtain ⟨R', hR'⟩ := ih
      obtain ⟨C, hC⟩ := hstep n R' 0
      choose G hG using fun v => hint v C
      refine ⟨∑ v ∈ (List.finite_length_le (Fin 3) (n + 1)).toFinset, |G v|,
        fun a t ht v hv i x => ((hG v a (fun s hs i y => hC a s hs (hR' a s hs) v hv i y)
          t ht i x).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun v => |G v|)
            (fun v _ => abs_nonneg _)
            ((List.finite_length_le (Fin 3) (n + 1)).mem_toFinset.2 hv))⟩
  refine ⟨fun w => ?_, fun j w => ?_⟩
  · obtain ⟨R', hR'⟩ := key w.length
    exact ⟨R', fun a t ht => hR' a t ht w le_rfl⟩
  · obtain ⟨R', hR'⟩ := key w.length
    obtain ⟨C, hC⟩ := hstep w.length R' j
    exact ⟨C, fun a t ht => hC a t ht (hR' a t ht) w (Nat.le_succ _)⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- Bootstrap: if the velocity in each order is small by an integrable weight wherever the
connections are bounded in the order below, all orders of the velocity are small. -/
theorem exists_velocity_small_of_step {e : OrientedFrame o} {A : ℝ → Form M} (hA : IsSmoothPath A)
    {S : Set ℝ} {t₀ R L : ℝ} {E : ℝ → ℝ}
    (hbase : ∀ t ∈ S, ∀ i x, ‖A t i x‖ ≤ R)
    (hint : ∀ (c c' : ℝ → ℍ[ℝ]) (C : ℝ), (∀ t, HasDerivAt c (c' t) t) →
      (∀ t ∈ S, ‖c' t‖ ≤ C * E t) → ∀ t ∈ S, ‖c t - c t₀‖ ≤ C * L)
    (hstep : ∀ (n : ℕ) (R : ℝ) (k : ℕ), ∃ C : ℝ, ∀ t ∈ S,
      (∀ v : List (Fin 3), v.length ≤ n → ∀ i x, ‖e.iteratedDeriv v (A t i) x‖ ≤ R) →
        ∀ w : List (Fin 3), w.length ≤ n + 1 → ∀ i x,
          ‖e.iteratedDeriv w (formVelocity^[k + 1] A t i) x‖ ≤ C * E t) :
    ∀ j w, ∃ C, ∀ t ∈ S, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤ C * E t := by
  refine fun j w => Exists.imp (fun C hC t ht i x => hC () t ht i x)
    ((exists_jets_bound_of_step (A := fun _ : Unit => A) (S := fun _ => S) (E := fun _ => E)
      (fun _ => hbase) (fun v C => ?_)
      (fun n R k => Exists.imp (fun C hC _ => hC) (hstep n R k))).2 j w)
  choose G hG using fun i : Fin 3 => isCompact_univ.exists_bound_of_continuousOn
    (e.contMDiff_iteratedDeriv v (contMDiff_slice (hA i) t₀)).continuous.continuousOn
  refine ⟨(∑ i, |G i|) + C * L, fun _ hb t ht i x => ?_⟩
  have h1 := hint (fun s => e.iteratedDeriv v (A s i) x)
    (fun s => e.iteratedDeriv v (formVelocity A s i) x) C
    (fun s => hasDerivAt_iteratedDeriv_family e (hA i) v s x) (fun s hs => hb s hs i x) t ht
  have h2 : ‖e.iteratedDeriv v (A t₀ i) x‖ ≤ ∑ i, |G i| :=
    ((hG i x trivial).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |G i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  linarith [norm_le_norm_add_norm_sub' (e.iteratedDeriv v (A t i) x)
    (e.iteratedDeriv v (A t₀ i) x)]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A connection is bounded. -/
theorem exists_norm_connection_le {γ : Form M} (hγ : IsConnection γ) :
    ∃ G, ∀ i x, ‖γ i x‖ ≤ G := by
  choose G hG using fun i =>
    isCompact_univ.exists_bound_of_continuousOn (hγ i).1.continuous.continuousOn
  exact ⟨∑ i, |G i|, fun i x => ((hG i x trivial).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |G i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))⟩

variable {e : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Bounds of all derivatives in some gauge bound the velocity, its derivative in time and its
covariant derivative, none of which changes with the gauge. -/
theorem exists_velocity_le_of_gauge (B : ℕ → List (Fin 3) → ℝ) :
    ∃ L, ∀ A : ℝ → Form M, IsSmoothPath A → ∀ h ∈ gaugeGroup M, ∀ t,
      (∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (A r)) t i) x‖ ≤ B k u) →
      (∀ i x, ‖formVelocity A t i x‖ ≤ L) ∧
        (∀ i x, ‖formVelocity (formVelocity A) t i x‖ ≤ L) ∧
          ∀ i j x, ‖covDeriv e (A t) (formVelocity A t i) j x‖ ≤ L := by
  refine ⟨|B 1 []| + |B 2 []| + ∑ j, |B 1 [j]| + 2 * (|B 0 []| * |B 1 []|),
    fun A hA h hh t hB => ?_⟩
  have h0 : 0 ≤ |B 1 []| := abs_nonneg _
  have h1 : 0 ≤ |B 2 []| := abs_nonneg _
  have h2 : 0 ≤ ∑ j, |B 1 [j]| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h3 : 0 ≤ 2 * (|B 0 []| * |B 1 []|) := by positivity
  have hv := fun k i x => congrFun (congrFun
    (congrFun (formVelocity_iterate_gaugeTransform (e := e) hA hh k) t) i) x
  have hn : ∀ k i x, ‖formVelocity^[k + 1] A t i x‖ ≤ |B (k + 1) []| := fun k i x => by
    rw [← norm_star_mul_mul hh x, ← hv]
    exact (hB (k + 1) [] i x).trans (le_abs_self _)
  refine ⟨fun i x => (hn 0 i x).trans (by linarith), fun i x => (hn 1 i x).trans (by linarith),
    fun i j x => ?_⟩
  rw [← norm_star_mul_mul hh x]
  show ‖star (h x) * (e.deriv j (formVelocity A t i) x + ⁅A t j x, formVelocity A t i x⁆) * h x‖ ≤ _
  rw [← deriv_conj_add_lie e hh (A t) (contMDiff_slice (isSmoothPath_formVelocity hA i) t) j x]
  have hw : (fun y => star (h y) * formVelocity A t i y * h y) =
      formVelocity^[1] (fun r => gaugeTransform e h (A r)) t i := funext fun y => (hv 0 i y).symm
  rw [hw, show star (h x) * formVelocity A t i x * h x =
    formVelocity^[1] (fun r => gaugeTransform e h (A r)) t i x from congrFun hw x, Ring.lie_def]
  have hd := ((hB 1 [j] i x).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |B 1 [j]|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))
  have hp := mul_le_mul ((hB 0 [] j x).trans (le_abs_self _))
    ((hB 1 [] i x).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  have hq : ∀ p q : ℍ[ℝ], ‖p‖ * ‖q‖ ≤ |B 0 []| * |B 1 []| →
      ‖p * q - q * p‖ ≤ 2 * (|B 0 []| * |B 1 []|) := fun p q hpq => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖q‖, ← two_mul]
    exact mul_le_mul_of_nonneg_left hpq zero_le_two
  refine (norm_add_le _ _).trans (le_trans (add_le_add hd (hq _ _ hp)) ?_)
  linarith

omit [T2Space M] [ConnectedSpace M] in
/-- A solution of the flow equation stays one in a fixed gauge, with the same energy density. -/
theorem formVelocity_gaugeTransform {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {t : ℝ}
    (hflow : formVelocity A t = vectorField P π (A t)) :
    formVelocity (fun t => gaugeTransform e g (A t)) t =
        vectorField P π (gaugeTransform e g (A t)) ∧
      l2Inner e (formVelocity (fun t => gaugeTransform e g (A t)) t)
        (formVelocity (fun t => gaugeTransform e g (A t)) t) =
        l2Inner e (formVelocity A t) (formVelocity A t) := by
  have hv := (isSmoothPath_gaugeTransform (e := e) hA hg).2 t
  refine ⟨funext fun i => funext fun x => ?_, ?_⟩
  · rw [hv, hflow]
    simp only [vectorField, Pi.add_apply, starCurvature_gaugeTransform e hg (hA' t),
      P.gradient_gaugeTransform π hg (hA' t), mul_add, add_mul]
  · refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun i _ => ?_)
    rw [hv, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_star_mul_mul hg]

/-- **Decay at plus infinity in one gauge from bounds in local gauges.**  A solution that in one
gauge stays on a half line near a connection with a gap, with small speed, and near each of these
times has all derivatives bounded in some gauge, has in the first gauge exponentially decaying
velocity in every order. -/
theorem exists_velocity_decay_atTop {γ : Form M} {C₀ : ℝ} (hγ : IsConnection γ) (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C₀ * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ R > 0, ∃ δ > 0, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ g ∈ gaugeGroup M, ∀ a, (∀ q ∈ Ici a, formVelocity A q = vectorField P π (A q)) →
        (∀ q ∈ Ici a, ∀ i x,
          ‖gaugeTransform e g (A q) i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R) →
        ∀ B : ℕ → List (Fin 3) → ℝ, (∀ t ∈ Ici a, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1),
          ∀ k u i x, ‖e.iteratedDeriv u
            (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ B k u) →
          ∀ j w, ∃ C, ∀ t ≥ a, ∀ i x, ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun r => gaugeTransform e g (A r)) t i) x‖ ≤
              C * Real.exp (-δ * (t - a)) := by
  obtain ⟨R, hR, r, hr, hdec⟩ := exists_decay_atTop_near hγ hC₀ hgap
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨G, hG⟩ := exists_norm_connection_le hγ
  refine ⟨R, hR, r / 24, by positivity, fun A hA hA' g hg a hflow hnear B hwin => ?_⟩
  set H := 3 * R * R * (Manifold.frameVolume e.toFun).real univ
  set A' := fun s => gaugeTransform e g (A s) with hA'def
  have hA's := (isSmoothPath_gaugeTransform (e := e) hA hg).1
  have hv : ∀ s i x, ‖formVelocity A' s i x‖ = ‖formVelocity A s i x‖ := fun s i x => by
    rw [(isSmoothPath_gaugeTransform hA hg).2, norm_star_mul_mul hg]
  have hl2 := hdec A' hA's (fun s => isConnection_gaugeTransform e hg (hA' s)) a
    (fun s hs => (formVelocity_gaugeTransform hA hA' hg (hflow s (Ioi_subset_Ici_self hs))).1)
    fun q hq i x => ⟨(hnear q hq i x).1, (hv q i x).trans_le (hnear q hq i x).2⟩
  refine exists_velocity_small_of_step hA's (S := Ici a) (R := R + G) (t₀ := a) (L := 24 / r)
    (E := fun t => Real.exp (-(r / 24) * (t - a)))
    (fun t ht i x => (norm_le_norm_add_norm_sub' _ (γ i x)).trans
      (by linarith [(hnear t ht i x).1, hG i x]))
    (fun c c' C hc hb t ht => ?_) fun n R' k => ?_
  · have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hb a self_mem_Ici)) (Real.exp_pos _)
    refine (norm_sub_le_of_exp_speed (neg_ne_zero.2 (by positivity)) ht (fun s _ => hc s)
      fun s hs => hb s hs.1).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (a := 24 / r) (by positivity)
          (sub_le_self 1 (Real.exp_pos (-(r / 24) * (t - a))).le)) hC))
    rw [sub_self a, mul_zero, Real.exp_zero]
    field_simp
    ring
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedDeriv_velocity_gauge_le e B n R' (H := H) (K := 1)
    (by positivity) zero_le_one k
  refine ⟨C, fun t ht hbd => ?_⟩
  obtain ⟨h, hh, hB⟩ := hwin t ht
  refine hC A hA hA' g hg h hh t _ (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (by nlinarith [show a ≤ t from ht])) hbd hB fun s hs => ?_
  have hsa : s ∈ Ici a := le_trans ht hs.1
  rw [← (formVelocity_gaugeTransform hA hA' hg (hflow s hsa)).2, ← exp_neg_eq_pow]
  refine (hl2 s hsa).trans (mul_le_mul ((le_abs_self _).trans (abs_l2Inner_le hR.le
    (fun i x => ?_) fun i x => ?_)) (Real.exp_le_exp.2 (by nlinarith [hs.1])) (Real.exp_pos _).le
      (by positivity)) <;>
    exact (hv a i x).trans_le (hnear a self_mem_Ici i x).2

/-- **Decay at minus infinity in one gauge from bounds in local gauges.** -/
theorem exists_velocity_decay_atBot {γ : Form M} {C₀ : ℝ} (hγ : IsConnection γ) (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C₀ * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ R > 0, ∃ δ > 0, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ g ∈ gaugeGroup M, ∀ b, (∀ q ∈ Iic b, formVelocity A q = vectorField P π (A q)) →
        (∀ q ∈ Iic b, ∀ i x,
          ‖gaugeTransform e g (A q) i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R) →
        ∀ B : ℕ → List (Fin 3) → ℝ, (∀ t ∈ Iic (b - 1), ∃ h ∈ gaugeGroup M,
          ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
            (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ B k u) →
          ∀ j w, ∃ C, ∀ t ≤ b - 1, ∀ i x, ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun r => gaugeTransform e g (A r)) t i) x‖ ≤
              C * Real.exp (-δ * (b - 1 - t)) := by
  obtain ⟨R, hR, r, hr, hdec⟩ := exists_decay_atBot_near hγ hC₀ hgap
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨G, hG⟩ := exists_norm_connection_le hγ
  refine ⟨R, hR, r / 24, by positivity, fun A hA hA' g hg b hflow hnear B hwin => ?_⟩
  set H := 3 * R * R * (Manifold.frameVolume e.toFun).real univ
  set A' := fun s => gaugeTransform e g (A s) with hA'def
  have hA's := (isSmoothPath_gaugeTransform (e := e) hA hg).1
  have hv : ∀ s i x, ‖formVelocity A' s i x‖ = ‖formVelocity A s i x‖ := fun s i x => by
    rw [(isSmoothPath_gaugeTransform hA hg).2, norm_star_mul_mul hg]
  have hl2 := hdec A' hA's (fun s => isConnection_gaugeTransform e hg (hA' s)) b
    (fun s hs => (formVelocity_gaugeTransform hA hA' hg (hflow s (Iio_subset_Iic_self hs))).1)
    fun q hq i x => ⟨(hnear q hq i x).1, (hv q i x).trans_le (hnear q hq i x).2⟩
  refine exists_velocity_small_of_step hA's (S := Iic (b - 1)) (R := R + G) (t₀ := b - 1)
    (L := 24 / r) (E := fun t => Real.exp (-(r / 24) * (b - 1 - t)))
    (fun t ht i x => (norm_le_norm_add_norm_sub' _ (γ i x)).trans
      (by linarith [(hnear t (le_trans ht (sub_le_self b zero_le_one)) i x).1, hG i x]))
    (fun c c' C hc hb t ht => ?_) fun n R' k => ?_
  · have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hb (b - 1) self_mem_Iic)) (Real.exp_pos _)
    rw [norm_sub_rev]
    refine (norm_sub_le_of_exp_speed (κ := r / 24) (s₀ := b - 1) (by positivity) ht
      (fun s _ => hc s) fun s hs => (hb s hs.2).trans_eq (by ring_nf)).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (a := 24 / r) (by positivity)
          (sub_le_self 1 (Real.exp_pos (r / 24 * (t - (b - 1)))).le)) hC))
    rw [sub_self (b - 1), mul_zero, Real.exp_zero]
    field_simp
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedDeriv_velocity_gauge_le e B n R' (H := H) (K := 1)
    (by positivity) zero_le_one k
  refine ⟨C, fun t ht hbd => ?_⟩
  obtain ⟨h, hh, hB⟩ := hwin t ht
  have htb : t ≤ b - 1 := ht
  refine hC A hA hA' g hg h hh t _ (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (by nlinarith)) hbd hB fun s hs => ?_
  have hsb : s ∈ Iic b := mem_Iic.2 (by linarith [hs.2])
  rw [← (formVelocity_gaugeTransform hA hA' hg (hflow s hsb)).2, ← exp_neg_eq_pow]
  refine (hl2 s hsb).trans (mul_le_mul ((le_abs_self _).trans (abs_l2Inner_le hR.le
    (fun i x => ?_) fun i x => ?_)) (Real.exp_le_exp.2 (by nlinarith [hs.2])) (Real.exp_pos _).le
      (by positivity)) <;>
    exact (hv b i x).trans_le (hnear b self_mem_Iic i x).2

end FarTopology.InstantonClosed
