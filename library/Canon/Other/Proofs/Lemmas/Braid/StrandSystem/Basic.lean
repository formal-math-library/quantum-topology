import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Matched
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Strand systems and their links

A strand system is a motion of `n` distinct points in a plane which, after one unit of time,
returns to its starting position up to a permutation. Turning the plane about an axis, once in each
unit of time, sweeps out a link. Motions joined by a smooth family of strand systems give isotopic
links.

## Main definitions

* `Canon.StrandSystem`: the motions.
* `Canon.StrandSystem.toLink`: the link swept out, one component for each cycle of the permutation.
* `Canon.StrandSystem.componentOf`: the component through each point.

## Main results

* `Canon.StrandSystem.isIsotopic_of_family`: a family of strand systems gives isotopic links.
* `Canon.StrandSystem.isIsotopicMatching_of_family`: the components follow the points.
* `Canon.StrandSystem.isIsotopic_shift`: delaying a motion gives an isotopic link.
* `Canon.StrandSystem.isIsotopic_relabel`: so does renaming the points.
-/

noncomputable section

open Set Function
open scoped Real ContDiff

namespace Canon

/-- A smooth periodic motion of `n` distinct points in a plane. -/
structure StrandSystem (n : ℕ) where
  /-- The point that takes the place of each point after one unit of time. -/
  perm : Equiv.Perm (Fin n)
  /-- The position of each point at each time. -/
  point : Fin n → ℝ → ℝ × ℝ
  contDiff : ∀ p, ContDiff ℝ ∞ (point p)
  point_add_one : ∀ p t, point p (t + 1) = point (perm p) t
  injective : ∀ t, Injective fun p => point p t

namespace StrandSystem

/-- The point in space of a plane point at a time: the first coordinate moves towards the axis,
the second is the height and the time is the angle in turns. -/
def sweep (θ : ℝ) (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (-v.1) * Real.cos (2 * π * θ), Real.exp (-v.1) * Real.sin (2 * π * θ), v.2]

lemma sweep_add_int (θ : ℝ) (k : ℤ) (v : ℝ × ℝ) : sweep (θ + k) v = sweep θ v := by
  rw [sweep, sweep, mul_add, show 2 * π * (k : ℝ) = k * (2 * π) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma sweep_eq_sweep {θ θ' : ℝ} {v v' : ℝ × ℝ} (h : sweep θ v = sweep θ' v') :
    v = v' ∧ ∃ k : ℤ, θ' = θ + k := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 : v.2 = v'.2 := by
    simpa [sweep] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [sweep] at h0 h1
  have hsq : Real.exp (-v.1) ^ 2 = Real.exp (-v'.1) ^ 2 := by
    linear_combination (Real.exp (-v.1) * Real.cos (2 * π * θ) +
      Real.exp (-v'.1) * Real.cos (2 * π * θ')) * h0 + (Real.exp (-v.1) * Real.sin (2 * π * θ) +
      Real.exp (-v'.1) * Real.sin (2 * π * θ')) * h1 -
      Real.exp (-v.1) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * θ) +
      Real.exp (-v'.1) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * θ')
  have he : Real.exp (-v.1) = Real.exp (-v'.1) :=
    (pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le two_ne_zero).1 hsq
  refine ⟨Prod.ext (neg_injective (Real.exp_injective he)) h2, ?_⟩
  rw [← he] at h0 h1
  have hne := (Real.exp_pos (-v.1)).ne'
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj
    (mul_left_cancel₀ hne h0.symm) (mul_left_cancel₀ hne h1.symm) :
    ((2 * π * θ' : ℝ) : Real.Angle) = ((2 * π * θ : ℝ) : Real.Angle))
  refine ⟨k, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
  linear_combination hk

lemma contDiff_sweep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {g : E → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => sweep (f x) (g x) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [sweep] <;> fun_prop

/-- The shadow of a swept curve turns anticlockwise about the origin. -/
lemma planeCross_deriv_sweep {v : ℝ → ℝ × ℝ} (hv : Differentiable ℝ v) (m t : ℝ) :
    Link.planeCross (sweep (m * t) (v t) 0, sweep (m * t) (v t) 1)
      (deriv (fun u => (sweep (m * u) (v u) 0, sweep (m * u) (v u) 1)) t) =
        Real.exp (-(v t).1) ^ 2 * (2 * π * m) := by
  have hfst : HasDerivAt (fun u => (v u).1) (deriv v t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hv t).hasDerivAt
  have h1 : HasDerivAt (fun u => Real.exp (-(v u).1))
      (Real.exp (-(v t).1) * (-(deriv v t).1)) t :=
    hfst.fun_neg.exp
  have h2 : HasDerivAt (fun u : ℝ => 2 * π * (m * u)) (2 * π * m) t := by
    simpa using ((hasDerivAt_id t).const_mul m).const_mul (2 * π)
  have hd := ((h1.mul h2.cos).prodMk (h1.mul h2.sin))
  have hd' : HasDerivAt (fun u => (sweep (m * u) (v u) 0, sweep (m * u) (v u) 1)) _ t :=
    hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [sweep])
  rw [hd'.deriv]
  simp [Link.planeCross, sweep]
  linear_combination
    (Real.exp (-(v t).1) ^ 2 * (2 * π * m)) * Real.sin_sq_add_cos_sq (2 * π * (m * t))

variable {n : ℕ} (P : StrandSystem n)

lemma point_add_natCast (p : Fin n) (t : ℝ) (k : ℕ) :
    P.point p (t + k) = P.point ((P.perm ^ k) p) t := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, P.point_add_one, ih, pow_succ, Equiv.Perm.mul_apply]

lemma point_add_intCast (p : Fin n) (t : ℝ) (k : ℤ) :
    P.point p (t + k) = P.point ((P.perm ^ k) p) t := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast P.point_add_natCast p t k
  · have h := P.point_add_natCast ((P.perm ^ (-(k : ℤ))) p) (t + ((-(k : ℤ) : ℤ) : ℝ)) k
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply] at h
    rw [← h]
    push_cast
    ring_nf

/-- The components of the link: the cycles of the permutation. -/
abbrev Component : Type := Quotient (Equiv.Perm.SameCycle.setoid P.perm)

/-- The number of turns that a component makes. -/
def turnCount (c : P.Component) : ℕ := minimalPeriod P.perm c.out

lemma turnCount_pos (c : P.Component) : 0 < P.turnCount c :=
  minimalPeriod_pos_of_mem_periodicPts (P.perm.injective.mem_periodicPts _)

/-- The curve of a component, starting from a chosen point of its cycle. -/
def sweptCurve (c : P.Component) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sweep (P.turnCount c * t) (P.point c.out (P.turnCount c * t))

lemma contDiff_sweptCurve (c : P.Component) : ContDiff ℝ ∞ (P.sweptCurve c) :=
  contDiff_sweep (by fun_prop) ((P.contDiff _).comp (by fun_prop))

lemma perm_pow_turnCount (c : P.Component) : (P.perm ^ P.turnCount c) c.out = c.out := by
  rw [← Equiv.Perm.iterate_eq_pow]
  exact iterate_minimalPeriod

lemma sweptCurve_periodic (c : P.Component) : Periodic (P.sweptCurve c) 1 := fun t => by
  simp only [sweptCurve, mul_add, mul_one]
  rw [P.point_add_natCast, P.perm_pow_turnCount,
    show ((P.turnCount c : ℕ) : ℝ) = ((P.turnCount c : ℤ) : ℝ) by push_cast; rfl, sweep_add_int]

lemma planeCross_sweptCurve_pos (c : P.Component) (t : ℝ) :
    0 < Link.planeCross (P.sweptCurve c t 0, P.sweptCurve c t 1)
      (deriv (fun u => (P.sweptCurve c u 0, P.sweptCurve c u 1)) t) := by
  have hm : (0 : ℝ) < P.turnCount c := by exact_mod_cast P.turnCount_pos c
  have hd : Differentiable ℝ fun u => P.point c.out ((P.turnCount c : ℝ) * u) :=
    ((P.contDiff _).differentiable (by simp)).comp (differentiable_id.const_mul _)
  simp only [sweptCurve, planeCross_deriv_sweep hd]
  positivity

lemma deriv_sweptCurve_ne_zero (c : P.Component) (t : ℝ) : deriv (P.sweptCurve c) t ≠ 0 := by
  intro h0
  have hd := ((P.contDiff_sweptCurve c).differentiable (by simp) t).hasDerivAt
  rw [h0] at hd
  have hk (k : Fin 3) : HasDerivAt (fun u => P.sweptCurve c u k) 0 t := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
  have := P.planeCross_sweptCurve_pos c t
  rw [((hk 0).prodMk (hk 1)).deriv] at this
  simp [Link.planeCross] at this

lemma sweptCurve_eq {c d : P.Component} {s t : ℝ} (h : P.sweptCurve c s = P.sweptCurve d t) :
    c = d ∧ ∃ k : ℤ, t = s + k := by
  obtain ⟨hv, k, hk⟩ := sweep_eq_sweep h
  rw [hk, P.point_add_intCast] at hv
  have hcd : (P.perm ^ k) d.out = c.out := (P.injective _ hv).symm
  obtain rfl : c = d := by
    rw [← Quotient.out_eq c, ← Quotient.out_eq d, Quotient.eq]
    exact Equiv.Perm.SameCycle.symm ⟨k, hcd⟩
  refine ⟨rfl, ?_⟩
  have hper : IsPeriodicPt P.perm k.natAbs c.out := by
    rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
    rcases k.natAbs_eq with e | e <;> rw [e] at hcd
    · rwa [zpow_natCast] at hcd
    · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq] at hcd
      exact hcd.symm
  obtain ⟨j, hj⟩ : (P.turnCount c : ℤ) ∣ k := Int.natCast_dvd.2 hper.minimalPeriod_dvd
  refine ⟨j, mul_left_cancel₀
    (show (P.turnCount c : ℝ) ≠ 0 by exact_mod_cast (P.turnCount_pos c).ne') ?_⟩
  rw [hk, hj]
  push_cast
  ring

/-- The numbering of the components. -/
def componentEquiv : P.Component ≃ Fin (Nat.card P.Component) := Finite.equivFin _

/-- The link swept out by a strand system, oriented by the passage of time. -/
def toLink : Link where
  numComponents := Nat.card P.Component
  curve i := P.sweptCurve (P.componentEquiv.symm i)
  smooth _ := P.contDiff_sweptCurve _
  periodic _ := P.sweptCurve_periodic _
  deriv_ne_zero _ := P.deriv_sweptCurve_ne_zero _
  eq_imp _ _ _ _ h :=
    ⟨P.componentEquiv.symm.injective (P.sweptCurve_eq h).1, (P.sweptCurve_eq h).2⟩

lemma curve_componentEquiv (c : P.Component) :
    P.toLink.curve (P.componentEquiv c) = P.sweptCurve c := by
  show P.sweptCurve (P.componentEquiv.symm (P.componentEquiv c)) = _
  rw [Equiv.symm_apply_apply]

/-- The component of the link through a point. -/
def componentOf (p : Fin n) : Fin P.toLink.numComponents := P.componentEquiv (Quotient.mk _ p)

lemma componentOf_out (c : P.Component) : P.componentOf c.out = P.componentEquiv c :=
  congrArg P.componentEquiv (Quotient.out_eq c)

lemma componentOf_eq_of_sameCycle {p q : Fin n} (h : P.perm.SameCycle p q) :
    P.componentOf p = P.componentOf q :=
  congrArg P.componentEquiv (Quotient.sound h)

lemma componentOf_surjective : Surjective P.componentOf := fun i =>
  ⟨(P.componentEquiv.symm i).out,
    (P.componentOf_out _).trans (P.componentEquiv.apply_symm_apply i)⟩

/-- A link whose components run through the same points at the same angles is isotopic to the
link of a strand system, component by component. -/
theorem isIsotopicMatching_toLink {L : Link} (e : P.Component ≃ Fin L.numComponents)
    (q : P.Component → Fin n) (hq : ∀ c, P.perm.SameCycle c.out (q c))
    (hL : ∀ c t, L.curve (e c) t =
      sweep (P.turnCount c * t) (P.point (q c) (P.turnCount c * t))) :
    L.IsIsotopicMatching P.toLink e P.componentEquiv := by
  choose k hk using hq
  refine ⟨e.symm.trans P.componentEquiv, .refl, fun i =>
    ⟨fun t => t + k (e.symm i) / P.turnCount (e.symm i), by fun_prop, fun t => by simp,
      fun t => by ring⟩, fun i t => ?_, fun c => congrArg P.componentEquiv (e.symm_apply_apply c)⟩
  set c := e.symm i with hc
  have hi : i = e c := by simp [hc]
  have hm : (P.turnCount c : ℝ) ≠ 0 := by exact_mod_cast (P.turnCount_pos c).ne'
  show AmbientIsotopy.refl.toFun 1 (L.curve i t) =
    P.toLink.curve (P.componentEquiv c) (t + k c / P.turnCount c)
  rw [P.curve_componentEquiv, hi]
  simp only [AmbientIsotopy.refl, sweptCurve, hL, mul_add, mul_div_cancel₀ _ hm, sweep_add_int,
    P.point_add_intCast, hk]

/-- A link whose components run through the same points at the same angles is isotopic to the
link of a strand system. -/
theorem isIsotopic_toLink {L : Link} (e : P.Component ≃ Fin L.numComponents)
    (q : P.Component → Fin n) (hq : ∀ c, P.perm.SameCycle c.out (q c))
    (hL : ∀ c t, L.curve (e c) t =
      sweep (P.turnCount c * t) (P.point (q c) (P.turnCount c * t))) :
    L.IsIsotopic P.toLink :=
  (P.isIsotopicMatching_toLink e q hq hL).isIsotopic

/-- A smooth family of strand systems with one permutation gives isotopic links, the component
through each point going to the component through that point. -/
theorem isIsotopicMatching_of_family {P Q : StrandSystem n} {H : ℝ → Fin n → ℝ → ℝ × ℝ}
    (hH : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2)
    (hnext : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, H u p (t + 1) = H u (P.perm p) t)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H u p t)
    (h₀ : ∀ p t, H 0 p t = P.point p t) (h₁ : ∀ p t, H 1 p t = Q.point p t)
    (hperm : Q.perm = P.perm) :
    P.toLink.IsIsotopicMatching Q.toLink P.componentOf Q.componentOf := by
  obtain ⟨σ, point, hs, hn, hi⟩ := Q
  obtain rfl : σ = P.perm := hperm
  let N := Nat.card P.Component
  let out : Fin N → Fin n := fun i => (P.componentEquiv.symm i).out
  let m : Fin N → ℝ := fun i => P.turnCount (P.componentEquiv.symm i)
  let K : Fin N → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i u t => sweep (m i * t) (H u (out i) (m i * t))
  refine (Link.isIsotopicMatching_of_family (La := P.toLink)
    (Lb := StrandSystem.toLink ⟨P.perm, point, hs, hn, hi⟩) (H := K) (fun i => ?_) (a := 0) (b :=
        1) (fun u hu => ?_)
    (Equiv.refl _) (fun i => ?_) (Equiv.refl _) (fun i => ?_)).comp P.componentOf
  · exact contDiff_sweep (by fun_prop)
      ((hH (out i)).comp (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.1, m i * x.2)))
  · rw [uIcc_of_le zero_le_one] at hu
    let R : StrandSystem n :=
      ⟨P.perm, H u, fun p => (hH p).comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (u, t)),
        hnext u hu, hinj u hu⟩
    exact ⟨R.toLink, Equiv.refl _, fun i => rfl⟩
  · funext t
    simp only [K, out, m, h₀]
    rfl
  · funext t
    simp only [K, out, m, h₁]
    rfl

/-- The motion delayed by a fixed time. -/
def shift (s : ℝ) : StrandSystem n where
  perm := P.perm
  point p t := P.point p (t + s)
  contDiff p := (P.contDiff p).comp (by fun_prop)
  point_add_one p t := by
    show P.point p (t + 1 + s) = P.point (P.perm p) (t + s)
    rw [add_right_comm, P.point_add_one]
  injective t := P.injective _

/-- A smooth family of strand systems with one permutation gives isotopic links. -/
theorem isIsotopic_of_family {P Q : StrandSystem n} {H : ℝ → Fin n → ℝ → ℝ × ℝ}
    (hH : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2)
    (hnext : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, H u p (t + 1) = H u (P.perm p) t)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H u p t)
    (h₀ : ∀ p t, H 0 p t = P.point p t) (h₁ : ∀ p t, H 1 p t = Q.point p t)
    (hperm : Q.perm = P.perm) : P.toLink.IsIsotopic Q.toLink :=
  (isIsotopicMatching_of_family hH hnext hinj h₀ h₁ hperm).isIsotopic

/-- Delaying a motion does not change the link, nor the component through a point. -/
theorem isIsotopicMatching_shift (s : ℝ) :
    P.toLink.IsIsotopicMatching (P.shift s).toLink P.componentOf (P.shift s).componentOf :=
  isIsotopicMatching_of_family (H := fun u p t => P.point p (t + u * s))
    (fun p => (P.contDiff p).comp (by fun_prop))
    (fun u _ p t => by rw [add_right_comm, P.point_add_one])
    (fun u _ t => P.injective _) (fun p t => by simp) (fun p t => by simp [shift]) rfl

/-- Delaying a motion does not change the link. -/
theorem isIsotopic_shift (s : ℝ) : P.toLink.IsIsotopic (P.shift s).toLink :=
  (P.isIsotopicMatching_shift s).isIsotopic

/-- A motion with renamed points gives an isotopic link, the components following the names. -/
theorem isIsotopicMatching_relabel (Q : StrandSystem n) (e : Equiv.Perm (Fin n))
    (h : ∀ p t, Q.point p t = P.point (e p) t) :
    P.toLink.IsIsotopicMatching Q.toLink (P.componentOf ∘ e) Q.componentOf := by
  have hperm : ∀ p, e (Q.perm p) = P.perm (e p) := fun p => P.injective 0 <| by
    show P.point (e (Q.perm p)) 0 = P.point (P.perm (e p)) 0
    rw [← h, ← P.point_add_one, ← Q.point_add_one, h]
  have hpow : ∀ (k : ℤ) p, e ((Q.perm ^ k) p) = (P.perm ^ k) (e p) := by
    have h' : e * Q.perm = P.perm * e := Equiv.ext hperm
    intro k p
    exact congrArg (fun f : Equiv.Perm (Fin n) => f p) (SemiconjBy.zpow_right h' k)
  have hiff : ∀ a b, Q.perm.SameCycle a b ↔ P.perm.SameCycle (e a) (e b) := fun a b =>
    exists_congr fun k => by rw [← hpow, e.injective.eq_iff]
  let φ : Q.Component ≃ P.Component := Quotient.congr e fun a b => hiff a b
  refine Link.IsIsotopicMatching.symm ?_
  have hQ : Q.componentOf = φ.symm.trans Q.componentEquiv ∘ Quotient.mk _ ∘ e := funext fun p => by
    show Q.componentEquiv _ = Q.componentEquiv (φ.symm (φ (Quotient.mk _ p)))
    rw [Equiv.symm_apply_apply]
  rw [hQ]
  refine (P.isIsotopicMatching_toLink (L := Q.toLink) (φ.symm.trans Q.componentEquiv)
      (fun c => e (φ.symm c).out)
    (fun c => ?_) (fun c t => ?_)).comp (Quotient.mk _ ∘ e)
  · obtain ⟨d, rfl⟩ := φ.surjective c
    rw [Equiv.symm_apply_apply]
    refine (Quotient.exact (s := Equiv.Perm.SameCycle.setoid P.perm) ?_)
    rw [Quotient.out_eq]
    conv_lhs => rw [← Quotient.out_eq d]
    rfl
  · obtain ⟨d, rfl⟩ := φ.surjective c
    show Q.toLink.curve (Q.componentEquiv (φ.symm (φ d))) t = _
    rw [Equiv.symm_apply_apply]
    have hm : P.turnCount (φ d) = Q.turnCount d := by
      obtain ⟨j, hj⟩ : P.perm.SameCycle (e d.out) (φ d).out := by
        refine (Quotient.exact (s := Equiv.Perm.SameCycle.setoid P.perm) ?_)
        rw [Quotient.out_eq]
        conv_rhs => rw [← Quotient.out_eq d]
        rfl
      simp only [turnCount]
      refine minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
      simp only [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, ← zpow_natCast, ← hj,
        ← hpow, e.injective.eq_iff]
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply]
      exact (Q.perm ^ j).injective.eq_iff
    rw [Q.curve_componentEquiv, sweptCurve, hm, h]

/-- A motion with renamed points gives an isotopic link. -/
theorem isIsotopic_relabel (Q : StrandSystem n) (e : Equiv.Perm (Fin n))
    (h : ∀ p t, Q.point p t = P.point (e p) t) : P.toLink.IsIsotopic Q.toLink :=
  (P.isIsotopicMatching_relabel Q e h).isIsotopic

end StrandSystem

end Canon
