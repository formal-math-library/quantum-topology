import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.Knot.ExampleCurves

/-!
# A trefoil on the three-sphere and its diagram

The curve `ζ ↦ (4/5 ζ², 3/5 ζ³)` on the sphere in `ℂ²`, seen in `ℝ³` by stereographic projection,
winds twice round the vertical axis and goes up and down three times; it projects to the standard
trefoil code.
-/

noncomputable section

open scoped ContDiff Real

namespace Canon.KnotExample

open SphereThree

/-- The point `(4/5 ζ², 3/5 ζ³)` of the sphere, `ζ = exp (2π i t)`. -/
def trefoilPoint (t : ℝ) : SphereThree :=
  mk' !₂[4 / 5 * Real.cos (2 * π * (2 * t)), 4 / 5 * Real.sin (2 * π * (2 * t)),
      3 / 5 * Real.cos (2 * π * (3 * t)), 3 / 5 * Real.sin (2 * π * (3 * t))] (by
    simp only [Matrix.cons_val]
    linear_combination 16 / 25 * Real.sin_sq_add_cos_sq (2 * π * (2 * t)) +
      9 / 25 * Real.sin_sq_add_cos_sq (2 * π * (3 * t)))

lemma trefoil_denom_pos (t : ℝ) : 0 < 5 - 3 * Real.sin (2 * π * (3 * t)) := by
  linarith [Real.sin_le_one (2 * π * (3 * t))]

lemma trefoilPoint_ne_northPole (t : ℝ) : trefoilPoint t ≠ northPole := by
  rw [Ne, eq_northPole_iff]
  simp [trefoilPoint, mk']
  linarith [Real.sin_le_one (2 * π * (3 * t))]

/-- The trefoil in space. -/
def trefoilCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4 * Real.cos (2 * π * (2 * t)) / (5 - 3 * Real.sin (2 * π * (3 * t))),
    4 * Real.sin (2 * π * (2 * t)) / (5 - 3 * Real.sin (2 * π * (3 * t))),
    3 * Real.cos (2 * π * (3 * t)) / (5 - 3 * Real.sin (2 * π * (3 * t)))]

lemma trefoilCurve_eq (t : ℝ) : trefoilCurve t = ofSphereThree (trefoilPoint t) := by
  have := (trefoil_denom_pos t).ne'
  ext j
  fin_cases j <;> simp [trefoilCurve, ofSphereThree, trefoilPoint, mk'] <;> field_simp

lemma toSphereThree_trefoilCurve (t : ℝ) : toSphereThree (trefoilCurve t) = trefoilPoint t := by
  rw [trefoilCurve_eq, toSphereThree_ofSphereThree (trefoilPoint_ne_northPole t)]

lemma contDiff_trefoilCurve : ContDiff ℝ ∞ trefoilCurve := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [trefoilCurve] <;>
    exact ContDiff.div (by fun_prop) (by fun_prop) fun t => (trefoil_denom_pos t).ne'

lemma trefoilCurve_periodic : Function.Periodic trefoilCurve 1 := by
  intro t
  have h2 : 2 * π * (2 * (t + 1)) = 2 * π * (2 * t) + (2 : ℤ) * (2 * π) := by push_cast; ring
  have h3 : 2 * π * (3 * (t + 1)) = 2 * π * (3 * t) + (3 : ℤ) * (2 * π) := by push_cast; ring
  simp only [trefoilCurve, h2, h3, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma trefoilPoint_injective_mod {s t : ℝ} (h : trefoilPoint s = trefoilPoint t) :
    ∃ k : ℤ, t = s + k := by
  have key : ∀ j, (trefoilPoint s).1 j = (trefoilPoint t).1 j := fun j => by rw [h]
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  have h3 := key 3
  simp [trefoilPoint, mk'] at h0 h1 h2 h3
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin h0 h1
  obtain ⟨l, hl⟩ := exists_int_of_cos_sin h2 h3
  exact ⟨l - k, by push_cast; linarith⟩

lemma hasDerivAt_trefoil_denom (t : ℝ) :
    HasDerivAt (fun u => 5 - 3 * Real.sin (2 * π * (3 * u)))
      (-(18 * π * Real.cos (2 * π * (3 * t)))) t := by
  have h : HasDerivAt (fun u : ℝ => 2 * π * (3 * u)) (6 * π) t := by
    simpa [show 2 * π * 3 = 6 * π by ring, mul_assoc] using
      ((hasDerivAt_id t).const_mul 3).const_mul (2 * π)
  exact ((h.sin.const_mul 3).const_sub 5).congr_deriv (by ring)

/-- The velocity of the shadow of the trefoil. -/
def trefoilVelocity (t : ℝ) : ℝ × ℝ :=
  let D := 5 - 3 * Real.sin (2 * π * (3 * t))
  let c := 72 * π * Real.cos (2 * π * (3 * t)) / D ^ 2
  let w := 16 * π / D
  (c * Real.cos (2 * π * (2 * t)) - w * Real.sin (2 * π * (2 * t)),
    c * Real.sin (2 * π * (2 * t)) + w * Real.cos (2 * π * (2 * t)))

lemma deriv_trefoil_shadow (t : ℝ) :
    deriv (fun u => (trefoilCurve u 0, trefoilCurve u 1)) t = trefoilVelocity t := by
  have h : HasDerivAt (fun u : ℝ => 2 * π * (2 * u)) (4 * π) t := by
    simpa [show 2 * π * 2 = 4 * π by ring, mul_assoc] using
      ((hasDerivAt_id t).const_mul 2).const_mul (2 * π)
  have hD := hasDerivAt_trefoil_denom t
  have hne := (trefoil_denom_pos t).ne'
  have hx := (h.cos.const_mul 4).div hD hne
  have hy := (h.sin.const_mul 4).div hD hne
  refine (hx.prodMk hy).deriv.trans ?_
  refine Prod.ext ?_ ?_ <;> simp only [trefoilVelocity] <;> field_simp <;> ring

lemma trefoilVelocity_ne_zero (t : ℝ) : trefoilVelocity t ≠ 0 := by
  intro h
  simp only [trefoilVelocity, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have hw : (0 : ℝ) < 16 * π / (5 - 3 * Real.sin (2 * π * (3 * t))) :=
    div_pos (by positivity) (trefoil_denom_pos t)
  have e := Real.sin_sq_add_cos_sq (2 * π * (2 * t))
  exact hw.ne' <| by
    linear_combination Real.cos (2 * π * (2 * t)) * h2 - Real.sin (2 * π * (2 * t)) * h1 -
      (16 * π / (5 - 3 * Real.sin (2 * π * (3 * t)))) * e

/-- The trefoil as a link. -/
def trefoilKnot : Link where
  numComponents := 1
  curve _ := trefoilCurve
  smooth _ := contDiff_trefoilCurve
  periodic _ := trefoilCurve_periodic
  deriv_ne_zero _ t h := by
    refine trefoilVelocity_ne_zero t ?_
    rw [← deriv_trefoil_shadow]
    have hd := fun j => deriv_coord contDiff_trefoilCurve j t
    have hdj : ∀ j : Fin 3, DifferentiableAt ℝ (fun u => trefoilCurve u j) t := fun j =>
      (contDiff_euclidean.1 contDiff_trefoilCurve j).differentiable (by simp) t
    rw [((hdj 0).hasDerivAt.prodMk (hdj 1).hasDerivAt).deriv]
    rw [hd 0, hd 1, h]
    simp
  eq_imp i j s t h := by
    refine ⟨Subsingleton.elim i j, trefoilPoint_injective_mod ?_⟩
    rw [← toSphereThree_trefoilCurve, ← toSphereThree_trefoilCurve, h]

lemma trefoilKnot_isKnot : trefoilKnot.IsKnot := rfl

lemma mem_sphereImage_trefoilKnot (t : ℝ) : trefoilPoint t ∈ trefoilKnot.sphereImage :=
  ⟨trefoilCurve t, Set.mem_iUnion.2 ⟨⟨0, Nat.zero_lt_one⟩, t, rfl⟩, toSphereThree_trefoilCurve t⟩

/-- The number of the partner of the visit `m` at its double point. -/
lemma sixth_add_three (m : Fin 6) :
    (((m + 3 : Fin 6) : ℕ) : ℝ) = (m : ℕ) + 3 ∧ ((m : ℕ) : ℝ) ≤ 2 ∨
      (((m + 3 : Fin 6) : ℕ) : ℝ) = (m : ℕ) - 3 ∧ (3 : ℝ) ≤ (m : ℕ) := by
  have h : ((m + 3 : Fin 6) : ℕ) = (m : ℕ) + 3 ∧ (m : ℕ) ≤ 2 ∨
      ((m + 3 : Fin 6) : ℕ) + 3 = (m : ℕ) ∧ 3 ≤ (m : ℕ) := by
    revert m; decide
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨by exact_mod_cast h, by exact_mod_cast h'⟩
  · have h2 : (((m + 3 : Fin 6) : ℕ) : ℝ) + 3 = (m : ℕ) := by exact_mod_cast h
    exact Or.inr ⟨by linarith, by exact_mod_cast h'⟩

lemma sixth_parity : ∀ m : Fin 6, ((m + 3 : Fin 6) : ℕ) % 2 ≠ (m : ℕ) % 2 := by decide

lemma trefoil_shadow_eq {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hx : trefoilCurve s 0 = trefoilCurve t 0) (hy : trefoilCurve s 1 = trefoilCurve t 1) :
    s = t ∨ ∃ m : Fin 6, t = (m : ℕ) / 6 ∧ s = ((m + 3 : Fin 6) : ℕ) / 6 := by
  have hDs := trefoil_denom_pos s
  have hDt := trefoil_denom_pos t
  simp [trefoilCurve] at hx hy
  rw [div_eq_div_iff hDs.ne' hDt.ne'] at hx hy
  have e1 := Real.sin_sq_add_cos_sq (2 * π * (2 * s))
  have e2 := Real.sin_sq_add_cos_sq (2 * π * (2 * t))
  have hD : 5 - 3 * Real.sin (2 * π * (3 * s)) = 5 - 3 * Real.sin (2 * π * (3 * t)) := by
    have hsq : (5 - 3 * Real.sin (2 * π * (3 * s))) ^ 2 =
        (5 - 3 * Real.sin (2 * π * (3 * t))) ^ 2 := by
      have := congrArg₂ (fun a b => a ^ 2 + b ^ 2) hx hy
      linear_combination -1 / 16 * this + (5 - 3 * Real.sin (2 * π * (3 * t))) ^ 2 * e1 -
        (5 - 3 * Real.sin (2 * π * (3 * s))) ^ 2 * e2
    exact (pow_left_inj₀ hDs.le hDt.le two_ne_zero).1 hsq
  rw [hD] at hx hy
  have hsin : Real.sin (2 * π * (3 * s)) = Real.sin (2 * π * (3 * t)) := by linarith
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin
    (show Real.cos (2 * π * (2 * s)) = Real.cos (2 * π * (2 * t)) by
      have := mul_right_cancel₀ hDt.ne' hx; linarith)
    (show Real.sin (2 * π * (2 * s)) = Real.sin (2 * π * (2 * t)) by
      have := mul_right_cancel₀ hDt.ne' hy; linarith)
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have hk1 : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by linarith)
  have hk2 : -2 < k := by exact_mod_cast (show ((-2 : ℤ) : ℝ) < k by push_cast; linarith)
  rcases (show k = 0 ∨ k = 1 ∨ k = -1 by omega) with rfl | rfl | rfl
  · exact Or.inl (by push_cast at hk; linarith)
  all_goals
    push_cast at hk
    right
    have h0 : Real.sin (2 * π * (3 * t)) = 0 := by
      have he : 2 * π * (3 * s) = 2 * π * (3 * t) - π + (-1 : ℤ) * (2 * π) ∨
          2 * π * (3 * s) = 2 * π * (3 * t) - π + (2 : ℤ) * (2 * π) := by
        first
        | exact Or.inl (by push_cast; linear_combination -(3 * π) * hk)
        | exact Or.inr (by push_cast; linear_combination -(3 * π) * hk)
      rcases he with he | he <;>
        rw [he, Real.sin_add_int_mul_two_pi, Real.sin_sub_pi] at hsin <;> linarith
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    have hn' : (n : ℝ) = 6 * t :=
      mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hn)
    have hn0 : 0 ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ n by linarith)
    have hn6 : n < 6 := by exact_mod_cast (show (n : ℝ) < 6 by linarith)
    lift n to ℕ using hn0
    have hn6' : n < 6 := by exact_mod_cast hn6
    push_cast at hn'
    refine ⟨⟨n, hn6'⟩, by linarith, ?_⟩
    rcases sixth_add_three ⟨n, hn6'⟩ with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      rw [e] <;> simp only at e' <;> simp only <;>
      linarith

lemma trig_at_sixth (m : ℕ) :
    Real.sin (2 * π * (3 * ((m : ℝ) / 6))) = 0 ∧
      Real.cos (2 * π * (3 * ((m : ℝ) / 6))) = (-1) ^ m := by
  rw [show 2 * π * (3 * ((m : ℝ) / 6)) = m * π by ring]
  exact ⟨Real.sin_nat_mul_pi m, Real.cos_nat_mul_pi m⟩

lemma trefoil_shadow_sixth (m : Fin 6) :
    trefoilCurve (((m + 3 : Fin 6) : ℕ) / 6) 0 = trefoilCurve ((m : ℕ) / 6) 0 ∧
      trefoilCurve (((m + 3 : Fin 6) : ℕ) / 6) 1 = trefoilCurve ((m : ℕ) / 6) 1 := by
  have key : ∃ j : ℤ, 2 * π * (2 * (((m + 3 : Fin 6) : ℕ) / 6 : ℝ)) =
      2 * π * (2 * ((m : ℕ) / 6 : ℝ)) + j * (2 * π) := by
    rcases sixth_add_three m with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨1, by rw [e]; push_cast; ring⟩
    · exact ⟨-1, by rw [e]; push_cast; ring⟩
  obtain ⟨j, hj⟩ := key
  simp [trefoilCurve, (trig_at_sixth _).1, hj, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

lemma trefoil_isDoublePoint {p : Fin trefoilKnot.numComponents × ℝ}
    (hp : p.2 ∈ Set.Ico (0 : ℝ) 1) :
    trefoilKnot.IsDoublePoint p ↔ ∃ m : Fin 6, p.2 = (m : ℕ) / 6 := by
  constructor
  · rintro ⟨q, hq, hne, h⟩
    rw [Link.shadow, Link.shadow, Prod.mk.injEq] at h
    rcases trefoil_shadow_eq hq hp h.1 h.2 with e | ⟨m, hm, -⟩
    · exact absurd ⟨Fin.ext ((Nat.lt_one_iff.1 q.1.2).trans (Nat.lt_one_iff.1 p.1.2).symm), 0,
        by simp [e]⟩ hne
    · exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨(p.1, ((m + 3 : Fin 6) : ℕ) / 6), ⟨by positivity, ?_⟩, ?_, ?_⟩
    · have : (((m + 3 : Fin 6) : ℕ) : ℝ) < 6 := by exact_mod_cast (m + 3 : Fin 6).isLt
      rw [div_lt_one (by norm_num)]
      exact this
    · rintro ⟨-, k, hk⟩
      rw [hm] at hk
      simp only at hk
      rcases sixth_add_three m with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hk
      · have h2 : ((2 * k : ℤ) : ℝ) = (-1 : ℤ) := by push_cast; linarith
        have := Int.cast_inj.1 h2
        omega
      · have h2 : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
        have := Int.cast_inj.1 h2
        omega
    · rw [Link.shadow, Link.shadow, Prod.mk.injEq, hm]
      exact trefoil_shadow_sixth m

lemma trefoil_shadow_deriv (i : Fin trefoilKnot.numComponents) (t : ℝ) :
    deriv (trefoilKnot.shadow i) t = trefoilVelocity t :=
  deriv_trefoil_shadow t

lemma planeCross_sixth (m : Fin 6) :
    Link.planeCross (trefoilVelocity ((m : ℕ) / 6)) (trefoilVelocity (((m + 3 : Fin 6) : ℕ) / 6)) =
      2304 / 125 * π ^ 2 * (-1 : ℝ) ^ (m : ℕ) := by
  have key : ∃ j : ℤ, 2 * π * (2 * (((m + 3 : Fin 6) : ℕ) / 6 : ℝ)) =
      2 * π * (2 * ((m : ℕ) / 6 : ℝ)) + j * (2 * π) := by
    rcases sixth_add_three m with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨1, by rw [e]; push_cast; ring⟩
    · exact ⟨-1, by rw [e]; push_cast; ring⟩
  obtain ⟨j, hj⟩ := key
  have hp : (-1 : ℝ) ^ ((m + 3 : Fin 6) : ℕ) = -(-1) ^ (m : ℕ) := by
    have := sixth_parity m
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (R := ℝ) (n := (m : ℕ))]
    rcases Nat.mod_two_eq_zero_or_one (m : ℕ) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one ((m + 3 : Fin 6) : ℕ) with h' | h' <;> simp_all
  simp only [Link.planeCross, trefoilVelocity, (trig_at_sixth _).1, (trig_at_sixth _).2, hj,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, hp]
  linear_combination (2304 / 125 * π ^ 2 * (-1 : ℝ) ^ (m : ℕ)) *
    Real.sin_sq_add_cos_sq (2 * π * (2 * ((m : ℕ) / 6 : ℝ)))

lemma trefoilKnot_isGeneric : trefoilKnot.IsGeneric := by
  have hi : ∀ i j : Fin trefoilKnot.numComponents, i = j := fun i j =>
    Fin.ext ((Nat.lt_one_iff.1 i.2).trans (Nat.lt_one_iff.1 j.2).symm)
  refine ⟨fun i t h => trefoilVelocity_ne_zero t ?_, fun p q r hp hq hr h₁ h₂ => ?_,
    fun p q hp hq hne h => ?_⟩
  · rw [← trefoil_shadow_deriv i t, h]
  · rw [Link.shadow, Link.shadow, Prod.mk.injEq] at h₁ h₂
    rcases trefoil_shadow_eq hp hq h₁.1 h₁.2 with e | ⟨m, hm, hm'⟩
    · exact Or.inl (Prod.ext (hi _ _) e)
    rcases trefoil_shadow_eq hp hr h₂.1 h₂.2 with e | ⟨n, hn, hn'⟩
    · exact Or.inr (Or.inl (Prod.ext (hi _ _) e))
    refine Or.inr (Or.inr (Prod.ext (hi _ _) ?_))
    have hmn : ((m + 3 : Fin 6) : ℕ) = ((n + 3 : Fin 6) : ℕ) := by
      have h6 : (((m + 3 : Fin 6) : ℕ) : ℝ) = (((n + 3 : Fin 6) : ℕ) : ℝ) := by linarith
      exact_mod_cast h6
    rw [hm, hn, add_right_cancel (Fin.ext hmn)]
  · rw [Link.shadow, Link.shadow, Prod.mk.injEq] at h
    rcases trefoil_shadow_eq hp hq h.1 h.2 with e | ⟨m, hm, hm'⟩
    · exact absurd (Prod.ext (hi _ _) e) hne
    rw [trefoil_shadow_deriv, trefoil_shadow_deriv, hm, hm']
    have := planeCross_sixth m
    simp only [Link.planeCross] at this ⊢
    have hn : (2304 / 125 * π ^ 2 * (-1 : ℝ) ^ (m : ℕ)) ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero _ (by norm_num))
    intro h0
    exact hn (by linarith)

/-- The visit of a crossing of the trefoil code, counted in sixths of the period: upper visits are
even. -/
def trefoilVisit (c : Fin 3) (b : Bool) : Fin 6 :=
  if b then ![0, 4, 2] c else ![3, 1, 5] c

lemma trefoilVisit_injective : ∀ (c c' : Fin 3) (b b' : Bool),
    trefoilVisit c b = trefoilVisit c' b' → c = c' ∧ b = b' := by decide

lemma trefoilVisit_surjective : ∀ m : Fin 6, ∃ x : Fin 3 × Bool, trefoilVisit x.1 x.2 = m := by
  decide

lemma trefoilVisit_partner : ∀ c : Fin 3, trefoilVisit c true + 3 = trefoilVisit c false ∧
    Even (trefoilVisit c true : ℕ) ∧ Odd (trefoilVisit c false : ℕ) := by decide

lemma trefoilVisit_next : ∀ (c : Fin 3) (b : Bool),
    trefoilVisit (c + 1) (!b) = trefoilVisit c b + 1 ∧
      LinkDiagram.trefoil.edge (c, LinkDiagram.trefoil.outSlot c b) =
        (c + 1, LinkDiagram.trefoil.inSlot (c + 1 : Fin 3) (!b)) := by
  intro c b
  fin_cases c <;> cases b <;> exact ⟨rfl, rfl⟩

lemma sixth_add_one (m : Fin 6) : ∃ k : ℤ,
    ((m : ℕ) : ℝ) / 6 + 1 / 6 = (((m + 1 : Fin 6) : ℕ) : ℝ) / 6 + k := by
  have h : ((m + 1 : Fin 6) : ℕ) = (m : ℕ) + 1 ∨
      ((m + 1 : Fin 6) : ℕ) = 0 ∧ (m : ℕ) = 5 := by revert m; decide
  rcases h with h | ⟨h, h'⟩
  · exact ⟨0, by rw [h]; push_cast; ring⟩
  · exact ⟨1, by rw [h, h']; norm_num⟩

/-- The places of the strands of the trefoil code on the trefoil knot. -/
def trefoilStrand (x : Fin LinkDiagram.trefoil.numCrossings × Bool) :
    Fin trefoilKnot.numComponents × ℝ :=
  (⟨0, Nat.zero_lt_one⟩, (trefoilVisit x.1 x.2 : ℕ) / 6)

theorem trefoil_isProjectionVia :
    LinkDiagram.trefoil.IsProjectionVia trefoilKnot trefoilStrand := by
  unfold trefoilStrand
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, b⟩ ⟨c', b'⟩ h
    have h' : trefoilVisit c b = trefoilVisit c' b' := by
      have := (Prod.ext_iff.1 h).2
      refine Fin.ext ?_
      have h6 : ((trefoilVisit c b : ℕ) : ℝ) = (trefoilVisit c' b' : ℕ) := by
        simp only at this; linarith
      exact_mod_cast h6
    obtain ⟨h1, h2⟩ := trefoilVisit_injective c c' b b' h'
    exact Prod.ext h1 h2
  · intro p
    constructor
    · rintro ⟨x, rfl⟩
      have hx : ((trefoilVisit x.1 x.2 : ℕ) / 6 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by norm_num)]
        exact_mod_cast (trefoilVisit x.1 x.2).isLt
      exact ⟨hx, (trefoil_isDoublePoint hx).2 ⟨_, rfl⟩⟩
    · rintro ⟨hp, hd⟩
      obtain ⟨m, hm⟩ := (trefoil_isDoublePoint hp).1 hd
      obtain ⟨x, hx⟩ := trefoilVisit_surjective m
      exact ⟨x, Prod.ext (Fin.ext (Nat.lt_one_iff.1 p.1.2).symm) (by simp [hx, hm])⟩
  · intro c
    obtain ⟨hc, he, ho⟩ := trefoilVisit_partner c
    refine ⟨?_, ?_, ?_⟩
    · rw [Link.shadow, Link.shadow, Prod.mk.injEq]
      obtain ⟨h0, h1⟩ := trefoil_shadow_sixth (trefoilVisit c true)
      rw [hc] at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    · show trefoilCurve _ 2 < trefoilCurve _ 2
      simp [trefoilCurve, (trig_at_sixth _).1, (trig_at_sixth _).2, he.neg_one_pow, ho.neg_one_pow]
      norm_num
    · rw [trefoil_shadow_deriv, trefoil_shadow_deriv]
      simp only
      rw [← hc, planeCross_sixth, he.neg_one_pow]
      exact iff_of_true rfl (by positivity)
  · intro c b
    revert c
    show ∀ c : Fin 3, _
    intro c
    obtain ⟨hv, hedge⟩ := trefoilVisit_next c b
    refine ⟨(c + 1 : Fin 3), !b, hedge, rfl, 1 / 6, by norm_num, by norm_num, ?_, ?_⟩
    · show ∃ k : ℤ, ((trefoilVisit c b : ℕ) : ℝ) / 6 + 1 / 6 =
        ((trefoilVisit (c + 1 : Fin 3) (!b) : ℕ) : ℝ) / 6 + k
      rw [hv]
      exact sixth_add_one _
    · intro u hu hd
      simp only at hu
      set m := trefoilVisit c b
      have hm : ((m : ℕ) : ℝ) < 6 := by exact_mod_cast m.isLt
      have hm5 : ((m : ℕ) : ℝ) + 1 ≤ 6 := by exact_mod_cast m.isLt
      have hu' : u ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨le_of_lt (lt_of_le_of_lt (by positivity) hu.1), by linarith [hu.2]⟩
      obtain ⟨n, hn⟩ := (trefoil_isDoublePoint (p := (⟨0, Nat.zero_lt_one⟩, u)) hu').1 hd
      simp only at hn
      have h1 : (m : ℕ) < (n : ℕ) := by
        exact_mod_cast (show ((m : ℕ) : ℝ) < (n : ℕ) by linarith [hu.1])
      have h2 : (n : ℕ) < (m : ℕ) + 1 := by
        exact_mod_cast (show ((n : ℕ) : ℝ) < (m : ℕ) + 1 by linarith [hu.2])
      omega
  · rw [show LinkDiagram.trefoil.numFreeCircles = 0 from rfl]
    have : IsEmpty {i : Fin trefoilKnot.numComponents //
        ∀ _x : Fin LinkDiagram.trefoil.numCrossings × Bool,
          (⟨0, Nat.zero_lt_one⟩ : Fin trefoilKnot.numComponents) ≠ i} :=
      ⟨fun i => i.2 (⟨0, Nat.succ_pos 2⟩, true) (Fin.ext (Nat.lt_one_iff.1 i.1.2).symm)⟩
    exact Nat.card_of_isEmpty.symm

theorem trefoil_isProjectionOf : LinkDiagram.trefoil.IsProjectionOf trefoilKnot :=
  ⟨trefoilKnot_isGeneric, trefoilStrand, trefoil_isProjectionVia⟩

end Canon.KnotExample

end
