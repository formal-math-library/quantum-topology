import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Crossings
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.AnnularCoordinates

/-!
# A link along the annular curves of a grid diagram

Such a link is braided about the axis of the annulus and in general position. Its double points
are the crossings of vertical with horizontal pieces, the vertical one higher, and one is positive
exactly when the vertical piece runs downwards. The number of its sheets further out than a
radius on a ray is counted by rows.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.GridDiagram

variable {n : ℕ} (G : GridDiagram n) {κ : ℝ}

/-- The shadow of the annular curve through a column within a unit of time. -/
def annularShadow (κ : ℝ) (i : Fin n) (u : ℝ) : ℝ × ℝ :=
  (((n : ℝ) + 1 - G.annularY i u) * cos (2 * π * (G.annularX κ i u + 1 / 2) / n),
    ((n : ℝ) + 1 - G.annularY i u) * sin (2 * π * (G.annularX κ i u + 1 / 2) / n))

theorem hasDerivAt_annularShadow (i : Fin n) (u : ℝ) :
    HasDerivAt (G.annularShadow κ i)
      (-deriv (G.annularY i) u * cos (2 * π * (G.annularX κ i u + 1 / 2) / n) -
          ((n : ℝ) + 1 - G.annularY i u) * sin (2 * π * (G.annularX κ i u + 1 / 2) / n) *
            (2 * π * deriv (G.annularX κ i) u / n),
        -deriv (G.annularY i) u * sin (2 * π * (G.annularX κ i u + 1 / 2) / n) +
          ((n : ℝ) + 1 - G.annularY i u) * cos (2 * π * (G.annularX κ i u + 1 / 2) / n) *
            (2 * π * deriv (G.annularX κ i) u / n)) u := by
  have hy := (((G.annularY_contDiff i).differentiable (by simp) u).hasDerivAt).const_sub
    ((n : ℝ) + 1)
  have hx := (((((G.annularX_contDiff (κ := κ) i).differentiable (by simp) u).hasDerivAt).add_const
    (1 / 2 : ℝ)).const_mul (2 * π)).div_const (n : ℝ)
  exact ((hy.mul hx.cos).congr_deriv (by ring)).prodMk ((hy.mul hx.sin).congr_deriv (by ring))

theorem planeCross_annularShadow (i : Fin n) (u : ℝ) :
    Link.planeCross (G.annularShadow κ i u) (deriv (G.annularShadow κ i) u) =
      ((n : ℝ) + 1 - G.annularY i u) ^ 2 * (2 * π * deriv (G.annularX κ i) u / n) := by
  rw [(G.hasDerivAt_annularShadow i u).deriv]
  simp only [Link.planeCross, annularShadow]
  linear_combination ((n : ℝ) + 1 - G.annularY i u) ^ 2 *
    (2 * π * deriv (G.annularX κ i) u / n) *
      sin_sq_add_cos_sq (2 * π * (G.annularX κ i u + 1 / 2) / n)

variable {B : Link} (e : G.Component ≃ Fin B.numComponents)

/-- The time along the strand at a parameter of the link. -/
def annularClock (q : Fin B.numComponents × ℝ) : ℝ :=
  Function.minimalPeriod G.componentPerm (Quotient.out (e.symm q.1)) * q.2

/-- The column that the unit of time at a parameter starts in. -/
def annularColumn (q : Fin B.numComponents × ℝ) : Fin n :=
  G.columnAt (Quotient.out (e.symm q.1)) (G.annularClock e q)

/-- The time within the unit at a parameter. -/
def annularTime (q : Fin B.numComponents × ℝ) : ℝ :=
  Int.fract (G.annularClock e q)

theorem annularTime_mem (q : Fin B.numComponents × ℝ) : G.annularTime e q ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem exists_annularParam (i : Fin n) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∃ q : Fin B.numComponents × ℝ, G.annularColumn e q = i ∧ G.annularTime e q = u := by
  set b := Quotient.out (G.component i)
  obtain ⟨m, hm⟩ : G.componentPerm.SameCycle b i :=
    Quotient.exact (Quotient.out_eq (G.component i))
  have hN : (Function.minimalPeriod G.componentPerm b : ℝ) ≠ 0 := by
    exact_mod_cast (G.minimalPeriod_pos b).ne'
  refine ⟨(e (G.component i), ((m : ℝ) + u) / Function.minimalPeriod G.componentPerm b), ?_, ?_⟩
  all_goals simp only [annularColumn, annularTime, annularClock, Equiv.symm_apply_apply, b] at *
  · rw [mul_div_cancel₀ _ hN, columnAt, Int.floor_intCast_add,
      Int.floor_eq_zero_iff.2 hu, add_zero, hm]
  · rw [mul_div_cancel₀ _ hN, Int.fract_intCast_add, Int.fract_eq_self.2 hu]

variable {e} (hB : ∀ c t, B.curve (e c) t = G.annularCurve κ c t)
include hB

theorem curve_eq_annularStrand (q : Fin B.numComponents × ℝ) :
    B.curve q.1 q.2 =
      G.annularStrand κ (Quotient.out (e.symm q.1)) (G.annularClock e q) := by
  conv_lhs => rw [← e.apply_symm_apply q.1, hB]
  rfl

theorem curve_eq_annularPoint (q : Fin B.numComponents × ℝ) :
    B.curve q.1 q.2 = annularPoint n (G.annularX κ (G.annularColumn e q) (G.annularTime e q))
      (G.annularY (G.annularColumn e q) (G.annularTime e q))
      (sin (2 * π * G.annularTime e q)) :=
  (G.curve_eq_annularStrand hB q).trans (G.annularStrand_eq _ _)

theorem shadow_eq_annularShadow (q : Fin B.numComponents × ℝ) :
    B.shadow q.1 q.2 = G.annularShadow κ (G.annularColumn e q) (G.annularTime e q) := by
  simp [Link.shadow, G.curve_eq_annularPoint hB q, annularPoint, annularShadow]

theorem annular_sameParam_iff (hk : IsSmallTilt κ) {q q' : Fin B.numComponents × ℝ} :
    SameParam q q' ↔
      G.annularColumn e q = G.annularColumn e q' ∧ G.annularTime e q = G.annularTime e q' := by
  constructor
  · rintro ⟨h₁, k, hk'⟩
    refine G.annularStrand_eq_imp hk ?_
    rw [← G.curve_eq_annularStrand hB, ← G.curve_eq_annularStrand hB, ← h₁, hk']
    simpa using ((B.periodic q.1).int_mul k q.2).symm
  · rintro ⟨hc, ht⟩
    obtain ⟨h₁, k, hk'⟩ := G.eq_of_columnAt_eq_of_fract_eq hc ht
    exact ⟨e.symm.injective h₁, k, hk'⟩

theorem deriv_shadow_annular (q : Fin B.numComponents × ℝ) :
    deriv (B.shadow q.1) q.2 =
      (Function.minimalPeriod G.componentPerm (Quotient.out (e.symm q.1)) : ℝ) •
        deriv (G.annularShadow κ (G.annularColumn e q)) (G.annularTime e q) := by
  obtain ⟨j, t⟩ := q
  set N : ℝ := ((Function.minimalPeriod G.componentPerm (Quotient.out (e.symm j)) : ℕ) : ℝ)
    with hNdef
  have hN : 0 < N := by
    have := G.minimalPeriod_pos (Quotient.out (e.symm j))
    positivity
  set m := ⌊N * t⌋ with hm
  have heq : EqOn (B.shadow j)
      (fun s => G.annularShadow κ (G.annularColumn e (j, t)) (N * s - m))
      (Ico t (t + (1 - Int.fract (N * t)) / N)) := fun s hs => by
    have h₁ : N * s < m + 1 := by
      have h := mul_lt_mul_of_pos_left hs.2 hN
      rw [mul_add, mul_div_cancel₀ _ hN.ne', Int.fract] at h
      linarith
    have h₀ : (m : ℝ) ≤ N * s := (Int.floor_le _).trans (mul_le_mul_of_nonneg_left hs.1 hN.le)
    have hfl : ⌊N * s⌋ = m := Int.floor_eq_iff.2 ⟨h₀, h₁⟩
    rw [G.shadow_eq_annularShadow hB (j, s)]
    simp [annularColumn, annularTime, annularClock, columnAt, Int.fract, ← hNdef, hfl, ← hm]
  have hpos : t < t + (1 - Int.fract (N * t)) / N := by
    have := Int.fract_lt_one (N * t)
    have : 0 < (1 - Int.fract (N * t)) / N := div_pos (by linarith) hN
    linarith
  have hd : HasDerivAt (fun s => G.annularShadow κ (G.annularColumn e (j, t)) (N * s - m))
      (N • deriv (G.annularShadow κ (G.annularColumn e (j, t))) (G.annularTime e (j, t))) t := by
    have h₁ : HasDerivAt (G.annularShadow κ (G.annularColumn e (j, t)))
        (deriv (G.annularShadow κ (G.annularColumn e (j, t))) (G.annularTime e (j, t)))
        (N * t - m) :=
      (G.hasDerivAt_annularShadow _ _).differentiableAt.hasDerivAt
    have h₂ : HasDerivAt (fun s => N * s - m) N t := by
      simpa using ((hasDerivAt_id' t).const_mul N).sub_const (m : ℝ)
    exact HasDerivAt.scomp (h := fun s => N * s - m) t h₁ h₂
  refine (uniqueDiffWithinAt_Ici t).eq_deriv _
    ((B.contDiff_shadow j).differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
    (hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (heq ⟨le_rfl, hpos⟩))
  exact Filter.eventually_of_mem (Ico_mem_nhdsGE hpos) heq

theorem annular_isBraided (hk : IsSmallTilt κ) : B.IsBraided := fun j t => by
  rw [G.shadow_eq_annularShadow hB (j, t), G.deriv_shadow_annular hB (j, t)]
  have h : ∀ (a : ℝ) (x y : ℝ × ℝ), Link.planeCross x (a • y) = a * Link.planeCross x y :=
    fun a x y => by simp [Link.planeCross]; ring
  rw [h, planeCross_annularShadow]
  have hu := G.annularTime_mem e (j, t)
  have := G.deriv_annularX_pos hk (G.annularColumn e (j, t)) ⟨hu.1, hu.2.le⟩
  have := G.annularY_lt (G.annularColumn e (j, t)) (G.annularTime e (j, t))
  have := G.minimalPeriod_pos (Quotient.out (e.symm j))
  have hn : (0 : ℝ) < n := by exact_mod_cast G.pos
  have : (0 : ℝ) <
      (n : ℝ) + 1 - G.annularY (G.annularColumn e (j, t)) (G.annularTime e (j, t)) := by
    linarith
  positivity

theorem annular_meet_cases (hk : IsSmallTilt κ) {p q : Fin B.numComponents × ℝ}
    (h : B.shadow p.1 p.2 = B.shadow q.1 q.2) :
    SameParam p q ∨
      (G.IsAnnularCrossing (G.annularColumn e p) (G.annularColumn e q) (G.annularTime e p) ∧
        1 / 2 ≤ G.annularTime e q) ∨
      (G.IsAnnularCrossing (G.annularColumn e q) (G.annularColumn e p) (G.annularTime e q) ∧
        1 / 2 ≤ G.annularTime e p) := by
  simp only [Link.shadow, G.curve_eq_annularStrand hB, Prod.ext_iff] at h
  rw [G.annular_sameParam_iff hB hk]
  exact G.annularStrand_meet hk h.1 h.2

/-- At a crossing the vertical velocity followed by the horizontal one turns to the left exactly
when the vertical piece runs downwards. -/
theorem planeCross_annular_crossing (hk : IsSmallTilt κ) {p q : Fin B.numComponents × ℝ}
    (h : B.shadow p.1 p.2 = B.shadow q.1 q.2)
    (hc : G.IsAnnularCrossing (G.annularColumn e p) (G.annularColumn e q) (G.annularTime e p))
    (hq : 1 / 2 ≤ G.annularTime e q) :
    Link.planeCross (deriv (B.shadow p.1) p.2) (deriv (B.shadow q.1) q.2) ≠ 0 ∧
      (0 < Link.planeCross (deriv (B.shadow p.1) p.2) (deriv (B.shadow q.1) q.2) ↔
        G.O (G.annularColumn e p) < G.X (G.annularColumn e p)) := by
  rw [G.shadow_eq_annularShadow hB p, G.shadow_eq_annularShadow hB q] at h
  rw [G.deriv_shadow_annular hB p, G.deriv_shadow_annular hB q,
    (G.hasDerivAt_annularShadow _ _).deriv, (G.hasDerivAt_annularShadow _ _).deriv]
  set i := G.annularColumn e p
  set a := G.annularColumn e q
  set u := G.annularTime e p
  set v := G.annularTime e q
  have hv := G.annularTime_mem e q
  have hY : G.annularY a v = G.annularY i u := by rw [G.annularY_of_half_le a hq, hc.2.1]
  have hv0 : deriv (G.annularY a) v = 0 := by
    rw [deriv_annularY, deriv_smoothTransition_eq_zero (Or.inr (by linarith)), mul_zero, mul_zero]
  have hr : 0 < (n : ℝ) + 1 - G.annularY i u := by linarith [G.annularY_lt i u]
  simp only [annularShadow, Prod.mk.injEq, hY, mul_eq_mul_left_iff, hr.ne', or_false] at h
  rw [hv0, hY, ← h.1, ← h.2]
  have hN : ∀ c, (0 : ℝ) < Function.minimalPeriod G.componentPerm (Quotient.out (e.symm c)) :=
    fun c => by exact_mod_cast G.minimalPeriod_pos _
  have hX := G.deriv_annularX_pos hk a ⟨hv.1, hv.2.le⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast G.pos
  have hD : 0 < 2 * deriv smoothTransition (2 * u) :=
    mul_pos two_pos (deriv_smoothTransition_pos (by linarith [hc.1.1]) (by linarith [hc.1.2]))
  have key : ∀ (M M' c s a₁ b D : ℝ), s ^ 2 + c ^ 2 = 1 →
      Link.planeCross (M • (-D * c - a₁ * s * b, -D * s + a₁ * c * b))
        (M' • (-0 * c - ((n : ℝ) + 1 - G.annularY i u) * s * (2 * π * deriv (G.annularX κ a) v / n),
          -0 * s + ((n : ℝ) + 1 - G.annularY i u) * c * (2 * π * deriv (G.annularX κ a) v / n))) =
      -D * (M * M' * ((n : ℝ) + 1 - G.annularY i u) * (2 * π * deriv (G.annularX κ a) v / n)) :=
    fun M M' c s a₁ b D hcs => by
      simp only [Link.planeCross, Prod.smul_mk, smul_eq_mul]
      linear_combination (-D * (M * M' * ((n : ℝ) + 1 - G.annularY i u) *
        (2 * π * deriv (G.annularX κ a) v / n))) * hcs
  rw [key _ _ _ _ _ _ _ (sin_sq_add_cos_sq _), deriv_annularY]
  have hK := mul_pos (mul_pos (mul_pos (hN p.1) (hN q.1)) hr)
    (div_pos (mul_pos (mul_pos two_pos pi_pos) hX) hn)
  refine ⟨mul_ne_zero (neg_ne_zero.2 (mul_ne_zero ?_ hD.ne')) hK.ne', ?_⟩
  · exact sub_ne_zero.2 fun h' => G.O_ne_X i (natCast_fin_inj.1 h')
  rw [mul_pos_iff_of_pos_right hK, neg_pos, ← not_le, mul_nonneg_iff_of_pos_right hD, not_le,
    sub_neg, Nat.cast_lt, Fin.val_fin_lt]

theorem annular_isGeneric (hk : IsSmallTilt κ) : B.IsGeneric where
  immersed j t h := by
    have := G.annular_isBraided hB hk j t
    rw [h] at this
    simp [Link.planeCross] at this
  double p q r hp hq hr hpq hpr := by
    by_contra hne
    simp only [not_or] at hne
    have hs : ∀ {x y : Fin B.numComponents × ℝ}, x.2 ∈ Ico (0 : ℝ) 1 → y.2 ∈ Ico (0 : ℝ) 1 →
        x ≠ y → B.shadow x.1 x.2 = B.shadow y.1 y.2 →
        (G.annularTime e x < 1 / 2 ∧ 1 / 2 ≤ G.annularTime e y) ∨
          (G.annularTime e y < 1 / 2 ∧ 1 / 2 ≤ G.annularTime e x) := fun hx hy hxy he => by
      rcases G.annular_meet_cases hB hk he with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact absurd (B.eq_of_sameParam_of_mem hx hy h) hxy
      · exact Or.inl ⟨h.1.2, h'⟩
      · exact Or.inr ⟨h.1.2, h'⟩
    rcases hs hp hq hne.1 hpq with h₁ | h₁ <;> rcases hs hp hr hne.2.1 hpr with h₂ | h₂ <;>
      rcases hs hq hr hne.2.2 (hpq.symm.trans hpr) with h₃ | h₃ <;> linarith
  transverse p q hp hq hne he := by
    rcases G.annular_meet_cases hB hk he with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact absurd (B.eq_of_sameParam_of_mem hp hq h) hne
    · exact (G.planeCross_annular_crossing hB hk he h h').1
    · intro h0
      refine (G.planeCross_annular_crossing hB hk he.symm h h').1 ?_
      simp only [Link.planeCross] at h0 ⊢
      linarith

theorem annular_radius_turns (hk : IsSmallTilt κ) (q : Fin B.numComponents × ℝ) :
    B.radius q.1 q.2 = (n : ℝ) + 1 - G.annularY (G.annularColumn e q) (G.annularTime e q) ∧
      ∃ k : ℤ, B.turns q.1 q.2 =
        (G.annularX κ (G.annularColumn e q) (G.annularTime e q) + 1 / 2) / n + k := by
  have hb := G.annular_isBraided hB hk
  set r := (n : ℝ) + 1 - G.annularY (G.annularColumn e q) (G.annularTime e q) with hr'
  set x := (G.annularX κ (G.annularColumn e q) (G.annularTime e q) + 1 / 2) / n
  have hr : 0 < r := by
    linarith [G.annularY_lt (G.annularColumn e q) (G.annularTime e q)]
  have hexp : Complex.exp (B.logShadow q.1 q.2) =
      Complex.exp ((Real.log r : ℝ) + (2 * π * x : ℝ) * Complex.I) := by
    rw [hb.exp_logShadow, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, Real.exp_log hr,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Link.planePoint, G.shadow_eq_annularShadow hB q, annularShadow, ← hr', x,
      mul_div_assoc]
    push_cast
    ring
  obtain ⟨k, hk'⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  refine ⟨?_, k, ?_⟩
  · simp [Link.radius, hk', Real.exp_log hr]
  · simp only [Link.turns, hk']
    simp
    field_simp

/-- On the ray of the column coordinate `x` the sheets further out than the row coordinate `y`
are the rows of a set `R`, when exactly these rows have horizontal pieces below `y` that meet the
ray and no other piece below `y` meets it. -/
theorem numOuter_eq_card (hk : IsSmallTilt κ) {x y : ℝ} {R : Finset (Fin n)}
    (hsub : ∀ i, ∀ u ∈ Ico (0 : ℝ) 1, (∃ k : ℤ, G.annularX κ i u = x + k * n) →
      G.annularY i u < y → 1 / 2 ≤ u ∧ G.O i ∈ R)
    (hmem : ∀ a, G.O a ∈ R → (G.O a : ℝ) < y ∧
      ∃ u ∈ Ico (1 / 2 : ℝ) 1, ∃ k : ℤ, G.annularX κ a u = x + k * n) :
    (G.annular_isBraided hB hk).numOuter ((n : ℝ) + 1 - y) ((x + 1 / 2) / n) = R.card := by
  set hb := G.annular_isBraided hB hk
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast G.pos.ne'
  set φ := (x + 1 / 2) / n with hφ
  have hray : ∀ a : hb.Sheet, ∃ k : ℤ, G.annularX κ (G.annularColumn e (hb.pointAt a φ))
      (G.annularTime e (hb.pointAt a φ)) = x + k * n := fun a => by
    obtain ⟨-, k, hk'⟩ := G.annular_radius_turns hB hk (hb.pointAt a φ)
    rw [show B.turns (hb.pointAt a φ).1 (hb.pointAt a φ).2 = φ + ((a.2 : ℕ) : ℝ) from
      hb.turns_paramAt _ _] at hk'
    refine ⟨(a.2 : ℕ) - k, ?_⟩
    have e₁ := congrArg (fun z : ℝ => z * n) hk'
    simp only [hφ, add_mul, div_mul_cancel₀ _ hn] at e₁
    push_cast
    linarith
  have hrad : ∀ a : hb.Sheet, hb.sheetRadius a φ = (n : ℝ) + 1 -
      G.annularY (G.annularColumn e (hb.pointAt a φ)) (G.annularTime e (hb.pointAt a φ)) :=
    fun a => (G.annular_radius_turns hB hk (hb.pointAt a φ)).1
  unfold Link.IsBraided.numOuter
  refine Finset.card_bij (fun a _ => G.O (G.annularColumn e (hb.pointAt a φ))) (fun a ha => ?_)
    (fun a ha a' ha' h => ?_) (fun r hr => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrad] at ha
    exact (hsub _ _ (G.annularTime_mem e _) (hray a) (by linarith)).2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrad] at ha ha'
    have hu := (hsub _ _ (G.annularTime_mem e _) (hray a) (by linarith)).1
    have hu' := (hsub _ _ (G.annularTime_mem e _) (hray a') (by linarith)).1
    have hc := G.O.injective h
    obtain ⟨k, hk₁⟩ := hray a
    obtain ⟨l, hl⟩ := hray a'
    rw [← hc] at hl
    refine hb.eq_of_sameParam (φ := φ) ((G.annular_sameParam_iff hB hk).2 ⟨hc, ?_⟩)
    exact G.horizontal_eq_of_congr hk.mem_Icc ((G.annularX_strictMonoOn hk _).mono
      (Icc_subset_Icc_left (by norm_num))) ⟨hu, (G.annularTime_mem e _).2.le⟩
      ⟨hu', (G.annularTime_mem e _).2.le⟩ (k := k - l) (by push_cast; linarith)
  · obtain ⟨i, rfl⟩ : ∃ i, G.O i = r := ⟨G.O.symm r, G.O.apply_symm_apply r⟩
    obtain ⟨hlt, u, hu, k, hk'⟩ := hmem i hr
    obtain ⟨q, hqi, hqu⟩ := G.exists_annularParam e i (u := u) ⟨by linarith [hu.1], hu.2⟩
    obtain ⟨hqr, l, hql⟩ := G.annular_radius_turns hB hk q
    rw [hqi, hqu, hk', show (x + k * n + 1 / 2) / n = φ + k by rw [hφ]; field_simp; ring] at hql
    obtain ⟨a, ha⟩ := hb.exists_sheet (j := q.1) (t := q.2) (φ := φ) (k := k + l)
      (by push_cast; linarith)
    have hcol := (G.annular_sameParam_iff hB hk).1 ha
    refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by rw [hcol.1, hqi]⟩
    rw [hb.sheetRadius_eq_of_sameParam ha, hqr, hqi, hqu, G.annularY_of_half_le i hu.1]
    linarith

theorem card_sheet_eq_numStrands (hk : IsSmallTilt κ) :
    Fintype.card (G.annular_isBraided hB hk).Sheet = G.numStrands := by
  set hb := G.annular_isBraided hB hk
  set t : Fin n := ⟨0, G.pos⟩ with ht
  have hiff := fun a => G.exists_horizontal_at_line_iff hk a t
  have h := G.numOuter_eq_card hB hk (x := -1 / 2) (y := n) (R := G.activeRows t)
    (fun i u hu hray _ => by
      rcases lt_or_ge u (1 / 2) with h | h
      · obtain ⟨k, hk'⟩ := hray
        rw [G.annularX_of_le_half i h.le] at hk'
        have b := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc u)
        obtain ⟨rfl, rfl⟩ := column_eq_of_congr (j := t) (y := -1 / 2) (k := k)
          (abs_lt.2 ⟨by linarith, by linarith⟩) (hk'.trans (by simp [ht]))
        simp [ht] at hk'
        linarith
      · refine ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff i).1 ⟨u, ⟨h, hu.2⟩, ?_⟩⟩⟩
        obtain ⟨k, hk'⟩ := hray
        exact ⟨k, by rw [hk', ht]; push_cast; ring⟩)
    fun a ha => by
      refine ⟨by exact_mod_cast (G.O a).isLt, ?_⟩
      obtain ⟨u, hu, k, hk'⟩ := (hiff a).2 (Finset.mem_filter.1 ha).2
      exact ⟨u, hu, k, by rw [hk', ht]; push_cast; ring⟩
  rw [numStrands, ← h]
  unfold Link.IsBraided.numOuter
  refine (Finset.card_univ.symm.trans (congrArg Finset.card (Finset.eq_univ_iff_forall.2 fun a =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩).symm))
  have hr := (G.annular_radius_turns hB hk (hb.pointAt a ((-1 / 2 + 1 / 2) / n))).1
  have := G.annularY_lt (G.annularColumn e (hb.pointAt a ((-1 / 2 + 1 / 2) / n)))
    (G.annularTime e (hb.pointAt a ((-1 / 2 + 1 / 2) / n)))
  simp only [Link.IsBraided.sheetRadius, Link.IsBraided.pointAt] at hr this ⊢
  linarith

end Canon.GridDiagram
