import Canon.Other.Proofs.Floer.Grid.Curve
import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The curves of a grid diagram form a link
-/

noncomputable section

open Real Filter
open scoped ContDiff Topology

namespace Canon

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

theorem componentPerm_ne (i : Fin n) : G.componentPerm i ≠ i := fun h ↦
  G.O_ne_X i (by simpa [componentPerm, Equiv.symm_apply_eq] using h)

/-- Starting one component from another of its columns shifts the parameter by a whole number. -/
theorem strand_add_int (b : Fin n) (s : ℝ) (m : ℤ) :
    G.strand b (s + m) = G.strand ((G.componentPerm ^ m) b) s := by
  have h1 : G.columnAt b (s + m) = G.columnAt ((G.componentPerm ^ m) b) s := by
    simp only [columnAt, Int.floor_add_intCast, zpow_add, Equiv.Perm.mul_apply]
  have h2 : sin (2 * π * (s + m)) = sin (2 * π * s) := by
    rw [mul_add, show 2 * π * (m : ℝ) = m * (2 * π) by ring, sin_add_int_mul_two_pi]
  simp only [strand, h1, Int.fract_add_intCast, h2]

theorem componentPerm_zpow_minimalPeriod (b : Fin n) :
    (G.componentPerm ^ (Function.minimalPeriod G.componentPerm b : ℤ)) b = b := by
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
  exact Function.iterate_minimalPeriod

theorem strand_periodic (b : Fin n) (s : ℝ) :
    G.strand b (s + Function.minimalPeriod G.componentPerm b) = G.strand b s := by
  have h := G.componentPerm_zpow_minimalPeriod b
  have := G.strand_add_int b s (Function.minimalPeriod G.componentPerm b)
  rw [h] at this
  exact_mod_cast this

theorem minimalPeriod_pos (b : Fin n) : 0 < Function.minimalPeriod G.componentPerm b :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    (G.componentPerm.injective.mem_periodicPts b)

/-- The three coordinates of a strand near a whole unit of time. -/
theorem strand_eventuallyEq_fst (b : Fin n) (m : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo ((m : ℝ) - 1 / 2) (m + 1 / 2)) :
    G.strand b s =
      !₂[((G.componentPerm ^ m) b : ℝ) +
          (((G.componentPerm ^ m) b : ℝ) - (G.componentPerm ^ (m - 1)) b) *
            (smoothTransition (2 * (s - m) + 1) - 1),
        (G.X ((G.componentPerm ^ m) b) : ℝ) +
          ((G.O ((G.componentPerm ^ m) b) : ℝ) - G.X ((G.componentPerm ^ m) b)) *
            smoothTransition (2 * (s - m)),
        sin (2 * π * s)] := by
  obtain ⟨hs1, hs2⟩ := hs
  rcases lt_or_ge s (m : ℝ) with hlt | hge
  · have hfl : ⌊s⌋ = m - 1 := Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith)
    have hfr : Int.fract s = s - m + 1 := by rw [Int.fract, hfl]; push_cast; ring
    have hcol : G.componentPerm ((G.componentPerm ^ (m - 1)) b) = (G.componentPerm ^ m) b := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
    have hX : G.X ((G.componentPerm ^ m) b) = G.O ((G.componentPerm ^ (m - 1)) b) := by
      rw [← hcol]; simp [componentPerm]
    simp only [strand, columnAt, hfl, hfr, hcol,
      smoothTransition.one_of_one_le (show 1 ≤ 2 * (s - m + 1) by linarith),
      show 2 * (s - m + 1) - 1 = 2 * (s - m) + 1 by ring,
      smoothTransition.zero_of_nonpos (show 2 * (s - m) ≤ 0 by linarith), hX]
    ext k
    fin_cases k <;> simp <;> ring
  · have hfl : ⌊s⌋ = m := Int.floor_eq_iff.2 ⟨hge, by linarith⟩
    have hfr : Int.fract s = s - m := by rw [Int.fract, hfl]
    simp only [strand, columnAt, hfl, hfr,
      smoothTransition.one_of_one_le (show 1 ≤ 2 * (s - m) + 1 by linarith),
      smoothTransition.zero_of_nonpos (show 2 * (s - m) - 1 ≤ 0 by linarith), mul_zero, add_zero,
      sub_self]

/-- The three coordinates of a strand inside one unit of time. -/
theorem strand_eventuallyEq_snd (b : Fin n) (m : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo (m : ℝ) (m + 1)) :
    G.strand b s =
      !₂[((G.componentPerm ^ m) b : ℝ) +
          ((G.componentPerm ((G.componentPerm ^ m) b) : ℝ) - (G.componentPerm ^ m) b) *
            smoothTransition (2 * (s - m) - 1),
        (G.X ((G.componentPerm ^ m) b) : ℝ) +
          ((G.O ((G.componentPerm ^ m) b) : ℝ) - G.X ((G.componentPerm ^ m) b)) *
            smoothTransition (2 * (s - m)),
        sin (2 * π * s)] := by
  have hfl : ⌊s⌋ = m := Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩
  have hfr : Int.fract s = s - m := by rw [Int.fract, hfl]
  simp only [strand, columnAt, hfl, hfr]

theorem strand_contDiff (b : Fin n) : ContDiff ℝ ∞ (G.strand b) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s = ⌊s⌋
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem
      (Ioo_mem_nhds (a := (⌊s⌋ : ℝ) - 1 / 2) (b := ⌊s⌋ + 1 / 2) (by linarith) (by linarith))
      fun u hu ↦ G.strand_eventuallyEq_fst b ⌊s⌋ hu)
    refine (contDiff_euclidean.2 fun k ↦ ?_).contDiffAt
    fin_cases k <;> simp <;> fun_prop
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem
      (Ioo_mem_nhds (a := (⌊s⌋ : ℝ)) (b := ⌊s⌋ + 1)
        (lt_of_le_of_ne (Int.floor_le s) (Ne.symm hs)) (Int.lt_floor_add_one s))
      fun u hu ↦ G.strand_eventuallyEq_snd b ⌊s⌋ hu)
    refine (contDiff_euclidean.2 fun k ↦ ?_).contDiffAt
    fin_cases k <;> simp <;> fun_prop

/-- The height is stationary only at the odd multiples of a quarter. -/
theorem exists_eq_of_cos_two_pi_mul_eq_zero {s : ℝ} (h : cos (2 * π * s) = 0) :
    ∃ j : ℤ, s = (2 * (j : ℝ) + 1) / 4 := by
  obtain ⟨j, hj⟩ := cos_eq_zero_iff.1 h
  have hp := pi_pos
  refine ⟨j, ?_⟩
  field_simp at hj ⊢
  nlinarith

/-- Within a unit of time the height is stationary only in the middles of the two halves. -/
theorem eq_or_eq_of_cos_two_pi_mul_eq_zero {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (h : cos (2 * π * u) = 0) : u = 1 / 4 ∨ u = 3 / 4 := by
  obtain ⟨j, rfl⟩ := exists_eq_of_cos_two_pi_mul_eq_zero h
  have h₀ : -1 < j := by exact_mod_cast (show (-1 : ℝ) < j by linarith [hu.1])
  have h₁ : j < 2 := by exact_mod_cast (show (j : ℝ) < 2 by linarith [hu.2])
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact Or.inl (by norm_num)
  · exact Or.inr (by norm_num)

theorem strand_deriv_ne_zero (b : Fin n) (s : ℝ) : deriv (G.strand b) s ≠ 0 := by
  intro h0
  have hd := ((G.strand_contDiff b).differentiable (by simp) s).hasDerivAt
  rw [h0] at hd
  have hk (k : Fin 3) : HasDerivAt (fun u ↦ G.strand b u k) 0 s := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s hd
  have hz := hk 2
  simp only [strand, Matrix.cons_val] at hz
  have hsin : HasDerivAt (fun u ↦ sin (2 * π * u)) (cos (2 * π * s) * (2 * π)) s := by
    simpa using ((hasDerivAt_id' s).const_mul (2 * π)).sin
  have hcos : cos (2 * π * s) = 0 := by
    have := hz.unique hsin
    simpa [pi_ne_zero] using this.symm
  obtain ⟨j, hs⟩ := exists_eq_of_cos_two_pi_mul_eq_zero hcos
  set m : ℤ := ⌊s⌋
  have hσ : ((G.componentPerm ((G.componentPerm ^ m) b) : ℝ) - (G.componentPerm ^ m) b) ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne (G.componentPerm_ne _))
  have hOX : ((G.O ((G.componentPerm ^ m) b) : ℝ) - G.X ((G.componentPerm ^ m) b)) ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne (G.O_ne_X _))
  obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' j
  · -- a quarter into a unit: the vertical speed does not vanish
    have hm : m = q := Int.floor_eq_iff.2 (by rw [hs]; push_cast; constructor <;> linarith)
    have hy := (hk 1).congr_of_eventuallyEq (eventually_of_mem
      (Ioo_mem_nhds (a := (m : ℝ)) (b := m + 1) (by rw [hm, hs]; push_cast; linarith)
        (by rw [hm, hs]; push_cast; linarith))
      fun u hu ↦ (congrArg (· 1) (G.strand_eventuallyEq_snd b m hu)).symm)
    simp only [Matrix.cons_val] at hy
    have hinner : HasDerivAt (fun u : ℝ ↦ 2 * (u - m)) 2 s := by
      simpa using ((hasDerivAt_id' s).sub_const (m : ℝ)).const_mul (2 : ℝ)
    have hst : HasDerivAt (fun u : ℝ ↦ smoothTransition (2 * (u - m))) (2 * 2) s := by
      refine (HasDerivAt.comp s (h₂ := smoothTransition) (h₂' := 2) ?_ hinner)
      rw [show 2 * (s - m) = 1 / 2 by rw [hm, hs]; push_cast; ring]
      exact smoothTransition_hasDerivAt_half
    have := hy.unique ((hst.const_mul _).const_add _)
    simp [hOX] at this
  · -- three quarters into a unit: the horizontal speed does not vanish
    have hm : m = q := Int.floor_eq_iff.2 (by rw [hs]; push_cast; constructor <;> linarith)
    have hx := (hk 0).congr_of_eventuallyEq (eventually_of_mem
      (Ioo_mem_nhds (a := (m : ℝ)) (b := m + 1) (by rw [hm, hs]; push_cast; linarith)
        (by rw [hm, hs]; push_cast; linarith))
      fun u hu ↦ (congrArg (· 0) (G.strand_eventuallyEq_snd b m hu)).symm)
    simp only [Matrix.cons_val] at hx
    have hinner : HasDerivAt (fun u : ℝ ↦ 2 * (u - m) - 1) 2 s := by
      simpa using (((hasDerivAt_id' s).sub_const (m : ℝ)).const_mul (2 : ℝ)).sub_const 1
    have hst : HasDerivAt (fun u : ℝ ↦ smoothTransition (2 * (u - m) - 1)) (2 * 2) s := by
      refine (HasDerivAt.comp s (h₂ := smoothTransition) (h₂' := 2) ?_ hinner)
      rw [show 2 * (s - m) - 1 = 1 / 2 by rw [hm, hs]; push_cast; ring]
      exact smoothTransition_hasDerivAt_half
    have := hx.unique ((hst.const_mul _).const_add _)
    simp [hσ] at this

/-- Where a point is in its unit of time, judged by the sign of its height. -/
theorem sin_two_pi_mul_fract (s : ℝ) : sin (2 * π * Int.fract s) = sin (2 * π * s) := by
  rw [Int.fract, mul_sub, show 2 * π * (⌊s⌋ : ℝ) = ⌊s⌋ * (2 * π) by ring,
    sin_sub_int_mul_two_pi]

theorem sin_pos_iff_fract {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    0 < sin (2 * π * u) ↔ 0 < u ∧ u < 1 / 2 := by
  have hp := pi_pos
  constructor
  · intro h
    by_contra hc
    simp only [not_and_or, not_lt] at hc
    rcases hc with hc | hc
    · simp [le_antisymm hc h0] at h
    · have := sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * π * u - 2 * π)
        (by nlinarith) (by nlinarith)
      rw [sin_sub_two_pi] at this
      linarith
  · rintro ⟨h0', h1'⟩
    exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

theorem sin_neg_iff_fract {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    sin (2 * π * u) < 0 ↔ 1 / 2 < u := by
  have hp := pi_pos
  constructor
  · intro h
    by_contra hc
    have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * u) (by positivity) (by nlinarith)
    linarith
  · intro h
    have := sin_neg_of_neg_of_neg_pi_lt (x := 2 * π * u - 2 * π) (by nlinarith) (by nlinarith)
    rwa [sin_sub_two_pi] at this

theorem natCast_fin_inj {i j : Fin n} : (i : ℝ) = j ↔ i = j := by
  rw [Nat.cast_inj, Fin.val_inj]

/-- A point of the link determines the column and the time within the unit. -/
theorem strand_eq_imp {b b' : Fin n} {s s' : ℝ} (h : G.strand b s = G.strand b' s') :
    G.columnAt b s = G.columnAt b' s' ∧ Int.fract s = Int.fract s' := by
  have hc (k : Fin 3) := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p k) h
  have hx := hc 0
  have hy := hc 1
  have hz := hc 2
  simp only [strand, Matrix.cons_val] at hx hy hz
  rw [← sin_two_pi_mul_fract, ← sin_two_pi_mul_fract s'] at hz
  set i := G.columnAt b s
  set i' := G.columnAt b' s'
  set u := Int.fract s
  set u' := Int.fract s'
  have u0 : 0 ≤ u := Int.fract_nonneg s
  have u1 : u < 1 := Int.fract_lt_one s
  have v0 : 0 ≤ u' := Int.fract_nonneg s'
  have v1 : u' < 1 := Int.fract_lt_one s'
  have hOX : ∀ k, (G.O k : ℝ) - G.X k ≠ 0 := fun k ↦
    sub_ne_zero.2 fun e ↦ G.O_ne_X k (natCast_fin_inj.1 e)
  have hσ : (G.componentPerm i : ℝ) - i ≠ 0 :=
    sub_ne_zero.2 fun e ↦ G.componentPerm_ne i (natCast_fin_inj.1 e)
  rcases lt_trichotomy (sin (2 * π * u)) 0 with hu | hu | hu
  · have hu' := (sin_neg_iff_fract v0 v1).1 (hz ▸ hu)
    have hu := (sin_neg_iff_fract u0 u1).1 hu
    rw [smoothTransition.one_of_one_le (show 1 ≤ 2 * u by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * u' by linarith)] at hy
    have hi : i = i' := G.O.injective (natCast_fin_inj.1 (by linarith))
    rw [← hi] at hx
    refine ⟨hi, ?_⟩
    have := smoothTransition_strictMonoOn.injOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (mul_left_cancel₀ hσ (by linarith) :
        smoothTransition (2 * u - 1) = smoothTransition (2 * u' - 1))
    linarith
  · have key : ∀ w : ℝ, 0 ≤ w → w < 1 → sin (2 * π * w) = 0 → w = 0 ∨ w = 1 / 2 := by
      intro w w0 w1 hw
      rcases w0.eq_or_lt with hw0 | hw0
      · exact Or.inl hw0.symm
      refine Or.inr (le_antisymm ?_ ?_)
      · by_contra hlt
        linarith [(sin_neg_iff_fract w0 w1).2 (by linarith)]
      · by_contra hlt
        linarith [(sin_pos_iff_fract w0 w1).2 ⟨hw0, by linarith⟩]
    have hm1 : smoothTransition (-1) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    rcases key u u0 u1 hu with eu | eu <;> rcases key u' v0 v1 (hz ▸ hu) with eu' | eu' <;>
      (rw [eu, eu'] at hx hy; norm_num [eu, eu', hm1, smoothTransition.zero, smoothTransition.one,
        smoothTransition.zero_of_nonpos, natCast_fin_inj] at hx hy ⊢)
    · exact Fin.ext hx
    · exact G.O_ne_X i' (Fin.ext (by rw [Fin.ext hx] at hy; linarith))
    · exact G.O_ne_X i' (Fin.ext (by rw [Fin.ext hx] at hy; linarith))
    · exact Fin.ext hx
  · have hu' := (sin_pos_iff_fract v0 v1).1 (hz ▸ hu)
    have hu := (sin_pos_iff_fract u0 u1).1 hu
    rw [smoothTransition.zero_of_nonpos (show 2 * u - 1 ≤ 0 by linarith [hu.2]),
      smoothTransition.zero_of_nonpos (show 2 * u' - 1 ≤ 0 by linarith [hu'.2])] at hx
    have hi : i = i' := natCast_fin_inj.1 (by linarith)
    rw [← hi] at hy
    refine ⟨hi, ?_⟩
    have := smoothTransition_strictMonoOn.injOn ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ (mul_left_cancel₀ (hOX i) (by linarith) :
        smoothTransition (2 * u) = smoothTransition (2 * u'))
    linarith

theorem componentCurve_contDiff (c : G.Component) : ContDiff ℝ ∞ (G.componentCurve c) :=
  (G.strand_contDiff _).comp (contDiff_const.mul contDiff_id)

theorem componentCurve_periodic (c : G.Component) : Function.Periodic (G.componentCurve c) 1 := by
  intro t
  simp only [componentCurve, mul_add, mul_one]
  exact G.strand_periodic _ _

theorem componentCurve_deriv_ne_zero (c : G.Component) (t : ℝ) :
    deriv (G.componentCurve c) t ≠ 0 := by
  have h := (((G.strand_contDiff (Quotient.out c)).differentiable (by simp) _).hasDerivAt.scomp t
    ((hasDerivAt_id' t).const_mul (Function.minimalPeriod G.componentPerm (Quotient.out c) : ℝ)))
  rw [show G.componentCurve c = G.strand (Quotient.out c) ∘
    fun y ↦ (Function.minimalPeriod G.componentPerm (Quotient.out c) : ℝ) * y from rfl, h.deriv]
  refine smul_ne_zero ?_ (G.strand_deriv_ne_zero _ _)
  have := G.minimalPeriod_pos (Quotient.out c)
  positivity

/-- A column and a time within the unit determine the component and the parameter modulo `1`. -/
theorem eq_of_columnAt_eq_of_fract_eq {c c' : G.Component} {s t : ℝ}
    (hcol : G.columnAt (Quotient.out c)
        (Function.minimalPeriod G.componentPerm (Quotient.out c) * s) =
      G.columnAt (Quotient.out c') (Function.minimalPeriod G.componentPerm (Quotient.out c') * t))
    (hfr : Int.fract ((Function.minimalPeriod G.componentPerm (Quotient.out c) : ℝ) * s) =
      Int.fract ((Function.minimalPeriod G.componentPerm (Quotient.out c') : ℝ) * t)) :
    c = c' ∧ ∃ k : ℤ, t = s + k := by
  have hc : c = c' := by
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    apply Quotient.sound
    simp only [columnAt] at hcol
    have hl : G.componentPerm.SameCycle (Quotient.out c) ((G.componentPerm ^
        ⌊(Function.minimalPeriod G.componentPerm (Quotient.out c) : ℝ) * s⌋) (Quotient.out c)) :=
      Equiv.Perm.sameCycle_zpow_right.2 (Equiv.Perm.SameCycle.refl _ _)
    rw [hcol] at hl
    exact Equiv.Perm.sameCycle_zpow_right.1 hl
  subst hc
  refine ⟨rfl, ?_⟩
  set b := Quotient.out c
  set N := Function.minimalPeriod G.componentPerm b with hN
  simp only [columnAt] at hcol
  have hfix : (G.componentPerm ^ (⌊(N : ℝ) * t⌋ - ⌊(N : ℝ) * s⌋)) b = b := by
    have e := congrArg (G.componentPerm ^ (-⌊(N : ℝ) * s⌋)) hcol
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
      neg_add_cancel, neg_add_eq_sub] at e
    exact e.symm
  obtain ⟨k, hk⟩ := (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := G.componentPerm)
    (b := b)).1 hfix
  refine ⟨k, ?_⟩
  have hk' : ((⌊(N : ℝ) * t⌋ : ℝ) - ⌊(N : ℝ) * s⌋) = N * k := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) hk
    push_cast at this
    simpa [hN, Equiv.Perm.smul_def] using this
  have hfr' : (N : ℝ) * s - ⌊(N : ℝ) * s⌋ = N * t - ⌊(N : ℝ) * t⌋ := hfr
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast (G.minimalPeriod_pos b).ne'
  apply mul_left_cancel₀ hpos
  linear_combination hk' - hfr'

theorem componentCurve_eq_imp {c c' : G.Component} {s t : ℝ}
    (h : G.componentCurve c s = G.componentCurve c' t) : c = c' ∧ ∃ k : ℤ, t = s + k :=
  G.eq_of_columnAt_eq_of_fract_eq (G.strand_eq_imp h).1 (G.strand_eq_imp h).2

/-- The oriented link drawn by a planar grid diagram. -/
def link : Link where
  numComponents := Fintype.card G.Component
  curve k := G.componentCurve ((Fintype.equivFin G.Component).symm k)
  smooth _ := G.componentCurve_contDiff _
  periodic _ := G.componentCurve_periodic _
  deriv_ne_zero _ := G.componentCurve_deriv_ne_zero _
  eq_imp i j _ _ h := by
    obtain ⟨hc, hk⟩ := G.componentCurve_eq_imp h
    exact ⟨(Fintype.equivFin G.Component).symm.injective hc, hk⟩

end GridDiagram

end Canon
