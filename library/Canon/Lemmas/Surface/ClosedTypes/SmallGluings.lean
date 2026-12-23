/-
A sphere with one tube is a torus or a sphere with two crosscaps.
-/
import Canon.Lemmas.Surface.ClosedTypes.Uniqueness
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TorusType
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A sphere with one tube

The image of a cylinder with its two ends identified by a rotation-invariant map `w ↦ w ^ s`,
`s = ±1`, is the torus for `s = 1`; for `s = -1` it is the image of another cylinder, each of
whose ends is folded antipodally.

* `Surface.exists_torus_or_two_folds`: every gluing of a sphere with one tube and no folded
  circle is a gluing of a torus or a gluing of a sphere with two folded circles.
* `Surface.IsClosedGluing.tube_of_handle`, `Surface.IsClosedGluing.tube_of_two_folds`: conversely
  a torus, and a sphere with two folded circles, is a sphere with one tube.
-/

open Set Function Metric Topology Real

noncomputable section

namespace Surface

/-- A point of an end of the cylinder is not planar. -/
theorem not_isPlanarAt_cylinder_end (w : Circle) {t : unitInterval} (ht : t = 0 ∨ t = 1) :
    ¬ IsPlanarAt ((w, t) : Circle × unitInterval) := by
  let φ : Circle × unitInterval → EuclideanSpace ℝ (Fin 2) := fun p =>
    ((1 : ℝ) + p.2) • circlePlane p.1
  have hnorm : ∀ p : Circle × unitInterval, ‖φ p‖ = 1 + p.2 := fun p => by
    show ‖((1 : ℝ) + p.2) • circlePlane p.1‖ = _
    rw [norm_smul, norm_circlePlane, mul_one, Real.norm_of_nonneg (by linarith [p.2.2.1])]
  have hφc : Continuous φ :=
    (continuous_const.add (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_circlePlane.comp continuous_fst)
  have hφi : Injective φ := by
    intro p p' h
    have h1 := congrArg norm h
    rw [hnorm, hnorm, add_right_inj] at h1
    refine Prod.ext (injective_circlePlane (smul_right_injective _
      (by linarith [p'.2.2.1] : (1 : ℝ) + p'.2 ≠ 0) ?_)) (Subtype.ext h1)
    simpa [φ, h1] using h
  have hemb : IsEmbedding φ := (hφc.isClosedEmbedding hφi).isEmbedding
  intro hp
  refine not_isPlanarAt_of_mem_closure_compl (mem_range_self (w, t))
    (isPlanarAt_euclideanSpace _) ?_ ((isPlanarAt_homeomorph_iff hemb.toHomeomorph).2 hp)
  rcases ht with rfl | rfl
  · have h1 : ball 0 1 ⊆ (range φ)ᶜ := by
      rintro _ hb ⟨p, rfl⟩
      rw [mem_ball_zero_iff, hnorm] at hb
      linarith [p.2.2.1]
    refine closure_mono h1 ?_
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hnorm]
    simp
  · have h1 : (closedBall 0 2)ᶜ ⊆ (range φ)ᶜ := by
      rintro _ hb ⟨p, rfl⟩
      rw [mem_compl_iff, mem_closedBall_zero_iff, hnorm] at hb
      exact hb (by linarith [p.2.2.2])
    refine closure_mono h1 ?_
    rw [closure_compl, interior_closedBall _ two_ne_zero, mem_compl_iff, mem_ball_zero_iff,
      hnorm, not_lt]
    norm_num

/-- Two parameters in `[0, 1]` of one point of the circle are equal or are the two ends. -/
theorem exp_two_pi_mul_eq_iff {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    Circle.exp (2 * π * a) = Circle.exp (2 * π * b) ↔
      a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hab : a = b + m := by
      have := Real.pi_pos
      nlinarith
    have h1 : (-1 : ℤ) ≤ m ∧ m ≤ 1 := by
      constructor
      · exact_mod_cast (by push_cast; linarith [ha.1, hb.2] : ((-1 : ℤ) : ℝ) ≤ (m : ℤ))
      · exact_mod_cast (by push_cast; linarith [ha.2, hb.1] : ((m : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ))
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · right; left
      push_cast at hab
      constructor <;> linarith [ha.1, hb.2]
    · left
      simpa using hab
    · right; right
      push_cast at hab
      constructor <;> linarith [ha.2, hb.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]
    · rw [mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]

/-- The half turn, as a value of the exponential. -/
theorem exp_add_pi (x : ℝ) : Circle.exp (x + π) = -Circle.exp x := by
  refine Circle.ext ?_
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The cylinder with its ends identified by `w ↦ w ^ s` is a gluing of a sphere with one
tube. -/
theorem isClosedGluing_of_cylinder {Y : Type*} [TopologicalSpace Y] (s : ℤˣ)
    {r : Circle × unitInterval → Y} (hrc : Continuous r) (hrs : Surjective r)
    (hr : ∀ x y, r x = r y ↔ x = y ∨ (∃ w, x = (w, 0) ∧ y = (w ^ (s : ℤ), 1)) ∨
      ∃ w, y = (w, 0) ∧ x = (w ^ (s : ℤ), 1)) :
    IsClosedGluing Y 0 0 1 := by
  refine ⟨Circle × unitInterval, inferInstance, inferInstance, inferInstance, fun i => i.elim0,
    fun _ b w => if b then (w ^ (s : ℤ), 1) else (w, 0), r, isOfType_cylinder,
    { continuous_circle := ?_
      injective_circle := ?_
      not_isPlanarAt := ?_
      pairwise_disjoint := ?_
      continuous := hrc
      eq_iff := ?_ }, hrs⟩
  · rintro (i | ⟨i, b⟩ | i)
    · exact i.elim0
    · cases b <;> simp [gluingCircles] <;> constructor <;> fun_prop
    · exact i.elim0
  · rintro (i | ⟨i, b⟩ | i)
    · exact i.elim0
    · intro w w' h
      cases b <;> simp [gluingCircles] at h
      · exact h
      · simpa [zpow_units_zpow_units] using congrArg (· ^ (s : ℤ)) h
    · exact i.elim0
  · rintro (i | ⟨i, b⟩ | i) w
    · exact i.elim0
    · cases b <;> simp only [gluingCircles, Sum.elim_inr, Sum.elim_inl, if_true,
        Bool.false_eq_true, if_false]
      · exact not_isPlanarAt_cylinder_end _ (Or.inl rfl)
      · exact not_isPlanarAt_cylinder_end _ (Or.inr rfl)
    · exact i.elim0
  · rintro (i | ⟨i, b⟩ | i) (j | ⟨j, b'⟩ | j) hne
    all_goals first | exact i.elim0 | exact j.elim0 | skip
    refine disjoint_left.2 ?_
    rintro x ⟨z, rfl⟩ ⟨w, hw⟩
    cases b <;> cases b' <;> simp [gluingCircles] at hw hne <;>
      exact hne (Subsingleton.elim _ _)
  · intro x y
    rw [hr]
    constructor
    · rintro (h | ⟨w, h₁, h₂⟩ | ⟨w, h₁, h₂⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨0, false, w, by simp [h₁], by simp [h₂]⟩)
      · exact Or.inr (Or.inr ⟨0, true, w, by simp [h₂], by simp [h₁]⟩)
    · rintro (h | ⟨i, -⟩ | ⟨i, b, w, h₁, h₂⟩)
      · exact Or.inl h
      · exact i.elim0
      · cases b <;> simp at h₁ h₂
        · exact Or.inr (Or.inl ⟨w, h₁, h₂⟩)
        · exact Or.inr (Or.inr ⟨w, h₂, h₁⟩)

/-- A gluing of a sphere with one tube is a cylinder with its ends identified by `w ↦ w ^ s`. -/
theorem IsClosedGluing.exists_cylinder {Y : Type*} [TopologicalSpace Y]
    (hY : IsClosedGluing Y 0 0 1) :
    ∃ (r : Circle × unitInterval → Y) (s : ℤˣ), Continuous r ∧ Surjective r ∧
      ∀ x y, r x = r y ↔ x = y ∨ (∃ w, x = (w, 0) ∧ y = (w ^ (s : ℤ), 1)) ∨
        ∃ w, y = (w, 0) ∧ x = (w ^ (s : ℤ), 1) := by
  obtain ⟨P, _, _, _, γf, γt, q, hP, hq, hqs⟩ := hY
  let γ : Fin 2 → Circle → P := fun k => γt 0 (decide (k = 1))
  have hne : ∀ i j : Fin 2, i ≠ j → decide (i = 1) ≠ decide (j = 1) := by decide
  obtain ⟨H, ε, hH⟩ := (show IsOfType P 0 2 0 from hP).exists_homeomorph_of_circles
    isOfType_cylinder (γ := γ) (fun k => hq.continuous_circle (Sum.inr (Sum.inl (0, _))))
    (fun k => hq.injective_circle (Sum.inr (Sum.inl (0, _))))
    (fun k z => hq.not_isPlanarAt (Sum.inr (Sum.inl (0, _))) z)
    (fun i j h => hq.pairwise_disjoint (i := Sum.inr (Sum.inl (0, decide (i = 1))))
      (j := Sum.inr (Sum.inl (0, decide (j = 1)))) fun h' =>
      hne i j h (congrArg Prod.snd (Sum.inl_injective (Sum.inr_injective h'))))
    (δ := fun k w => (w, if k = 1 then 1 else 0)) (fun k => by fun_prop)
    (fun k w w' h => congrArg Prod.fst h)
    (fun k w => not_isPlanarAt_cylinder_end w (by split_ifs <;> simp))
    (fun i j h => disjoint_left.2 (by
      rintro x ⟨z, rfl⟩ ⟨w, hw⟩
      fin_cases i <;> fin_cases j <;> simp at hw h))
  have h0 : ∀ w, H.symm (w, 0) = γt 0 false (w ^ (ε 0 : ℤ)) := fun w => by
    rw [Homeomorph.symm_apply_eq]
    refine Eq.symm ((hH 0 _).trans ?_)
    rw [zpow_units_zpow_units]
    rfl
  have h1 : ∀ w, H.symm (w, 1) = γt 0 true (w ^ (ε 1 : ℤ)) := fun w => by
    rw [Homeomorph.symm_apply_eq]
    refine Eq.symm ((hH 1 _).trans ?_)
    rw [zpow_units_zpow_units]
    rfl
  have hs : ∀ (w : Circle), (w ^ ((ε 0 * ε 1 : ℤˣ) : ℤ)) ^ (ε 1 : ℤ) = w ^ (ε 0 : ℤ) :=
    fun w => by rw [← zpow_mul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
  refine ⟨q ∘ H.symm, ε 0 * ε 1, hq.continuous.comp H.symm.continuous,
    hqs.comp H.symm.surjective, fun x y => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, hq.eq_iff]
  constructor
  · rintro (h | ⟨i, -⟩ | ⟨i, b, z, h₁, h₂⟩)
    · exact Or.inl (H.symm.injective h)
    · exact i.elim0
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      cases b
      · refine Or.inr (Or.inl ⟨z ^ (ε 0 : ℤ), H.symm.injective ?_, H.symm.injective ?_⟩)
        · rw [h0, zpow_units_zpow_units, h₁]
        · rw [h1, hs, zpow_units_zpow_units, h₂]
          rfl
      · refine Or.inr (Or.inr ⟨z ^ (ε 0 : ℤ), H.symm.injective ?_, H.symm.injective ?_⟩)
        · rw [h0, zpow_units_zpow_units, h₂]
          rfl
        · rw [h1, hs, zpow_units_zpow_units, h₁]
  · rintro (rfl | ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨0, false, _, h0 w, by rw [h1, hs]; rfl⟩)
    · exact Or.inr (Or.inr ⟨0, true, _, by rw [h1, hs], h0 w⟩)

/-- The ends of the cylinder identified by the identity give the torus. -/
theorem exists_torus_cylinder :
    ∃ r : Circle × unitInterval → Circle × Circle, Continuous r ∧ Surjective r ∧
      ∀ x y, r x = r y ↔ x = y ∨ (∃ w, x = (w, 0) ∧ y = (w ^ ((1 : ℤˣ) : ℤ), 1)) ∨
        ∃ w, y = (w, 0) ∧ x = (w ^ ((1 : ℤˣ) : ℤ), 1) := by
  refine ⟨fun p => (p.1, Circle.exp (2 * π * (p.2 : ℝ))), by fun_prop, ?_, ?_⟩
  · rintro ⟨w, v⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    have h2 : (0 : ℝ) < 2 * π := by positivity
    refine ⟨(w, ⟨Int.fract (t / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩),
      Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-⌊t / (2 * π)⌋, ?_⟩)⟩
    show 2 * π * Int.fract (t / (2 * π)) = _
    rw [Int.fract]
    push_cast
    field_simp
    ring
  · rintro ⟨w, s⟩ ⟨w', t⟩
    simp only [Prod.mk.injEq, exp_two_pi_mul_eq_iff s.2 t.2, Units.val_one, zpow_one]
    constructor
    · rintro ⟨rfl, h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact Or.inl ⟨rfl, Subtype.ext h⟩
      · exact Or.inr (Or.inl ⟨w, ⟨rfl, Subtype.ext h₁⟩, rfl, Subtype.ext h₂⟩)
      · exact Or.inr (Or.inr ⟨w, ⟨rfl, Subtype.ext h₂⟩, rfl, Subtype.ext h₁⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨u, ⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨u, ⟨rfl, rfl⟩, rfl, rfl⟩) <;> simp

/-- The ends of the cylinder identified by the conjugation give a sphere with two folded
circles. -/
theorem isClosedGluing_two_folds_of_cylinder {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {r : Circle × unitInterval → Y} (hrc : Continuous r) (hrs : Surjective r)
    (hr : ∀ x y, r x = r y ↔ x = y ∨ (∃ w, x = (w, 0) ∧ y = (w ^ ((-1 : ℤˣ) : ℤ), 1)) ∨
      ∃ w, y = (w, 0) ∧ x = (w ^ ((-1 : ℤˣ) : ℤ), 1)) :
    IsClosedGluing Y 0 2 0 := by
  let δ : Fin 2 → Circle → Circle × unitInterval := fun k w => (w, if k = 1 then 1 else 0)
  have hgc : ∀ k, Continuous (gluingCircles δ (fun i : Fin 0 => i.elim0)
      (fun i : Fin 0 => i.elim0) k) := by
    rintro (i | ⟨i, s⟩ | i)
    · exact continuous_id.prodMk continuous_const
    · exact i.elim0
    · exact i.elim0
  have hgi : ∀ k, Injective (gluingCircles δ (fun i : Fin 0 => i.elim0)
      (fun i : Fin 0 => i.elim0) k) := by
    rintro (i | ⟨i, s⟩ | i)
    · exact fun w w' h => congrArg Prod.fst h
    · exact i.elim0
    · exact i.elim0
  have hgd : Pairwise fun k l => Disjoint
      (range (gluingCircles δ (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) k))
      (range (gluingCircles δ (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) l)) := by
    rintro (i | ⟨i, s⟩ | i) (j | ⟨j, t⟩ | j) hij
    all_goals first | exact i.elim0 | exact j.elim0 | skip
    refine disjoint_left.2 ?_
    rintro x ⟨z, rfl⟩ ⟨w, hw⟩
    fin_cases i <;> fin_cases j <;> simp [gluingCircles, δ] at hw hij
  obtain ⟨Z, _, _, _, π', hπc, hπs, hπ⟩ :=
    exists_circle_gluing δ (fun i => i.elim0) hgc hgi hgd
  have hre : ∀ w : Circle, -1 ≤ (w : ℂ).re ∧ (w : ℂ).re ≤ 1 := fun w =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans (Circle.norm_coe w).le)
  have hsq : ∀ w : Circle, (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := fun w => by
    have := Circle.normSq_coe w
    rw [Complex.normSq_apply] at this
    linarith
  -- the height of a point, and the points over one height
  let X : Circle → unitInterval := fun w => ⟨Real.arccos (w : ℂ).re / π,
    div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
  have hXc : Continuous X := Continuous.subtype_mk (by fun_prop) _
  have hexp : ∀ w : Circle, 0 ≤ (w : ℂ).im → Circle.exp (π * X w) = w := fun w hw => by
    refine Circle.ext (Complex.ext ?_ ?_) <;>
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, X,
        mul_div_cancel₀ _ Real.pi_ne_zero]
    · rw [Real.cos_arccos (hre w).1 (hre w).2]
    · rw [Real.sin_arccos, ← Real.sqrt_sq hw]
      congr 1
      linarith [hsq w]
  have hX : ∀ {w w'}, X w = X w' → w' = w ∨ w' = w⁻¹ := fun {w w'} h => by
    have h1 : (w : ℂ).re = (w' : ℂ).re :=
      (Real.arccos_inj (hre w).1 (hre w).2 (hre w').1 (hre w').2).1 (by
        simpa [X, mul_div_cancel₀ _ Real.pi_ne_zero] using
          congrArg (fun u : unitInterval => π * (u : ℝ)) h)
    have h2 : (w' : ℂ).im ^ 2 = (w : ℂ).im ^ 2 := by
      have := hsq w'
      rw [← h1] at this
      linarith [hsq w]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact Or.inl (Circle.ext (Complex.ext h1.symm h3))
    · refine Or.inr (Circle.ext (Complex.ext ?_ ?_)) <;>
        simp [h1, h3]
  have hXinv : ∀ w, X w⁻¹ = X w := fun w => by simp [X]
  have hX01 : ∀ w : Circle, X w = 0 ∨ X w = 1 ↔ (w : ℂ).im = 0 := fun w => by
    constructor
    · intro h
      have h' : (w : ℂ).re ^ 2 = 1 := by
        rcases h with h | h
        · have h1 := congrArg (fun u : unitInterval => π * (u : ℝ)) h
          simp only [X, mul_div_cancel₀ _ Real.pi_ne_zero, Icc.coe_zero, mul_zero] at h1
          nlinarith [Real.arccos_eq_zero.1 h1, (hre w).2]
        · have h1 := congrArg (fun u : unitInterval => π * (u : ℝ)) h
          simp only [X, mul_div_cancel₀ _ Real.pi_ne_zero, Icc.coe_one, mul_one] at h1
          nlinarith [Real.arccos_eq_pi.1 h1, (hre w).1]
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith [hsq w])
    · intro h
      have h' : ((w : ℂ).re - 1) * ((w : ℂ).re + 1) = 0 := by nlinarith [hsq w]
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact Or.inl (Subtype.ext (by simp [X, show (w : ℂ).re = 1 by linarith]))
      · exact Or.inr (Subtype.ext (by
          simp [X, show (w : ℂ).re = -1 by linarith, Real.arccos_neg_one, Real.pi_ne_zero]))
  have hfold : ∀ v {x : unitInterval}, x = 0 ∨ x = 1 → π' (v, x) = π' (-v, x) := fun v x hx =>
    (hπ _ _).2 (Or.inr (Or.inl (by
      rcases hx with rfl | rfl
      · exact ⟨0, v, by simp [δ]⟩
      · exact ⟨1, v, by simp [δ]⟩)))
  -- the new coordinates
  let F : Circle × unitInterval → Z := fun p =>
    if (0 : ℝ) ≤ (p.1 : ℂ).im then π' (Circle.exp (π * (p.2 : ℝ)), X p.1)
    else π' (-Circle.exp (π * (p.2 : ℝ)), X p.1)
  have hFc : Continuous F :=
    Continuous.if_le (hπc.comp (by fun_prop)) (hπc.comp (by fun_prop)) continuous_const
      (by fun_prop) fun p hp => hfold _ ((hX01 p.1).2 hp.symm)
  have hFs : Surjective F := by
    intro z
    obtain ⟨⟨v, x⟩, rfl⟩ := hπs z
    have hcos : ∀ a : ℝ, (Circle.exp a : ℂ).re = Real.cos a := fun a => by
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have hXexp : ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 →
        (X (Circle.exp (π * a)) : ℝ) = a ∧ (X (Circle.exp (-(π * a))) : ℝ) = a := fun a ha => by
      have h1 : Real.arccos (Real.cos (π * a)) = π * a := Real.arccos_cos
        (by nlinarith [Real.pi_pos, ha.1]) (by nlinarith [Real.pi_pos, ha.2])
      constructor <;> simp only [X, hcos, Real.cos_neg, h1] <;>
        exact mul_div_cancel_left₀ _ Real.pi_ne_zero
    have him : ∀ a : ℝ, (Circle.exp a : ℂ).im = Real.sin a := fun a => by
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hsin : 0 ≤ Real.sin (π * x) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos, x.2.1]) (by nlinarith [Real.pi_pos, x.2.2])
    by_cases hv : 0 ≤ (v : ℂ).im
    · refine ⟨(Circle.exp (π * x), X v), ?_⟩
      simp only [F, if_pos (show (0 : ℝ) ≤ _ from (him _).symm ▸ hsin), hexp v hv]
      rw [show X (Circle.exp (π * (x : ℝ))) = x from Subtype.ext (hXexp x x.2).1]
    · have hv' : 0 ≤ ((-v : Circle) : ℂ).im := by
        rw [Circle.coe_neg, Complex.neg_im]
        linarith
      by_cases hx : x = 0 ∨ x = 1
      · refine ⟨(Circle.exp (π * x), X (-v)), ?_⟩
        simp only [F, if_pos (show (0 : ℝ) ≤ _ from (him _).symm ▸ hsin), hexp _ hv']
        rw [show X (Circle.exp (π * (x : ℝ))) = x from Subtype.ext (hXexp x x.2).1]
        exact (hfold v hx).symm
      · have hxs : X (Circle.exp (-(π * (x : ℝ)))) = x := Subtype.ext (hXexp x x.2).2
        refine ⟨(Circle.exp (-(π * x)), X (-v)), ?_⟩
        have hn : ¬ (0 : ℝ) ≤ (Circle.exp (-(π * (x : ℝ))) : ℂ).im := fun h => hx (by
          rw [← hxs, hX01]
          rw [him, Real.sin_neg] at h ⊢
          linarith)
        simp only [F, if_neg hn, hexp _ hv', neg_neg, hxs]
  obtain ⟨e, he⟩ := exists_homeomorph_of_fibres_eq hFc hFs hrc hrs fun p p' => by
    rw [hr]
    obtain ⟨w, t⟩ := p
    obtain ⟨w', t'⟩ := p'
    constructor
    · intro h
      -- the heights and the angles
      have key : X w = X w' ∧
          (if (0 : ℝ) ≤ (w : ℂ).im then Circle.exp (π * (t : ℝ))
            else -Circle.exp (π * (t : ℝ))) =
          (if (0 : ℝ) ≤ (w' : ℂ).im then Circle.exp (π * (t' : ℝ))
            else -Circle.exp (π * (t' : ℝ))) ∨
          X w = X w' ∧ (w : ℂ).im = 0 ∧
          (if (0 : ℝ) ≤ (w' : ℂ).im then Circle.exp (π * (t' : ℝ))
            else -Circle.exp (π * (t' : ℝ))) =
          -(if (0 : ℝ) ≤ (w : ℂ).im then Circle.exp (π * (t : ℝ))
            else -Circle.exp (π * (t : ℝ))) := by
        simp only [F, ← apply_ite π', ← apply_ite (fun v : Circle => (v, X w)),
          ← apply_ite (fun v : Circle => (v, X w')), hπ, δ] at h
        rcases h with h | ⟨i, z, h₁, h₂⟩ | ⟨i, -⟩
        · exact Or.inl ⟨(congrArg Prod.snd h), congrArg Prod.fst h⟩
        · simp only [Prod.mk.injEq] at h₁ h₂
          refine Or.inr ⟨h₁.2.trans h₂.2.symm, (hX01 w).1 ?_, by rw [h₁.1, h₂.1]⟩
          rw [h₁.2]
          split_ifs <;> simp
        · exact i.elim0
      have hexpeq : ∀ {a b : unitInterval}, Circle.exp (π * (a : ℝ)) = Circle.exp (π * (b : ℝ)) →
          a = b := fun {a b} h => by
        have := (exp_two_pi_mul_eq_iff (a := (a : ℝ) / 2) (b := (b : ℝ) / 2)
          ⟨by linarith [a.2.1], by linarith [a.2.2]⟩ ⟨by linarith [b.2.1], by linarith [b.2.2]⟩).1
          (by convert h using 2 <;> ring)
        rcases this with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Subtype.ext (by linarith)
        · linarith [b.2.2]
        · linarith [a.2.2]
      have hexpneg : ∀ {a b : unitInterval},
          Circle.exp (π * (b : ℝ)) = -Circle.exp (π * (a : ℝ)) →
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := fun {a b} h => by
        rw [← exp_add_pi] at h
        have := (exp_two_pi_mul_eq_iff (a := ((a : ℝ) + 1) / 2) (b := (b : ℝ) / 2)
          ⟨by linarith [a.2.1], by linarith [a.2.2]⟩ ⟨by linarith [b.2.1], by linarith [b.2.2]⟩).1
          (by convert h.symm using 2 <;> ring)
        rcases this with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨Subtype.ext (show (a : ℝ) = 0 by linarith [a.2.1, b.2.2]),
            Subtype.ext (show (b : ℝ) = 1 by linarith [a.2.1, b.2.2])⟩
        · linarith [a.2.1]
        · exact Or.inr ⟨Subtype.ext (show (a : ℝ) = 1 by linarith),
            Subtype.ext (show (b : ℝ) = 0 by linarith)⟩
      have hinv : ∀ {u : Circle}, (u : ℂ).im = 0 → u⁻¹ = u := fun {u} hu =>
        Circle.ext (Complex.ext (by simp)
          (by simp [hu]))
      have hends : ∀ {a b : unitInterval}, (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) → w' = w⁻¹ →
          ((w, a) : Circle × unitInterval) = (w', b) ∨
          (∃ u, (w, a) = (u, (0 : unitInterval)) ∧ (w', b) = (u ^ ((-1 : ℤˣ) : ℤ), 1)) ∨
          ∃ u, (w', b) = (u, (0 : unitInterval)) ∧ (w, a) = (u ^ ((-1 : ℤˣ) : ℤ), 1) := by
        rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) rfl
        · exact Or.inr (Or.inl ⟨w, rfl, by simp⟩)
        · exact Or.inr (Or.inr ⟨w⁻¹, rfl, by simp⟩)
      rcases key with ⟨hh, hv⟩ | ⟨hh, hw0, hv⟩
      · rcases hX hh with rfl | rfl
        · split_ifs at hv
          · exact Or.inl (Prod.ext rfl (hexpeq hv))
          · exact Or.inl (Prod.ext rfl (hexpeq (neg_injective hv)))
        · by_cases hw : (w : ℂ).im = 0
          · rw [hinv hw] at hv ⊢
            rw [if_pos hw.ge, if_pos hw.ge] at hv
            exact Or.inl (Prod.ext rfl (hexpeq hv))
          · have him : ((w⁻¹ : Circle) : ℂ).im = -(w : ℂ).im := by
              simp
            refine hends (hexpneg ?_) rfl
            rcases lt_or_gt_of_ne hw with hlt | hlt
            · rw [if_neg (not_le.2 hlt), if_pos (by linarith)] at hv
              exact hv.symm
            · rw [if_pos hlt.le, if_neg (by linarith)] at hv
              rw [hv, neg_neg]
      · obtain rfl : w' = w := (hX hh).elim id fun h => h.trans (hinv hw0)
        rw [if_pos hw0.ge, if_pos hw0.ge] at hv
        exact hends (hexpneg hv) (hinv hw0).symm
    · intro h
      have h01 : ∀ u : Circle, F (u, 0) = F (u⁻¹, 1) := fun u => by
        have him : ((u⁻¹ : Circle) : ℂ).im = -(u : ℂ).im := by simp
        simp only [F, hXinv, Icc.coe_zero, Icc.coe_one, mul_zero, mul_one, Circle.exp_zero,
          show Circle.exp π = -1 by rw [← zero_add π, exp_add_pi, Circle.exp_zero], neg_neg, him]
        by_cases hu : (u : ℂ).im = 0
        · rw [if_pos hu.ge, if_pos (by linarith)]
          exact hfold 1 ((hX01 u).2 hu)
        · rcases lt_or_gt_of_ne hu with hlt | hlt
          · rw [if_neg (not_le.2 hlt), if_pos (by linarith)]
          · rw [if_pos hlt.le, if_neg (by linarith)]
      rcases h with h | ⟨u, h₁, h₂⟩ | ⟨u, h₁, h₂⟩
      · rw [h]
      · rw [h₁, h₂]
        simpa using h01 u
      · rw [h₁, h₂]
        simpa using (h01 u).symm
  refine IsClosedGluing.of_homeomorph ⟨Circle × unitInterval, inferInstance, inferInstance,
    inferInstance, δ, fun i => i.elim0, π', isOfType_cylinder,
    { continuous_circle := hgc
      injective_circle := hgi
      not_isPlanarAt := ?_
      pairwise_disjoint := hgd
      continuous := hπc
      eq_iff := hπ }, hπs⟩ e
  rintro (i | ⟨i, s⟩ | i) z
  · exact not_isPlanarAt_cylinder_end z (by split_ifs <;> simp)
  · exact i.elim0
  · exact i.elim0

/-- **A sphere with one tube** is a torus or a sphere with two crosscaps. -/
theorem exists_torus_or_two_folds {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : IsClosedGluing Y 0 0 1) : IsClosedGluing Y 1 0 0 ∨ IsClosedGluing Y 0 2 0 := by
  obtain ⟨r, s, hrc, hrs, hr⟩ := hY.exists_cylinder
  obtain rfl | rfl := Int.units_eq_one_or s
  · obtain ⟨π', hπc, hπs, hπ⟩ := exists_torus_cylinder
    obtain ⟨e, -⟩ := exists_homeomorph_of_fibres_eq hπc hπs hrc hrs
      fun x y => (hπ x y).trans (hr x y).symm
    exact Or.inl (IsClosedGluing.of_isOfType (isOfType_torus.of_homeomorph e))
  · exact Or.inr (isClosedGluing_two_folds_of_cylinder hrc hrs hr)

/-- A torus is a sphere with one tube. -/
theorem IsClosedGluing.tube_of_handle {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : IsClosedGluing Y 1 0 0) : IsClosedGluing Y 0 0 1 := by
  obtain ⟨r, hrc, hrs, hr⟩ := exists_torus_cylinder
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType isOfType_torus hY.isOfType
  exact (isClosedGluing_of_cylinder 1 hrc hrs hr).of_homeomorph e

/-- A sphere with two folded circles is a sphere with one tube. -/
theorem IsClosedGluing.tube_of_two_folds {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : IsClosedGluing Y 0 2 0) : IsClosedGluing Y 0 0 1 := by
  let γt : Fin 1 → Bool → Circle → Circle × unitInterval :=
    fun _ b w => if b then (w⁻¹, 1) else (w, 0)
  obtain ⟨K, _, _, _, r, hrc, hrs, hr⟩ := exists_circle_gluing (fun i : Fin 0 => i.elim0) γt
    (by
      rintro (i | ⟨i, b⟩ | i)
      · exact i.elim0
      · cases b <;> simp [gluingCircles, γt] <;> constructor <;> fun_prop
      · exact i.elim0)
    (by
      rintro (i | ⟨i, b⟩ | i)
      · exact i.elim0
      · intro w w' h
        cases b <;> simpa [gluingCircles, γt] using h
      · exact i.elim0)
    (by
      rintro (i | ⟨i, b⟩ | i) (j | ⟨j, b'⟩ | j) hne
      all_goals first | exact i.elim0 | exact j.elim0 | skip
      refine disjoint_left.2 ?_
      rintro x ⟨z, rfl⟩ ⟨w, hw⟩
      cases b <;> cases b' <;> simp [gluingCircles, γt] at hw hne <;>
        exact hne (Subsingleton.elim _ _))
  have hr' : ∀ x y, r x = r y ↔ x = y ∨
      (∃ w, x = (w, 0) ∧ y = (w ^ ((-1 : ℤˣ) : ℤ), 1)) ∨
      ∃ w, y = (w, 0) ∧ x = (w ^ ((-1 : ℤˣ) : ℤ), 1) := by
    intro x y
    rw [hr]
    constructor
    · rintro (h | ⟨i, -⟩ | ⟨i, b, w, h₁, h₂⟩)
      · exact Or.inl h
      · exact i.elim0
      · cases b <;> simp [γt] at h₁ h₂
        · exact Or.inr (Or.inl ⟨w, h₁, by simp [h₂]⟩)
        · exact Or.inr (Or.inr ⟨w, h₂, by simp [h₁]⟩)
    · rintro (h | ⟨w, h₁, h₂⟩ | ⟨w, h₁, h₂⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨0, false, w, by simp [γt, h₁], by simp [γt, h₂]⟩)
      · exact Or.inr (Or.inr ⟨0, true, w, by simp [γt, h₂], by simp [γt, h₁]⟩)
  obtain ⟨e⟩ := (isClosedGluing_two_folds_of_cylinder hrc hrs hr').nonempty_homeomorph hY
  exact (isClosedGluing_of_cylinder (-1) hrc hrs hr').of_homeomorph e

end Surface
