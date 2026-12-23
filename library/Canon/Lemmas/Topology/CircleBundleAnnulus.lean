import Canon.Lemmas.Topology.CircleFamily
import Canon.Lemmas.Topology.TrivialPullback
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Circle bundles over the annulus

A pullback to the plane with fibre the circle, periodic in the first coordinate, has a
parametrisation that a translation by one period turns by the identity or by inversion. If it
turns by the identity, the parametrisation descends to the annulus.

* `Topology.exists_twisted_param`: the parametrisation.
* `Topology.exists_twisted_param_involutive`: the same when the translation is combined with an
  involution of the second coordinate.
* `Topology.exists_descend_annulus`: the descended one.
-/

open Set Function

namespace Topology

variable {E B : Type*} [TopologicalSpace E] {p : E → B} {f : ℝ × ℝ → B}

/-- A pullback to the plane with fibre the circle that is invariant under a translation by one
period, combined with an involution `σ` of the second coordinate, has a parametrisation that this
map turns by the identity or by inversion. -/
theorem exists_twisted_param_involutive {σ : ℝ → ℝ} (hσc : Continuous σ) (hσσ : Involutive σ)
    (hper : ∀ s t, f (s + 1, σ t) = f (s, t))
    (h : ∀ b, ∃ A ∈ nhds b, ∃ (Φ : E × (ℝ × ℝ) → Circle) (Ψ : (ℝ × ℝ) × Circle → E),
      IsTrivialPullback p f A Φ Ψ) :
    ∃ (J : Circle → Circle) (P : (ℝ × ℝ) × Circle → E), (J = id ∨ J = fun v => v⁻¹) ∧
      Continuous P ∧ (∀ q, p (P q) = f q.1) ∧
      (∀ s t v, P ((s + 1, σ t), v) = P ((s, t), J v)) ∧
      (∀ b, Injective fun v => P (b, v)) ∧ ∀ b x, p x = f b → ∃ v, P (b, v) = x := by
  obtain ⟨Φ, Ψ, hΨ⟩ := exists_isTrivialPullback_univ h
  have hΨc : Continuous Ψ := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hΨ.continuousOn_param
  -- the return map over the two sides of a period
  have h10 : ∀ t, f (1, σ t) = f (0, t) := fun t => by
    have := hper 0 t
    rwa [zero_add] at this
  let g : ℝ × Circle → Circle := fun q => Φ (Ψ ((1, σ q.1), q.2), (0, q.1))
  have hgΨ : ∀ t v, Ψ ((0, t), g (t, v)) = Ψ ((1, σ t), v) := fun t v =>
    hΨ.param_coord _ _ (mem_univ _) ((hΨ.proj_param _ (mem_univ _) v).trans (h10 t))
  have hgc : Continuous g := hΨ.continuousOn_coord.comp_continuous
    ((hΨc.comp ((continuous_const.prodMk (hσc.comp continuous_fst)).prodMk
      continuous_snd)).prodMk
      (continuous_const.prodMk continuous_fst))
    fun q => ⟨mem_univ _, (hΨ.proj_param _ (mem_univ _) _).trans (h10 _)⟩
  have hginj : ∀ t, Injective fun v => g (t, v) := fun t v w hvw => by
    simp only at hvw
    rw [← hΨ.coord_param (1, σ t) (mem_univ _) v, ← hgΨ t v, hvw, hgΨ t w,
      hΨ.coord_param (1, σ t) (mem_univ _) w]
  obtain ⟨J, H, hJ, hHc, hH1, hH0, hHb⟩ := Circle.exists_bijective_deformation hgc hginj
  have hJJ : ∀ v, J (J v) = v := by rcases hJ with rfl | rfl <;> simp
  have hJc : Continuous J := by
    rcases hJ with rfl | rfl
    · exact continuous_id
    · exact continuous_inv
  let Q : (ℝ × ℝ) × Circle → E := fun q => Ψ (q.1, H q)
  have hQc : Continuous Q := hΨc.comp (continuous_fst.prodMk hHc)
  have hQp : ∀ q, p (Q q) = f q.1 := fun q => hΨ.proj_param _ (mem_univ _) _
  have hQ10 : ∀ t v, Q ((1, σ t), v) = Q ((0, t), J v) := fun t v => by
    simp only [Q, hH1, hH0, hJJ, hgΨ]
  have hQ01 : ∀ t v, Q ((1, σ t), J v) = Q ((0, t), v) := fun t v => by rw [hQ10, hJJ]
  -- one double period
  let R : (ℝ × ℝ) × Circle → E := fun q =>
    if q.1.1 ≤ 1 then Q q else Q ((q.1.1 - 1, σ q.1.2), J q.2)
  have hRc : Continuous R := by
    refine Continuous.if_le hQc (hQc.comp (((continuous_fst.comp continuous_fst).sub
      continuous_const).prodMk (hσc.comp (continuous_snd.comp continuous_fst)) |>.prodMk
      (hJc.comp continuous_snd))) (continuous_fst.comp continuous_fst) continuous_const ?_
    rintro ⟨⟨s, t⟩, v⟩ (hs : s = 1)
    subst hs
    simp only [sub_self]
    simpa only [hσσ t] using hQ10 (σ t) v
  have hR02 : ∀ t v, R ((0, t), v) = R ((2, t), v) := fun t v => by
    simp only [R, zero_le_one, if_true, if_neg (show ¬(2 : ℝ) ≤ 1 by norm_num)]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, hQ01]
  let P : (ℝ × ℝ) × Circle → E := fun q => R ((2 * Int.fract (q.1.1 / 2), q.1.2), q.2)
  have hPc : Continuous P := by
    refine ContinuousOn.comp_fract (f := fun (x : (ℝ × ℝ) × Circle) σ =>
      R ((2 * σ, x.1.2), x.2)) (hRc.comp ?_).continuousOn ?_ fun x => ?_
    · exact ((continuous_const.mul continuous_snd).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_snd.comp continuous_fst)
    · exact (continuous_fst.comp continuous_fst).div_const 2
    · simp only [mul_zero, mul_one]
      exact hR02 _ _
  have hcases : ∀ b : ℝ × ℝ, ∃ (c : ℝ × ℝ) (L : Circle → Circle), c.1 ∈ Icc (0 : ℝ) 1 ∧
      f c = f b ∧ Bijective L ∧ ∀ v, P (b, v) = Q (c, L v) := by
    rintro ⟨s, t⟩
    have hp2 : Function.Periodic (fun s => f (s, t)) 2 := fun s => by
      show f (s + 2, t) = f (s, t)
      rw [show s + 2 = s + 1 + 1 by ring, ← hper s t]
      conv_lhs => rw [← hσσ t, hper]
    have hσ : 2 * Int.fract (s / 2) = s - (⌊s / 2⌋ : ℤ) * 2 := by
      rw [Int.fract]
      ring
    have hf : f (2 * Int.fract (s / 2), t) = f (s, t) := by
      rw [hσ]
      exact hp2.sub_int_mul_eq _
    rcases le_or_gt (2 * Int.fract (s / 2)) 1 with h | h
    · exact ⟨_, id, ⟨by positivity, h⟩, hf, bijective_id, fun v => if_pos h⟩
    · refine ⟨(2 * Int.fract (s / 2) - 1, σ t), J, ⟨?_, ?_⟩, ?_,
        Function.Involutive.bijective hJJ, fun v => if_neg (not_le.2 h)⟩
      · simp only
        linarith
      · simp only
        linarith [Int.fract_lt_one (s / 2)]
      · rw [← hf]
        have := hper (2 * Int.fract (s / 2) - 1) (σ t)
        rw [sub_add_cancel, hσσ t] at this
        exact this.symm
  refine ⟨J, P, hJ, hPc, fun q => ?_, fun s t v => ?_, fun b => ?_, fun b x hx => ?_⟩
  · obtain ⟨c, L, -, hc, -, hP⟩ := hcases q.1
    rw [show P q = P (q.1, q.2) from rfl, hP, hQp, hc]
  · simp only [P]
    have hσ := Int.fract_nonneg (s / 2)
    have hσ' := Int.fract_lt_one (s / 2)
    rcases lt_or_ge (Int.fract (s / 2)) (1 / 2) with h | h
    · have e : Int.fract ((s + 1) / 2) = Int.fract (s / 2) + 1 / 2 :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊s / 2⌋, by rw [Int.fract]; ring⟩
      rw [e]
      simp only [R]
      rw [if_pos (show 2 * Int.fract (s / 2) ≤ 1 by linarith)]
      rcases hσ.eq_or_lt with h0 | h0
      · rw [← h0, if_pos (by norm_num), mul_zero, show 2 * (0 + 1 / 2 : ℝ) = 1 by norm_num]
        exact hQ10 _ _
      · rw [if_neg (by linarith), hσσ, show 2 * (Int.fract (s / 2) + 1 / 2) - 1 =
          2 * Int.fract (s / 2) by ring]
    · have e : Int.fract ((s + 1) / 2) = Int.fract (s / 2) - 1 / 2 :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊s / 2⌋ + 1, by
          rw [Int.fract]; push_cast; ring⟩
      rw [e]
      simp only [R]
      rw [if_pos (show 2 * (Int.fract (s / 2) - 1 / 2) ≤ 1 by linarith)]
      rcases h.eq_or_lt with h0 | h0
      · rw [← h0, if_pos (by norm_num), show 2 * ((1 : ℝ) / 2 - 1 / 2) = 0 by norm_num,
          show 2 * ((1 : ℝ) / 2) = 1 by norm_num]
        simpa only [hσσ t] using (hQ01 (σ t) v).symm
      · rw [if_neg (by linarith), hJJ, show 2 * (Int.fract (s / 2) - 1 / 2) =
          2 * Int.fract (s / 2) - 1 by ring]
  · obtain ⟨c, L, hc01, -, hL, hP⟩ := hcases b
    intro v w hvw
    simp only [hP, Q] at hvw
    have h1 := congrArg (fun e => Φ (e, c)) hvw
    simp only [hΨ.coord_param c (mem_univ _)] at h1
    exact hL.1 ((hHb c.1 hc01 c.2).1 h1)
  · obtain ⟨c, L, hc01, hc, hL, hP⟩ := hcases b
    obtain ⟨w, hw⟩ := (hHb c.1 hc01 c.2).2 (Φ (x, c))
    obtain ⟨v, rfl⟩ := hL.2 w
    refine ⟨v, ?_⟩
    simp only [hP, Q]
    rw [show H (c, L v) = Φ (x, c) from hw]
    exact hΨ.param_coord x c (mem_univ _) (hx.trans hc.symm)

/-- A periodic pullback to the plane with fibre the circle has a parametrisation that the
translation by one period turns by the identity or by inversion. -/
theorem exists_twisted_param (hper : ∀ s t, f (s + 1, t) = f (s, t))
    (h : ∀ b, ∃ A ∈ nhds b, ∃ (Φ : E × (ℝ × ℝ) → Circle) (Ψ : (ℝ × ℝ) × Circle → E),
      IsTrivialPullback p f A Φ Ψ) :
    ∃ (J : Circle → Circle) (P : (ℝ × ℝ) × Circle → E), (J = id ∨ J = fun v => v⁻¹) ∧
      Continuous P ∧ (∀ q, p (P q) = f q.1) ∧
      (∀ s t v, P ((s + 1, t), v) = P ((s, t), J v)) ∧
      (∀ b, Injective fun v => P (b, v)) ∧ ∀ b x, p x = f b → ∃ v, P (b, v) = x :=
  exists_twisted_param_involutive continuous_id (fun _ => rfl) hper h

/-- A parametrisation that is periodic in the first coordinate descends to the annulus. -/
theorem exists_descend_annulus {P : (ℝ × ℝ) × Circle → E} (hP : Continuous P)
    (hper : ∀ s t v, P ((s + 1, t), v) = P ((s, t), v)) :
    ∃ e : (Circle × ℝ) × Circle → E, Continuous e ∧
      ∀ s t v, e ((Circle.exp (2 * Real.pi * s), t), v) = P ((s, t), v) := by
  have hsurj : ∀ u : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = u := fun u => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    exact ⟨x / (2 * Real.pi), by field_simp⟩
  choose σ hσ using hsurj
  have hwd : ∀ s s', Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * s') →
      ∀ t v, P ((s, t), v) = P ((s', t), v) := by
    intro s s' h t v
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hs : s = s' + m * 1 := by
      refine mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_
      linarith
    rw [hs]
    exact (show Function.Periodic (fun s => P ((s, t), v)) 1 from fun s => hper s t v).int_mul m s'
  refine ⟨fun q => P ((σ q.1.1, q.1.2), q.2), ?_, fun s t v => hwd _ _ (hσ _) t v⟩
  have hq : IsOpenQuotientMap (Prod.map (Prod.map (fun s : ℝ => Circle.exp (2 * Real.pi * s))
      (id : ℝ → ℝ)) (id : Circle → Circle)) := by
    refine (IsOpenQuotientMap.prodMap ⟨fun u => ⟨σ u, hσ u⟩, ?_, ?_⟩
      IsOpenQuotientMap.id).prodMap IsOpenQuotientMap.id
    · exact Circle.exp.continuous.comp (continuous_const.mul continuous_id)
    · exact isLocalHomeomorph_circleExp.isOpenMap.comp
        (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap
  refine hq.continuous_comp_iff.1 (hP.congr fun q => ?_)
  exact (hwd _ _ (hσ _) _ _).symm

end Topology
