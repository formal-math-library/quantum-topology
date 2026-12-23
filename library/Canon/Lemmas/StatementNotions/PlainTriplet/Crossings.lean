/-
The data of the two diagrams of a handle slide.
-/
import Canon.Lemmas.StatementNotions.PlainTriplet.Diagrams
import Canon.Lemmas.StatementNotions.PlainTriplet.Codes

/-!
# The data before and after the slide

* `StatementNotions.PlainTriplet.isCode_before`: the datum before the slide is
  `StatementNotions.PlainTriplet.hexagon`.
* `StatementNotions.PlainTriplet.isCode_after`: after it, `StatementNotions.PlainTriplet.bigon`.
-/

open Set
open Surface (standard)
open HandleCalculus.DiagramModels
open scoped Manifold ContDiff Real

noncomputable section

namespace StatementNotions.PlainTriplet

variable {γ : Fin 3 → Fin 2 → Circle → standard 2}

/-- The angle at which the circles of the colours `c` and `c + 1` first cross. -/
def start (c : Fin 3) : ℝ :=
  ![0, π / 4, π / 2] c

theorem start_mem (c : Fin 3) : start c ∈ Icc 0 (π / 2) := by
  have := Real.pi_pos
  fin_cases c
  exacts [⟨le_rfl, by positivity⟩, ⟨show 0 ≤ π / 4 by positivity, show π / 4 ≤ π / 2 by linarith⟩,
    ⟨show 0 ≤ π / 2 by positivity, le_rfl⟩]

/-- Consecutive circles meet at this angle and the opposite one. -/
theorem waveRadius_eq_succ_iff (c : Fin 3) (s : ℝ) :
    waveRadius c (Circle.exp s) = waveRadius (c + 1) (Circle.exp s) ↔
      Real.sin (s - start c) = 0 := by
  rw [waveRadius_eq_iff, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  fin_cases c
  · simp [start, eq_comm]
  · have : √2 / 2 ≠ 0 := by positivity
    simp [start, Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, ← sub_mul, sub_eq_zero]
  · simp [start, Real.sin_sub_pi_div_two]

/-- The signs of these crossings. -/
theorem slope_start (c : Fin 3) :
    0 < (![1, -1, 1] c : ℝ) *
      (slope (c + 1) (Circle.exp (start c)) - slope c (Circle.exp (start c))) := by
  simp only [slope, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  fin_cases c
  · simp [start]
  · simp [start]
  · simp [start]

theorem slope_neg (c : Fin 3) (z : ℂ) : slope c (-z) = -slope c z := by
  fin_cases c <;> simp [slope]

/-- **The crossings of two consecutive colours**: the first curves cross at the angle `start c`
and at the opposite one, with opposite signs. -/
theorem isPairCode_pushedCurve (hγ : γ = slideCurve ∨ γ = slidCurve) (c : Fin 3)
    (h0 : c ≠ 1 → γ = slideCurve) {X Y : Type*} {La : Fin 2 → List X} {Lb : Fin 2 → List Y}
    {ιa : Fin 2 → X} {ιb : Fin 2 → Y} {pa : X → ℝ} {pb : Y → ℝ} {ε : Fin 2 → ℤˣ}
    (hLa : ∀ i x, ιa x ∈ La i ↔ i = 0) (hLb : ∀ i x, ιb x ∈ Lb i ↔ i = 0)
    (hpa : ∀ x, pa (ιa x) = start c + ![0, π] x) (hpb : ∀ x, pb (ιb x) = start c + ![0, π] x)
    (hε : ∀ x, ((ε x : ℤ) : ℝ) = ![1, -1, 1] c * ![1, -1] x) :
    Trisection.IsPairCode surfaceOrientation (pushedCurve γ c) (pushedCurve γ (c + 1)) La Lb
      ιa ιb pa pb ε := by
  have hc : c ≠ c + 1 := by fin_cases c <;> decide
  have hz : c = 0 → γ = slideCurve := fun h => h0 (by rw [h]; decide)
  have hz' : c + 1 = 0 → γ = slideCurve := fun h => h0 (by rintro rfl; exact absurd h (by decide))
  refine ⟨fun i j x hi hj => ?_, fun i j s hs t ht h => ?_⟩
  · rw [hLa] at hi
    rw [hLb] at hj
    rw [hi, hj, hpa, hpb, pushedCurve_zero hz, pushedCurve_zero hz']
    refine isCrossing_wave rfl ((waveRadius_eq_succ_iff c _).2 ?_) ?_
    · fin_cases x <;> simp
    · have h := slope_start c
      rw [hε]
      fin_cases x
      · simpa using h
      · have e : ((Circle.exp (start c + π) : Circle) : ℂ) = -(Circle.exp (start c) : ℂ) := by
          rw [Circle.exp_add, Circle.coe_mul]
          simp
        simp only [Matrix.cons_val, Fin.mk_one] at h ⊢
        rw [e, slope_neg, slope_neg]
        linarith
  · obtain ⟨hi, hj, hu, hr, -⟩ := eq_of_pushedCurve_eq hγ hc h
    rw [waveRadius_eq_succ_iff, Real.sin_eq_zero_iff] at hr
    obtain ⟨n, hn⟩ := hr
    obtain rfl := Circle.exp_injOn_Ico (by simp) hs ht hu
    have hp := Real.pi_pos
    have hm := start_mem c
    have hn0 : (-1 : ℤ) < n := by
      exact_mod_cast lt_of_mul_lt_mul_right (show (-1 : ℝ) * π < n * π by
        linarith [hs.1, hm.2]) hp.le
    have hn2 : n < 2 := by
      exact_mod_cast lt_of_mul_lt_mul_right (show (n : ℝ) * π < 2 * π by
        linarith [hs.2, hm.1]) hp.le
    have hx : ∃ x : Fin 2, start c + ![0, π] x = s := by
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · exact ⟨0, by simp at hn ⊢; linarith⟩
      · exact ⟨1, by simp at hn ⊢; linarith⟩
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, (hLa i x).2 hi, (hLb j x).2 hj, (hpa x).trans hx, (hpb x).trans hx⟩

theorem start_add_mem (c : Fin 3) (x : Fin 2) : start c + ![0, π] x ∈ Ico 0 (2 * π) := by
  have hp := Real.pi_pos
  have hm := start_mem c
  fin_cases x
  · exact ⟨by simpa using hm.1, by simp; linarith [hm.2]⟩
  · exact ⟨by simp; linarith [hm.1], by simp; linarith [hm.2]⟩

/-- Four alternating crossings come in the order of their angles. -/
theorem pairwise_lt {c c' : Fin 3} (h : start c < start c') (i : Fin 2) :
    ((![[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], []] : Fin 2 → List (Fin 2 ⊕ Fin 2))
      i).Pairwise fun x y =>
        Sum.elim (fun x => start c + ![0, π] x) (fun x => start c' + ![0, π] x) x <
          Sum.elim (fun x => start c + ![0, π] x) (fun x => start c' + ![0, π] x) y := by
  have hp := Real.pi_pos
  have hm := (start_mem c).1
  have hm' := (start_mem c').2
  fin_cases i
  · simp
    refine ⟨⟨h, hp, by linarith⟩, ⟨by linarith, hp⟩, h⟩
  · exact List.Pairwise.nil

/-- The datum before the slide. -/
theorem isCode_before : Trisection.IsCode before hexagon := by
  have hp := Real.pi_pos
  let p : Fin 3 → Fin 2 → ℝ := fun c x => start c + ![0, π] x
  have h01 : start 0 < start 1 := show 0 < π / 4 by positivity
  have h12 : start 1 < start 2 := show π / 4 < π / 2 by linarith
  have hL : ∀ i x : Fin 2, (Sum.inl x : Fin 2 ⊕ Fin 2) ∈
      (![[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], []] : Fin 2 → List (Fin 2 ⊕ Fin 2)) i ↔
        i = 0 := fun i x => by fin_cases i <;> fin_cases x <;> simp
  have hR : ∀ i x : Fin 2, (Sum.inr x : Fin 2 ⊕ Fin 2) ∈
      (![[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], []] : Fin 2 → List (Fin 2 ⊕ Fin 2)) i ↔
        i = 0 := fun i x => by fin_cases i <;> fin_cases x <;> simp
  exact ⟨Sum.elim (p 0) (p 2), Sum.elim (p 0) (p 1), Sum.elim (p 1) (p 2),
    Sum.forall.2 ⟨start_add_mem 0, start_add_mem 2⟩,
    Sum.forall.2 ⟨start_add_mem 0, start_add_mem 1⟩,
    Sum.forall.2 ⟨start_add_mem 1, start_add_mem 2⟩,
    pairwise_lt (h01.trans h12), pairwise_lt h01, pairwise_lt h12,
    isPairCode_pushedCurve (.inl rfl) 0 (fun _ => rfl) hL hL (fun _ => rfl) (fun _ => rfl)
      fun x => by fin_cases x <;> simp [hexagon],
    isPairCode_pushedCurve (.inl rfl) 1 (fun _ => rfl) hR hL (fun _ => rfl) (fun _ => rfl)
      fun x => by fin_cases x <;> simp [hexagon],
    isPairCode_pushedCurve (.inl rfl) 2 (fun _ => rfl) hR hR (fun _ => rfl) (fun _ => rfl)
      fun x => by fin_cases x <;> simp [hexagon]⟩

/-- The slid curve crosses nothing. -/
theorem isPairCode_slid (c : Fin 3) (hc : c ≠ 1) {X Y : Type*} {La : Fin 2 → List X}
    {Lb : Fin 2 → List Y} {ιa : Fin 0 → X} {ιb : Fin 0 → Y} {pa : X → ℝ} {pb : Y → ℝ}
    {ε : Fin 0 → ℤˣ} : Trisection.IsPairCode surfaceOrientation (pushedCurve slidCurve c)
      (pushedCurve slidCurve (c + 1)) La Lb ιa ιb pa pb ε := by
  refine ⟨fun i j x => x.elim0, fun i j s hs t ht h => ?_⟩
  have hn : slidCurve = slideCurve :=
    (eq_of_pushedCurve_eq (.inr rfl) (by fin_cases c <;> decide) h).2.2.2.2.1
      (by fin_cases c <;> simp_all)
  obtain ⟨v, hv, hvu, h3⟩ := exists_slidCurve_zero 1
  have e : pantsSheet v = radialCurve (waveRadius 0) 1 := by
    rw [← pushedCurve_zero fun _ => hn, ← hvu]
    exact (congrFun (if_neg fun h => h.1 rfl) 1).symm
  rw [pantsSheet_injOn hv (annulus_subset (wave_mem 0 1)) e] at h3
  linarith [(wave_mem 0 1).2]

/-- The datum after the slide. -/
theorem isCode_after : Trisection.IsCode after bigon := by
  have hp := Real.pi_pos
  let p : Fin 2 → ℝ := fun x => start 1 + ![0, π] x
  have hlt : p 0 < p 1 := by simp [p, hp]
  have hR : ∀ i x : Fin 2, (Sum.inr x : Fin 0 ⊕ Fin 2) ∈
      (![[Sum.inr 0, Sum.inr 1], []] : Fin 2 → List (Fin 0 ⊕ Fin 2)) i ↔ i = 0 :=
    fun i x => by fin_cases i <;> fin_cases x <;> simp
  have hL : ∀ i x : Fin 2, (Sum.inl x : Fin 2 ⊕ Fin 0) ∈
      (![[Sum.inl 0, Sum.inl 1], []] : Fin 2 → List (Fin 2 ⊕ Fin 0)) i ↔ i = 0 :=
    fun i x => by fin_cases i <;> fin_cases x <;> simp
  refine ⟨fun _ => 0, Sum.elim (fun _ => 0) p, Sum.elim p fun _ => 0,
    fun _ => ⟨le_rfl, by positivity⟩, Sum.forall.2 ⟨fun x => x.elim0, start_add_mem 1⟩,
    Sum.forall.2 ⟨start_add_mem 1, fun x => x.elim0⟩, fun i => ?_, fun i => ?_, fun i => ?_,
    isPairCode_slid 0 (by decide), isPairCode_pushedCurve (.inr rfl) 1 (fun h => absurd rfl h) hR hL
      (fun _ => rfl) (fun _ => rfl) fun x => ?_, isPairCode_slid 2 (by decide)⟩
  · fin_cases i <;> exact List.Pairwise.nil
  · fin_cases i
    exacts [List.pairwise_pair.2 hlt, List.Pairwise.nil]
  · fin_cases i
    exacts [List.pairwise_pair.2 hlt, List.Pairwise.nil]
  · fin_cases x <;> simp [bigon]

end StatementNotions.PlainTriplet

end
