/-
The sides of the middle level in the coordinate about the saddle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.BlocksFibration
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideModel

/-!
# The sides of the middle level in coordinates

In the coordinates of the circle times the plane about the saddle, off the three cores, a point of
Seifert blocks is above or below the middle value of the height as it is above or below the saddle
surface, everywhere on the pants. The solid tori about the cores are neighbourhoods of the ends.

## Main definitions

* `Manifold3.SeifertBlocks.coordDomain`, `Manifold3.SeifertBlocks.sidePoint`: the coordinates.

## Main results

* `Manifold3.SeifertBlocks.height_sidePoint_iff`
* `Manifold3.SeifertBlocks.exists_sidePoint_eq_openTorus`,
  `Manifold3.SeifertBlocks.exists_openTorus_eq_sidePoint`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Complex
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

/-- The coordinates of the points of the pants. -/
def coordDomain : Set ℂ :=
  Sweep.saddlePoint ⁻¹' domain

theorem isOpen_coordDomain : IsOpen coordDomain :=
  isOpen_domain.preimage (continuous_const.add (continuous_const.mul continuous_id))

theorem norm_saddlePoint_le (s : ℂ) : ‖Sweep.saddlePoint s‖ ≤ 3 / 8 * (1 + ‖s‖) := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Sweep.saddle, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
  ring

theorem mem_coordDomain_iff {s : ℂ} :
    s ∈ coordDomain ↔ 1 - s ^ 2 ≠ 0 ∧ ‖Sweep.saddlePoint s‖ < 4 := by
  have h := Sweep.norm_mul_saddlePoint s
  constructor
  · intro hs
    obtain ⟨h0, h1, h4⟩ := Sweep.pos_of_mem_domain hs
    refine ⟨fun e => ?_, h4⟩
    rw [e, norm_zero, mul_zero] at h
    exact (mul_pos h0 h1).ne' h
  · rintro ⟨hne, h4⟩
    refine ⟨Metric.mem_ball.2 (by simpa using h4), fun hm => ?_⟩
    have h0 : 0 < ‖Sweep.saddlePoint s‖ * ‖Sweep.saddlePoint s - Sweep.hole‖ := by
      rw [h]
      have := norm_pos_iff.2 hne
      positivity
    rcases hm with e | e
    · simp [e] at h0
    · rw [mem_singleton_iff.1 e] at h0
      simp [Sweep.hole] at h0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- The point with given coordinates. -/
def sidePoint (p : Circle × ℂ) : M :=
  B.pants (arg (p.1 : ℂ), Sweep.saddlePoint p.2)

theorem sidePoint_exp (φ : ℝ) {s : ℂ} (hs : s ∈ coordDomain) :
    B.sidePoint (Circle.exp φ, s) = B.pants (φ, Sweep.saddlePoint s) := by
  refine (B.pants_eq_iff _ _ _ _ hs hs).2 ⟨rfl, ?_⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp φ))
  exact ⟨k, by rw [hk]; ring⟩

theorem continuousOn_sidePoint : ContinuousOn B.sidePoint (univ ×ˢ coordDomain) := by
  have h := continuous_periodic_comp_arg (Z := coordDomain)
    (f := fun q : ℝ × coordDomain => B.pants (q.1, Sweep.saddlePoint q.2))
    (continuous_iff_continuousAt.2 fun q => ContinuousAt.comp
      (f := fun q : ℝ × coordDomain => (q.1, Sweep.saddlePoint (q.2 : ℂ)))
      (B.continuousAt_pants (x := (q.1, Sweep.saddlePoint (q.2 : ℂ))) q.2.2)
      (by unfold Sweep.saddlePoint; fun_prop))
    fun φ φ' z h => (B.pants_eq_iff _ _ _ _ z.2 z.2).2 ⟨rfl, by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
      exact ⟨k, by rw [hk]; ring⟩⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.comp (f := fun p : ↥((univ : Set Circle) ×ˢ coordDomain) => (p.1.1, (⟨p.1.2, p.2.2⟩ :
    coordDomain))) (by fun_prop)

theorem injOn_sidePoint : InjOn B.sidePoint (univ ×ˢ coordDomain) := by
  rintro ⟨c, s⟩ ⟨-, hs⟩ ⟨c', s'⟩ ⟨-, hs'⟩ h
  obtain ⟨hz, k, hk⟩ := (B.pants_eq_iff _ _ _ _ hs hs').1 h
  refine Prod.ext ?_ (by simpa [Sweep.saddlePoint] using hz)
  show c = c'
  rw [← Circle.exp_arg c, ← Circle.exp_arg c', Circle.exp_eq_exp]
  exact ⟨k, by linarith⟩

theorem isOpen_image_sidePoint {A : Set (Circle × ℂ)} (hA : IsOpen A)
    (hAd : A ⊆ univ ×ˢ coordDomain) : IsOpen (B.sidePoint '' A) := by
  set A' : Set (ℝ × ℂ) :=
    {q | (Circle.exp q.1, (q.2 - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ)) ∈ A} with hA'
  have ho : IsOpen A' := hA.preimage (by fun_prop)
  have hsp : ∀ z, Sweep.saddlePoint ((z - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ)) = z := fun z => by
    rw [Sweep.saddlePoint, mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
  have hd : ∀ q ∈ A', q.2 ∈ domain := fun q hq => hsp q.2 ▸ (hAd hq).2
  have himg : B.sidePoint '' A = B.pants '' A' := by
    ext x
    constructor
    · rintro ⟨⟨c, s⟩, hp, rfl⟩
      refine ⟨(arg (c : ℂ), Sweep.saddlePoint s), ?_, rfl⟩
      show (Circle.exp _, _) ∈ A
      simpa [Sweep.saddlePoint, Circle.exp_arg] using hp
    · rintro ⟨⟨φ, z⟩, hq, rfl⟩
      refine ⟨_, hq, ?_⟩
      rw [B.sidePoint_exp φ (hAd hq).2, hsp]
  rw [himg, isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨Φ, hqΦ, hΦ⟩ := B.isLocalDiffeomorphAt_pants (hd q hq)
  refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (ho.inter Φ.open_source) inter_subset_right).mem_nhds ⟨q, ⟨hq, hqΦ⟩, (hΦ hqΦ).symm⟩) ?_
  rintro _ ⟨q', ⟨hq', hqs⟩, rfl⟩
  exact ⟨q', hq', hΦ hqs⟩

/-- Off the cores every point has coordinates. -/
theorem exists_sidePoint_eq (x : M) :
    (∃ p : Circle × ℂ, p.2 ∈ coordDomain ∧ B.sidePoint p = x) ∨ ∃ i t, B.torus i (t, 0) = x := by
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | h
  · left
    have hsp : Sweep.saddlePoint ((z - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ)) = z := by
      rw [Sweep.saddlePoint, mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
    have hm : (z - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ) ∈ coordDomain :=
      show Sweep.saddlePoint _ ∈ domain by rwa [hsp]
    exact ⟨(Circle.exp φ, _), hm, by rw [B.sidePoint_exp φ hm, hsp]⟩
  · exact Or.inr h

theorem sidePoint_ne_core {p : Circle × ℂ} (hp : p.2 ∈ coordDomain) (i : Fin 3) (t : ℝ) :
    B.sidePoint p ≠ B.torus i (t, 0) :=
  (B.torus_zero_ne i t _ _ hp).symm

/-- **The sides of the middle level** in coordinates. -/
theorem height_sidePoint_iff (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) {p : Circle × ℂ}
    (hp : p.2 ∈ coordDomain) :
    (Sweep.potential Sweep.saddle < B.height ε (B.sidePoint p) ↔
        p ∈ upperRegion (Sweep.profile ε)) ∧
      (B.height ε (B.sidePoint p) < Sweep.potential Sweep.saddle ↔
        p ∈ lowerRegion (Sweep.profile ε)) := by
  obtain ⟨c, s⟩ := p
  set z := Sweep.saddlePoint s with hz
  obtain ⟨hne, h4⟩ := mem_coordDomain_iff.1 hp
  have hv := Sweep.norm_mul_saddlePoint s
  rw [← hz] at hv
  have hb : |Sweep.profile ε (s ^ 2) * (c : ℂ).re| ≤ ε := by
    rw [abs_mul, abs_of_nonneg (profile_le hε.le _).1]
    exact (mul_le_mul (profile_le hε.le _).2
      ((abs_re_le_norm _).trans (le_of_eq (Circle.norm_coe c)))
      (abs_nonneg _) hε.le).trans (le_of_eq (mul_one ε))
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hlow : 999 / 1000 ≤ Real.exp (Sweep.profile ε (s ^ 2) * (c : ℂ).re) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hhigh : Real.exp (Sweep.profile ε (s ^ 2) * (c : ℂ).re) < 2 :=
    (Real.exp_le_exp.2 hb2).trans_lt ((Real.exp_bound_div_one_sub_of_interval' hε
      (by linarith)).trans (by rw [div_lt_iff₀ (by linarith)]; linarith))
  have hsum := Sweep.three_quarters_le z
  have hoff := Sweep.height_off_middle (ε := ε) (φ := arg (c : ℂ)) (hp : z ∈ domain)
  simp only [sidePoint, upperRegion, lowerRegion, mem_ofPred_eq, ← hz]
  by_cases hin : ‖z‖ ≤ 1 / 8 ∨ ‖z - Sweep.hole‖ ≤ 1 / 8
  · have h := hoff.1 hin
    rw [← B.height_pants ε (arg (c : ℂ)) hp] at h
    have h1 := norm_sub_le z Sweep.hole
    have h2 := norm_add_le (z - Sweep.hole) Sweep.hole
    rw [Sweep.norm_hole] at h1
    rw [sub_add_cancel, Sweep.norm_hole] at h2
    have hv' : ‖1 - s ^ 2‖ < 999 / 1000 := by
      rcases hin with h8 | h8
      · nlinarith [norm_nonneg z, norm_nonneg (z - Sweep.hole),
          mul_le_mul h8 (show ‖z - Sweep.hole‖ ≤ 7 / 8 by linarith) (norm_nonneg _)
            (by norm_num)]
      · nlinarith [norm_nonneg z, norm_nonneg (z - Sweep.hole),
          mul_le_mul (show ‖z‖ ≤ 7 / 8 by linarith) h8 (norm_nonneg _) (by norm_num)]
    exact ⟨iff_of_true h (hv'.trans_le hlow), iff_of_false h.not_gt (by linarith)⟩
  rcases le_or_gt 3 ‖z‖ with hout | hout
  · have h := hoff.2 hout
    rw [← B.height_pants ε (arg (c : ℂ)) hp] at h
    have h2 := norm_sub_norm_le z Sweep.hole
    rw [Sweep.norm_hole] at h2
    have hv' : 2 ≤ ‖1 - s ^ 2‖ := by
      nlinarith [mul_le_mul hout (show 9 / 4 ≤ ‖z - Sweep.hole‖ by linarith) (by norm_num)
        (norm_nonneg z)]
    exact ⟨iff_of_false h.not_gt (by linarith), iff_of_true h (hhigh.trans_le hv')⟩
  push Not at hin
  rw [B.height_pants_saddlePoint ε _ ⟨hin.1, hin.2, hout⟩ hne,
    Complex.cos_arg (Circle.coe_ne_zero c), Circle.norm_coe, div_one]
  set l := Real.log ‖1 - s ^ 2‖ with hl
  rw [show ‖1 - s ^ 2‖ = Real.exp l from (Real.exp_log (norm_pos_iff.2 hne)).symm,
    Real.exp_lt_exp, Real.exp_lt_exp]
  constructor <;> constructor <;> intro h <;> linarith

theorem openTorus_zero (i : Fin 3) (c : Circle) :
    B.openTorus i (0, c) = B.torus i (arg (c : ℂ), 0) :=
  rfl

/-- The squared distance to an end. -/
def endDistSq (i : Fin 3) (z : ℂ) : ℝ :=
  ‖z - ![0, 0, Sweep.hole] i‖ ^ 2

/-- A punctured solid torus lies over its end. -/
theorem exists_sidePoint_eq_openTorus (i : Fin 3) {w : ℂ} (hw : w ≠ 0) (d : Circle) :
    ∃ p : Circle × ℂ, p.2 ∈ coordDomain ∧ B.sidePoint p = B.openTorus i (w, d) ∧
      endDistSq i (Sweep.saddlePoint p.2) =
        ![16 * (1 + ‖w‖ ^ 2) / (1 + 7 * ‖w‖ ^ 2), ‖w‖ ^ 2 / (8 * (1 + ‖w‖ ^ 2)),
          ‖w‖ ^ 2 / (8 * (1 + ‖w‖ ^ 2))] i := by
  obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, w = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) :=
    ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw]⟩
  set t := arg (d : ℂ)
  set z := ring i u ((β i : ℝ) * θ + (b i : ℝ) * t)
  set s := (z - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ)
  have hsp : Sweep.saddlePoint s = z := by
    rw [Sweep.saddlePoint, mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
  have hs : s ∈ coordDomain :=
    show Sweep.saddlePoint s ∈ domain by rw [hsp]; exact ring_mem_domain _ _ _
  refine ⟨(Circle.exp ((α i : ℝ) * θ + (a i : ℝ) * t), s), hs, ?_, ?_⟩
  · rw [B.sidePoint_exp _ hs, hsp]
    exact (B.torus_exp i t u θ).symm
  · rw [hsp, endDistSq, ring_norm_sq]
    have hn : ‖Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp u := by
      simp [Complex.norm_exp]
    have hR : outerRadius u ^ 2 = 16 * ((1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2)) := by
      rw [outerRadius, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hr : innerRadius u ^ 2 = Real.exp u ^ 2 / (8 * (1 + Real.exp u ^ 2)) := by
      rw [innerRadius, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hn, hR, hr, mul_div_assoc]

/-- A neighbourhood of an end lies in its solid torus. -/
theorem exists_openTorus_eq_sidePoint (i : Fin 3) {p : Circle × ℂ} (hp : p.2 ∈ coordDomain)
    {E : ℝ} (hE : 0 < E)
    (h : if i = 0 then 16 * (1 + E) / (1 + 7 * E) < endDistSq i (Sweep.saddlePoint p.2)
      else endDistSq i (Sweep.saddlePoint p.2) < E / (8 * (1 + E))) :
    ∃ w d, ‖w‖ ^ 2 < E ∧ B.openTorus i (w, d) = B.sidePoint p := by
  obtain ⟨c, s⟩ := p
  set z := Sweep.saddlePoint s
  obtain ⟨h0, h1, h4⟩ := Sweep.pos_of_mem_domain (hp : z ∈ domain)
  set N := endDistSq i z with hN
  obtain ⟨X, hX, hXE, hu⟩ : ∃ X, 0 < X ∧ X < E ∧ N =
      ![16 * (1 + X) / (1 + 7 * X), X / (8 * (1 + X)), X / (8 * (1 + X))] i := by
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl, div_lt_iff₀ (by positivity)] at h
      have hN16 : N < 16 := by
        have : N = ‖z‖ ^ 2 := by simp [hN, endDistSq]
        rw [this]
        nlinarith [show ‖z‖ < 4 from h4]
      have hden : 0 < 7 * N - 16 := pos_of_mul_pos_left (by nlinarith : 0 < (7 * N - 16) * E) hE.le
      refine ⟨(16 - N) / (7 * N - 16), div_pos (by linarith) hden, ?_, ?_⟩
      · rw [div_lt_iff₀ hden]; nlinarith
      · show N = _
        have hd := hden.ne'
        rw [show 1 + (16 - N) / (7 * N - 16) = 6 * N / (7 * N - 16) by
            rw [one_add_div hd]; ring,
          show 1 + 7 * ((16 - N) / (7 * N - 16)) = 96 / (7 * N - 16) by
            rw [← mul_div_assoc, one_add_div hd]; ring]
        simp only [Matrix.cons_val_zero]
        rw [mul_div_assoc', div_div_div_cancel_right₀ hd]
        ring
    · rw [if_neg hi, lt_div_iff₀ (by positivity)] at h
      have hN0 : 0 < N := by
        refine pow_pos ?_ 2
        fin_cases i
        · exact absurd rfl hi
        · simpa using h0
        · simpa using h1
      have hden : 0 < 1 - 8 * N :=
        pos_of_mul_pos_left (by nlinarith : 0 < (1 - 8 * N) * E) hE.le
      refine ⟨8 * N / (1 - 8 * N), div_pos (by linarith) hden, ?_, ?_⟩
      · rw [div_lt_iff₀ hden]; nlinarith
      · rw [show 1 + 8 * N / (1 - 8 * N) = 1 / (1 - 8 * N) by
            rw [one_add_div hden.ne']; ring]
        have hkey : N = 8 * N / (1 - 8 * N) / (8 * (1 / (1 - 8 * N))) := by
          rw [mul_one_div, div_div_div_cancel_right₀ hden.ne']
          ring
        fin_cases i
        · exact absurd rfl hi
        all_goals exact hkey
  set u := Real.log X / 2
  have hXu : Real.exp u ^ 2 = X := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * u = Real.log X by simp [u]; ring,
      Real.exp_log hX]
  have hR : outerRadius u ^ 2 = 16 * (1 + X) / (1 + 7 * X) := by
    rw [outerRadius, mul_pow, hXu, Real.sq_sqrt (by positivity), mul_div_assoc]
    norm_num
  have hr : innerRadius u ^ 2 = X / (8 * (1 + X)) := by
    rw [innerRadius, div_pow, hXu, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  -- the direction
  obtain ⟨χ, hχ⟩ : ∃ χ, ring i u χ = z := by
    have hn : ∀ χ, ‖ring i u χ - ![0, 0, Sweep.hole] i‖ = ‖z - ![0, 0, Sweep.hole] i‖ := fun χ =>
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
        rw [ring_norm_sq, hR, hr]; exact hu.symm)
    fin_cases i
    · refine ⟨arg z, ?_⟩
      have h := hn 0
      simp [ring] at h ⊢
      rw [abs_of_nonneg (by linarith [(outerRadius_mem u).1] : (0 : ℝ) ≤ outerRadius u)] at h
      rw [h, norm_mul_exp_arg_mul_I]
    · refine ⟨-arg z, ?_⟩
      have h := hn 0
      simp [ring] at h ⊢
      rw [abs_of_nonneg (innerRadius_mem u).1.le] at h
      rw [h, norm_mul_exp_arg_mul_I]
    · refine ⟨-arg (z - Sweep.hole), ?_⟩
      have h := hn 0
      simp [ring, Sweep.hole] at h ⊢
      rw [abs_of_nonneg (innerRadius_mem u).1.le] at h
      rw [h, norm_mul_exp_arg_mul_I]
      ring
  set φ := arg (c : ℂ)
  set θ := (b i : ℝ) * φ - (a i : ℝ) * χ
  set t := -(β i : ℝ) * φ + (α i : ℝ) * χ
  have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
  refine ⟨Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I), Circle.exp t, ?_, ?_⟩
  · simp only [Complex.norm_exp, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    rw [hXu]
    exact hXE
  · rw [B.openTorus_exp, B.torus_exp, show (α i : ℝ) * θ + (a i : ℝ) * t = φ by
      simp only [θ, t]; linear_combination φ * hdet,
      show (β i : ℝ) * θ + (b i : ℝ) * t = χ by simp only [θ, t]; linear_combination χ * hdet, hχ]
    rfl

end Manifold3.SeifertBlocks
