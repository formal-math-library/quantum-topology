/-
The closure of a vertical strand is isotopic to the round annulus.
-/
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Regularity
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.RibbonGraph.DiagramMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The closure of a vertical strand is the round annulus

A diagram with the figure of the closure of a vertical strand coloured `V`, a kink compensated by a
full turn, is isomorphic to the round annulus coloured `V` and directed counterclockwise, with its
flat framing.

## Main results

* `RibbonDiagramB.UnknotLoop.isomorphic_roundAnnulus`: the isomorphism.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter Topology
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.UnknotLoop

/-! ### The schedule -/

/-- The `i`-th of five successive smooth steps in time. -/
def stage (i : ℕ) (t : ℝ) : ℝ :=
  smoothStep (i / 5) ((i + 1) / 5) t

theorem stage_mem (i : ℕ) (t : ℝ) : stage i t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

theorem contDiff_stage (i : ℕ) : ContDiff ℝ ∞ (stage i) :=
  contDiff_smoothStep _ _

theorem stage_eq_zero {i : ℕ} {t : ℝ} (h : t ≤ i / 5) : stage i t = 0 :=
  smoothStep_of_le (by linarith) h

theorem stage_eq_one {i : ℕ} {t : ℝ} (h : ((i : ℝ) + 1) / 5 ≤ t) : stage i t = 1 :=
  smoothStep_of_ge (by linarith) h

theorem stage_cases (t : ℝ) :
    stage 1 t = 0 ∧ stage 2 t = 0 ∧ stage 3 t = 0 ∧ stage 4 t = 0 ∨
      stage 0 t = 1 ∧ (stage 2 t = 0 ∨ stage 1 t = 1) ∧ stage 3 t = 0 ∧ stage 4 t = 0 ∨
      stage 0 t = 1 ∧ stage 1 t = 1 ∧ stage 2 t = 1 := by
  rcases le_total t (1 / 5) with h | h
  · left
    refine ⟨stage_eq_zero ?_, stage_eq_zero ?_, stage_eq_zero ?_, stage_eq_zero ?_⟩ <;>
      push_cast <;> linarith
  rcases le_total t (3 / 5) with h' | h'
  · refine Or.inr (Or.inl ⟨stage_eq_one (by push_cast; linarith), ?_,
      stage_eq_zero (by push_cast; linarith), stage_eq_zero (by push_cast; linarith)⟩)
    rcases le_total t (2 / 5) with h'' | h''
    · exact Or.inl (stage_eq_zero (by push_cast; linarith))
    · exact Or.inr (stage_eq_one (by push_cast; linarith))
  · exact Or.inr (Or.inr ⟨stage_eq_one (by push_cast; linarith),
      stage_eq_one (by push_cast; linarith), stage_eq_one (by push_cast; linarith)⟩)

/-- The map of space at time `t`, before it is cut off. -/
def pushAt (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  push (stage 0 t) (stage 1 t) (stage 2 t) (stage 3 t) (stage 4 t) p

/-- The place of a point at time `t`. -/
def placeAt (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  target (stage 0 t) (stage 3 t) (stage 4 t) p

/-! ### Places of the points of the loop -/

theorem flatX_eq_combination (c : ℝ) (p : ℝ × ℝ × ℝ) :
    flatX c p = (1 - c) * (p.1 - 1 / 2) + c * flatX 1 p := by
  simp only [flatX, mulRe, mulIm]
  ring

theorem flatY_eq_combination (c : ℝ) (p : ℝ × ℝ × ℝ) :
    flatY c p = (1 - c) * (p.2.1 - 1 / 2) + c * flatY 1 p := by
  simp only [flatY, mulRe, mulIm]
  ring

theorem abs_combination_le {b x y m : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hx : |x| ≤ m) (hy : |y| ≤ m) :
    |(1 - b) * x + b * y| ≤ m := by
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [abs_le.1 hx, abs_le.1 hy, hb.1, hb.2]

theorem OnLoop.radial_eq {p : ℝ × ℝ × ℝ} (h : OnLoop p) (b : ℝ) :
    radial 1 b p = (1 - b) + b / (4 * Real.sqrt (flatX 1 p ^ 2 + (p.2.2 - 5 / 8) ^ 2)) := by
  rw [radial, guard_eq (by norm_num) (by linarith [h.le_radius_sq])]

theorem OnLoop.round_bounds {p : ℝ × ℝ × ℝ} (h : OnLoop p) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    |radial 1 b p * flatX 1 p| ≤ 1 / 4 ∧
      radial 1 b p * (p.2.2 - 5 / 8) ∈ Icc (-3 / 8 : ℝ) (5 / 16) := by
  obtain ⟨-, -, hz1, hz2⟩ := h.mem_box
  have hX := h.abs_flatX_le
  rw [h.radial_eq]
  set R := Real.sqrt (flatX 1 p ^ 2 + (p.2.2 - 5 / 8) ^ 2) with hR
  have hRpos : 0 < R := Real.sqrt_pos.2 (by linarith [h.le_radius_sq])
  have hXR : |flatX 1 p / (4 * R)| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * R), div_le_iff₀ (by positivity)]
    have : |flatX 1 p| ≤ R := Real.abs_le_sqrt (by nlinarith)
    linarith
  have hZR : |(p.2.2 - 5 / 8) / (4 * R)| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * R), div_le_iff₀ (by positivity)]
    have : |p.2.2 - 5 / 8| ≤ R := Real.abs_le_sqrt (by nlinarith)
    linarith
  constructor
  · rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact abs_combination_le hb (by linarith) hXR
  · obtain ⟨h1, h2⟩ := abs_le.1 hZR
    rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
    constructor <;> nlinarith [hb.1, hb.2]

theorem OnLoop.placeAt_mem_openCube {p : ℝ × ℝ × ℝ} (h : OnLoop p) (t : ℝ) :
    placeAt t p ∈ openCube := by
  obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hz1, hz2⟩ := h.mem_box
  have hc := stage_mem 0 t
  have hb := stage_mem 3 t
  have ha := stage_mem 4 t
  have key : stage 3 t = 0 ∧ stage 4 t = 0 ∨ stage 0 t = 1 := by
    rcases stage_cases t with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨h0, -⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr h0
  rw [placeAt]
  rcases key with ⟨h3, h4⟩ | h0
  · rw [h3, h4, target_zero]
    have e1 := abs_le.1 (abs_combination_le hc (x := p.1 - 1 / 2) (y := flatX 1 p) (m := 1 / 4)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith [h.abs_flatX_le]))
    have e2 := abs_le.1 (abs_combination_le hc (x := p.2.1 - 1 / 2) (y := flatY 1 p) (m := 1 / 4)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [h.flatY_one]; norm_num))
    rw [← flatX_eq_combination] at e1
    rw [← flatY_eq_combination] at e2
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [h0]
    obtain ⟨hX, hZ1, hZ2⟩ := h.round_bounds hb
    obtain ⟨hX1, hX2⟩ := abs_le.1 hX
    have hs := Real.abs_sin_le_one (Real.pi * stage 4 t / 2)
    have hcs := Real.cos_le_one (Real.pi * stage 4 t / 2)
    have hcn : 0 ≤ Real.cos (Real.pi * stage 4 t / 2) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos, ha.1])
        (by nlinarith [Real.pi_pos, ha.2])
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    simp only [target, tilt, h.flatY_one, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo,
      Prod.mk_add_mk, mul_zero, zero_add]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [ha.1, ha.2]

theorem OnLoop.placeAt_injective {p q : ℝ × ℝ × ℝ} (hp : OnLoop p) (hq : OnLoop q) {t : ℝ}
    (h : placeAt t p = placeAt t q) : p = q := by
  have hc := stage_mem 0 t
  rcases stage_cases t with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨h0, -⟩
  iterate 2
    · rw [placeAt, placeAt, h3, h4, target_zero, target_zero] at h
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact eq_of_flat_eq hc h.1 h.2.1 h.2.2
  · rw [placeAt, placeAt, h0] at h
    have h' := tilt_injective _ (add_left_cancel h)
    simp only [Prod.mk.injEq] at h'
    exact eq_of_flat_smul_eq hp hq (radial_pos 1 (stage_mem 3 t) p)
      (radial_pos 1 (stage_mem 3 t) q) h'.1 h'.2.2

/-- At the end every point of the loop is on the round circle. -/
theorem OnLoop.exists_eq_roundStrand {p : ℝ × ℝ × ℝ} (h : OnLoop p) :
    ∃ s ∈ Icc (0 : ℝ) 1, target 1 1 1 p = roundStrand s := by
  set A := radial 1 1 p * flatX 1 p with hA
  set B := radial 1 1 p * (p.2.2 - 5 / 8) with hB
  have hcirc : A * A + B * B = 1 / 16 := by
    have hpos : 0 < flatX 1 p ^ 2 + (p.2.2 - 5 / 8) ^ 2 := by linarith [h.le_radius_sq]
    have hsq := Real.mul_self_sqrt hpos.le
    rw [hA, hB, h.radial_eq, sub_self, zero_add]
    set R := Real.sqrt (flatX 1 p ^ 2 + (p.2.2 - 5 / 8) ^ 2)
    calc 1 / (4 * R) * flatX 1 p * (1 / (4 * R) * flatX 1 p) +
          1 / (4 * R) * (p.2.2 - 5 / 8) * (1 / (4 * R) * (p.2.2 - 5 / 8))
        = (flatX 1 p ^ 2 + (p.2.2 - 5 / 8) ^ 2) / (16 * (R * R)) := by ring
      _ = 1 / 16 := by rw [hsq, div_mul_eq_div_div_swap, div_self hpos.ne']
  set w : ℂ := ⟨4 * A, 4 * B⟩ with hw
  have hnorm : ‖w‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    simp only [hw]
    linarith
  have hne : w ≠ 0 := fun h0 => by simp [h0] at hnorm
  refine ⟨Int.fract (Complex.arg w / (2 * Real.pi)),
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [show roundStrand (Int.fract (Complex.arg w / (2 * Real.pi))) =
      roundStrand (Complex.arg w / (2 * Real.pi)) from
    roundStrand_eq_iff.2 ⟨-⌊Complex.arg w / (2 * Real.pi)⌋, by rw [Int.fract]; push_cast; ring⟩]
  have hang : 2 * Real.pi * (Complex.arg w / (2 * Real.pi)) = Complex.arg w := by
    field_simp
  rw [roundStrand, hang, Complex.cos_arg hne, Complex.sin_arg, hnorm]
  simp only [target, tilt, hw, h.flatY_one, ← hA, ← hB, Prod.mk_add_mk, Prod.mk.injEq, mul_one,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- A continuous closed curve on a circle with no double point passes through every point. -/
theorem exists_hit {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hc : ∀ s, u s * u s + v s * v s = 1 / 16) (h01 : u 0 = u 1 ∧ v 0 = v 1)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      u s = u s' → v s = v s' → s = s' ∨ |s - s'| = 1)
    {a b : ℝ} (hab : a * a + b * b = 1 / 16) :
    ∃ s ∈ Icc (0 : ℝ) 1, u s = a ∧ v s = b := by
  by_contra hmiss
  push Not at hmiss
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 16 - (u s * a + v s * b) ≠ 0 := by
    intro s hs h0
    have h2 : (u s - a) ^ 2 + (v s - b) ^ 2 = 0 := by
      linear_combination hc s + hab + 2 * h0
    have h3 : u s = a := by nlinarith [sq_nonneg (u s - a), sq_nonneg (v s - b)]
    have h4 : v s = b := by nlinarith [sq_nonneg (u s - a), sq_nonneg (v s - b)]
    exact hmiss s hs h3 h4
  set g := fun s => (u s * b - v s * a) / (1 / 16 - (u s * a + v s * b)) with hg
  have hcont : ContinuousOn g (Icc 0 1) :=
    ((hu.mul continuous_const).sub (hv.mul continuous_const)).continuousOn.div
      (continuous_const.sub ((hu.mul continuous_const).add (hv.mul continuous_const))).continuousOn
      hne
  have hinjg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, g s = g s' →
      s = s' ∨ |s - s'| = 1 := by
    intro s hs s' hs' e
    have h1 := hne s hs
    have h2 := hne s' hs'
    simp only [hg] at e
    rw [div_eq_div_iff h1 h2] at e
    set X := u s * a + v s * b with hX
    set Y := u s * b - v s * a with hY
    set X' := u s' * a + v s' * b with hX'
    set Y' := u s' * b - v s' * a with hY'
    have hXY : X * X + Y * Y = 1 / 256 := by
      rw [hX, hY]
      linear_combination (a * a + b * b) * hc s + (1 / 16 : ℝ) * hab
    have hXY' : X' * X' + Y' * Y' = 1 / 256 := by
      rw [hX', hY']
      linear_combination (a * a + b * b) * hc s' + (1 / 16 : ℝ) * hab
    have hkey : (X - X') * ((1 / 16 - X) * (1 / 16 - X')) = 0 := by
      have h3 : (Y * (1 / 16 - X')) ^ 2 = (Y' * (1 / 16 - X)) ^ 2 := by rw [e]
      linear_combination 8 * h3 - 8 * (1 / 16 - X') ^ 2 * hXY + 8 * (1 / 16 - X) ^ 2 * hXY'
    have hXe : X = X' := by
      rcases mul_eq_zero.1 hkey with h4 | h4
      · linarith
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · exact absurd h5 h1
        · exact absurd h5 h2
    have hYe : Y = Y' := by
      rw [← hXe] at e
      exact mul_right_cancel₀ h1 e
    refine hinj s hs s' hs' ?_ ?_
    · linear_combination (16 * a) * hXe + (16 * b) * hYe + (16 * (u s' - u s)) * hab
    · linear_combination (16 * b) * hXe - (16 * a) * hYe + (16 * (v s' - v s)) * hab
  have hends : g 0 = g 1 := by simp only [hg, h01.1, h01.2]
  have hmid : g (1 / 2) ≠ g 0 := fun e => by
    rcases hinjg _ (by norm_num) _ (by norm_num) e with h | h <;> norm_num at h
  set y := (g 0 + g (1 / 2)) / 2 with hy
  have hymem : y ∈ uIcc (g 0) (g (1 / 2)) ∧ y ∈ uIcc (g (1 / 2)) (g 1) := by
    rw [← hends, uIcc_comm (g (1 / 2)), and_self]
    rcases le_total (g 0) (g (1 / 2)) with h | h
    · rw [uIcc_of_le h]
      constructor <;> linarith
    · rw [uIcc_of_ge h]
      constructor <;> linarith
  obtain ⟨s₁, hs₁, e₁⟩ := intermediate_value_uIcc
    (hcont.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num)))
    hymem.1
  obtain ⟨s₂, hs₂, e₂⟩ := intermediate_value_uIcc
    (hcont.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl))
    hymem.2
  rw [uIcc_of_le (by norm_num)] at hs₁ hs₂
  rcases hinjg s₁ ⟨hs₁.1, by linarith [hs₁.2]⟩ s₂ ⟨by linarith [hs₂.1], hs₂.2⟩
    (e₁.trans e₂.symm) with h | h
  · have : s₁ = 1 / 2 := by linarith [hs₁.2, hs₂.1]
    rw [this] at e₁
    exact hmid (by linarith)
  · have : s₁ = 0 := by
      rcases abs_cases (s₁ - s₂) with ⟨h', -⟩ | ⟨h', -⟩ <;>
        linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
    rw [this] at e₁
    exact hmid (by linarith)

/-! ### The isotopy -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The closure of a vertical strand coloured `V` is isomorphic to the round annulus coloured
`V`**, directed counterclockwise and framed by the vertical. -/
theorem isomorphic_roundAnnulus {V : C}
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hD : D.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) :
      RibbonDiagramB C _ _).closure.figure) :
    D.Isomorphic (Diagram.roundAnnulus V true) := by
  have hcol : ∀ z ∈ D.figure.1, z.2.2.2 = V := fun z hz =>
    colours_figure_closure_id_subset V ⟨z, hD ▸ hz, rfl⟩
  have hnc : D.figure.2 = ∅ := by
    rw [hD]
    exact figure_closure_snd _ (figure_id_snd _)
  have hE := D.isEmpty_coupons_of_figure hnc
  have hsub := subsingleton_ribbons_of_figure_eq_closure _ (figure_id_snd _)
    (horizontal_figure_id _) D hD
  obtain ⟨r⟩ := nonempty_ribbons_of_figure_eq_closure _ D hD
  have hper := (D.annular_periodic r (D.annular_of_closed hnc r)).1
  set γ := D.strand r with hγdef
  have hγ : Differentiable ℝ γ := (D.strand_contDiff r).differentiable (by simp)
  have helem : ∀ z ∈ D.figure.1, IsLoopElem z.1 z.2.1 z.2.2.1 := fun z hz =>
    isLoopElem_of_mem (hD ▸ hz)
  have hon : ∀ s, OnLoop (γ s) := by
    intro s
    have hs : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    rw [show γ s = γ (Int.fract s) by
      rw [Int.fract, hper.sub_int_mul_eq ⌊s⌋ |>.symm.trans (by rw [mul_one])]]
    exact (helem _ ⟨r, Int.fract s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩).1.onLoop
  have hsupp : ∀ p ∈ D.support, OnLoop p := by
    rintro p (hp | hp)
    · obtain ⟨r', s, -, rfl⟩ := mem_iUnion.1 hp
      rw [Subsingleton.elim r' r]
      exact hon s
    · obtain ⟨c, -⟩ := mem_iUnion.1 hp
      exact hE.elim c
  have hvanish : ∀ F : ℝ × ℝ × ℝ → ℝ, Differentiable ℝ F → (∀ p, OnLoop p → F p = 0) →
      ∀ z ∈ D.figure.1, fderiv ℝ F z.1 z.2.1 = 0 := by
    rintro F hF h0 _ ⟨r', s, -, a, -, b, -, e, rfl⟩
    rw [Subsingleton.elim r' r]
    show fderiv ℝ F (γ s) (_ • deriv γ s) = 0
    rw [map_smul, ← fderiv_comp_deriv s (hF _) (hγ s),
      show F ∘ γ = fun _ => (0 : ℝ) from funext fun x => h0 _ (hon x), deriv_const, smul_zero]
  have halong := hvanish along (contDiff_along.differentiable (by simp))
    fun p hp => hp.along_eq_zero
  have hflatY := hvanish (flatY 1) (differentiable_flatY 1) fun p hp => hp.flatY_one
  -- the cut-off and the maps
  set K : Set (ℝ × ℝ × ℝ) :=
    Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (1 / 4 : ℝ) (15 / 16) with hK
  set F : Set (ℝ × ℝ × ℝ) := openCubeᶜ ∪ {p | p.2.2 ≤ 1 / 8 ∨ 31 / 32 ≤ p.2.2} with hF
  have hopen : IsOpen openCube :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  have hFc : IsClosed F :=
    hopen.isClosed_compl.union ((isClosed_le continuous_snd.snd continuous_const).union
      (isClosed_le continuous_const continuous_snd.snd))
  have hKF : Disjoint K F := by
    rw [Set.disjoint_left]
    rintro p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hz1, hz2⟩ (hp | hp | hp)
    · exact hp ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
    · linarith
    · linarith
  obtain ⟨χ, hχ, -, hχ1, hχ0⟩ :=
    _root_.exists_contDiff_cutoff (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hFc hKF
  set H := fun (t : ℝ) (p : ℝ × ℝ × ℝ) => p + χ p • (pushAt t p - p) with hH
  have hHs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2 := by
    have hp : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => pushAt z.1 z.2 :=
      ((contDiff_stage 0).comp contDiff_fst).unknotLoop_push ((contDiff_stage 1).comp contDiff_fst)
        ((contDiff_stage 2).comp contDiff_fst) ((contDiff_stage 3).comp contDiff_fst)
        ((contDiff_stage 4).comp contDiff_fst) contDiff_snd
    exact contDiff_snd.add ((hχ.comp contDiff_snd).smul (hp.sub contDiff_snd))
  have h0 : ∀ p, H 0 p = p := fun p => by
    simp only [hH, pushAt]
    rw [stage_eq_zero (by norm_num), stage_eq_zero (by norm_num), stage_eq_zero (by norm_num),
      stage_eq_zero (by norm_num), stage_eq_zero (by norm_num), push_zero]
    simp
  have hfix : ∀ t p, p ∈ F → H t p = p := fun t p hp => by
    simp only [hH]
    rw [(hχ0.filter_mono (nhds_le_nhdsSet hp)).self_of_nhds]
    simp
  have hnear : ∀ t p, OnLoop p → H t =ᶠ[𝓝 p] pushAt t := fun t p hp => by
    have hpK : p ∈ K := ⟨hp.mem_box.1, hp.mem_box.2.1, hp.mem_box.2.2⟩
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hpK)] with q hq
    simp only [hH, hq, one_smul, add_sub_cancel]
  have hHp : ∀ t p, OnLoop p → H t p = placeAt t p := fun t p hp => by
    rw [(hnear t p hp).self_of_nhds, pushAt, push_eq_target _ _ _ _ _ hp.along_eq_zero]
    rfl
  -- the derivatives on the loop
  have hderiv : ∀ t, ∀ z ∈ D.figure.1, ∃ β > (0 : ℝ), ∃ η : ℝ,
      fderiv ℝ (H t) z.1 z.2.1 = fderiv ℝ (placeAt t) z.1 z.2.1 ∧
        fderiv ℝ (H t) z.1 z.2.2.1 =
          β • newFraming (stage 0 t) (stage 1 t) (stage 2 t) (stage 4 t) z.1 +
            η • fderiv ℝ (placeAt t) z.1 z.2.1 := by
    intro t z hz
    obtain ⟨hdir, β, hβ, η, hn⟩ := helem z hz
    have hl := hdir.onLoop
    have e : ∀ v, fderiv ℝ (H t) z.1 v = fderiv ℝ (pushAt t) z.1 v := fun v => by
      rw [(hnear t z.1 hl).fderiv_eq]
    have e1 : fderiv ℝ (H t) z.1 z.2.1 = fderiv ℝ (placeAt t) z.1 z.2.1 := by
      rw [e]
      show fderiv ℝ (push _ _ _ _ _) z.1 z.2.1 = _
      rw [fderiv_push _ _ _ _ _ hl.along_eq_zero, halong z hz, zero_smul, sub_zero, zero_smul,
        add_zero]
      rfl
    refine ⟨β, hβ, η, e1, ?_⟩
    rw [hn, map_add, map_smul, map_smul, e1, e]
    show β • fderiv ℝ (push _ _ _ _ _) z.1 (framing z.1) + _ = _
    rw [fderiv_push _ _ _ _ _ hl.along_eq_zero, fderiv_along_framing hl, one_smul, sub_self,
      map_zero, zero_add, one_smul]
  have hind : ∀ t, ∀ z ∈ D.figure.1,
      LinearIndependent ℝ ![fderiv ℝ (H t) z.1 z.2.1, fderiv ℝ (H t) z.1 z.2.2.1] := by
    intro t z hz
    obtain ⟨β, hβ, η, e1, e2⟩ := hderiv t z hz
    rw [e1, e2, LinearIndependent.pair_iff]
    intro x y hxy
    have hst : stage 1 t = 0 ∧ stage 2 t = 0 ∧ stage 3 t = 0 ∧ stage 4 t = 0 ∨
        stage 0 t = 1 ∧ (stage 2 t = 0 ∨ stage 1 t = 1) ∧ stage 3 t = 0 ∧ stage 4 t = 0 ∨
        stage 0 t = 1 ∧ stage 1 t = 1 ∧ stage 2 t = 1 := stage_cases t
    obtain ⟨hx, hy⟩ := independent (helem z hz).1 (stage_mem 0 t) (stage_mem 1 t) (stage_mem 2 t)
      (stage_mem 3 t) (hflatY z hz) hst (x := x + y * η) (y := y * β) (by
        rw [← hxy, show placeAt t = target (stage 0 t) (stage 3 t) (stage 4 t) from rfl]
        simp only [smul_add, smul_smul, add_smul]
        abel)
    have hy0 : y = 0 := (mul_eq_zero.1 hy).resolve_right hβ.ne'
    exact ⟨by rw [hy0, zero_mul, add_zero] at hx; exact hx, hy0⟩
  -- the end
  have h1 : ∀ i : ℕ, i ≤ 4 → stage i 1 = 1 := fun i hi => stage_eq_one (by
    have : (i : ℝ) ≤ 4 := by exact_mod_cast hi
    linarith)
  have hplace : placeAt 1 = target 1 1 1 := by
    funext p
    rw [placeAt, h1 0 (by norm_num), h1 3 (by norm_num), h1 4 le_rfl]
  have hend : ∀ z ∈ D.figure.1, ∀ s : ℝ, target 1 1 1 z.1 = roundStrand s →
      ∃ w > (0 : ℝ), fderiv ℝ (H 1) z.1 z.2.1 = w • deriv roundStrand s ∧
        ∃ β > (0 : ℝ), ∃ η : ℝ,
          fderiv ℝ (H 1) z.1 z.2.2.1 = β • (0, 0, 1) + η • deriv roundStrand s := by
    intro z hz s hs
    obtain ⟨β, hβ, η, e1, e2⟩ := hderiv 1 z hz
    rw [hplace] at e1 e2
    obtain ⟨w, hw, hw'⟩ := exists_round_speed (helem z hz).1 (hflatY z hz) hs
    have hT : newFraming (stage 0 1) (stage 1 1) (stage 2 1) (stage 4 1) z.1 = (0, 0, 1) := by
      rw [h1 0 (by norm_num), h1 1 (by norm_num), h1 2 (by norm_num), h1 4 le_rfl]
      simp [newFraming, planeFraming, tilt]
    exact ⟨w, hw, e1.trans hw', β, hβ, η * w, by rw [e2, hT, hw', smul_smul]⟩
  have hcirc : ∀ s, ((H 1 (γ s)).1 - 1 / 2) * ((H 1 (γ s)).1 - 1 / 2) +
      ((H 1 (γ s)).2.1 - 1 / 2) * ((H 1 (γ s)).2.1 - 1 / 2) = 1 / 16 := by
    intro s
    obtain ⟨s', -, e⟩ := (hon s).exists_eq_roundStrand
    rw [hHp 1 _ (hon s), hplace, e]
    simp only [roundStrand, add_sub_cancel_left]
    linear_combination (1 / 16 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.pi * s')
  have hhit : ∀ x : ℝ, ∃ s ∈ Icc (0 : ℝ) 1, target 1 1 1 (γ s) = roundStrand x := by
    intro x
    have hc : Continuous fun s => H 1 (γ s) :=
      (hHs.continuous.comp (continuous_const.prodMk hγ.continuous))
    obtain ⟨s, hs, e1, e2⟩ := exists_hit (hc.fst.sub continuous_const)
      (hc.snd.fst.sub continuous_const) hcirc
      (by have e0 : γ 0 = γ 1 := by rw [← hper 0, zero_add]
          simp [e0])
      (fun s hs s' hs' eu ev => by
        have e : placeAt 1 (γ s) = placeAt 1 (γ s') := by
          obtain ⟨a, -, ha⟩ := (hon s).exists_eq_roundStrand
          obtain ⟨b, -, hb⟩ := (hon s').exists_eq_roundStrand
          simp only [Pi.sub_apply, hHp 1 _ (hon _), hplace, ha, hb, sub_left_inj] at eu ev
          rw [hplace, ha, hb]
          exact Prod.ext eu (Prod.ext ev rfl)
        rcases D.strand_injective r r s s' hs hs' ((hon s).placeAt_injective (hon s') e) with
          ⟨-, h | ⟨-, h⟩⟩
        · exact Or.inl h
        · exact Or.inr h)
      (a := Real.cos (2 * Real.pi * x) / 4) (b := Real.sin (2 * Real.pi * x) / 4)
      (by linear_combination (1 / 16 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.pi * x))
    obtain ⟨s', -, e⟩ := (hon s).exists_eq_roundStrand
    simp only [Pi.sub_apply, hHp 1 _ (hon s), hplace, e, roundStrand] at e1 e2
    refine ⟨s, hs, e.trans ?_⟩
    simp only [roundStrand]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> linarith
  have hfig : (Diagram.roundAnnulus V true).figure = D.figure.map (H 1) := by
    refine Prod.ext (Set.ext fun y => ⟨?_, ?_⟩) ?_
    · rintro ⟨r', x, hx, a, ha, b, hb, e, rfl⟩
      obtain ⟨s, hs, hs'⟩ := hhit x
      have hz₀ : (γ s, ((1 : ℝ) * outward (D.graph.dir r)) • deriv γ s,
          (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv γ s, D.colouring.ribbon r) ∈ D.figure.1 :=
        ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
      obtain ⟨w, hw, ew, β, hβ, η, en⟩ := hend _ hz₀ x hs'
      set τ₀ := ((1 : ℝ) * outward (D.graph.dir r)) • deriv γ s with hτ₀
      set n₀ := (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv γ s with hn₀
      refine ⟨(γ s, (a / w) • τ₀, (b / β) • n₀ + ((e - b / β * η) / w) • τ₀, V), ?_, ?_⟩
      · refine ⟨r, s, hs, a / w, div_pos ha hw, b / β, div_pos hb hβ,
          (e - b / β * η) / w * outward (D.graph.dir r), ?_⟩
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (hcol _ hz₀).symm))
        · show (a / w) • τ₀ = _
          rw [hτ₀, smul_smul, one_mul]
        · show (b / β) • n₀ + ((e - b / β * η) / w) • τ₀ = _
          rw [hn₀, hτ₀, one_mul, one_smul, zero_smul, add_zero, smul_smul]
      · show (H 1 (γ s), fderiv ℝ (H 1) (γ s) ((a / w) • τ₀),
          fderiv ℝ (H 1) (γ s) ((b / β) • n₀ + ((e - b / β * η) / w) • τ₀), V) = _
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
        · show H 1 (γ s) = roundStrand x
          rw [hHp 1 _ (hon s), hplace, hs']
        · show fderiv ℝ (H 1) (γ s) ((a / w) • τ₀) =
            (a * outward ((annulusGraph true).dir r')) • deriv roundStrand x
          rw [map_smul, ew, smul_smul, div_mul_cancel₀ a hw.ne']
          simp [annulusGraph, outward]
        · show fderiv ℝ (H 1) (γ s) ((b / β) • n₀ + ((e - b / β * η) / w) • τ₀) =
            b • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + e • deriv roundStrand x
          rw [map_add, map_smul, map_smul, ew, en, smul_add, smul_smul, smul_smul, smul_smul,
            div_mul_cancel₀ b hβ.ne', div_mul_cancel₀ _ hw.ne', sub_smul]
          abel
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hx'⟩ := (helem z hz).1.onLoop.exists_eq_roundStrand
      obtain ⟨w, hw, ew, β, hβ, η, en⟩ := hend z hz x hx'
      refine ⟨(0 : Fin 1), x, hx, w, hw, β, hβ, η, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext en (hcol z hz)))
      · show H 1 z.1 = roundStrand x
        rw [hHp 1 _ (helem z hz).1.onLoop, hplace, hx']
      · show fderiv ℝ (H 1) z.1 z.2.1 = _
        rw [ew]
        simp [Diagram.roundAnnulus, annulusGraph, outward]
    · show range _ = _
      simp [Figure.map, hnc, range_eq_empty_iff]
      exact inferInstanceAs (IsEmpty (Fin 0))
  refine Relation.EqvGen.rel _ _ (Diagram.isotopic_of_maps_of_no_coupon hnc hHs h0
    (fun t p hp => hfix t p (Or.inl hp))
    (fun t _ => ⟨fun p hp q hq e => ?_, ⟨1 / 32, by norm_num, fun p hp => hfix t p (Or.inr ?_)⟩,
      fun p hp _ => ?_, hind t⟩) hfig)
  · rw [hHp t p (hsupp p hp), hHp t q (hsupp q hq)] at e
    exact (hsupp p hp).placeAt_injective (hsupp q hq) e
  · rcases hp with hp | hp
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rw [hHp t p (hsupp p hp)]
    exact (hsupp p hp).placeAt_mem_openCube t

/-- There is a diagram with the figure of the closure of a vertical strand coloured `V`, and it
is isomorphic to the round annulus coloured `V`. -/
theorem exists_isomorphic_roundAnnulus (V : C) :
    ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) :
        RibbonDiagramB C _ _).closure.figure ∧ D.Isomorphic (Diagram.roundAnnulus V true) := by
  obtain ⟨D, hD⟩ := isDrawn_closure_id V
  exact ⟨D, hD, isomorphic_roundAnnulus D hD⟩

end RibbonDiagramB.UnknotLoop

end
