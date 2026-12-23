/-
Choices for resolving drawings of webs exist.
-/
import Canon.Lemmas.Skein.SLnCounit.Room
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Choices exist

For every upward direction at each vertex that is transversal to the framing a drawing of a web
has an adapted choice, with the principal angles; along a smooth family with smooth upward
directions there are locally smooth adapted choices.

## Main definitions

* `Skein.SLnCounit.IsUp`: upward directions that fit a drawing.
* `Skein.SLnCounit.principalChoice`: the choice with the principal angles.

## Main results

* `Skein.SLnCounit.IsUp.exists_isAdapted`: adapted choices exist.
* `Skein.SLnCounit.IsUp.exists_local_choice`: and locally smooth ones along families.
-/

open Set RibbonGraphB Filter Real
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} [NeZero n] {N : Net n}

/-- **The upward directions `up` fit the drawing**: they have positive height and are transversal
to the framings at the vertices. -/
def IsUp (D : Drawing N) (up : Fin N.vertices → ℝ × ℝ × ℝ) : Prop :=
  ∀ v, 0 < (up v).2.2 ∧ cross (up v) (vertexFrame D v) ≠ 0

/-- The coordinates of a combination of a vector and the framing. -/
theorem chartCoord_combination {a ν : ℝ × ℝ × ℝ} (h : cross a ν ≠ 0) (w : ℝ × ℝ × ℝ) (s r : ℝ) :
    chartCoord a ν (s • w + r • ν) =
      (s * (chartCoord a ν w).1, s * (chartCoord a ν w).2.1, s * (chartCoord a ν w).2.2 + r) := by
  have hd := (det3_cross_pos h).ne'
  simp only [chartCoord]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    · field_simp
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

/-- A pair with positive first entry in polar coordinates. -/
theorem eq_sqrt_mul_cos_arctan {c s : ℝ} (hc : 0 < c) :
    c = √(c ^ 2 + s ^ 2) * cos (arctan (s / c)) ∧
      s = √(c ^ 2 + s ^ 2) * sin (arctan (s / c)) := by
  have e : √(c ^ 2 + s ^ 2) = c * √(1 + (s / c) ^ 2) := by
    rw [show c ^ 2 + s ^ 2 = c ^ 2 * (1 + (s / c) ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]
  have hpos : 0 < √(1 + (s / c) ^ 2) := Real.sqrt_pos.2 (by positivity)
  constructor
  · rw [e, cos_arctan]
    field_simp
  · rw [e, sin_arctan]
    field_simp

/-- The choice with the upward directions `up` and the principal angles. -/
def principalChoice (D : Drawing N) (up : Fin N.vertices → ℝ × ℝ × ℝ) : Choice N :=
  ⟨up, fun x => match N.attach x with
    | .inl _ => 0
    | .inr v => Complex.arg ⟨(chartCoord (up v) (D.reading.frame x) (D.away x)).1,
        (chartCoord (up v) (D.reading.frame x) (D.away x)).2.1⟩⟩

omit [NeZero n] in
/-- The principal angle of a leg. -/
theorem principalChoice_angle (D : Drawing N) (up : Fin N.vertices → ℝ × ℝ × ℝ)
    {x : Fin N.edges × Bool} {v : Fin N.vertices} (hx : N.attach x = .inr v) :
    (principalChoice D up).angle x =
      Complex.arg ⟨(chartCoord (up v) (D.reading.frame x) (D.away x)).1,
        (chartCoord (up v) (D.reading.frame x) (D.away x)).2.1⟩ := by
  simp only [principalChoice, hx]

namespace IsUp

variable {D : Drawing N} {up : Fin N.vertices → ℝ × ℝ × ℝ}

/-- Upward directions are transversal to the framing at each leg. -/
theorem cross_ne_zero (hup : IsUp D up) (hD : D.IsGood) {x : Fin N.edges × Bool}
    {v : Fin N.vertices} (hx : N.attach x = .inr v) : cross (up v) (D.reading.frame x) ≠ 0 := by
  rw [(pos_eq_vertexPos hD.placed hx).2]
  exact (hup v).2

/-- Seen along the framing a leg has a direction. -/
theorem coord_ne_zero (hup : IsUp D up) (hD : D.IsGood) {x : Fin N.edges × Bool}
    {v : Fin N.vertices} (hx : N.attach x = .inr v) :
    ¬ ((chartCoord (up v) (D.reading.frame x) (D.away x)).1 = 0 ∧
      (chartCoord (up v) (D.reading.frame x) (D.away x)).2.1 = 0) := by
  rintro ⟨h1, h2⟩
  have hc := hup.cross_ne_zero hD hx
  have key := chartPoint_chartCoord hc 0 (D.away x)
  simp only [chartPoint] at key
  rw [h1, h2] at key
  simp only [zero_smul, zero_add] at key
  obtain ⟨g, hg⟩ : ∃ g, g = (chartCoord (up v) (D.reading.frame x) (D.away x)).2.2 := ⟨_, rfl⟩
  rw [← hg] at key
  have hind := LinearIndependent.pair_iff.1 (hD.embedded.edge_independent x.1 _
    (endTime_mem_unit x.2)) (-outward x.2) (-g) (by
      show D.away x + (-g) • D.reading.frame x = 0
      rw [← key, neg_smul, add_neg_cancel])
  cases hb : x.2 <;> simp [hb, outward] at hind

/-- The principal choice is adapted. -/
theorem isAdapted_principalChoice (hup : IsUp D up) (hD : D.IsGood) :
    (principalChoice D up).IsAdapted D := by
  let z : Fin N.edges × Bool → Fin N.vertices → ℂ := fun x v =>
    ⟨(chartCoord (up v) (D.reading.frame x) (D.away x)).1,
      (chartCoord (up v) (D.reading.frame x) (D.away x)).2.1⟩
  set C : Choice N := principalChoice D up
  have hang : ∀ x v, N.attach x = .inr v → C.angle x = Complex.arg (z x v) := fun x v hx =>
    principalChoice_angle D up hx
  have hz : ∀ x v, N.attach x = .inr v → z x v ≠ 0 := fun x v hx h0 =>
    hup.coord_ne_zero hD hx ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
  have hn : ∀ x v, ‖z x v‖ = legSpeed D C v x := fun x v => by
    rw [legSpeed, Complex.norm_def, Complex.normSq_apply, pow_two, pow_two]
    rfl
  refine ⟨fun v => (hup v).1, fun x v hx => hup.cross_ne_zero hD hx, fun x v hx => ?_,
    fun x v hx => ?_, fun x y v hx hy hne => ⟨fun he => ?_, ?_⟩⟩
  · rw [← hn]
    exact norm_pos_iff.2 (hz x v hx)
  · rw [← hn, hang x v hx]
    exact ⟨(Complex.norm_mul_cos_arg (z x v)).symm, (Complex.norm_mul_sin_arg (z x v)).symm⟩
  · rw [hang x v hx, hang y v hy] at he
    have hc := hup.cross_ne_zero hD hx
    have hfr : D.reading.frame y = D.reading.frame x := (hD.placed.joined y x v hy hx).2
    have hside : x.2 = y.2 := (N.side_eq x v hx).trans (N.side_eq y v hy).symm
    set cx := chartCoord (up v) (D.reading.frame x) (D.away x)
    set cy := chartCoord (up v) (D.reading.frame x) (D.away y)
    have hl : 0 < ‖z y v‖ / ‖z x v‖ :=
      div_pos (norm_pos_iff.2 (hz y v hy)) (norm_pos_iff.2 (hz x v hx))
    set l := ‖z y v‖ / ‖z x v‖
    have hzy : z y v = (l : ℂ) * z x v := by
      refine Complex.ext_norm_arg ?_ ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le,
          div_mul_cancel₀ _ (norm_pos_iff.2 (hz x v hx)).ne']
      · rw [Complex.arg_real_mul _ hl, he]
    have e1 : cy.1 = l * cx.1 := by simpa [z, hfr] using congrArg Complex.re hzy
    have e2 : cy.2.1 = l * cx.2.1 := by simpa [z, hfr] using congrArg Complex.im hzy
    have key : D.away y = l • D.away x + (cy.2.2 - l * cx.2.2) • D.reading.frame x := by
      rw [← zero_add (D.away y), ← chartPoint_chartCoord hc 0 (D.away y)]
      refine (?_ : _ = chartPoint 0 _ _ (chartCoord _ _ _)).trans
        ((chartPoint_chartCoord hc 0 (l • D.away x + (cy.2.2 - l * cx.2.2) •
          D.reading.frame x)).trans (zero_add _))
      rw [chartCoord_combination hc]
      refine congrArg _ (Prod.ext e1 (Prod.ext e2 ?_))
      ring
    refine hD.embedded.generic x y v hx hy hne l
      ((-outward x.2) * (cy.2.2 - l * cx.2.2)) hl ?_
    have hy' := congrArg (fun w => (-outward x.2) • w) key
    have ho : (-outward x.2) * (-outward x.2) = 1 := by cases x.2 <;> simp [outward]
    simp only [Drawing.away, ← hside, smul_add, smul_smul, ho, one_smul] at hy'
    rw [mul_comm, mul_assoc, ho, mul_one] at hy'
    exact hy'
  · rw [hang x v hx, hang y v hy, abs_lt]
    have h1 := Complex.arg_mem_Ioc (z x v)
    have h2 := Complex.arg_mem_Ioc (z y v)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- An adapted choice: the angles are principal. -/
theorem exists_isAdapted (hup : IsUp D up) (hD : D.IsGood) :
    ∃ C : Choice N, C.IsAdapted D ∧ C.up = up :=
  ⟨_, hup.isAdapted_principalChoice hD, rfl⟩

/-- Every drawing of a web has fitting upward directions. -/
theorem exists_isUp (hD : D.IsGood) : ∃ up, IsUp D up := by
  have key : ∀ v, ∃ a : ℝ × ℝ × ℝ, 0 < a.2.2 ∧ cross a (vertexFrame D v) ≠ 0 := by
    intro v
    have hne : vertexFrame D v ≠ 0 :=
      (hD.embedded.edge_independent _ _ (endTime_mem_unit (N.legEquiv v 0).1.2)).ne_zero 1
    by_contra hall
    push Not at hall
    have h1 := hall (0, 0, 1) one_pos
    have h2 := hall (0, 1, 1) one_pos
    simp only [cross, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h1 h2
    exact hne (Prod.ext (show _ = (0 : ℝ) by linarith [h1.2.1])
      (Prod.ext (show _ = (0 : ℝ) by linarith [h1.1]) (show _ = (0 : ℝ) by linarith [h1.1, h2.1])))
  choose up hup using key
  exact ⟨up, hup⟩

variable {Df : ℝ → Drawing N} {upf : ℝ → Fin N.vertices → ℝ × ℝ × ℝ} {t₀ : ℝ}

/-- **Locally smooth adapted choices along a family**, through a given one. -/
theorem exists_local_choice {C₀ : Choice N} (hC₀ : C₀.IsAdapted (Df t₀))
    (hup₀ : C₀.up = upf t₀)
    (hfam : ∀ᶠ t in 𝓝 t₀, IsSmoothFamilyAt Df (fun u => (⟨upf u, C₀.angle⟩ : Choice N)) t)
    (hup : ∀ᶠ t in 𝓝 t₀, IsUp (Df t) (upf t) ∧ (Df t).IsGood) :
    ∃ C : ℝ → Choice N, C t₀ = C₀ ∧ ∀ᶠ t in 𝓝 t₀, (C t).up = upf t ∧
      (C t).IsAdapted (Df t) ∧ IsSmoothFamilyAt Df C t := by
  classical
  -- the coordinates of the legs, rotated so that the first one is positive
  let co : ℝ → Fin N.edges × Bool → Fin N.vertices → ℝ × ℝ × ℝ := fun t x v =>
    chartCoord (upf t v) ((Df t).reading.frame x) ((Df t).away x)
  let c' : ℝ → Fin N.edges × Bool → Fin N.vertices → ℝ := fun t x v =>
    (co t x v).1 * cos (C₀.angle x) + (co t x v).2.1 * sin (C₀.angle x)
  let s' : ℝ → Fin N.edges × Bool → Fin N.vertices → ℝ := fun t x v =>
    -(co t x v).1 * sin (C₀.angle x) + (co t x v).2.1 * cos (C₀.angle x)
  let C : ℝ → Choice N := fun t => ⟨upf t, fun x => match N.attach x with
    | .inl _ => C₀.angle x
    | .inr v => C₀.angle x + arctan (s' t x v / c' t x v)⟩
  have h0 : ∀ x v, N.attach x = .inr v →
      c' t₀ x v = legSpeed (Df t₀) C₀ v x ∧ s' t₀ x v = 0 := fun x v hx => by
    obtain ⟨e1, e2⟩ := hC₀.coord_eq x v hx
    rw [hup₀] at e1 e2
    constructor <;> simp only [c', s', co, e1, e2]
    · linear_combination legSpeed (Df t₀) C₀ v x * Real.sin_sq_add_cos_sq (C₀.angle x)
    · ring
  have hCt₀ : C t₀ = C₀ := by
    obtain ⟨u₀, θ₀⟩ := C₀
    refine congrArg₂ Choice.mk hup₀.symm (funext fun x => ?_)
    cases hx : N.attach x with
    | inl i => rfl
    | inr v => simp [(h0 x v hx).2]
  refine ⟨C, hCt₀, ?_⟩
  have hstep : ∀ t, IsSmoothFamilyAt Df (fun u => (⟨upf u, C₀.angle⟩ : Choice N)) t →
      ∀ x v, N.attach x = .inr v → cross (upf t v) ((Df t).reading.frame x) ≠ 0 →
      ContDiffAt ℝ ∞ (fun u => c' u x v) t ∧ ContDiffAt ℝ ∞ (fun u => s' u x v) t := by
    intro t hft x v _ hcr
    have hco : ContDiffAt ℝ ∞ (fun u => co u x v) t := hft.coord hcr
    exact ⟨(hco.fst.mul contDiffAt_const).add (hco.snd.fst.mul contDiffAt_const),
      (hco.fst.neg.mul contDiffAt_const).add (hco.snd.fst.mul contDiffAt_const)⟩
  have hangle : ∀ t, IsSmoothFamilyAt Df (fun u => (⟨upf u, C₀.angle⟩ : Choice N)) t →
      ∀ x, (∀ v, N.attach x = .inr v → cross (upf t v) ((Df t).reading.frame x) ≠ 0 ∧
        0 < c' t x v) → ContDiffAt ℝ ∞ (fun u => (C u).angle x) t := by
    intro t hft x hyp
    cases hx : N.attach x with
    | inl i =>
      simp only [C, hx]
      exact contDiffAt_const
    | inr v =>
      simp only [C, hx]
      obtain ⟨hcr, hc⟩ := hyp v hx
      exact contDiffAt_const.add (contDiff_arctan.contDiffAt.comp t
        ((hstep t hft x v hx hcr).2.div (hstep t hft x v hx hcr).1 hc.ne'))
  have hcr₀ : ∀ x v, N.attach x = .inr v →
      cross (upf t₀ v) ((Df t₀).reading.frame x) ≠ 0 ∧ 0 < c' t₀ x v := fun x v hx =>
    ⟨by rw [← hup₀]; exact hC₀.cross_ne_zero x v hx,
      by rw [(h0 x v hx).1]; exact hC₀.speed_pos x v hx⟩
  have hf₀ := hfam.self_of_nhds
  have hang : ∀ x, ContDiffAt ℝ ∞ (fun t => (C t).angle x) t₀ := fun x =>
    hangle t₀ hf₀ x (hcr₀ x)
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ x v, N.attach x = .inr v → 0 < c' t x v ∧
      ∀ y, N.attach y = .inr v → x ≠ y →
        (C t).angle x ≠ (C t).angle y ∧ |(C t).angle x - (C t).angle y| < 2 * π := by
    simp only [eventually_all]
    intro x v hx
    refine ((hstep t₀ hf₀ x v hx (hcr₀ x v hx).1).1.continuousAt.eventually
      (eventually_gt_nhds (hcr₀ x v hx).2)).and ?_
    simp only [eventually_all]
    intro y hy hne
    obtain ⟨h1, h2⟩ := hC₀.window x y v hx hy hne
    rw [← hCt₀] at h1 h2
    have hc := ((hang x).continuousAt.sub (hang y).continuousAt)
    exact ((hc.eventually_ne (sub_ne_zero.2 h1)).mono fun t ht => sub_ne_zero.1 ht).and
      (hc.abs.eventually_lt_const h2)
  filter_upwards [hup, hev, hfam] with t ⟨hu, hg⟩ ht hft
  have hst : IsSmoothFamilyAt Df C t :=
    ⟨hft.loop_contDiffAt, hft.loopFraming_contDiffAt, hft.edge_contDiffAt,
      hft.edgeFraming_contDiffAt, hft.up_contDiffAt,
      fun x => hangle t hft x fun v hx => ⟨hu.cross_ne_zero hg hx, (ht x v hx).1⟩⟩
  refine ⟨rfl, ⟨fun v => (hu v).1, fun x v hx => hu.cross_ne_zero hg hx, fun x v hx => ?_,
    fun x v hx => ?_, fun x y v hx hy hne => (ht x v hx).2 y hy hne⟩, hst⟩
  · exact Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) fun e => hu.coord_ne_zero hg hx
      ⟨by nlinarith [sq_nonneg (co t x v).1, sq_nonneg (co t x v).2.1],
        by nlinarith [sq_nonneg (co t x v).1, sq_nonneg (co t x v).2.1]⟩)
  · obtain ⟨hc, -⟩ := ht x v hx
    obtain ⟨e1, e2⟩ := eq_sqrt_mul_cos_arctan (s := s' t x v) hc
    have hsq : c' t x v ^ 2 + s' t x v ^ 2 = (co t x v).1 ^ 2 + (co t x v).2.1 ^ 2 := by
      simp only [c', s']
      linear_combination ((co t x v).1 ^ 2 + (co t x v).2.1 ^ 2) *
        Real.sin_sq_add_cos_sq (C₀.angle x)
    rw [hsq] at e1 e2
    have ea : (C t).angle x = C₀.angle x + arctan (s' t x v / c' t x v) := by simp only [C, hx]
    rw [ea, cos_add, sin_add]
    have hsc := Real.sin_sq_add_cos_sq (C₀.angle x)
    simp only [c', s'] at e1 e2
    simp only [legSpeed]
    constructor
    · linear_combination cos (C₀.angle x) * e1 - sin (C₀.angle x) * e2 -
        (co t x v).1 * hsc
    · linear_combination sin (C₀.angle x) * e1 + cos (C₀.angle x) * e2 -
        (co t x v).2.1 * hsc

end IsUp

end Skein.SLnCounit

end
