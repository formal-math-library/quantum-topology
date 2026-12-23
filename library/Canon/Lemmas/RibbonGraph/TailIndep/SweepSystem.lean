/-
The systems of tails of a sweep of the core of a ruled tail.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.RuledRows
import Canon.Lemmas.RibbonGraph.TailIndep.Squeeze

/-!
# The systems of a sweep

The core of a ruled tail of a system of tails is moved through a smooth family of cores
`A (s, ·)`, from the core `K` of the tail at the times `s ≤ 0` to a core `K₁` at the times
`s ≥ 1`, while the rows of the tail are carried along, shortened by a factor `μ₀` between two
heights `b < z₀` that contain the moving part of the cores. A sweep is the data of such a
family; its systems of tails are the members of the family of replacements of the core and
the rows.

## Main definitions

* `RibbonGraphB.Diagram.TailSystem.Sweep`: the data of a sweep.
* `RibbonGraphB.Diagram.TailSystem.Sweep.rows`: the shortened rows.
* `RibbonGraphB.Diagram.TailSystem.Sweep.system`: the system of tails of a squeeze factor and
  a time.
* `RibbonGraphB.Diagram.TailSystem.Sweep.IsEvent`: the events of a sweep with respect to a
  family of curves.
* `RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric`: the sweeps with finitely many transversal
  events at different times.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

/-- **The data of a sweep** of the tail of the coupon `c` of a system of tails: the tail is
ruled below the height `t₁` of its chart with the core `K` and the rows `w`; the cores
`A (s, ·)` of the sweep are the core `K` at the times `s ≤ 0` and a core `K₁` at the times
`s ≥ 1`, and at all times they are the core `K` outside the heights between `b` and `z₀`; the
rows are shortened between the heights `a < b` and `z₀ < z₁`, by factors below `bound`, for
which the shortened rows along the cores of the sweep lie over the open square. -/
structure Sweep (τ : D.TailSystem) (c : Fin D.graph.coupons) where
  /-- The height of the chart below which the tail is ruled. -/
  t₁ : ℝ
  /-- The core of the tail. -/
  K : ℝ → ℝ × ℝ
  /-- The rows of the tail. -/
  w : ℝ → ℝ × ℝ
  /-- The core at the end of the sweep. -/
  K₁ : ℝ → ℝ × ℝ
  /-- The cores of the sweep, as a function of the time and the height. -/
  A : ℝ × ℝ → ℝ × ℝ
  /-- The height from which the rows are shortened. -/
  a : ℝ
  /-- The lower end of the heights at which the cores move. -/
  b : ℝ
  /-- The upper end of the heights at which the cores move. -/
  z₀ : ℝ
  /-- The height up to which the rows are shortened. -/
  z₁ : ℝ
  /-- The bound of the squeeze factors. -/
  bound : ℝ
  isRuled : (τ c).IsRuled t₁ K w
  contDiff : ContDiff ℝ ∞ A
  a_pos : 0 < a
  a_lt : a < b
  b_lt : b < z₀
  z₀_lt : z₀ < z₁
  z₁_lt : z₁ < t₁ + (τ c).depth
  bound_pos : 0 < bound
  bound_le : bound ≤ 1
  eq_of_nonpos : ∀ p : ℝ × ℝ, p.1 ≤ 0 → A p = K p.2
  eq_of_one_le : ∀ p : ℝ × ℝ, 1 ≤ p.1 → A p = K₁ p.2
  eq_of_notMem : ∀ p : ℝ × ℝ, p.2 ∉ Ioo b z₀ → A p = K p.2
  mem_openSquare : ∀ p : ℝ × ℝ, p.2 ∈ Icc b z₀ → ∀ ξ : ℝ,
    |ξ| ≤ (τ c).halfWidth * bound → A p + ξ • w p.2 ∈ openSquare

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- The rows of the sweep with the squeeze factor `μ₀`, as a function of the time and the
height: the rows of the tail, shortened by the factor `μ₀` between the heights `b` and `z₀`
and not shortened below `a` and above `z₁`. -/
def rows (μ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ p.2 • S.w p.2

theorem contDiff_rows (μ₀ : ℝ) : ContDiff ℝ ∞ (S.rows μ₀) :=
  ((contDiff_squeezeProfile _ _ _ _ _).comp contDiff_snd).smul
    (S.isRuled.contDiff_row.comp contDiff_snd)

theorem rows_of_le (μ₀ : ℝ) {p : ℝ × ℝ} (hp : p.2 ≤ S.a) : S.rows μ₀ p = S.w p.2 := by
  rw [rows, squeezeProfile_of_le S.a_lt hp, one_smul]

theorem rows_of_ge (μ₀ : ℝ) {p : ℝ × ℝ} (hp : S.z₁ ≤ p.2) : S.rows μ₀ p = S.w p.2 := by
  rw [rows, squeezeProfile_of_ge S.z₀_lt hp, one_smul]

theorem rows_of_mem (μ₀ : ℝ) {p : ℝ × ℝ} (hp : p.2 ∈ Icc S.b S.z₀) :
    S.rows μ₀ p = μ₀ • S.w p.2 := by
  rw [rows, squeezeProfile_of_mem S.a_lt S.z₀_lt hp]

theorem htop (μ₀ : ℝ) (p : ℝ × ℝ) (hp : S.z₁ ≤ p.2) :
    S.A p = S.K p.2 ∧ S.rows μ₀ p = S.w p.2 :=
  ⟨S.eq_of_notMem p fun h => absurd h.2 (not_lt.2 (S.z₀_lt.le.trans hp)), S.rows_of_ge μ₀ hp⟩

theorem hfoot (μ₀ : ℝ) (p : ℝ × ℝ) (hp : p.2 < S.a) :
    S.A p = S.K p.2 ∧ S.rows μ₀ p = S.w p.2 :=
  ⟨S.eq_of_notMem p fun h => absurd h.1 (not_lt.2 (hp.le.trans S.a_lt.le)),
    S.rows_of_le μ₀ hp.le⟩

theorem hrow {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ 1) (p : ℝ × ℝ) (hp : p.2 ∈ Icc 0 S.z₁) :
    S.rows μ₀ p ≠ 0 :=
  smul_ne_zero (squeezeProfile_pos h0 h1 _).ne' (S.isRuled.row_ne_zero hp.1 (hp.2.trans_lt S.z₁_lt))

theorem hsq {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ S.bound) (p : ℝ × ℝ) (hp : p.2 ∈ Ioc 0 S.z₁)
    (ξ : ℝ) (hξ : ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth) :
    S.A p + ξ • S.rows μ₀ p ∈ openSquare := by
  have hw := (τ c).halfWidth_pos
  by_cases hmem : p.2 ∈ Icc S.b S.z₀
  · rw [S.rows_of_mem μ₀ hmem, smul_smul]
    refine S.mem_openSquare p hmem _ ?_
    rw [abs_mul, abs_of_pos h0]
    exact mul_le_mul (abs_le.2 hξ) h1 h0.le hw.le
  · have hn : p.2 ∉ Ioo S.b S.z₀ := fun h => hmem ⟨h.1.le, h.2.le⟩
    rw [S.eq_of_notMem p hn, rows, smul_smul]
    have hμ1 := squeezeProfile_le_one (a := S.a) (b := S.b) (c := S.z₀) (d := S.z₁)
      (h1.trans S.bound_le) p.2
    have hμ0 := squeezeProfile_pos (a := S.a) (b := S.b) (c := S.z₀) (d := S.z₁) h0
      (h1.trans S.bound_le) p.2
    refine S.isRuled.add_smul_mem_openSquare hp.1 (hp.2.trans S.z₁_lt.le) ⟨?_, ?_⟩
    · nlinarith [hξ.1, hξ.2]
    · nlinarith [hξ.1, hξ.2]

open Classical in
/-- **The system of tails of a sweep** with the squeeze factor `μ₀` at the time `s`: the core
and the rows of the tail of the coupon are replaced by the core `A (s, ·)` and the shortened
rows. For a factor that is not positive or above the bound of the sweep it is the system of
tails itself. -/
def system (μ₀ s : ℝ) : D.TailSystem :=
  if hμ : 0 < μ₀ ∧ μ₀ ≤ S.bound then
    ruleFamily S.isRuled S.contDiff (S.contDiff_rows μ₀) S.z₁_lt (S.htop μ₀) S.a_pos
      (S.hfoot μ₀) (S.hrow hμ.1 (hμ.2.trans S.bound_le)) (S.hsq hμ.1 hμ.2) s
  else τ

theorem system_eq {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ S.bound) (s : ℝ) :
    S.system μ₀ s =
      ruleFamily S.isRuled S.contDiff (S.contDiff_rows μ₀) S.z₁_lt (S.htop μ₀) S.a_pos
        (S.hfoot μ₀) (S.hrow h0 (h1.trans S.bound_le)) (S.hsq h0 h1) s :=
  dif_pos ⟨h0, h1⟩

/-- The tails of the other coupons are not changed by the sweep. -/
theorem system_of_ne (μ₀ s : ℝ) {c' : Fin D.graph.coupons} (hc : c' ≠ c) :
    S.system μ₀ s c' = τ c' := by
  unfold system
  split_ifs with hμ
  · exact Function.update_of_ne hc _ _
  · rfl

theorem system_column (μ₀ s : ℝ) (c' : Fin D.graph.coupons) :
    (S.system μ₀ s c').column = (τ c').column := by
  unfold system
  split_ifs with hμ
  · exact update_column τ (T := Tail.rule _ _ _ _ _ _ _ _ _ _ _) rfl c'
  · rfl

theorem system_halfWidth (μ₀ s : ℝ) (c' : Fin D.graph.coupons) :
    (S.system μ₀ s c').halfWidth = (τ c').halfWidth := by
  unfold system
  split_ifs with hμ
  · exact update_halfWidth τ (T := Tail.rule _ _ _ _ _ _ _ _ _ _ _) rfl c'
  · rfl

theorem system_depth (μ₀ s : ℝ) (c' : Fin D.graph.coupons) :
    (S.system μ₀ s c').depth = (τ c').depth := by
  unfold system
  split_ifs with hμ
  · exact update_depth τ (T := Tail.rule _ _ _ _ _ _ _ _ _ _ _) rfl c'
  · rfl

theorem system_shift (μ₀ s : ℝ) (c' : Fin D.graph.coupons) :
    (S.system μ₀ s c').shift = (τ c').shift := by
  unfold system
  split_ifs with hμ
  · rcases eq_or_ne c' c with rfl | hne
    · simp only [ruleFamily, Function.update_self, Tail.rule_shift]
    · simp only [ruleFamily, Function.update_of_ne hne]
  · rfl

/-- The chart of the moving tail of the system of a sweep. -/
theorem system_chart {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ S.bound) (s : ℝ) :
    (S.system μ₀ s c).chart =
      (τ c).ruleChart S.K S.w (fun z => S.A (s, z)) fun z => S.rows μ₀ (s, z) := by
  rw [S.system_eq h0 h1]
  simp only [ruleFamily, Function.update_self, Tail.rule_chart]

/-- The systems of a sweep with one squeeze factor are a smooth family of systems of tails. -/
theorem isSmoothOn_system (μ₀ : ℝ) (U : Set ℝ) : IsSmoothOn (S.system μ₀) U := by
  by_cases hμ : 0 < μ₀ ∧ μ₀ ≤ S.bound
  · have e : S.system μ₀ = ruleFamily S.isRuled S.contDiff (S.contDiff_rows μ₀) S.z₁_lt
        (S.htop μ₀) S.a_pos (S.hfoot μ₀) (S.hrow hμ.1 (hμ.2.trans S.bound_le))
        (S.hsq hμ.1 hμ.2) := funext fun s => S.system_eq hμ.1 hμ.2 s
    rw [e]
    exact (isSmoothOn_ruleFamily _ _ _ _ _ _ _ _ _).mono (subset_univ _)
  · have e : S.system μ₀ = fun _ => τ := funext fun s => dif_neg hμ
    rw [e]
    exact isSmoothOn_const τ U

/-! ### Times without events -/

/-- **The cuts along the systems of a sweep between two times are isotopic if all the systems
of an open interval of times that contains them are separated.** -/
theorem cutsIsotopic_system {μ₀ a b : ℝ} (hsep : ∀ s ∈ Ioo a b, (S.system μ₀ s).IsSeparated)
    (hA : A.IsCentred) (hB : B.IsCentred) {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) :
    CutsIsotopic (S.system μ₀ s) (S.system μ₀ s') ((S.system μ₀ s).bottom (hsep s hs))
      ((S.system μ₀ s').bottom (hsep s' hs')) :=
  (S.isSmoothOn_system μ₀ (Ioo a b)).cutsIsotopic_of_isSeparated hsep hA hB hs hs'

/-! ### Events -/

/-- The position of the point of the parameter `p.2` of a curve of space relative to the core
of the sweep of the time `p.1`, at the height of the point. -/
def gap (ρ : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((ρ p.2).1, (ρ p.2).2.1) - S.A (p.1, (ρ p.2).2.2)

theorem contDiff_gap {ρ : ℝ → ℝ × ℝ × ℝ} (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (S.gap ρ) := by
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ p.2 := hρ.comp contDiff_snd
  exact ((contDiff_fst.comp h2).prodMk (contDiff_fst.comp (contDiff_snd.comp h2))).sub
    (S.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.comp (contDiff_snd.comp h2))))

variable {ι : Type*} (ρ : ι → ℝ → ℝ × ℝ × ℝ) (e : ι → ℝ)

/-- An event of a sweep with respect to a family of curves of space `ρ i`, run over the
parameters from `0` to `e i`: a time `p.1` and a parameter `p.2` at which the core of the
sweep passes through the point of the curve `ρ i`, at a height at which the cores move. -/
def IsEvent (i : ι) (p : ℝ × ℝ) : Prop :=
  p.2 ∈ Icc 0 (e i) ∧ (ρ i p.2).2.2 ∈ Icc S.b S.z₀ ∧ S.gap (ρ i) p = 0

/-- A sweep is generic with respect to a family of curves of space: it has finitely many
events, at pairwise different times strictly between `0` and `1`, none at an end of a curve
and none at an end of the interval of the heights at which the cores move, and at every event
the relative position of the curve and the core has an invertible derivative in the time and
the parameter. -/
structure IsGeneric : Prop where
  finite : {x : ι × ℝ × ℝ | S.IsEvent ρ e x.1 x.2}.Finite
  det_ne_zero : ∀ i p, S.IsEvent ρ e i p → (fderiv ℝ (S.gap (ρ i)) p).det ≠ 0
  time_injective : ∀ i p j q, S.IsEvent ρ e i p → S.IsEvent ρ e j q → p.1 = q.1 →
    i = j ∧ p = q
  time_mem : ∀ i p, S.IsEvent ρ e i p → p.1 ∈ Ioo (0 : ℝ) 1
  parameter_mem : ∀ i p, S.IsEvent ρ e i p → p.2 ∈ Ioo 0 (e i)
  height_mem : ∀ i p, S.IsEvent ρ e i p → (ρ i p.2).2.2 ∈ Ioo S.b S.z₀

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
