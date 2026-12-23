/-
Forms on the square torus.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Variation
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Elliptic.Fibres
import Canon.Lemmas.TopologicalRecursion.SquareTorusCurve

/-!
# Forms on the square torus

In the charts of `ℂ / (ℤ + iℤ)` the coefficients of forms are periodic functions.  The form
`℘(z - w) dz dw` in two points is symmetric and has a double pole without residue on the diagonal.

## Main definitions

* `EynardOrantin.Torus.bergman`: this form.
* `EynardOrantin.Torus.halfPeriods`: the three points of order two.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold

namespace EynardOrantin.Torus

open TopologicalRecursion.SquareTorusCurve Manifold.SquareTorus Manifold

/-- The square torus is a Riemann surface. -/
theorem riemannSurface : RiemannSurface SquareTorus where

attribute [local instance] riemannSurface

/-- A chart of the torus, composed with the projection, is a translation. -/
theorem deriv_chartAt_proj (z : ℂ) : deriv (chartAt ℂ (proj z) ∘ proj) z = 1 := by
  set q := proj z
  obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (z := z) (proj_chartAt_self q).symm
  have htarget : chartAt ℂ q q ∈ (isLocalHomeomorph_proj.localInverseAt (lift q)).target := by
    have := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    simpa [chartAt_eq] using this
  have key := isLocalHomeomorph_proj.localInverseAt_comp_eventuallyEq (x := z)
    (φ := fun w => w + ((a : ℂ) + b * Complex.I)) (continuous_id.add continuous_const).continuousAt
    he.symm (Eventually.of_forall fun w => proj_add_int w a b) htarget
  refine (((hasDerivAt_id z).add_const ((a : ℂ) + b * Complex.I)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [key] with t ht
  simpa [chartAt_eq] using ht

/-- The coefficient of a form on the torus, in any chart, is a periodic function. -/
theorem chartCoeff_torus (η : SquareTorus → ℂ) (q : SquareTorus) :
    chartCoeff η q = fun z => η (proj z) := by
  funext z
  have h1 : (extChartAt 𝓘(ℂ) q).symm = proj := by
    funext w
    simp [chartAt_symm]
  have h2 : (extChartAt 𝓘(ℂ) (proj z) : SquareTorus → ℂ) = chartAt ℂ (proj z) := by
    funext w
    simp
  rw [chartCoeff, h1, h2, deriv_chartAt_proj, mul_one]

/-- The form `℘(z - w) dz dw`, a Bergman kernel up to a constant.  Its integral over a horizontal
loop is `-π` and not `0`: the kernel normalised on such a loop is `℘(z - w) + π`, by
`FurtherTheory.SquareTorus.isNormalised_iff` and `FurtherNotions.SquareTorus.constantC_eq`. -/
def bergman (p q : SquareTorus) : ℂ := periods.weierstrassP (lift p - lift q)

/-- In every chart the kernel is `℘` of a difference. -/
theorem chartCoeff_bergman (p q : SquareTorus) :
    chartCoeff (bergman p) q = fun z => periods.weierstrassP (lift p - z) := by
  rw [chartCoeff_torus]
  funext z
  have h := periodic_of_proj_eq (f := fun w => periods.weierstrassP (lift p - w))
    (fun w l => by rw [sub_add_eq_sub_sub, periods.weierstrassP_sub_coe]) (proj_lift (proj z))
  exact h.symm

/-- The representative of a point in its chart. -/
def point (q : SquareTorus) : ℂ := extChartAt 𝓘(ℂ) q q

/-- It lies over the point. -/
theorem proj_point (q : SquareTorus) : proj (point q) = q := by
  have h : point q = chartAt ℂ q q := by simp [point]
  rw [h, proj_chartAt_self]

/-- The periods are the points over `0`. -/
theorem mem_lattice_iff {z : ℂ} : z ∈ periods.lattice ↔ proj z = 0 := by
  have h0 : proj 0 = 0 := Prod.ext (by simp [proj]; rfl) (by simp [proj]; rfl)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 h
    have := proj_add_int 0 a b
    rw [h0, zero_add] at this
    simpa [periods] using this
  · obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (z := 0) (w := z) (h0.trans h.symm)
    rw [he, zero_add]
    exact int_add_int_mem_lattice a b

open Classical in
/-- The three half-periods. -/
def halfPeriods : Finset SquareTorus :=
  {proj (1 / 2), proj (Complex.I / 2), proj ((1 + Complex.I) / 2)}

/-- They are the points of order two. -/
theorem mem_halfPeriods {z : ℂ} :
    proj z ∈ halfPeriods ↔ z ∉ periods.lattice ∧ z + z ∈ periods.lattice := by
  have hl : ∀ w : ℂ, w ∈ periods.lattice ↔ ∃ a b : ℤ, (a : ℂ) + b * Complex.I = w := fun w => by
    rw [PeriodPair.mem_lattice]
    simp [periods]
  have hp : ∀ w : ℂ, proj z = proj w ↔ z - w ∈ periods.lattice := fun w => by
    have h := proj_add (z - w) w
    rw [sub_add_cancel] at h
    rw [mem_lattice_iff, h, add_eq_right]
  have hI : ∀ a b : ℤ, ((a : ℂ) + b * Complex.I).re = a ∧ ((a : ℂ) + b * Complex.I).im = b :=
    fun a b => by simp
  have hodd : ∀ a b : ℤ, (a : ℝ) ≠ b + 1 / 2 := fun a b h => by
    have h1 : ((2 * a : ℤ) : ℝ) = ((2 * b + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h1
    omega
  simp only [halfPeriods, Finset.mem_insert, Finset.mem_singleton, hp, hl]
  constructor
  · rintro (⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩)
    · refine ⟨fun ⟨a', b', h'⟩ => hodd a' a ?_, 2 * a + 1, 2 * b, ?_⟩
      · have := congrArg Complex.re (h'.trans (eq_add_of_sub_eq h.symm))
        simpa using this
      · push_cast
        linear_combination 2 * h
    · refine ⟨fun ⟨a', b', h'⟩ => hodd b' b ?_, 2 * a, 2 * b + 1, ?_⟩
      · have := congrArg Complex.im (h'.trans (eq_add_of_sub_eq h.symm))
        simpa using this
      · push_cast
        linear_combination 2 * h
    · refine ⟨fun ⟨a', b', h'⟩ => hodd a' a ?_, 2 * a + 1, 2 * b + 1, ?_⟩
      · have := congrArg Complex.re (h'.trans (eq_add_of_sub_eq h.symm))
        simpa using this
      · push_cast
        linear_combination 2 * h
  · rintro ⟨h0, a, b, h⟩
    obtain ⟨a', ha | ha⟩ := Int.even_or_odd' a <;> obtain ⟨b', hb | hb⟩ := Int.even_or_odd' b <;>
      subst ha hb <;> push_cast at h
    · exact absurd ⟨a', b', by linear_combination h / 2⟩ h0
    · exact Or.inr (Or.inl ⟨a', b', by linear_combination h / 2⟩)
    · exact Or.inl ⟨a', b', by linear_combination h / 2⟩
    · exact Or.inr (Or.inr ⟨a', b', by linear_combination h / 2⟩)

/-- The kernel is symmetric. -/
theorem bergman_symm (p q : SquareTorus) : bergman p q = bergman q p := by
  rw [bergman, bergman, ← periods.weierstrassP_neg, neg_sub]

/-- It has no pole off the diagonal. -/
theorem analyticAt_bergman {p q : SquareTorus} (hpq : p ≠ q) :
    AnalyticAt ℂ (chartCoeff (bergman q) p) (point p) := by
  rw [chartCoeff_bergman]
  have h : lift q - point p ∉ periods.lattice := fun h => hpq (by
    rw [mem_lattice_iff] at h
    have h' := proj_add (lift q - point p) (point p)
    rw [sub_add_cancel, h, zero_add, proj_lift, proj_point] at h'
    exact h'.symm)
  exact (periods.analyticOnNhd_weierstrassP _ h).comp (analyticAt_const.sub analyticAt_id)

/-- On the diagonal it has a double pole without residue. -/
theorem bergman_diagonal (q : SquareTorus) : ∃ h : ℂ → ℂ, AnalyticAt ℂ h (point q) ∧
    ∀ z, chartCoeff (bergman q) q z = 1 / (z - point q) ^ 2 + h z := by
  rw [chartCoeff_bergman]
  have h : ∀ z, periods.weierstrassP (lift q - z) = periods.weierstrassP (z - point q) := fun z => by
    have h1 : lift q - point q ∈ periods.lattice := by
      rw [mem_lattice_iff]
      have h' := proj_add (lift q - point q) (point q)
      rw [sub_add_cancel, proj_lift, proj_point] at h'
      exact add_eq_right.1 h'.symm
    rw [← periods.weierstrassP_neg, ← periods.weierstrassP_add_coe _ ⟨_, h1⟩]
    congr 1
    show -(lift q - z) + (lift q - point q) = _
    ring
  refine ⟨fun z => periods.weierstrassPExcept 0 (z - point q), ?_, fun z => ?_⟩
  · have h0 : AnalyticAt ℂ (periods.weierstrassPExcept 0) (point q - point q) := by
      rw [sub_self]
      exact periods.analyticAt_weierstrassPExcept 0
    exact AnalyticAt.comp (f := fun z => z - point q) h0 (analyticAt_id.sub analyticAt_const)
  · have h2 := periods.weierstrassPExcept_add 0 (z - point q)
    simp only [Submodule.coe_zero, sub_zero] at h2
    show periods.weierstrassP (lift q - z) = _
    rw [h, ← h2]
    simp [add_comm]

end EynardOrantin.Torus
