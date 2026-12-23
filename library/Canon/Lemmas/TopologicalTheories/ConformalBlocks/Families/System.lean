/-
Corrected polar monomials along a smooth family of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.PolarParts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Solution

/-!
# Corrected polar monomials

Along a smooth family of pointed curves the cut-off polar monomials, with the units `1` and `i`
as coefficients and less their normalised solutions `u` of the Beltrami equations, are functions
whose defect `∂̄ - μ ∂` on each curve is only `k̄ - μ k` for holomorphic forms `k` depending
smoothly on the parameter.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.PolarSystem`: such functions and forms.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.nonempty_polarSystem`: their existence.
-/

noncomputable section

open Set Filter Metric BordismB StableMappingClass.Moduli RiemannSurface
open scoped Topology Manifold ContDiff ComplexConjugate

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The unit of a real index. -/
def polarUnit (b : Bool) : ℂ :=
  cond b Complex.I 1

/-- Functions `fn ((i, k), b)`, near the parameter `p₀`, with the pole `polarUnit b * s ^ -(k + 1)`
at the point `i` and no other, holomorphic up to the class of the form `form ((i, k), b)`. -/
structure PolarSystem (c : P → PointedCurve S m) (p₀ : P) where
  /-- The parameters. -/
  base : Set P
  /-- The radius of the discs at the points. -/
  radius : ℝ
  /-- The functions. -/
  fn : (PointIndex S m × ℕ) × Bool → P → S.surface.carrier → ℂ
  /-- The forms. -/
  form : (PointIndex S m × ℕ) × Bool → P →
    holomorphicOneForms (c p₀).complexStructure.Curve
  /-- The parameters form an open set. -/
  isOpen_base : IsOpen base
  /-- The central parameter is one of them. -/
  mem_base : p₀ ∈ base
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The discs avoid the points. -/
  coordInv_mem : ∀ i, ∀ p ∈ base, ∀ s ∈ ball (0 : ℂ) radius,
    s ∈ ((c p).insertion.coord i).target ∧ (s ≠ 0 → (c p).coordInv i s ∉ range (c p).point)
  /-- The inverse coordinates are smooth. -/
  contMDiffOn_coordInv : ∀ i, ContMDiffOn 𝓘(ℝ, P × ℂ) (𝓡 2) ∞
    (fun b : P × ℂ => (c b.1).coordInv i b.2) (base ×ˢ ball 0 radius)
  /-- Smoothness and defect off the points. -/
  fn_off : ∀ j (e : atlas ℂ (c p₀).complexStructure.Curve) (p : P) (z : ℂ), p ∈ base →
    z ∈ e.1.target → (e.1.symm z : S.surface.carrier) ∉ range (c p).point →
    ContDiffAt ℝ ∞ (fun q : P × ℂ => fn j q.1 (e.1.symm q.2)) (p, z) ∧
      wirtingerBar (fun v => fn j p (e.1.symm v)) z -
          coefficientFamily (fun p => (c p).complexStructure) p₀ p e z *
            wirtinger (fun v => fn j p (e.1.symm v)) z =
        conj ((form j p).1 e z) -
          coefficientFamily (fun p => (c p).complexStructure) p₀ p e z * (form j p).1 e z
  /-- The forms are smooth in the parameter. -/
  contDiffOn_form : ∀ j (φ : holomorphicOneForms (c p₀).complexStructure.Curve →ₗ[ℝ] ℝ),
    ContDiffOn ℝ ∞ (fun p => φ (form j p)) base
  /-- The poles. -/
  expansion : ∀ j i, ∃ R : P × ℂ → ℂ, ContDiffOn ℝ ∞ R (base ×ˢ ball 0 radius) ∧
    ∀ p ∈ base, ∀ s ∈ ball (0 : ℂ) radius, s ≠ 0 →
      (j.1.1 = i → fn j p ((c p).coordInv i s) =
        polarUnit j.2 * (s ^ (j.1.2 + 1))⁻¹ + R (p, s)) ∧
      (j.1.1 ≠ i → fn j p ((c p).coordInv i s) = R (p, s))

variable [FiniteDimensional ℝ P] {c : P → PointedCurve S m}

/-- **The corrected polar monomials exist** near every parameter of a smooth family. -/
theorem nonempty_polarSystem (hc : IsSmoothFamily c) (p₀ : P) :
    Nonempty (PolarSystem c p₀) := by
  obtain ⟨U, r, Q, σ, hU, hp₀, hr, hinv, hdisc, hσ⟩ := exists_polarFamilies hc p₀
  set C := fun p => (c p).complexStructure
  have hC : HasCoordinateFamilies C := hc.1
  have hsolve := fun j : (PointIndex S m × ℕ) × Bool =>
    exists_normalised_solution hC p₀ hU (σ := fun p => polarUnit j.2 • σ j.1 p)
      (fun p => Submodule.smul_mem _ _ ((hσ j.1).1 p))
      (fun e => ((hσ j.1).2.1 e).const_smul (polarUnit j.2))
  choose w hw hws using hsolve
  refine ⟨{
    base := U
    radius := r
    fn := fun j p y => polarUnit j.2 * Q j.1 p y + -1 * (w j p).1.1 y
    form := fun j p => (w j p).2
    isOpen_base := hU
    mem_base := hp₀
    radius_pos := hr
    coordInv_mem := fun i p hp s hs =>
      ⟨(hdisc i p hp s hs).1, fun h => ((hdisc i p hp s hs).2 h).1⟩
    contMDiffOn_coordInv := hinv
    fn_off := fun j e p z hp hz hy => ?_
    contDiffOn_form := fun j φ => contDiffOn_linearMap_solution hC p₀ hU
      (fun p => Submodule.smul_mem _ _ ((hσ j.1).1 p))
      (fun e => ((hσ j.1).2.1 e).const_smul (polarUnit j.2)) (w j) (fun p _ => hw j p) φ
    expansion := fun j i => ?_ }⟩
  · obtain ⟨hQ, hQσ⟩ := ((hσ j.1).2.2 e p z hp hz).2 hy
    have hu : ContDiffAt ℝ ∞ (fun q : P × ℂ => (w j q.1).1.1 (e.1.symm q.2)) (p, z) :=
      (hws j e).contDiffAt ((hU.prod e.1.open_target).mem_nhds ⟨hp, hz⟩)
    have hu' : ContDiffAt ℝ ∞
        (fun q : P × ℂ => -1 * (w j q.1).1.1 (e.1.symm q.2)) (p, z) := contDiffAt_const.mul hu
    refine ⟨(contDiffAt_const.mul hQ).add hu', ?_⟩
    have hQd : DifferentiableAt ℝ (fun v => Q j.1 p (e.1.symm v)) z :=
      (Beltrami.contDiffAt_slice (T := fun p v => Q j.1 p (e.1.symm v)) hQ).differentiableAt
        (by simp)
    have hud : DifferentiableAt ℝ (fun v => (w j p).1.1 (e.1.symm v)) z :=
      IsSmoothFunction.differentiableAt (w j p).1.2 e hz
    obtain ⟨ha, hb⟩ := wirtinger_add (hQd.const_mul (polarUnit j.2)) (hud.const_mul (-1))
    rw [(wirtinger_const_mul _ hQd).1, (wirtinger_const_mul _ hud).1] at ha
    rw [(wirtinger_const_mul _ hQd).2, (wirtinger_const_mul _ hud).2] at hb
    rw [ha, hb]
    have h := congrFun (congrFun (hw j p) e) z
    simp only [Pi.smul_apply, smul_eq_mul, del, dbar, indicator_of_mem hz, Function.comp_def] at h
    rw [hQσ] at h
    linear_combination h
  · refine ⟨fun q => -1 * (w j q.1).1.1 ((c q.1).coordInv i q.2), fun q hq => ?_,
      fun p hp s hs hs0 => ⟨fun h => ?_, fun h => ?_⟩⟩
    · refine ContDiffAt.contDiffWithinAt (contDiffAt_const.mul ?_)
      let X := (C p₀).Curve
      let y : X := (c q.1).coordInv i q.2
      let e : atlas ℂ X := chartMem y
      have hy : (c q.1).coordInv i q.2 ∈ e.1.source := mem_chart_source ℂ y
      have hu : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
          (fun a : P × S.surface.carrier => (w j a.1).1.1 a.2) (q.1, (c q.1).coordInv i q.2) :=
        ((C p₀).contMDiffAt_prod_iff (G := fun p y => (w j p).1.1 y) e hy).2
          ((hws j e).contDiffAt ((hU.prod e.1.open_target).mem_nhds ⟨hq.1, e.1.map_source hy⟩))
      exact contMDiffAt_iff_contDiffAt.1 (hu.comp q
        (f := fun b : P × ℂ => (b.1, (c b.1).coordInv i b.2))
        (contDiff_fst.contMDiff.contMDiffAt.prodMk
          ((hinv i).contMDiffAt ((hU.prod isOpen_ball).mem_nhds hq))))
    · simp only [(((hdisc i p hp s hs).2 hs0).2 j.1).1 h]
    · simp only [(((hdisc i p hp s hs).2 hs0).2 j.1).2 h, mul_zero, zero_add]

end FarTopology.ConformalBlocks.PointedCurve

end
