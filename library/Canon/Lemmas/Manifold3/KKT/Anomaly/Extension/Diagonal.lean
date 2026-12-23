/-
The correcting potential in the polar coordinates at the diagonal.
-/
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Lemmas.Manifold.Propagator.ModelSpace
import Canon.Lemmas.Manifold3.KKT.Anomaly.Extension.Lift
import Canon.Lemmas.Manifold3.KKT.Anomaly.Extension.Potential

/-!
# The correcting potential at the diagonal

In polar coordinates `(u, z, s, v)` at the diagonal the secant is `s` times its lift, and a basic
one-form read at a direction does not see the factor `s`.  So the potential extends smoothly to
the depth `s = 0`; there its exterior derivative is, on the vectors tangent to the face, that of
the one-form read at the framed direction.

## Main definitions

* `Manifold3.KKT.diagonalPotential`: the extension.

## Main results

* `Manifold3.KKT.pullback_secantPotential_eq`: at positive depths it is the potential pulled back.
* `Manifold3.KKT.contDiffOn_extDeriv_diagonalPotential`: its exterior derivative is smooth.
* `Manifold3.KKT.extDeriv_diagonalPotential_apply`: the value at depth zero.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The parameters of the polar coordinates. -/
private abbrev P3 : Type := ℝ × EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H'' Z] {k : ℕ}

/-- The pull-back along a composite, at one point. -/
theorem pullback_comp_at {f : X → Y} {g : Y → Z} {x : X}
    (hg : MDifferentiableAt I' I'' g (f x)) (hf : MDifferentiableAt I I' f x)
    (θ : (z : Z) → TangentSpace I'' z [⋀^Fin k]→L[ℝ] ℝ) :
    pullback I I'' (g ∘ f) θ x = pullback I I' f (pullback I' I'' g θ) x := by
  ext v
  rw [pullback_apply, mfderiv_comp x hg hf]
  rfl

/-- The reading of a form on a normed space in its one chart is the form. -/
theorem formInChartB_modelSpace
    (θ : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ) (x₀ : E) :
    formInChartB 𝓘(ℝ, E) x₀ θ = (show E → E [⋀^Fin k]→L[ℝ] ℝ from θ) := by
  funext z
  ext v
  erw [formInChart_apply]
  simp only [tangentCoordChange_modelSpace_eq_id, extChartAt_modelSpace_symm_apply]
  rfl

end General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The first point of the polar coordinates in the chart at `x₀`, with parameter. -/
theorem contMDiffAt_polarFirst (x₀ : M) {q : P3} (h : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContMDiffAt 𝓘(ℝ, P3) (𝓡 3) ∞ (fun q : P3 => (extChartAt (𝓡 3) x₀).symm q.2.1) q := by
  refine ContMDiffAt.comp q ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds h)) (ContDiffAt.contMDiffAt ?_)
  fun_prop

/-- The second point of the polar coordinates in the chart at `x₀`, with parameter. -/
theorem contMDiffAt_polarSecond (x₀ : M) {q : P3}
    (h : q.2.1 + q.2.2.1 • q.2.2.2 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContMDiffAt 𝓘(ℝ, P3) (𝓡 3) ∞
      (fun q : P3 => (extChartAt (𝓡 3) x₀).symm (q.2.1 + q.2.2.1 • q.2.2.2)) q := by
  refine ContMDiffAt.comp q (f := fun q : P3 => q.2.1 + q.2.2.1 • q.2.2.2)
    ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds h)) (ContDiffAt.contMDiffAt ?_)
  fun_prop

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pull-back of a basic one-form does not see a positive factor of the direction. -/
theorem pullback_smul_direction
    {Θ : (q : ℝ × (M × E3)) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ}
    (hb : ∀ (u : ℝ) (x : M) (d : E3) (c : ℝ), 0 < c → ∀ (s t : ℝ) (a v : E3),
      Θ (u, x, c • d) ![(s, a, c • v + t • d)] = Θ (u, x, d) ![(s, a, v)])
    {f : P3 → M} {g : P3 → E3} {q : P3} (hf : MDifferentiableAt 𝓘(ℝ, P3) (𝓡 3) f q)
    (hg : DifferentiableAt ℝ g q) (hs : 0 < q.2.2.1) :
    pullback 𝓘(ℝ, P3) familyModel (fun q : P3 => (q.1, f q, q.2.2.1 • g q)) Θ q =
      pullback 𝓘(ℝ, P3) familyModel (fun q : P3 => (q.1, f q, g q)) Θ q := by
  have hu : MDifferentiableAt 𝓘(ℝ, P3) 𝓘(ℝ, ℝ) (fun q : P3 => q.1) q :=
    (by fun_prop : DifferentiableAt ℝ (fun q : P3 => q.1) q).mdifferentiableAt
  have hs' : DifferentiableAt ℝ (fun q : P3 => q.2.2.1) q := by fun_prop
  have hsg : DifferentiableAt ℝ (fun q : P3 => q.2.2.1 • g q) q := hs'.smul hg
  ext v
  obtain ⟨w, rfl⟩ : ∃ w : P3, v = ![w] := ⟨v 0, funext fun i => by fin_cases i; rfl⟩
  erw [pullback_oneForm_apply Θ, pullback_oneForm_apply Θ,
    mfderiv_triple hu hf hsg.mdifferentiableAt, mfderiv_triple hu hf hg.mdifferentiableAt,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_fun_smul hs' hg]
  exact hb q.1 (f q) (g q) q.2.2.1 hs _ _ _ _

variable (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
  (D : M × M → EuclideanSpace ℝ (Fin 3))
  (Θ : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ)
  (χ : M × M → ℝ)

/-- The two points of the polar coordinates in the chart at `x₀`. -/
def polarPair (x₀ : M)
    (q : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) : M × M :=
  ((extChartAt (𝓡 3) x₀).symm (polarMap q).1, (extChartAt (𝓡 3) x₀).symm (polarMap q).2)

/-- The potential in the polar coordinates at the diagonal, the factor `s` of the secant left
out. -/
def diagonalPotential (x₀ : M)
    (q : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) q
      [⋀^Fin 1]→L[ℝ] ℝ :=
  χ (polarPair x₀ q.2) • (1 / 2 : ℝ) •
    (pullback 𝓘(ℝ, P3) familyModel
        (fun q : P3 => (q.1, (extChartAt (𝓡 3) x₀).symm q.2.1, secantLift τ D x₀ q.2)) Θ q +
      pullback 𝓘(ℝ, P3) familyModel
        (fun q : P3 => (q.1, (extChartAt (𝓡 3) x₀).symm (q.2.1 + q.2.2.1 • q.2.2.2),
          secantLift τ D x₀ q.2)) Θ q)

/-- The polar coordinates of the pairs of points off `a` in the chart at `x₀`. -/
def polarOff (x₀ a : M) : Set (ℝ × EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) :=
  {q | (q.2.1 ∈ (extChartAt (𝓡 3) x₀).target ∧ (extChartAt (𝓡 3) x₀).symm q.2.1 ≠ a) ∧
    (q.2.1 + q.2.2.1 • q.2.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (extChartAt (𝓡 3) x₀).symm (q.2.1 + q.2.2.1 • q.2.2.2) ≠ a) ∧ q.2.2.2 ≠ 0}

variable {τ D Θ χ} {a : M} [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- These coordinates form an open set. -/
theorem isOpen_polarOff (x₀ a : M) : IsOpen (polarOff x₀ a) :=
  ((isOpen_chartOff x₀ a).preimage (by fun_prop : Continuous fun q : P3 => q.2.1)).inter
    (((isOpen_chartOff x₀ a).preimage
        (by fun_prop : Continuous fun q : P3 => q.2.1 + q.2.2.1 • q.2.2.2)).inter
      (isOpen_ne_fun (by fun_prop : Continuous fun q : P3 => q.2.2.2) continuous_const))

omit [T2Space M] in
/-- The pair of points is smooth. -/
theorem contMDiffAt_polarPair {x₀ : M} {q : P3} (hq : q ∈ polarOff x₀ a) :
    ContMDiffAt 𝓘(ℝ, P3) ((𝓡 3).prod (𝓡 3)) ∞ (fun q : P3 => polarPair x₀ q.2) q :=
  (contMDiffAt_polarFirst x₀ hq.1.1).prodMk (contMDiffAt_polarSecond x₀ hq.2.1.1)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- At positive depth the two points differ. -/
theorem polarPair_ne {x₀ : M} {q : P3} (hq : q ∈ polarOff x₀ a) (hs : q.2.2.1 ≠ 0) :
    (polarPair x₀ q.2).1 ≠ (polarPair x₀ q.2).2 := fun h => by
  have h' := (extChartAt (𝓡 3) x₀).symm.injOn hq.1.1 hq.2.1.1 h
  exact smul_ne_zero hs hq.2.2 (left_eq_add.1 h')

/-- **At positive depth the extension is the potential pulled back.** -/
theorem pullback_secantPotential_eq
    (hb : ∀ (u : ℝ) (x : M) (d : E3) (c : ℝ), 0 < c → ∀ (s t : ℝ) (a v : E3),
      Θ (u, x, c • d) ![(s, a, c • v + t • d)] = Θ (u, x, d) ![(s, a, v)])
    (hDs : ∀ p : M × M, p.1 ≠ a → p.2 ≠ a →
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ D p)
    (hD0 : ∀ x, D (x, x) = 0)
    (hDd : ∀ (x₀ : M), ∀ z ∈ (extChartAt (𝓡 3) x₀).target, (extChartAt (𝓡 3) x₀).symm z ≠ a →
      ∀ v, fderiv ℝ (fun w => D ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w))
        z v = framedDirection x₀ τ (z, v))
    {x₀ : M} {q : P3} (hq : q ∈ polarOff x₀ a) (hs : 0 < q.2.2.1) :
    pullback 𝓘(ℝ, P3) familyModel (fun q : P3 => (q.1, polarPair x₀ q.2))
        (secantPotential D Θ χ) q =
      diagonalPotential τ D Θ χ x₀ q := by
  have hD : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) D (polarPair x₀ q.2) :=
    (hDs _ hq.1.2 hq.2.1.2).mdifferentiableAt (by simp)
  have hQ : MDifferentiableAt 𝓘(ℝ, P3) familyModel (fun q : P3 => (q.1, polarPair x₀ q.2)) q :=
    (by fun_prop : DifferentiableAt ℝ (fun q : P3 => q.1) q).mdifferentiableAt.prodMk
      ((contMDiffAt_polarPair hq).mdifferentiableAt (by simp))
  have hsel : MDifferentiableAt familyModel (𝓡 3) (fun p : ℝ × (M × M) => D p.2)
      (q.1, polarPair x₀ q.2) :=
    MDifferentiableAt.comp (g := D) (q.1, polarPair x₀ q.2) hD mdifferentiableAt_snd
  have h1 : MDifferentiableAt familyModel familyModel
      (fun p : ℝ × (M × M) => (p.1, p.2.1, D p.2)) (q.1, polarPair x₀ q.2) :=
    mdifferentiableAt_fst.prodMk
      ((mdifferentiableAt_fst.comp _ mdifferentiableAt_snd).prodMk hsel)
  have h2 : MDifferentiableAt familyModel familyModel
      (fun p : ℝ × (M × M) => (p.1, p.2.2, D p.2)) (q.1, polarPair x₀ q.2) :=
    mdifferentiableAt_fst.prodMk
      ((mdifferentiableAt_snd.comp _ mdifferentiableAt_snd).prodMk hsel)
  have hG : DifferentiableAt ℝ (fun q : P3 => secantLift τ D x₀ q.2) q :=
    ((contDiffAt_secantLift hDs hD0 hDd x₀ hq.1.1 hq.1.2 hq.2.1.1 hq.2.1.2).differentiableAt
      (by simp)).comp q differentiableAt_snd
  have e1 : (fun p : ℝ × (M × M) => (p.1, p.2.1, D p.2)) ∘
      (fun q : P3 => (q.1, polarPair x₀ q.2)) =
      fun q : P3 => (q.1, (extChartAt (𝓡 3) x₀).symm q.2.1,
        q.2.2.1 • secantLift τ D x₀ q.2) :=
    funext fun q => by simp [polarPair, polarMap, smul_secantLift hD0 x₀ q.2]
  have e2 : (fun p : ℝ × (M × M) => (p.1, p.2.2, D p.2)) ∘
      (fun q : P3 => (q.1, polarPair x₀ q.2)) =
      fun q : P3 => (q.1, (extChartAt (𝓡 3) x₀).symm (q.2.1 + q.2.2.1 • q.2.2.2),
        q.2.2.1 • secantLift τ D x₀ q.2) :=
    funext fun q => by simp [polarPair, polarMap, smul_secantLift hD0 x₀ q.2]
  have p1 := pullback_comp_at (g := fun p : ℝ × (M × M) => (p.1, p.2.1, D p.2))
    (f := fun q : P3 => (q.1, polarPair x₀ q.2)) h1 hQ Θ
  have p2 := pullback_comp_at (g := fun p : ℝ × (M × M) => (p.1, p.2.2, D p.2))
    (f := fun q : P3 => (q.1, polarPair x₀ q.2)) h2 hQ Θ
  rw [e1, pullback_smul_direction hb
    ((contMDiffAt_polarFirst x₀ hq.1.1).mdifferentiableAt (by simp)) hG hs] at p1
  rw [e2, pullback_smul_direction hb
    ((contMDiffAt_polarSecond x₀ hq.2.1.1).mdifferentiableAt (by simp)) hG hs] at p2
  rw [diagonalPotential, p1, p2]
  ext v
  rfl

/-- The extension is smooth. -/
theorem isSmoothFormOn_diagonalPotential
    (hΘ : IsSmoothFormOn familyModel {q | q.2.2 ≠ 0} Θ)
    (hDs : ∀ p : M × M, p.1 ≠ a → p.2 ≠ a →
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ D p)
    (hD0 : ∀ x, D (x, x) = 0)
    (hDd : ∀ (x₀ : M), ∀ z ∈ (extChartAt (𝓡 3) x₀).target, (extChartAt (𝓡 3) x₀).symm z ≠ a →
      ∀ v, fderiv ℝ (fun w => D ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w))
        z v = framedDirection x₀ τ (z, v))
    (hχs : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ : tsupport χ ⊆ {p | p.1 = p.2 ∨ D p ≠ 0}) (x₀ : M) :
    IsSmoothFormOn 𝓘(ℝ, P3) (polarOff x₀ a) (diagonalPotential τ D Θ χ x₀) := by
  have hO := isOpen_polarOff x₀ a
  have hG : ContinuousOn (fun q : P3 => secantLift τ D x₀ q.2) (polarOff x₀ a) := fun q hq =>
    ((contDiffAt_secantLift hDs hD0 hDd x₀ hq.1.1 hq.1.2 hq.2.1.1 hq.2.1.2).continuousAt.comp
      continuousAt_snd).continuousWithinAt
  set V : Set P3 := polarOff x₀ a ∩ (fun q : P3 => secantLift τ D x₀ q.2) ⁻¹' {0}ᶜ with hV
  have hVo : IsOpen V := hG.isOpen_inter_preimage hO isOpen_compl_singleton
  have hu : ∀ q : P3, ContMDiffAt 𝓘(ℝ, P3) 𝓘(ℝ, ℝ) ∞ (fun q : P3 => q.1) q := fun q =>
    contDiffAt_fst.contMDiffAt
  have hg : ∀ q ∈ V, ContMDiffAt 𝓘(ℝ, P3) (𝓡 3) ∞ (fun q : P3 => secantLift τ D x₀ q.2) q :=
    fun q hq => ((contDiffAt_secantLift hDs hD0 hDd x₀ hq.1.1.1 hq.1.1.2 hq.1.2.1.1
      hq.1.2.1.2).comp q contDiffAt_snd).contMDiffAt
  have hs1 := hΘ.pullback (f := fun q : P3 =>
      (q.1, (extChartAt (𝓡 3) x₀).symm q.2.1, secantLift τ D x₀ q.2)) hVo
    (fun q hq => (hu q).prodMk ((contMDiffAt_polarFirst x₀ hq.1.1.1).prodMk (hg q hq)))
    (fun q hq => hq.2)
  have hs2 := hΘ.pullback (f := fun q : P3 =>
      (q.1, (extChartAt (𝓡 3) x₀).symm (q.2.1 + q.2.2.1 • q.2.2.2), secantLift τ D x₀ q.2)) hVo
    (fun q hq => (hu q).prodMk ((contMDiffAt_polarSecond x₀ hq.1.2.1.1).prodMk (hg q hq)))
    (fun q hq => hq.2)
  have hav := (hs1.add hs2).smul (1 / 2)
  intro q hq
  have hχc : ContinuousAt (fun q : P3 => polarPair x₀ q.2) q :=
    (contMDiffAt_polarPair hq).continuousAt
  by_cases hG0 : secantLift τ D x₀ q.2 = 0
  · -- the cut-off vanishes near `q`
    have hout : polarPair x₀ q.2 ∉ tsupport χ := fun h => by
      have hsne : q.2.2.1 ≠ 0 := fun h0 => by
        have hz : framedDirection x₀ τ (q.2.1, q.2.2.2) = 0 := by
          rwa [secantLift, if_pos h0] at hG0
        exact hq.2.2 (eq_zero_of_framedDirection_eq_zero hq.1.1 hz)
      refine (hχ h).resolve_left (polarPair_ne hq hsne) ?_
      have := smul_secantLift (τ := τ) hD0 x₀ q.2
      rw [hG0, smul_zero] at this
      exact this.symm
    obtain ⟨U, hUz, hU, hqU⟩ := eventually_nhds_iff.1
      (hχc.preimage_mem_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds hout))
    refine (isSmoothFormOn_zero (U := U)).congr hU (fun x hx => ?_) q hqU
    show diagonalPotential τ D Θ χ x₀ x = 0
    rw [diagonalPotential, image_eq_zero_of_notMem_tsupport (hUz x hx), zero_smul]
  · have hqV : q ∈ V := ⟨hq, hG0⟩
    have hm : ContMDiffAt 𝓘(ℝ, P3) 𝓘(ℝ, ℝ) ∞ (fun q : P3 => χ (polarPair x₀ q.2)) q :=
      (hχs _).comp q (contMDiffAt_polarPair hq)
    have h1 := hav q hqV
    erw [formInChartB_modelSpace] at h1 ⊢
    have h2 : ContDiffWithinAt ℝ ∞ (fun q : P3 => χ (polarPair x₀ q.2)) (range 𝓘(ℝ, P3))
        (extChartAt 𝓘(ℝ, P3) q q) := by
      simpa [chartAt_self_eq] using (contMDiffAt_iff_contDiffAt.1 hm).contDiffWithinAt
    exact h2.smul h1

/-- The exterior derivative of the extension is smooth. -/
theorem contDiffOn_extDeriv_diagonalPotential
    (hΘ : IsSmoothFormOn familyModel {q | q.2.2 ≠ 0} Θ)
    (hDs : ∀ p : M × M, p.1 ≠ a → p.2 ≠ a →
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ D p)
    (hD0 : ∀ x, D (x, x) = 0)
    (hDd : ∀ (x₀ : M), ∀ z ∈ (extChartAt (𝓡 3) x₀).target, (extChartAt (𝓡 3) x₀).symm z ≠ a →
      ∀ v, fderiv ℝ (fun w => D ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w))
        z v = framedDirection x₀ τ (z, v))
    (hχs : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ : tsupport χ ⊆ {p | p.1 = p.2 ∨ D p ≠ 0}) (x₀ : M) :
    ContDiffOn ℝ ∞ (show P3 → P3 [⋀^Fin 2]→L[ℝ] ℝ from
      Manifold.extDeriv 𝓘(ℝ, P3) (diagonalPotential τ D Θ χ x₀)) (polarOff x₀ a) :=
  contDiffOn_of_isSmoothFormOn
    ((isSmoothFormOn_diagonalPotential hΘ hDs hD0 hDd hχs hχ x₀).extDeriv (isOpen_polarOff x₀ a))

/-- The projection of the polar coordinates to the depth zero. -/
def depthZero :
    ℝ × EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ (E3 × ℝ × E3)).prod
    (((ContinuousLinearMap.fst ℝ E3 (ℝ × E3)).comp
        (ContinuousLinearMap.snd ℝ ℝ (E3 × ℝ × E3))).prod
      ((0 : P3 →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ E3).comp ((ContinuousLinearMap.snd ℝ E3 (ℝ × E3)).comp
          (ContinuousLinearMap.snd ℝ ℝ (E3 × ℝ × E3))))))

omit [IsManifold (𝓡 3) ∞ M] in
/-- Its value. -/
theorem depthZero_apply (u s : ℝ) (z v : E3) : depthZero (u, z, s, v) = (u, z, 0, v) := rfl

/-- **The value at depth zero.**  Where the cut-off is one near the diagonal, or the one-form
vanishes, the exterior derivative of the extension is on the face that of `Θ` read at the framed
direction. -/
theorem extDeriv_diagonalPotential_apply
    (hΘ : IsSmoothFormOn familyModel {q | q.2.2 ≠ 0} Θ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) {a}ᶜ)
    (hDs : ∀ p : M × M, p.1 ≠ a → p.2 ≠ a →
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ D p)
    (hD0 : ∀ x, D (x, x) = 0)
    (hDd : ∀ (x₀ : M), ∀ z ∈ (extChartAt (𝓡 3) x₀).target, (extChartAt (𝓡 3) x₀).symm z ≠ a →
      ∀ v, fderiv ℝ (fun w => D ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w))
        z v = framedDirection x₀ τ (z, v))
    (hχs : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ : tsupport χ ⊆ {p | p.1 = p.2 ∨ D p ≠ 0}) {x₀ : M} {q : P3}
    (hq : q ∈ polarOff x₀ a) (hs : q.2.2.1 = 0)
    (hflat : ∀ᶠ x : M in 𝓝 ((extChartAt (𝓡 3) x₀).symm q.2.1),
      χ (x, x) = 1 ∨ ∀ u d, Θ (u, x, d) = 0)
    (w₁ w₂ : P3) (h₁ : w₁.2.2.1 = 0) (h₂ : w₂.2.2.1 = 0) :
    Manifold.extDeriv 𝓘(ℝ, P3) (diagonalPotential τ D Θ χ x₀) q ![w₁, w₂] =
      pullback 𝓘(ℝ, P3) familyModel (framedPoint τ x₀) (Manifold.extDeriv familyModel Θ) q
        ![w₁, w₂] := by
  have hπq : depthZero q = q := by
    obtain ⟨u, z, s, v⟩ := q
    subst hs
    rfl
  have hπ : ∀ x : P3, ContMDiffAt 𝓘(ℝ, P3) 𝓘(ℝ, P3) ∞ depthZero x := fun x =>
    depthZero.contDiff.contDiffAt.contMDiffAt
  have hfp : ∀ x : P3, x.2.1 ∈ (extChartAt (𝓡 3) x₀).target →
      (extChartAt (𝓡 3) x₀).symm x.2.1 ≠ a →
      ContMDiffAt 𝓘(ℝ, P3) familyModel ∞ (framedPoint τ x₀) x := by
    intro x hx hxa
    refine (contDiffAt_fst.contMDiffAt).prodMk ((contMDiffAt_polarFirst x₀ hx).prodMk ?_)
    exact (ContDiffAt.comp (f := fun x : P3 => (x.2.1, x.2.2.2)) x
      (contDiffAt_framedDirection isOpen_compl_singleton hτ x₀ hx hxa)
      (by fun_prop)).contMDiffAt
  set S : Set P3 := {x | depthZero x ∈ polarOff x₀ a} with hSdef
  have hSo : IsOpen S := (isOpen_polarOff x₀ a).preimage depthZero.continuous
  have hqS : q ∈ S := by rw [hSdef, Set.mem_ofPred_eq, hπq]; exact hq
  have hα := isSmoothFormOn_diagonalPotential hΘ hDs hD0 hDd hχs hχ x₀
  -- near `q` the extension pulled back to depth zero is the form read at the framed direction
  have heq : ∀ᶠ x in 𝓝 q, pullback 𝓘(ℝ, P3) 𝓘(ℝ, P3) depthZero (diagonalPotential τ D Θ χ x₀) x =
      pullback 𝓘(ℝ, P3) familyModel (framedPoint τ x₀) Θ x := by
    have hc : ContinuousAt (fun x : P3 => (extChartAt (𝓡 3) x₀).symm x.2.1) q :=
      (contMDiffAt_polarFirst x₀ hq.1.1).continuousAt
    filter_upwards [hSo.mem_nhds hqS, hc.preimage_mem_nhds hflat] with x hx hfl
    obtain ⟨u, z, s, v⟩ := x
    have hx' : ((u, z, 0, v) : P3) ∈ polarOff x₀ a := hx
    have hR : ContMDiffAt 𝓘(ℝ, P3) familyModel ∞
        (fun q : P3 => (q.1, (extChartAt (𝓡 3) x₀).symm q.2.1, secantLift τ D x₀ q.2))
        (u, z, 0, v) :=
      (contDiffAt_fst.contMDiffAt).prodMk ((contMDiffAt_polarFirst x₀ hx'.1.1).prodMk
        (((contDiffAt_secantLift hDs hD0 hDd x₀ hx'.1.1 hx'.1.2 hx'.2.1.1 hx'.2.1.2).comp _
          contDiffAt_snd).contMDiffAt))
    have hR' : ContMDiffAt 𝓘(ℝ, P3) familyModel ∞
        (fun q : P3 => (q.1, (extChartAt (𝓡 3) x₀).symm (q.2.1 + q.2.2.1 • q.2.2.2),
          secantLift τ D x₀ q.2)) (u, z, 0, v) :=
      (contDiffAt_fst.contMDiffAt).prodMk ((contMDiffAt_polarSecond x₀ hx'.2.1.1).prodMk
        (((contDiffAt_secantLift hDs hD0 hDd x₀ hx'.1.1 hx'.1.2 hx'.2.1.1 hx'.2.1.2).comp _
          contDiffAt_snd).contMDiffAt))
    have c1 : (fun q : P3 => (q.1, (extChartAt (𝓡 3) x₀).symm q.2.1, secantLift τ D x₀ q.2)) ∘
        depthZero = framedPoint τ x₀ := funext fun ⟨u', z', s', v'⟩ => by
      simp [depthZero_apply, secantLift_zero, framedPoint]
    have c2 : (fun q : P3 => (q.1, (extChartAt (𝓡 3) x₀).symm (q.2.1 + q.2.2.1 • q.2.2.2),
        secantLift τ D x₀ q.2)) ∘ depthZero = framedPoint τ x₀ :=
      funext fun ⟨u', z', s', v'⟩ => by
        simp [depthZero_apply, secantLift_zero, framedPoint]
    have p1 := pullback_comp_at (f := depthZero) (x := (u, z, s, v))
      (hR.mdifferentiableAt (by simp)) ((hπ _).mdifferentiableAt (by simp)) Θ
    have p2 := pullback_comp_at (f := depthZero) (x := (u, z, s, v))
      (hR'.mdifferentiableAt (by simp)) ((hπ _).mdifferentiableAt (by simp)) Θ
    rw [c1] at p1
    rw [c2] at p2
    have hpair : polarPair x₀ ((z, 0, v) : E3 × ℝ × E3) =
        ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm z) := by
      simp [polarPair, polarMap]
    set A := pullback 𝓘(ℝ, P3) familyModel (framedPoint τ x₀) Θ (u, z, s, v) with hA
    have hsum : pullback 𝓘(ℝ, P3) 𝓘(ℝ, P3) depthZero (diagonalPotential τ D Θ χ x₀) (u, z, s, v) =
        χ ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm z) • A := by
      ext y
      have q1 := (congrArg (fun L => L y) p1).symm
      have q2 := (congrArg (fun L => L y) p2).symm
      show χ (polarPair x₀ ((z, 0, v) : E3 × ℝ × E3)) * ((1 / 2 : ℝ) * (_ + _)) = _ * A y
      erw [hpair, q1, q2]
      rw [hA]
      ring
    rw [hsum]
    rcases hfl with h | h
    · rw [h, one_smul]
    · have hA0 : A = 0 := by
        rw [hA, pullback, framedPoint, h]
        ext y
        rfl
      rw [hA0, smul_zero]
  have hne : framedPoint τ x₀ q ∈ {p : ℝ × (M × E3) | p.2.2 ≠ 0} := fun h =>
    hq.2.2 (eq_zero_of_framedDirection_eq_zero hq.1.1 h)
  have hd1 := extDeriv_pullback_apply (x := q) (f := depthZero) (Eventually.of_forall hπ)
    (η := diagonalPotential τ D Θ χ x₀)
    ((hα _ (hπq.symm ▸ hq)).differentiableWithinAt (by simp))
  have hd2 := extDeriv_pullback_apply (x := q) (f := framedPoint τ x₀) (I := 𝓘(ℝ, P3))
    (I' := familyModel)
    (by
      filter_upwards [(isOpen_polarOff x₀ a).mem_nhds hq] with x hx using hfp x hx.1.1 hx.1.2)
    (η := Θ) ((hΘ _ hne).differentiableWithinAt (by simp))
  rw [extDeriv_congr_of_eventuallyEq heq, hd2] at hd1
  rw [hd1, pullback_apply]
  have hfix : ∀ w : P3, w.2.2.1 = 0 → mfderiv 𝓘(ℝ, P3) 𝓘(ℝ, P3) depthZero q w = w := by
    intro w hw
    obtain ⟨u, z, s, v⟩ := w
    subst hw
    rw [mfderiv_eq_fderiv, depthZero.fderiv]
    rfl
  rw [hπq]
  congr 1
  funext i
  fin_cases i
  · exact (hfix w₁ h₁).symm
  · exact (hfix w₂ h₂).symm

end Manifold3.KKT

end
