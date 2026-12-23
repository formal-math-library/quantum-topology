/-
A framed link with plateau heights and a horizontal field over a straightened crossing.
-/
import Canon.Lemmas.Skein.Kauffman.Plateau
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Skein.FramedCurve

/-!
# A framed link with plateaus over a straightened crossing

Let a plane diagram of the cores of a family of bands of `ℝ³` be straight near one of its
crossings: the two branches are a horizontal and a vertical segment of the plane, run through
at constant speed.  This file lifts the diagram to a framed link whose two branches over the
crossing lie at constant heights and carry constant horizontal fields.  The framed link is
obtained from the framed link of the bands by an isotopy that keeps the numbering of the
components.  This is what the invariants that colour the components one by one, such as the
threadings of the bands by polynomials, need; the class of the link in the skein module forgets
the numbering.

## Main results

* `Skein.KauffmanSphere.exists_plateau_framedLink_numbered`: the framed link over a straight
  crossing, isotopic to the framed link of the bands as a numbered framed link.
* `Skein.KauffmanSphere.exists_plateau_framedLink`: the framed link over a straight crossing,
  in the class of the framed link swept out by the bands.
-/

open scoped Manifold ContDiff Topology

open Diagram Real

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- **A framed link with plateaus over a straightened crossing, with its numbering.**  Let `D₁`
be a plane diagram, isotopic with its numbering to a diagram of the cores of a family of bands
`b` of `ℝ³`, whose branches at a crossing `x₀` are straight: for the parameters within `ρ` of
`θ₁` the overcrossing runs along the first axis with the speed `v₁`, and for the parameters
within `ρ` of `θ₂` the other branch runs along the second axis with the speed `v₂` in the
direction `σ`.  Then `D₁` is the vertical projection of a framed link `F`, isotopic to the
framed link of the bands `b` with the numbering of the components, whose two branches lie, for
the parameters within `ρ / 2`, at the constant heights `z₀ + η₀` and `z₀ - η₀` and carry there
the constant horizontal fields `(0, 1, 0)` and `(-σ, 0, 0)`, the normals on the left of the two
branches of the diagram. -/
theorem exists_plateau_framedLink_numbered {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {D D₁ : PlaneDiagram n}
    (hD : D.IsDiagramOf (coreLink b hb)) (hDD : D.NumberedIsotopic D₁)
    {i₁ i₂ : Fin n} {θ₁ θ₂ : ℝ} (hne : ¬ SameParam i₁ i₂ θ₁ θ₂) (hov : D₁.IsOver i₁ θ₁)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ v₁ v₂ σ : ℝ} (hρ : 0 < ρ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hσ : |σ| = 1)
    (h₁ : ∀ ϑ, |ϑ| ≤ ρ → D₁ i₁ (θ₁ + ϑ) = x₀ + !₂[v₁ * ϑ, 0])
    (h₂ : ∀ ϑ, |ϑ| ≤ ρ → D₁ i₂ (θ₂ + ϑ) = x₀ + !₂[0, σ * v₂ * ϑ]) :
    ∃ (F : Knot.FramedLink E3 n) (z₀ η₀ : ℝ), 0 < η₀ ∧ D₁.IsProjectionOf F.toLink ∧
      (Knot.FramedLink.ofBands b hb).IsotopicB F ∧
      (∀ ϑ, |ϑ| ≤ ρ / 2 → F.toFun i₁ (θ₁ + ϑ) = !₂[x₀ 0 + v₁ * ϑ, x₀ 1, z₀ + η₀] ∧
        F.framing i₁ (θ₁ + ϑ) = !₂[0, 1, 0]) ∧
      ∀ ϑ, |ϑ| ≤ ρ / 2 → F.toFun i₂ (θ₂ + ϑ) = !₂[x₀ 0, x₀ 1 + σ * v₂ * ϑ, z₀ - η₀] ∧
        F.framing i₂ (θ₂ + ϑ) = !₂[-σ, 0, 0] := by
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ
  have hρπ : ρ < π := lt_pi_of_straight (D₁.periodic i₁) hv₁.ne' h₁
  -- the two windows are disjoint
  have hdis : i₁ = i₂ → ∀ (ϑ ϑ' : ℝ) (m : ℤ), |ϑ| ≤ ρ → |ϑ'| ≤ ρ →
      θ₁ + ϑ ≠ θ₂ + ϑ' + m * (2 * π) := by
    intro hi ϑ ϑ' m hϑ hϑ' heq
    have e := h₁ ϑ hϑ
    rw [heq, (D₁.periodic i₁).int_mul m, hi, h₂ ϑ' hϑ'] at e
    obtain ⟨ha, hb⟩ := eq_zero_of_axes_eq e.symm
    have e1 : ϑ = 0 := by
      rcases mul_eq_zero.1 ha with h | h
      · exact absurd h hv₁.ne'
      · exact h
    have e2 : ϑ' = 0 := by
      rcases mul_eq_zero.1 hb with h | h
      · exact absurd h (mul_ne_zero hσ0 hv₂.ne')
      · exact h
    refine hne ⟨hi, m, ?_⟩
    rw [e1, e2] at heq
    linarith
  -- the link over the diagram
  obtain ⟨h, hh, hhp, hh3, hpl₁, hpl₂⟩ :=
    exists_plateau_height D₁ hne hov hρ hρπ hv₁ hv₂ hσ h₁ h₂
  obtain ⟨K₂, hproj, hK₂⟩ := D₁.exists_isProjectionOf_of_height h hh hhp hh3
  have hform : ∀ i t, K₂ i t = !₂[D₁ i t 0, D₁ i t 1, h i t] := by
    intro i t
    refine eq_of_vertProj_eq_of_height_eq ?_ ?_
    · rw [← hproj.1 i t]
      ext k
      fin_cases k <;> simp [vertProj]
    · rw [hK₂ i t]
      simp
  have hiso : (coreLink b hb).IsotopicB K₂ :=
    hproj.isDiagramOf_iff_isotopic.1 (hDD.isDiagramOf hD)
  -- the field of the bands carried to the link, compared with the vertical field
  obtain ⟨K', hK', hKK'⟩ :=
    (Knot.FramedLink.ofBands b hb).exists_isotopic_of_link_isotopic hiso
  obtain ⟨G, hGl, hGf⟩ : ∃ G : Knot.FramedLink E3 n, G.toLink = K₂ ∧
      ∀ i t, G.framing i t = EuclideanSpace.single 2 1 :=
    ⟨Knot.FramedLink.blackboard K₂ (EuclideanSpace.single 2 1)
      (fun i t c => hproj.vertical_ne_smul_deriv i t c), rfl, fun _ _ => rfl⟩
  obtain ⟨k, hk⟩ := K'.exists_isotopic_twist G (fun i t => by rw [hK', hGl])
  -- the angles of the turn: a quarter turn from the vertical field on both windows
  obtain ⟨φ, hφ, hφk, hφ₁, hφ₂⟩ :=
    exists_plateau_angle hρ hρπ hdis k (-(π / 2)) (-(π / 2))
  have hturn : (G.twist k).IsotopicB (G.turn φ hφ fun i => ⟨k i, hφk i⟩) :=
    G.isotopic_turn_turn _ hφ _ _ k (fun i t => by ring) hφk
  -- the velocities on the plateaus
  have hT₁ : ∀ ϑ, |ϑ| ≤ ρ / 2 → deriv (G.toFun i₁) (θ₁ + ϑ) = !₂[v₁, 0, 0] := by
    intro ϑ hϑ
    have hfun : G.toFun i₁ = K₂ i₁ := by rw [hGl]
    rw [hfun]
    refine deriv_eq_of_eventually_eq_line (p := !₂[x₀ 0, x₀ 1, 3 / 4]) (θ := θ₁) ?_
    have hev : ∀ᶠ t in 𝓝 (θ₁ + ϑ), |t - θ₁| < ρ :=
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds (by
          show |θ₁ + ϑ - θ₁| < ρ
          rw [add_sub_cancel_left]
          linarith)
    filter_upwards [hev, hpl₁ ϑ hϑ] with t ht ht'
    have e := h₁ (t - θ₁) ht.le
    rw [add_sub_cancel] at e
    rw [hform, ht', e]
    ext j
    fin_cases j <;> simp [mul_comm]
  have hT₂ : ∀ ϑ, |ϑ| ≤ ρ / 2 → deriv (G.toFun i₂) (θ₂ + ϑ) = !₂[0, σ * v₂, 0] := by
    intro ϑ hϑ
    have hfun : G.toFun i₂ = K₂ i₂ := by rw [hGl]
    rw [hfun]
    refine deriv_eq_of_eventually_eq_line (p := !₂[x₀ 0, x₀ 1, 1 / 4]) (θ := θ₂) ?_
    have hev : ∀ᶠ t in 𝓝 (θ₂ + ϑ), |t - θ₂| < ρ :=
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds (by
          show |θ₂ + ϑ - θ₂| < ρ
          rw [add_sub_cancel_left]
          linarith)
    filter_upwards [hev, hpl₂ ϑ hϑ] with t ht ht'
    have e := h₂ (t - θ₂) ht.le
    rw [add_sub_cancel] at e
    rw [hform, ht', e]
    ext j
    fin_cases j <;> simp [mul_comm]
  refine ⟨G.turn φ hφ fun i => ⟨k i, hφk i⟩, 1 / 2, 1 / 4, by norm_num, ?_, ?_, fun ϑ hϑ => ?_,
    fun ϑ hϑ => ?_⟩
  · rw [Knot.FramedLink.turn_toLink, hGl]
    exact hproj
  · exact hKK'.trans (hk.trans hturn)
  · constructor
    · have hfun : (G.turn φ hφ fun i => ⟨k i, hφk i⟩).toFun i₁ = K₂ i₁ := by
        rw [Knot.FramedLink.turn_toLink, hGl]
      rw [hfun, hform, (hpl₁ ϑ hϑ).self_of_nhds, h₁ ϑ (by linarith [abs_nonneg ϑ])]
      ext j
      fin_cases j <;> simp
      norm_num
    · rw [Knot.FramedLink.turn_framing, Knot.FramedLink.turnedField, hT₁ ϑ hϑ, hGf,
        hφ₁ ϑ hϑ, normalRot_normalPart_vertical (by simp), norm_axis_zero, abs_of_pos hv₁]
      ext j
      fin_cases j <;> simp [hv₁.ne']
  · constructor
    · have hfun : (G.turn φ hφ fun i => ⟨k i, hφk i⟩).toFun i₂ = K₂ i₂ := by
        rw [Knot.FramedLink.turn_toLink, hGl]
      rw [hfun, hform, (hpl₂ ϑ hϑ).self_of_nhds, h₂ ϑ (by linarith [abs_nonneg ϑ])]
      ext j
      fin_cases j <;> simp
      norm_num
    · rw [Knot.FramedLink.turn_framing, Knot.FramedLink.turnedField, hT₂ ϑ hϑ, hGf,
        hφ₂ ϑ hϑ, normalRot_normalPart_vertical (by simp), norm_axis_one, abs_mul, hσ, one_mul,
        abs_of_pos hv₂]
      ext j
      fin_cases j <;> simp
      rw [mul_comm σ v₂, inv_mul_cancel_left₀ hv₂.ne']

/-- **A framed link with plateaus over a straightened crossing.**  Let `D₁` be a plane diagram,
plane isotopic to a diagram of the cores of a family of bands `b` sweeping out the framed link
`L` of `ℝ³`, whose branches at a crossing `x₀` are straight: for the parameters within `ρ` of
`θ₁` the overcrossing runs along the first axis with the speed `v₁`, and for the parameters
within `ρ` of `θ₂` the other branch runs along the second axis with the speed `v₂` in the
direction `σ`.  Then `D₁` is the vertical projection of a framed link `F` in the class of `L`
whose two branches lie, for the parameters within `ρ / 2`, at the constant heights `z₀ + η₀`
and `z₀ - η₀` and carry there the constant horizontal fields `(0, 1, 0)` and `(-σ, 0, 0)`, the
normals on the left of the two branches of the diagram. -/
theorem exists_plateau_framedLink {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {L : FramedLink 𝓘(ℝ, E3) E3} (hL : (L : Set E3) = bandSet b)
    {D D₁ : PlaneDiagram n} (hD : D.IsDiagramOf (coreLink b hb)) (hDD : D.NumberedIsotopic D₁)
    {i₁ i₂ : Fin n} {θ₁ θ₂ : ℝ} (hne : ¬ SameParam i₁ i₂ θ₁ θ₂) (hov : D₁.IsOver i₁ θ₁)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ v₁ v₂ σ : ℝ} (hρ : 0 < ρ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hσ : |σ| = 1)
    (h₁ : ∀ ϑ, |ϑ| ≤ ρ → D₁ i₁ (θ₁ + ϑ) = x₀ + !₂[v₁ * ϑ, 0])
    (h₂ : ∀ ϑ, |ϑ| ≤ ρ → D₁ i₂ (θ₂ + ϑ) = x₀ + !₂[0, σ * v₂ * ϑ]) :
    ∃ (F : Knot.FramedLink E3 n) (z₀ η₀ : ℝ), 0 < η₀ ∧ D₁.IsProjectionOf F.toLink ∧
      F.skeinClass = Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) L ∧
      (∀ ϑ, |ϑ| ≤ ρ / 2 → F.toFun i₁ (θ₁ + ϑ) = !₂[x₀ 0 + v₁ * ϑ, x₀ 1, z₀ + η₀] ∧
        F.framing i₁ (θ₁ + ϑ) = !₂[0, 1, 0]) ∧
      ∀ ϑ, |ϑ| ≤ ρ / 2 → F.toFun i₂ (θ₂ + ϑ) = !₂[x₀ 0, x₀ 1 + σ * v₂ * ϑ, z₀ - η₀] ∧
        F.framing i₂ (θ₂ + ϑ) = !₂[-σ, 0, 0] := by
  obtain ⟨F, z₀, η₀, hη₀, hproj, hiso, hp₁, hp₂⟩ :=
    exists_plateau_framedLink_numbered hb hD hDD hne hov hρ hv₁ hv₂ hσ h₁ h₂
  refine ⟨F, z₀, η₀, hη₀, hproj, ?_, hp₁, hp₂⟩
  rw [← hiso.skeinClass_eq]
  exact Knot.FramedLink.skeinClass_ofBands b hb hL

end KauffmanSphere

end Skein
