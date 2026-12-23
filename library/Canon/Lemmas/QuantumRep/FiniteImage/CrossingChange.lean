/-
Transparency at a crossing of a diagram of a family of bands of Euclidean 3-space.
-/
import Canon.Lemmas.Diagram.StraightenCrossing
import Canon.Lemmas.Skein.ChebyshevFrobenius.CentralityGeneral
import Canon.Lemmas.Skein.Kauffman.CrossingChangeDiagram
import Canon.Lemmas.Skein.Kauffman.CrossingChangeNamed
import Canon.Lemmas.Skein.Kauffman.PlateauIsotopic
import Canon.Lemmas.Skein.Kauffman.PlateauThread
import Canon.Lemmas.Skein.ThreadFramedCurve

/-!
# Changing a crossing of a diagram under a transparent polynomial

Let `D` be a plane diagram of the cores of a family of bands `b` of `ℝ³`, and let the component
`i₁` pass over another component `i₂` at a crossing of `D`.  If `P₀` is a polynomial such that
`P₀(x₁₀)` commutes with `x₀₁` in the skein algebra of the once-punctured torus, then threading
`P₀` along the band `i₁`, and arbitrary polynomials along the other bands, gives the same
element of the skein module of `ℝ³` as the same threading along a family of bands, with the same
numbering, whose cores have the diagram `D` with this crossing changed.

The crossing is straightened by an isotopy of the plane; a framed link over the straightened
diagram, isotopic to the framed link of `b` with the numbering of its components, has plateau
heights and a horizontal normal field near the crossing; its thin bands are moved to the
standard crossing by vertical maps; there the crossing is changed inside the box, and the
transparency of `P₀` at a crossing change applies.  Every step keeps the numbering of the bands,
so the threadings are followed band by band.

## Main results

* `Skein.KauffmanSphere.exists_thread_eq_of_crossingChange`: the threading with a transparent
  polynomial on the upper component is unchanged by the change of a crossing of a diagram.
-/

open scoped Manifold ContDiff

open Diagram Polynomial Function

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {R : Type*} [CommRing R]

/-- **Transparency at a crossing of a diagram.**  Let `D` be a plane diagram of the cores of the
family of bands `b` of `ℝ³`, let the component `i₁` pass over a different component `i₂` at the
crossing `D i₁ θ₁ = D i₂ θ₂`, and let `D'` be the plane diagram with the curves of `D` and this
crossing changed.  Let `P₀` be a polynomial such that `P₀(x₁₀)` commutes with `x₀₁` in the skein
algebra of the once-punctured torus.  Then there is a family of bands `bm`, with the same
numbering, whose cores have the diagram `D'`, such that threading `P₀` along the band `i₁` and
the polynomials `Q` along the other bands gives the same element of the skein module along `b`
and along `bm`. -/
theorem exists_thread_eq_of_crossingChange {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {D D' : PlaneDiagram n}
    (hD : D.IsDiagramOf (coreLink b hb)) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) {θ₁ θ₂ : ℝ}
    (hx : D i₁ θ₁ = D i₂ θ₂) (hov : D.IsOver i₁ θ₁) (hc' : ∀ i t, D' i t = D i t)
    (hov' : ∀ i t, D'.IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ D i₁ θ₁))
    (A : Rˣ) {P₀ : R[X]}
    (hP₀ : Commute (aeval (Punctured.slopeClass KCF.torusOr R A (1, 0)) P₀)
      (Punctured.slopeClass KCF.torusOr R A (0, 1))) (Q : Fin n → R[X]) :
    ∃ (bm : Fin n → ℝ × ℝ → E3) (hbm : IsBandFamily 𝓘(ℝ, E3) bm),
      D'.IsDiagramOf (coreLink bm hbm) ∧
      threadFamily (Manifold.Orientation.euclidean 3) A (update Q i₁ P₀) b =
        threadFamily (Manifold.Orientation.euclidean 3) A (update Q i₁ P₀) bm := by
  have hne' : ¬ SameParam i₁ i₂ θ₁ θ₂ := fun h => hne h.1
  -- the crossing is straightened by an isotopy of the plane
  obtain ⟨ψ, D₁, x₀, ρ, v₁, v₂, σ, r₀, hψs, hψ0, hD₁, hov₁, hx₀, hρ, hv₁, hv₂, hσ, hr₀, hr₁, hr₂,
    hw₁, hw₂, hsep⟩ := D.exists_straighten_crossing hx hne'
  have hDD : D.NumberedIsotopic D₁ := ⟨fun _ => id, fun _ => isCircleReparam_id,
    ⟨inferInstance, inferInstance, ψ, hψs, hψ0, funext fun p => (hD₁ p.1 p.2).symm⟩,
    fun i t => hov₁ i t⟩
  -- a framed link over the straightened diagram with plateaus at the crossing
  obtain ⟨F, z₀, η₀, hη₀, hF, hiso, hp₁, hp₂⟩ := exists_plateau_framedLink_numbered hb hD hDD
    hne' ((hov₁ _ _).2 hov) hρ hv₁ hv₂ hσ hw₁ hw₂
  -- nothing else over the smaller square
  have hsep' : ∀ i θ, |D₁ i θ 0 - x₀ 0| ≤ r₀ / 2 → |D₁ i θ 1 - x₀ 1| ≤ r₀ / 2 →
      ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ ρ / 2 ∧ ((i = i₁ ∧ θ = θ₁ + ϑ + k * (2 * Real.pi)) ∨
        (i = i₂ ∧ θ = θ₂ + ϑ + k * (2 * Real.pi))) := by
    intro i θ h0 h1
    obtain ⟨ϑ, k, hϑ, hcase⟩ := hsep i θ (h0.trans (by linarith)) (h1.trans (by linarith))
    refine ⟨ϑ, k, ?_, hcase⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hper : D₁ i (θ₁ + ϑ + k * (2 * Real.pi)) = D₁ i (θ₁ + ϑ) :=
        (D₁.periodic' i).int_mul k (θ₁ + ϑ)
      rw [hper, hw₁ ϑ hϑ] at h0
      have h0' : |v₁ * ϑ| ≤ r₀ / 2 := by simpa using h0
      rw [abs_mul, abs_of_pos hv₁] at h0'
      by_contra hcon
      push Not at hcon
      nlinarith
    · have hper : D₁ i (θ₂ + ϑ + k * (2 * Real.pi)) = D₁ i (θ₂ + ϑ) :=
        (D₁.periodic' i).int_mul k (θ₂ + ϑ)
      rw [hper, hw₂ ϑ hϑ] at h1
      have h1' : |σ * v₂ * ϑ| ≤ r₀ / 2 := by simpa using h1
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hv₂] at h1'
      by_contra hcon
      push Not at hcon
      nlinarith
  -- the thin bands of this framed link, moved to the standard crossing band by band
  obtain ⟨w, b₁, hb₁, t₁, c₁, e₁, t₂, c₂, e₂, hw, hbF, hthr, hs, hball, hc₁, he₁, h₁, hc₂, he₂,
    h₂⟩ := exists_isStandardCrossing_of_plateau_thread (R := R) F hF (x₀ := x₀) (z₀ := z₀)
      (ρ := ρ / 2) (r₀ := r₀ / 2) hη₀ hv₁ hv₂ hσ (by positivity) (by nlinarith) (by nlinarith)
      hp₁ hp₂ hsep'
  -- the crossing is changed inside the box
  obtain ⟨bm, hbm, hcr, hch, hprojm, houtm, hinm⟩ :=
    hs.exists_isCrossingChange hball hc₁ he₁ h₁ hc₂ he₂ h₂
  have hvq : vertProj (!₂[x₀ 0, x₀ 1, z₀] : E3) = x₀ := by
    ext k
    fin_cases k <;> simp [vertProj]
  refine ⟨bm, hbm, hs.isDiagramOf_crossingChange hbm hprojm houtm hinm hψs hψ0 hD₁ hov₁
    (hx₀.trans hvq.symm) hc' hov', ?_⟩
  -- the threading along `b` is the threading along the bands in standard position
  obtain ⟨ε, hε, hfam⟩ := (Knot.FramedLink.ofBands b hb).exists_pos_isBandFamily
  rw [← Knot.FramedLink.thread_bandOfWidth_ofBands _ A b hb hε (hfam ε hε le_rfl),
    hiso.thread_bandOfWidth_eq _ A hε hw (hfam ε hε le_rfl) hbF, hthr A]
  exact KCF.thread_update_eq_of_isCrossingChange_of_commute _ A hP₀ hcr hne hch Q

end KauffmanSphere

end Skein
