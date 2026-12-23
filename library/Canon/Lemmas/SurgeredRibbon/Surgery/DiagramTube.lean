/-
Tubes of the closed ribbons of a diagram, read in the 3-sphere.
-/
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.Skein.CubeChart
import Canon.Lemmas.SurgeredRibbon.Closed
import Canon.Lemmas.SurgeredRibbon.Round
import Canon.Lemmas.SurgeredRibbon.Surgery.StraightTube

/-!
# Tubes of closed ribbons

A diagram all of whose ribbons are annuli, read in the 3-sphere, has a tube with one component for
each ribbon whose bands between core and parallel are the ribbons (`CGP.IsAnnulusOf`).  It can be
taken in any neighbourhood of the ribbons and as narrow as wanted.

## Main results

* `RibbonGraphB.Diagram.exists_tube`
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set Metric

noncomputable section

universe v u

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- Along an annulus the velocity and the framing vector are independent at every parameter. -/
theorem linearIndependent_of_annular (Λ : Diagram A B) {r : Fin Λ.graph.ribbons}
    (h : Λ.graph.annular r = true) (s : ℝ) :
    LinearIndependent ℝ ![deriv (Λ.strand r) s, Λ.framing r s] := by
  have hp := Λ.annular_periodic r h
  have hd : Function.Periodic (deriv (Λ.strand r)) 1 := fun t => by
    rw [← deriv_comp_add_const (Λ.strand r) 1 t]
    exact congrArg (fun g => deriv g t) (funext fun s => hp.1 s)
  rw [← periodic_fract hd, ← periodic_fract hp.2]
  exact Λ.framing_independent r _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

/-- Points of annuli with the same position have parameters that differ by an integer. -/
theorem strand_eq_of_annular (Λ : Diagram A B) (h : ∀ r, Λ.graph.annular r = true)
    {r r' : Fin Λ.graph.ribbons} {s s' : ℝ} (e : Λ.strand r s = Λ.strand r' s') :
    r = r' ∧ ∃ k : ℤ, s - s' = k := by
  rw [← periodic_fract (Λ.annular_periodic r (h r)).1,
    ← periodic_fract (Λ.annular_periodic r' (h r')).1] at e
  obtain ⟨hr, hs⟩ := Λ.strand_injective r r' _ _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    ⟨Int.fract_nonneg s', (Int.fract_lt_one s').le⟩ e
  refine ⟨hr, ⌊s⌋ - ⌊s'⌋, ?_⟩
  have h1 := Int.fract_add_floor s
  have h2 := Int.fract_add_floor s'
  rcases hs with hs | ⟨-, hs⟩
  · push_cast
    linarith
  · have h3 : |Int.fract s - Int.fract s'| < 1 :=
      abs_lt.2 ⟨by linarith [Int.fract_nonneg s, Int.fract_lt_one s'],
        by linarith [Int.fract_nonneg s', Int.fract_lt_one s]⟩
    exact absurd hs h3.ne

/-- The velocity of the core of a ribbon, run through with period `2π`. -/
theorem hasDerivAt_core (Λ : Diagram A B) (i : Fin Λ.graph.ribbons) (t : ℝ) :
    HasDerivAt (fun t => Skein.ofCoords3 (Λ.strand i (t / (2 * Real.pi))))
      ((2 * Real.pi)⁻¹ • Skein.ofCoords3 (deriv (Λ.strand i) (t / (2 * Real.pi)))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi)) (2 * Real.pi)⁻¹ t := by
    simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
  have h2 := ((Λ.strand_contDiff i).differentiable (by simp) (t / (2 * Real.pi))).hasDerivAt.scomp
    t h1
  exact (Skein.ofCoords3.hasFDerivAt.comp_hasDerivAt t h2).congr_deriv (map_smul _ _ _)

/-- The cores of the ribbons of a diagram of annuli, as a link of space. -/
def coreLink (Λ : Diagram A B) (h : ∀ r, Λ.graph.annular r = true) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Λ.graph.ribbons :=
  Knot.Link.ofContDiff (fun i t => Skein.ofCoords3 (Λ.strand i (t / (2 * Real.pi))))
    (fun i => Skein.ofCoords3.contDiff.comp
      ((Λ.strand_contDiff i).comp (contDiff_id.div_const _)))
    (fun i t => by
      show Skein.ofCoords3 (Λ.strand i ((t + 2 * Real.pi) / (2 * Real.pi))) = _
      rw [add_div, div_self (by positivity : 2 * Real.pi ≠ 0), (Λ.annular_periodic i (h i)).1])
    (fun i t => by
      rw [(Λ.hasDerivAt_core i t).deriv]
      refine smul_ne_zero (inv_ne_zero (by positivity)) fun e => ?_
      exact (Λ.linearIndependent_of_annular (h i) (t / (2 * Real.pi))).ne_zero 0
        (by simpa using congrArg Knot.coords3 e))
    (fun i j s t e => by
      obtain ⟨hij, k, hk⟩ := Λ.strand_eq_of_annular h
        (by simpa using congrArg Knot.coords3 e)
      refine ⟨hij, k, ?_⟩
      field_simp at hk
      linarith)

/-- **Tubes of closed ribbons.**  A diagram of annuli has, in any neighbourhood of its points, an
orientation-preserving tube in the 3-sphere whose bands are the ribbons, up to a small width. -/
theorem exists_tube (Λ : Diagram A B) (h : ∀ r, Λ.graph.annular r = true) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) (hΛ : Λ.support ⊆ O) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (T : Knot.Tube (Λ.coreLink h).toSphere) (δ : ℝ), 0 < δ ∧ δ ≤ δ₀ ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ i p, T i p ∈ CGP.sphereChart '' O) ∧
      ∀ i s, ∀ c ∈ Icc (0 : ℝ) 1, CGP.sphereChart (Λ.strand i s + (c * δ) • Λ.framing i s) =
        T i (2 * Real.pi * s, (c : ℂ)) := by
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨T, δ, hδ, hδ', hT, hs⟩ := Knot.Tube.exists_straightTube (Λ.coreLink h)
    (v := fun i t => Skein.ofCoords3 (Λ.framing i (t / (2 * Real.pi))))
    (fun i => Skein.ofCoords3.contDiff.comp
      ((Λ.framing_contDiff i).comp (contDiff_id.div_const _)))
    (fun i t => by
      show Skein.ofCoords3 (Λ.framing i ((t + 2 * Real.pi) / (2 * Real.pi))) = _
      rw [add_div, div_self h2, (Λ.annular_periodic i (h i)).2])
    (fun i t c e => by
      rw [show deriv (Λ.coreLink h i) t = _ from (Λ.hasDerivAt_core i t).deriv, smul_smul,
        ← map_smul] at e
      have e' : Λ.framing i (t / (2 * Real.pi)) =
          (c * (2 * Real.pi)⁻¹) • deriv (Λ.strand i) (t / (2 * Real.pi)) := by
        simpa using congrArg Knot.coords3 e
      have := LinearIndependent.pair_iff.1
        (Λ.linearIndependent_of_annular (h i) (t / (2 * Real.pi))) (c * (2 * Real.pi)⁻¹) (-1)
        (by rw [← e', neg_one_smul, add_neg_cancel])
      exact neg_ne_zero.2 one_ne_zero this.2)
    (hO.preimage Knot.coords3.continuous) (fun i t => by
      show Knot.coords3 (Skein.ofCoords3 (Λ.strand i (t / (2 * Real.pi)))) ∈ O
      rw [Skein.coords3_ofCoords3, ← periodic_fract (Λ.annular_periodic i (h i)).1]
      exact hΛ (Λ.strand_mem_support i ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)) hδ₀
  obtain ⟨c, hc⟩ := T.toSphere.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  have hchart : ∀ x, CGP.sphereChart (Knot.coords3 x) = Knot.stereoInv x := fun x => by
    rw [CGP.sphereChart, ← Skein.ofCoords3_apply, Skein.ofCoords3_coords3]
  refine ⟨T.toSphere.conjOn c, δ, hδ, hδ', hc, fun i p => ?_, fun i s k hk => ?_⟩
  · exact ⟨_, hT i (Knot.Tube.discConjIf (c i) p), hchart _⟩
  · rw [Knot.Tube.conjOn_apply, Knot.Tube.discConjIf_ofReal]
    show _ = Knot.stereoInv (T i _)
    rw [hs i _ k hk, ← hchart]
    congr 1
    show _ = Knot.coords3 (Skein.ofCoords3 (Λ.strand i (2 * Real.pi * s / (2 * Real.pi))) + _)
    rw [mul_div_cancel_left₀ s h2]
    simp

end RibbonGraphB.Diagram
