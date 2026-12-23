/-
Shells over isotopic link cobordisms.
-/
import Canon.Lemmas.Lasagna.Twist.Shells.Motion
import Canon.Models.StatementNotions.Shapes.Carried

/-!
# Shells carried along an isotopy

An isotopy of link cobordisms carries a shell over the one to a shell over the other with the same
map.  No hypothesis on the algebra or on the surface is needed.

## Main results

* `Lasagna.Diagram.IsShellOver.norm_mem_Icc`: the surface of a shell lies between the radii.
* `Lasagna.Theory.exists_isShellOver_of_slabFamily`,
  `Lasagna.Theory.exists_isShellOver_of_isotopicB`: the carried shell.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {K K' : SphereLink} {m m' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S S' : Knot.LinkCobordism L L'}
  {E : Diagram (fun _ : Unit => K) K'}

/-- The surface of a shell lies between the radii `1/2` and `1`. -/
theorem Diagram.IsShellOver.norm_mem_Icc (h : E.IsShellOver S) {x : E4}
    (hx : x ∈ E.surface.carrier) : ‖x‖ ∈ Icc (1 / 2 : ℝ) 1 := by
  rw [h.2] at hx
  obtain ⟨q, ⟨-, h0, h1⟩, rfl⟩ := hx
  rw [norm_radialPoint (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- **The shell moved by a family of the slab.** -/
theorem Theory.exists_isShellOver_of_slabFamily {R : Type w} [CommRing R] {N : ℕ}
    (A : Theory.{v} R N) {n n' : ℕ} {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} {S' : Knot.LinkCobordism M M'}
    (hE : E.IsShellOver S)
    (ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hψ : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2)
    (h0 : ∀ p, ψ 0 p = p) (hfix : ∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p)
    (himg : ψ 1 '' S.carrier = S'.carrier) :
    ∃ E' : Diagram (fun _ : Unit => K) K', E'.IsShellOver S' ∧ A.totalMap E' = A.totalMap E := by
  obtain ⟨f, hf, hfix, hball, himg⟩ := exists_diffeomorph_of_slabFamily ψ hψ h0 hfix himg
  have hsph : ∀ p ∈ sphere (0 : E4) 1, f p = p := fun p hp =>
    hfix p (.inr (mem_sphere_zero_iff_norm.1 hp).ge)
  obtain ⟨E', hb, hS⟩ := E.exists_carried f hf hball hsph
  have hb' : ∀ p ∈ closedBall (0 : E4) 1, f ((E.ball ()).toFun p) = (E'.ball ()).toFun p := by
    intro p _
    rw [hb]
    rfl
  refine ⟨E', ⟨fun p hp => ?_, ?_⟩, A.totalMap_eq_of_carried E E' f hf hball hsph hb'
    (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl)⟩
  · rw [← hb' p hp, hE.1 p hp, hfix]
    left
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_of_le_one_right (by norm_num) (mem_closedBall_zero_iff.1 hp)
  · rw [hS]
    show f '' E.surface.carrier = _
    rw [hE.2, himg]

/-- **The carried shell.** -/
theorem Theory.exists_isShellOver_of_isotopicB {R : Type w} [CommRing R] {N : ℕ}
    (A : Theory.{v} R N) (hE : E.IsShellOver S) (h : S.IsotopicB S') :
    ∃ E' : Diagram (fun _ : Unit => K) K', E'.IsShellOver S' ∧ A.totalMap E' = A.totalMap E := by
  obtain ⟨ψ, hψ, h0, hfix, himg, -⟩ := h
  exact A.exists_isShellOver_of_slabFamily hE ψ hψ h0 hfix himg

end Lasagna

end
