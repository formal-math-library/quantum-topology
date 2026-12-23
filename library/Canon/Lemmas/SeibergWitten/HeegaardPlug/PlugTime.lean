/-
Exact fields with the same zeros and nearly the same lines as the field of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Energy

/-!
# The time of a plug along other fields

The function `winding` of a field of the plug is the exponential of a complex time. Its imaginary
part grows along the field. We need the lines of exact fields that are different near the zeros.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.timeSpeed`: the growth of the time along an exact field.
* `SeibergWitten.HeegaardPlug.PlugField.HasTime`: the time grows along the field.
* `SeibergWitten.HeegaardPlug.PlugField.HasSaddles`: fields that are different near the zeros.
-/

open Filter Manifold Metric Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L)

/-- The speed at which the time of the plug grows along the exact field `G`. -/
def timeSpeed (G : ExactField o) (x : M) : ℝ :=
  T / (2 * π) * ((show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x (G.vector (G.field x) x)) /
    F.winding x).im

/-- The time of the plug grows along the field, in the handles, too. -/
def HasTime : Prop :=
  ∀ x, F.field x ≠ 0 → F.winding x ≠ 0 → 0 < F.timeSpeed F.toExactField x

/-- The exact field `G` has the zeros of the field `F` of a plug, and off small balls about them it
has the same lines. In the flat coordinates `f` at the zeros the plane `p.2 = 0` is invariant. The
time of the plug, changed by the function `v`, grows along `G`. On the planes the one-forms have the
same values on `G`, up to the differential of the function `u` and a small multiple of this
speed. -/
structure HasSaddles (f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M) (G : ExactField o)
    (u v : M → ℝ) (r μ : ℝ) : Prop where
  contMDiff_potential : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u
  contMDiff_delay : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v
  apply_zero (j : Fin g ⊕ Fin g) : u (f j 0) = 0 ∧ v (f j 0) = 0
  form_vector (x : M) (hx : ∀ j, x ∉ f j '' closedBall 0 r) (y : Fin 3 → ℝ) :
    G.form x (fun _ => G.vector y x) = F.form x (fun _ => G.vector y x) + G.dirDeriv u x y
  density_pos (x : M) (hx : ∀ j, x ≠ f j 0) : 0 < G.density x
  speed_pos (x : M) (hx : ∀ j, x ≠ f j 0) (hW : F.winding x ≠ 0) :
    0 < F.timeSpeed G x + G.dirDeriv v x (G.field x)
  exists_mfderiv_eq (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ (f j).source) (h : p.2 = 0) :
    ∃ z : ℂ, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) p (z, (0 : ℝ)) = G.vector (G.field (f j p)) (f j p)
  eventually_le (j : Fin g ⊕ Fin g) : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), ∃ q : ℂ × ℝ,
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) p q = G.vector (G.field (f j p)) (f j p) ∧
      zeroSign j * (p.2 * q.2) ≤ 0
  abs_density_sub_le (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ (f j).source) (h : p.2 = 0) :
    let x := f j p
    |G.density x - F.form x (fun _ => G.vector (G.field x) x) - G.dirDeriv u x (G.field x)| ≤
      μ * (F.timeSpeed G x + G.dirDeriv v x (G.field x))

end SeibergWitten.HeegaardPlug.PlugField
