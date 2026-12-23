/-
One-forms that vanish on the surface of a disc near the curves, and do not move elsewhere.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Barrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeForm
import Canon.Lemmas.SeibergWitten.MovingPath.SlowForm

/-!
# Joined one-forms

A barrier gives a one-form behind the pages whose derivative is positive, and which does not depend
on the time. Near the curves of the diagram we replace it by one-forms that vanish on the surface of
a disc.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.collar`: the lines near a curve.
* `SeibergWitten.HeegaardPlug.AlignedField.relativeForm`: the one-forms there.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSteep`: the growth of their derivatives.
* `SeibergWitten.HeegaardPlug.AlignedField.IsJoinedForm`: the one-forms on the manifold.
-/

open Complex Manifold Set
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

/-- The lines near the curve number `j`, from the depth `ℓ` in the pages on. -/
def collar (η ℓ : ℝ) (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) :=
  {p | p.2 ∈ Ioo (-ℓ) (N.delay j) ∧ |p.1.im| < η * collarHeight μ (N.height j) p.2}

/-- Near the curve number `j`, a one-form that vanishes on the surface of the edge `f`. It fits to a
barrier with the factor `m`. -/
def relativeForm (B₀ η K : ℝ) (m : ℝ → ℝ) (j : Fin g ⊕ Fin g) (f : ℝ × ℝ → ℂ) :
    ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ :=
  (N.guide j f).edgeRelativeForm B₀ η μ d (N.delay j) (N.height j) fun t => m t / (2 * K)

/-- For the fields that follow the edges `f`, the derivatives of these one-forms are positive near
the curves until the handles begin, and they grow with the distance from the surface. -/
def IsSteep (B₀ η ℓ K : ℝ) (m : Fin g ⊕ Fin g → ℝ → ℝ) (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) : Prop :=
  ∀ j s, ∀ p ∈ N.collar η ℓ j, p.2 < N.delay j - μ →
    let R := N.relativeForm B₀ η K (m j) j (f j)
    ∃ k, deriv (fun t => m j t / (2 * K)) p.2 * (p.1.im - (R (s, p)).1.1) ^ 2 / 32 ≤ k ∧
      ((∀ i : ℤ, p.1 ≠ (N.guide j (f j)).curve (s, p.2) + i * w) → 0 < k) ∧
      IsPositiveForm (zeroSign j) k (N.turn j p)
        ((N.guide j (f j)).field η μ (N.height j) (s, p)) R (s, p)

/-- Near the curves, until the handles begin, the one-form `φ dt + α t` vanishes on the surfaces of
the edges `f`. Elsewhere in `V` it is given by the function `h` and the one-form `β`, to first
order. -/
structure IsJoinedForm (V : Set M) (B₀ η ℓ K : ℝ) (m : Fin g ⊕ Fin g → ℝ → ℝ) (h : M → ℝ)
    (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ)
    (φ : ℝ → M → ℝ) (α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  smooth_function : IsSmoothFunctionFamily φ
  smooth_form : IsSmoothFunctionFamily fun s => formField N.frame (α s)
  exists_abs_le : ∃ C, ∀ s x, |φ s x| + ‖formField N.frame (α s) x‖ ≤
    C * (N.field x ⬝ᵥ N.field x)
  exists_isBoundedBy : ∃ C, (PathForm.ofOneForm N.frame φ α).IsBoundedBy (fun _ => N.field) C
  line (j : Fin g ⊕ Fin g) (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ N.collar η ℓ j)
    (ht : p.2 < N.delay j - μ) : let R := N.relativeForm B₀ η K (m j) j (f j) (s, p)
    φ s (N.line j p) = R.2 ∧ ∀ u : ℂ × ℝ,
      α s (N.line j p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p u) =
        (R.1.1 - p.1.im) * u.1.re + R.1.2 * u.2
  still (s : ℝ) (x : M) (hx : x ∈ V)
    (hx' : ∀ j, ∀ p ∈ N.collar η ℓ j, p.2 < N.delay j - μ → N.line j p ≠ x) :
    let θ := PathForm.ofOneForm N.frame φ α
    φ s x = -h x / (2 * K) ∧ α s x = β x ∧ θ.1 s x = (2 * K)⁻¹ • N.gradient h x ∧
      θ.2 s x = N.field x

end SeibergWitten.HeegaardPlug.AlignedField
