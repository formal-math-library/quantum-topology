/-
One-forms that vanish on the surface of a disc, and currents that are sums of surfaces.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.MovingPath.SlowForm

/-!
# One-forms relative to the surface of a disc

A field that follows a holomorphic disc leads its edges to the zeros. We compare a positive current
with the surface of the disc. For this we need a one-form that vanishes on the surface behind the
pages, and whose derivative is positive there. Near the edges of the pages the current is a sum of
surfaces, which are given by points of the collars.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.pageLine`: the lines through the pages near a curve.
* `SeibergWitten.HeegaardPlug.AlignedField.planes`: the planes in the handles.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSurfaceForm`: one-forms relative to a surface.
* `SeibergWitten.HeegaardPlug.AlignedField.IsPageCurrent`: currents that are sums of surfaces.
* `SeibergWitten.HeegaardPlug.AlignedField.IsPageCutoff`: functions of the time near the edges.
-/

open Complex Manifold MeasureTheory Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The point `(z, t)` of the lines through the pages near the curve number `j`. At the time `t = 0`
the pages end. -/
def pageLine (_N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) : M :=
  F.page (P j p.1, 3 / 2 - zeroSign j * (1 / 2 - ε + p.2))

/-- In these coordinates, the derivative at `p`. -/
def pageVector (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g) (p v : ℂ × ℝ) :
    EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) p v

/-- The points of the handles on the planes `p 2 = 0`, up to the distance `r` from the zeros. -/
def planes (N : AlignedField F A H P ν ε δ μ B) (r : ℝ) : Set (ℝ × M) :=
  {x | ∃ j p, p 2 = 0 ∧ ‖p‖ ≤ r ∧ N.handle j p = x.2}

/-- The derivative of the one-form `φ dt + α t` is positive for the field `G` on the set `V`, also
after multiplication by functions of the time that change slowly, and strictly positive off `X`.
Near the edges of the pages its derivative is large away from the points `ξ`, and at a depth between
`ℓ / 4` and `ℓ / 2` the one-form is small near these points. -/
structure IsSurfaceForm (N : AlignedField F A H P ν ε δ μ B) (G : ℝ → ExactField o) (V : Set M)
    (X : Set (ℝ × M)) (δ₀ ℓ C γ : ℝ) (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (φ : ℝ → M → ℝ)
    (α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  smooth_function : IsSmoothFunctionFamily φ
  smooth_form : IsSmoothFunctionFamily fun s => formField N.frame (α s)
  exists_abs_le : ∃ K, ∀ s x, |φ s x| + ‖formField N.frame (α s) x‖ ≤
    K * ((G s).field x ⬝ᵥ (G s).field x)
  exists_isBoundedBy : ∃ K, (PathForm.ofOneForm N.frame φ α).IsBoundedBy (fun s => (G s).field) K
  isPositiveAt (r : ℝ) (hr : |r| ≤ γ) (s : ℝ) (x : M) (hx : x ∈ V) :
    let θ := PathForm.ofSlowForm N.frame (fun _ => r) φ α
    IsPositiveAt ((G s).field x) (θ.1 s x) (θ.2 s x) ∧
      ((s, x) ∉ X → IsStrictlyPositiveAt ((G s).field x) (θ.1 s x) (θ.2 s x))
  sq_le_apply (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Ioo (-μ) 0) (z v : ℂ) (hz : |z.im| < δ₀) :
    (z - ξ j (s, t)).im ^ 2 ≤ C * μ ^ 2 * (PathForm.ofOneForm N.frame φ α).apply N.isFrame
      (s, N.pageLine j (z, t)) (0, N.pageVector j (z, t) (v, 1))
        (zeroSign j, N.pageVector j (z, t) (quarterTurn (ν j (z, 0)) v, 0))
  abs_le (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Icc (-ℓ / 2) (-ℓ / 4)) (z v : ℂ)
    (hz : |z.im| < δ₀) :
    |φ s (N.pageLine j (z, t)) + α s (N.pageLine j (z, t)) fun _ => N.pageVector j (z, t) (v, 0)| ≤
      C * (‖z - ξ j (s, t)‖ ^ 2 + ‖v - fderiv ℝ (ξ j) (s, t) (1, 0)‖ ^ 2)

/-- In the open set `O` the functional `T` is the sum of the surfaces of the points `Y j (s, t)` of
the lines near the curves. These surfaces are holomorphic. -/
structure IsPageCurrent (N : AlignedField F A H P ν ε δ μ B) (δ₀ ℓ : ℝ) (O : Set M)
    (Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (T : PathForm M →ₗ[ℝ] ℝ) : Prop where
  isOpen : IsOpen O
  pageLine_mem (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| < δ₀) (ht : t ∈ Ioo (-ℓ) 0) :
    N.pageLine j (z, t) ∈ O
  contMDiffAt (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| < δ₀) (ht : t ∈ Ioo (-ℓ) 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.pageLine j) (z, t)
  contDiffOn (j : Fin g ⊕ Fin g) : ContDiffOn ℝ ∞ (Y j) (univ ×ˢ Ioo (-ℓ) 0)
  abs_im_lt (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Ioo (-ℓ) 0) : |(Y j (s, t)).im| < δ₀
  fderiv_apply (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Ioo (-ℓ) 0) :
    fderiv ℝ (Y j) (s, t) (1, 0) =
      zeroSign j * quarterTurn (ν j (Y j (s, t), 0)) (fderiv ℝ (Y j) (s, t) (0, 1))
  apply_eq (θ : PathForm M) (hθ : θ.IsTest) (h : θ.closedSupport ⊆ univ ×ˢ O) :
    T θ = ∑ j, ∫ x in univ ×ˢ Ioo (-ℓ) 0, zeroSign j * θ.apply N.isFrame
      (x.1, N.pageLine j (Y j x, x.2)) (0, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (0, 1), 1))
        (1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0))

/-- The function `k` vanishes off `V`, and off `O` it is constant near each point. Near the edges of
the pages it is the function `ψ` of the time. -/
structure IsPageCutoff (N : AlignedField F A H P ν ε δ μ B) (V O : Set M) (δ₀ ℓ : ℝ) (ψ : ℝ → ℝ)
    (k : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k
  mem_Icc (x : M) : k x ∈ Icc 0 1
  eq_zero (x : M) (hx : x ∉ V) : k x = 0
  eventually_eq (x : M) (hx : x ∉ O) : ∀ᶠ y in 𝓝 x, k y = k x
  pageLine_eq (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| < δ₀) (ht : t ∈ Ioo (-ℓ) 0) :
    k (N.pageLine j (z, t)) = ψ t

end SeibergWitten.HeegaardPlug.AlignedField
