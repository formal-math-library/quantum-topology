/-
The exact field of a three-manifold with a Heegaard plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Ellipsoid

/-!
# The field of the ellipsoid with a plug

We take an ellipsoid and put the plug of a Heegaard diagram in the place of a thin box. Outside the
plug the field stays as it is. In the plug its lines are those of the diagram.

## Main definitions

* `SeibergWitten.HeegaardPlug.Realisation`: these fields.
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T : ℝ}

/-- An exact field on `M` that is the one of the ellipsoid `E` outside the plug `P`, and in the plug
belongs to `dt` plus `u` times the one-form of `P`. -/
structure Realisation (E : Ellipsoid o' T) (P : Plug o ι a b c μ β) (u : ℝ) (thin : Set (S × ℝ))
    extends ExactField o where
  /-- The handles. Off them the field has length one. -/
  handles : Set M
  /-- The tube about the short orbit. -/
  short : LinearTube frame
  /-- The tube about the long orbit. -/
  long : LinearTube frame
  /-- The scale of the metric at the zeros. -/
  scale : ℝ
  /-- The size of the balls about the zeros in the coordinates of `P`. -/
  size : ℝ
  /-- Coordinates at the zeros at which the lines of `a` begin. -/
  lower : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M
  /-- Coordinates at the zeros at which the lines of `b` end. -/
  upper : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M
  form_core (x : M) (hx : x ∈ core β P.outer) (v : EuclideanSpace ℝ (Fin 3)) :
    form x (fun _ => v) = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v) + u * P.form x (fun _ => v)
  form_outer (x : X) (hx : x ∉ β '' cylinder 1 0 3) (v : EuclideanSpace ℝ (Fin 3)) :
    form (P.outer x) (fun _ => mfderiv (𝓡 3) (𝓡 3) P.outer x v) = E.form x (fun _ => v)
  leftMul_outer (x : X) (hx : x ∈ P.outer.source) (hx' : x ∉ β '' cylinder (2 / 3) (2 / 3) (7 / 3))
    (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    let D : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 3) :=
      Prod.map id (mfderiv (𝓡 3) (𝓡 3) P.outer x)
    leftMul toExactField.isFrame field (P.outer x) (D w) = D (leftMul E.isFrame E.field x w)
  leftMul_strip (q : S × ℝ) (hq : q ∈ P.strip.source) (ht : q.2 ∈ Ioo (3 / 4) (9 / 4))
    (h : q ∉ thin) (w : ℂ) :
    let D (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (w, (0 : ℝ))
    leftMul toExactField.isFrame field (P.strip q) (0, D w) = (0, D (I * w))
  isClosed_handles : IsClosed handles
  handles_subset : handles ⊆ interior (core β P.outer) ∩ P.time ⁻¹' Ioo (3 / 4) (9 / 4)
  strip_preimage_handles : P.strip.source ∩ P.strip ⁻¹' handles ⊆ thin
  dotProduct_self (x : M) (hx : x ∈ core β P.outer) (h : x ∉ handles) : field x ⬝ᵥ field x = 1
  mfderiv_time (x : M) (hx : x ∈ core β P.outer) (h : x ∉ handles) (v : Fin 3 → ℝ) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x (toExactField.vector v x)) = field x ⬝ᵥ v
  scale_pos : 0 < scale
  size_pos : 0 < size
  isFlatZero_lower (i : Fin g) : toExactField.IsFlatZero 1 scale (lower i)
  isFlatZero_upper (i : Fin g) : toExactField.IsFlatZero (-1) scale (upper i)
  lower_apply (i : Fin g) (p : ℂ × ℝ) (hp : p ∈ (lower i).source) :
    size • p ∈ (P.lower i).source ∧ lower i p = P.lower i (size • p)
  upper_apply (i : Fin g) (p : ℂ × ℝ) (hp : p ∈ (upper i).source) :
    size • p ∈ (P.upper i).source ∧ upper i p = P.upper i (size • p)
  balls_subset (i : Fin g) : (lower i).target ∪ (upper i).target ⊆ handles
  short_apply (t : ℝ) : short (t, 0) = P.outer (E.short (t, 0))
  long_apply (t : ℝ) : long (t, 0) = P.outer (E.long (t, 0))
  field_short (p : ℝ × ℂ) (hp : ‖p.2‖ < short.radius) : field (short p) = ![1, 0, 0]
  field_long (p : ℝ × ℂ) (hp : ‖p.2‖ < long.radius) : field (long p) = ![1, 0, 0]
  short_period : short.period = 1
  long_period : long.period = T
  short_shear (t : ℝ) : short.shear t = 0
  long_shear (t : ℝ) : long.shear t = 0
  short_rotation : ∃ k : ℤ, ∀ t, short.rotation t = 2 * π * (1 / T + k)
  long_rotation : ∃ k : ℤ, ∀ t, long.rotation t = 2 * π * (1 + k / T)

end SeibergWitten.HeegaardPlug
