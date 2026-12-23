/-
The sheets of several strips of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeSheets
import Canon.Lemmas.SeibergWitten.VortexSurface.WalledStrip

/-!
# The sheets of several strips

A holomorphic curve may consist of `g` strips with walls behind their edges. In a frame that
exchanges the strips near the left edge, functions on one wide strip with values in `ℂ^g` are normal
fields along all of them.

## Main definitions

* `SeibergWitten.VortexSurface.IsPageFrame`: frames for functions on several strips.
* `SeibergWitten.VortexSurface.AreStrips`: disjoint strips with walls.
* `SeibergWitten.VortexSurface.stripSheets`: the sheets of strips at the edges.
-/

open Complex Set
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

/-- The strip that has the component `j` of a vector near the edge `s`. -/
def stripIndex (τ : Fin g ≃ Fin g) (j : Fin g) (s : Bool) : Fin g := if s then j else τ.symm j

/-- Complex linear frames `G s` over the places `s` of the strip `[0, 1]`, for `g` strips. Near the
left edge the strip `i` has the component `τ i` of a vector, near the right edge the component `i`,
up to factors `a` that belong to the tangents of the edges. -/
structure IsPageFrame (τ : Fin g ≃ Fin g) (p : Fin g → ℂ) (ℓ K : ℝ) (a : Fin g → Bool → ℂ)
    (G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) : Prop where
  contDiff : ContDiff ℝ ∞ G
  smul_I (s : ℝ) (b : EuclideanSpace ℂ (Fin g)) : G s (I • b) = I • G s b
  bijective (s : ℝ) : Function.Bijective (G s)
  norm_le (s : ℝ) (b : EuclideanSpace ℂ (Fin g)) : ‖b‖ ≤ K * ‖G s b‖ ∧ ‖G s b‖ ≤ K * ‖b‖
  left (s : ℝ) (hs : s ≤ ℓ) (b : EuclideanSpace ℂ (Fin g)) (i : Fin g) :
    G s b i = a i false * b (τ i)
  right (s : ℝ) (hs : 1 - ℓ ≤ s) (b : EuclideanSpace ℂ (Fin g)) (i : Fin g) :
    G s b i = a i true * b i
  conj_left (i : Fin g) : conj (a i false) = a i false
  conj_right (i : Fin g) : p i * conj (a i true) = a i true

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Walled strips `F i` that are disjoint. In a wide strip the left edge of `F i` belongs to the
component `τ i`, the right one to the component `i`. Behind the places `x` the equation is that of
the walls, and they do not depend on the time. -/
structure AreStrips (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (v : ℝ → Y → Fin 3 → ℝ) (K κ h r : ℝ) (τ : Fin g ≃ Fin g) (p : Fin g → ℂ)
    (x q q' : Fin g → Bool → ℝ) (F : Fin g → ℂ → ℝ × Y) (E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ])
    (B : Fin g → Set ℝ) (m c : Fin g → ℂ → ℝ) (A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ) : Prop where
  isWalledStrip (i : Fin g) : IsWalledStrip he v K κ h r (p i) (F i) (E i) (B i) (m i) (c i) (A i)
    (A' i) (C i) (q (τ i) false) (q' (τ i) false) (1 - q' i true) (1 - q i true)
  eq_of_eq (i j : Fin g) (z z' : ℂ) (hz : z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r))
    (hz' : z'.re ∈ Ioo (q' (τ j) false - 2 * r) (q' j true + 2 * r)) (h : F i z = F j z') :
    i = j ∧ z = z'
  lt_place (i : Fin g) : q i false < x i false ∧ x i false ≤ 0 ∧ 1 ≤ x i true ∧ x i true < q i true
  exists_bound : ∃ M : ℝ, ∀ i z, z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r) →
    |m i z| ≤ M ∧ |c i z| ≤ M
  left (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioc (q' (τ i) false - 2 * r) (x (τ i) false)) :
    m i z = m i z.re ∧ ∀ b : ℂ, A i z b = I * b ∧ A' i z b = -b ∧
      C i z b = c i z * (b - conj b) - m i z * I * conj b
  right (i : Fin g) (z : ℂ) (hz : z.re ∈ Ico (x i true) (q' i true + 2 * r)) :
    m i z = m i z.re ∧ ∀ b : ℂ, A i z b = I * b ∧ A' i z b = -b ∧
      C i z b = c i z * (b - p i * conj b) + m i z * I * (p i * conj b)

/-- The sheets of strips `F i` near the edges. Functions are the fields `k i`, and `k' i` belong to
the values of the equation. -/
def stripSheets (τ : Fin g ≃ Fin g) (a : Fin g → Bool → ℂ) (F : Fin g → ℂ → ℝ × Y)
    (k k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (N : Fin g → ℂ → ℂ) (S : Fin g → ℂ → ℂ →L[ℝ] ℂ) :
    EdgeSheets Y g where
  point j s := F (stripIndex τ j s)
  field j s z := (k (stripIndex τ j s) z).comp (.mul ℝ ℂ (a (stripIndex τ j s) s))
  value j s z := (k' (stripIndex τ j s) z).comp (.mul ℝ ℂ (a (stripIndex τ j s) s))
  factor j s := N (stripIndex τ j s)
  term j s z := -(ContinuousLinearMap.mul ℝ ℂ (a (stripIndex τ j s) s)⁻¹).comp
    ((S (stripIndex τ j s) z).comp (.mul ℝ ℂ (a (stripIndex τ j s) s)))

end SeibergWitten.VortexSurface
