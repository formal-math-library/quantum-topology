/-
The explicit pair at rest where two lines in a plug exchange their fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeRoom
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PairBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceStarts

/-!
# The pair in an exchange

Near the zeros of the field and on the rays of the handles, the explicit pairs of all lines in a
plug are nearly the same. So one pair at rest may serve for all of them where two copies exchange
their fields. We choose such a pair. In the coordinates of a handle it depends only on the kind of
the handle and on the direction of the spinors.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsRaySection`: sections that are explicit
  near the rays.
* `SeibergWitten.HeegaardPlug.AlignedField.AgreesInExchange`: pairs that are equal to a given one
  where two copies exchange their fields.
* `SeibergWitten.HeegaardPlug.AlignedField.IsExchangePair`: pairs that serve for all surfaces.
* `SeibergWitten.HeegaardPlug.AlignedField.exchangePair`: one of them.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.AgreesInExchange.eq`: the pairs of two lines are equal in
  handles of one kind.
-/

open Metric Real Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)

/-- **The pairs `(A' ρ, φ' ρ)` are `E` in the exchange**: around the places where two copies
exchange their fields they are at rest, and in the coordinates of a handle they depend only on the
kind of the handle and on the direction `n` of the spinors at its zero. -/
def AlignedField.AgreesInExchange
    (E : Bool → (Fin 3 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] × ℍ[ℝ]) (n : M → Fin 3 → ℝ)
    (A' φ' : ℝ → ℝ → M → ℍ[ℝ]) : Prop :=
  ∀ (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)), s.roomPart p = 1 → ∀ ρ t,
    (A' ρ t (N.handle j p), φ' ρ t (N.handle j p)) = E j.isLeft (n (N.handle j 0)) ρ p

variable {N s}

/-- **The pairs of two lines are equal** where they exchange their fields, in handles of one kind
where the spinors have the same direction. -/
theorem AlignedField.AgreesInExchange.eq
    {E : Bool → (Fin 3 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] × ℍ[ℝ]} {n n' : M → Fin 3 → ℝ}
    {A₁ φ₁ A₂ φ₂ : ℝ → ℝ → M → ℍ[ℝ]} (h : N.AgreesInExchange s E n A₁ φ₁)
    (h' : N.AgreesInExchange s E n' A₂ φ₂) {i j : Fin g ⊕ Fin g} (hij : i.isLeft = j.isLeft)
    (hn : n' (N.handle j 0) = n (N.handle i 0)) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B)
    (hc : cos (N.exchangeAngle s (N.handle i p)) ≠ 0) (ρ t : ℝ) :
    A₂ ρ t (N.handle j p) = A₁ ρ t (N.handle i p) ∧
      φ₂ ρ t (N.handle j p) = φ₁ ρ t (N.handle i p) := by
  have h1 : s.exchangeBox p ≠ 0 := fun h1 => hc <| by
    rw [N.exchangeAngle_handle s i hp, h1, sub_zero, mul_one, cos_pi_div_two]
  have h2 := s.mem_of_mem_tsupport (subset_tsupport _ h1)
  have h3 := (s.eventually_roomPart_eq_one h2.1 h2.2).self_of_nhds
  have h4 := h' j p h3 ρ t
  rw [hn, ← hij, ← h i p h3 ρ t] at h4
  exact Prod.ext_iff.1 h4

variable [MeasurableSpace M] [BorelSpace M]

/-- **The section `σ` of the surface `R` is explicit near the rays** of the handles, in tubes of the
radius `b`. Elsewhere in the boxes about the rays the section of `R` is larger than `ε'`, off the
set where nothing moves and where the field is flat. -/
structure AlignedField.SolvableSurface.IsRaySection
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
    (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) (s : FineScale w d) (ε' b : ℝ)
    (σ P B : ℝ → M → ℍ[ℝ]) : Prop where
  eventually_eq (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ s.roomBox)
    (hl : s.start + s.room + 3 / 2 ≤ p 0) (hw : p 1 ^ 2 + p 2 ^ 2 ≤ b ^ 2) :
    ∀ᶠ y in 𝓝 (N.handle j p), ∀ t,
      σ t y = N.raySection (N.axisSpinor (direction he u)) (direction he u) R.unit t y ∧ P t y = 0 ∧
        B t y = N.raySpinor (N.axisSpinor (direction he u)) (direction he u) R.unit t y
  lt_norm (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ s.roomBox)
    (hp' : ¬(p 0 ∈ Icc (-1 / 4) (s.start + s.room + 3 / 2) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 64))
    (hw : s.start + s.room + 3 / 2 ≤ p 0 → b ^ 2 < p 1 ^ 2 + p 2 ^ 2)
    (hy : N.handle j p ∉ R.still.carrier) (t : ℝ) : ε' < ‖R.σ t (N.handle j p)‖

variable [T2Space M] [CompactSpace M] (N s) (f : ℂ → ℝ)

/-- **The pairs `E` serve for all surfaces** with room for the scale `s`: the explicit pairs along
such a surface may be changed to `E` where two copies exchange their fields. Between times where the
pairs are equal, the changed pairs are equal, too. -/
def AlignedField.IsExchangePair
    (E : Bool → (Fin 3 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] × ℍ[ℝ]) : Prop :=
  ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
    {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁}, R.HasRoom s →
    (∀ j, ∀ y ∈ (N.core (s.right + s.room) j).target, ∀ i, e i y = N.frame i y) →
    N.IsFitting (direction he u) → ∀ {l ε' S r b K τ C d : ℝ} {σ P B : ℝ → M → ℍ[ℝ]}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {A' φ' : ℝ → ℝ → M → ℍ[ℝ]},
    0 < ε' → 4 * r < R.radius → R.IsSection l ε' S r σ P B d foot R' →
    R.IsRaySection s ε' b σ P B →
    R.AreStarts f (pairBound M g f) l ε' S r K τ C σ P B A' φ' →
    ∃ (A'' φ'' : ℝ → ℝ → M → ℍ[ℝ]) (C' : ℝ),
      R.AreStarts f (pairBound M g f) l ε' S r K τ C' σ P B A'' φ'' ∧
      (∀ ρ t t', A' ρ t = A' ρ t' → A'' ρ t = A'' ρ t') ∧
      (∀ ρ t t', φ' ρ t = φ' ρ t' → φ'' ρ t = φ'' ρ t') ∧
      N.AgreesInExchange s E (direction he u) A'' φ''

open Classical in
/-- **The pair in an exchange**: one pair that serves for all surfaces. -/
def AlignedField.exchangePair :
    Bool → (Fin 3 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] × ℍ[ℝ] :=
  if h : ∃ E, N.IsExchangePair s f E then h.choose else 0

variable {N s f}

theorem AlignedField.isExchangePair (h : ∃ E, N.IsExchangePair s f E) :
    N.IsExchangePair s f (N.exchangePair s f) := by
  rw [exchangePair, dif_pos h]
  exact h.choose_spec

end SeibergWitten.HeegaardPlug
