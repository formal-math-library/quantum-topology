/-
Degrees of pairs near the generators of a plug, relative to monopoles.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Opposite
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PhaseDegree

/-!
# Degrees near the generators

Near each generator of a plug there is one monopole, up to gauge transformations. Its degree depends
on the gauge. So each pair near the generator has a number: the degree of the monopole in the gauge
in which it has the phase of the pair.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.IsReference`: the monopoles near the generators.
* `SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees`: the numbers of the pairs.
-/

open ContinuousLog Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) (Q : DataPath M) {J : Type*}
  (y : J → SymmetricProductSpace S g) (v : J → M → Fin 3 → ℝ) (ε r : ℝ)

/-- The spinor of `w` is that of a nondegenerate monopole near `q = [y j, k]` with `k < T`, for the
perturbation `r • v j` and the opposite orientation, divided by `√r`. The degree of the monopole is
`-δ`. -/
def IsReference (q : SymmetricProductSpace S g × ℕ) (w : MonopoleFloer.Field M) (δ : ℤ) : Prop :=
  q.2 < T ∧ ∃ j, y j = q.1 ∧ ∃ x ∈ F.labelSet Q.direction ε r q.1 q.2,
    (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • v j, 0)) h).IsNondegenerate x) ∧
      (Q.opposite.datum r).HasDegree x (-δ) ∧ w.2 = (√r)⁻¹ • x.2

/-- The numbers `E q z` are the degrees of the references for `q`, with the opposite sign, in the
gauge in which they have the phase of the pair `z` over `K`. A gauge transformation `γ` lowers the
degrees by `k γ`. Each phase changes them like some gauge transformation, by the number `e`, which
is additive for the phases of gauge transformations. -/
def HasLabelDegrees (K : Set S) (E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ) :
    Prop :=
  ∃ (k : (M → ℂ) → ℤ) (e : LogClasses K → ℤ), e 1 = 0 ∧
    (∀ γ ∈ gaugeGroup M, ∀ x m, IsSmoothField x → (Q.opposite.datum r).HasDegree x m →
      (Q.opposite.datum r).HasDegree (gaugeField (Q.opposite.datum r).isLocalFrameOn
        (Q.opposite.datum r).field γ x) (m - k γ)) ∧
    (∀ φ, (∃ γ ∈ gaugeGroup M, e φ = k γ) ∧ ∀ γ ∈ gaugeGroup M,
      e (logClass K (fun p => γ (F.page (p, 3 / 2))) * φ) = k γ + e φ) ∧
    ∀ q z w, F.IsClear Q.direction K z → F.IsClear Q.direction K w →
      (∀ δ, F.IsReference Q y v ε r q w δ → E q z = δ + e (F.phaseClass Q.direction K z w)) ∧
      ∀ γ ∈ gaugeGroup M, F.phaseClass Q.direction K z w =
        logClass K (fun p => γ (F.page (p, 3 / 2))) → E q z = E q w + k γ

end SeibergWitten.HeegaardPlug.PlugField
