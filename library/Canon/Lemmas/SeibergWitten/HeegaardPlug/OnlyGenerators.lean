/-
The only generator near a generator of the Heegaard diagram, for late data.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LateData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSet

/-!
# The only generator near a generator

If there is one monopole near a generator of the Floer complex of the Heegaard diagram, up to gauge
transformations, and it is nondegenerate, then late data have one generator there.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.hasOnly`
-/

open Filter HeegaardFloer Manifold MonopoleFloer Set SymmetricProductSpace
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **One monopole near a generator** gives one generator with its label, for late data. -/
theorem PlugField.hasOnly {P : DataPath M V} {C : Set V} {m : M → Fin 3 → ℝ} {ε r a₀ κ γ η E h : ℝ}
    {D : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ} {J : Type*}
    {y : J → SymmetricProductSpace S g} {β : V → ℝ}
    (hP : P.HasClusters C (F.gradedSet m ε r a₀ D y) a₀ κ β γ η E h) {p : V} (hp : p ∈ C) {j : J}
    {k : ℕ} (hk : F.action (y j) + k ≤ a₀) {z : MonopoleFloer.Field M}
    (hz : z ∈ F.labelSet m ε r (y j) k) (hzP : (P.datum p).IsNondegenerate z)
    (hu : ∀ x ∈ F.labelSet m ε r (y j) k, IsStationary (P.isLocalFrameOn p) (P.datum p).field
      (P.datum p).perturbation x → ∃ γ ∈ gaugeGroup M,
        gaugeField (P.isLocalFrameOn p) (P.datum p).field γ z = x)
    {σ : SignSystem (fun q : J × ℕ => F.action (y q.1) + q.2) a₀}
    (hσ : ∀ {q}, P.TendsTo p q → ∀ᶠ i in atTop,
      ∀ X : (P.datum p).LabelledDatum (F.gradedSet m ε r a₀ D y) a₀, X.perturbation = q i →
        ∀ g, X.label g = (j, k) → ∃ μ : ℤˣ, σ _ _ X g μ) :
    P.HasOnly (F.gradedSet m ε r a₀ D y) (j, k) σ p :=
  hP.hasOnly hp (m := ⟨(j, k), -D (y j, k) (z.1, (√r)⁻¹ • z.2)⟩) hzP ⟨hk, hz, (neg_neg _).symm⟩
    (fun x hx l hl hlm => hu x (by
      obtain ⟨l, i⟩ := l
      subst hlm
      exact hl.2.1) hx) hk hσ

end SeibergWitten.HeegaardPlug
