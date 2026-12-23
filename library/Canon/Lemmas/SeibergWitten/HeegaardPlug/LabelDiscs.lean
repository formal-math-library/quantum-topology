/-
The label of a stationary solution on a manifold with a Heegaard plug does not depend on the discs.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VacuumLimit

/-!
# Labels for all fine discs

A stationary solution is near a generator of the Floer complex of a Heegaard diagram, if its zeros
lie in small discs about the points of the generator. For large perturbations it does not matter how
small the discs are.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_hasLabel_of_isFine`: other discs.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.eventually_hasLabel_of_isFine`: families of
  solutions.
-/

open Filter HeegaardFloer Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace
open SeibergWitten.LargeField (IsPath IsVacuumData)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField.IsVariant

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ ε ε' C : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o} {y : SymmetricProductSpace S g}
  {k : ℕ} {n : M → Fin 3 → ℝ} {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ}
  (hD : IsPlugDiagram a b c T) (h : F.IsVariant A G E μ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
  (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
  (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)
  (hWi : Integrable W (frameVolume G.frame)) (hε : F.IsFine ε) (hε' : F.IsFine ε')
  (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))

include hD h hn hn1 hW hWi hε hε' hy

/-- **The label of a stationary solution does not depend on the size of the discs**, for large
perturbations. -/
theorem exists_hasLabel_of_isFine : ∃ R, ∀ r ≥ R, ∀ x,
    IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r (fun _ => x) →
    VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
      (fun y k => G.form y fun _ => G.frame k y) W x ≤ C →
    F.HasLabel n ε y k x → F.HasLabel n ε' y k x := by
  by_contra! h0
  choose r hr x hx hE hxy hxy' using fun i : ℕ => h0 (i + 1)
  obtain ⟨P, φ, hφ, rfl, N, B, K, Λ, hΛ⟩ := h.exists_hasCurrent hn hn1 hW hWi hr hx hE
    (U := hyperfilter ℕ) Nat.hyperfilter_le_atTop
  obtain ⟨y', hy', k', -, -, -, h1⟩ := hΛ.exists_hasLabel_of_outside hD h fun z hz =>
    hΛ.hasMultiplicity_outside hD h hε (fun i => ⟨y, hy, k, hxy (φ i)⟩) hz
  obtain ⟨i, h2, h3⟩ := ((h1 ε hε).and (h1 ε' hε')).exists
  obtain ⟨rfl, rfl⟩ := h.eq_of_hasLabel hD hn hn1 hε (hx (φ i)).smooth hy hy' (hxy (φ i)) h2
  exact hxy' (φ i) h3

/-- **A family of monopoles near a generator** has its label for all fine discs. -/
theorem eventually_hasLabel_of_isFine {x : ℝ → MonopoleFloer.Field M} (hx : ∀ᶠ r in atTop,
      IsStationary G.isFrame (fun y => G.vector (n y) y) (fun _ => (r • G.field, 0)) (x r) ∧
      VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
        (fun y k => G.form y fun _ => G.frame k y) W ((x r).1, (√r)⁻¹ • (x r).2) ≤ C ∧
      F.HasLabel n ε y k ((x r).1, (√r)⁻¹ • (x r).2)) :
    ∀ᶠ r in atTop, F.HasLabel n ε' y k ((x r).1, (√r)⁻¹ • (x r).2) := by
  obtain ⟨R, hR⟩ := exists_hasLabel_of_isFine hD h hn hn1 hW hWi hε hε' hy (k := k) (C := C)
  filter_upwards [hx, eventually_ge_atTop R, eventually_gt_atTop 0] with r ⟨h1, h2, h3⟩ hr hr0
  have h4 : (fun _ => (r • G.field, 0)) = LargeField.perturbation G.field 0 r :=
    funext fun _ => Prod.ext (sub_zero _).symm rfl
  exact hR r hr _ (LargeField.isPath_of_isStationary hr0 (h4 ▸ h1)) h2 h3

end SeibergWitten.HeegaardPlug.PlugField.IsVariant
