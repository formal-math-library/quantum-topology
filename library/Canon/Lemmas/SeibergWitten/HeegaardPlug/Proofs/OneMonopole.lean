/-
Monopoles near a generator of a Heegaard diagram are gauge transforms of each other.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OneMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniqueMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantData

/-!
# Gauge transforms of monopoles near a generator

For large multiples of the fields of a plug there is one monopole near each generator, up to gauge.
We state this for two given monopoles, in any frame that has the right directions.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_hasOneMonopole_of_isStill`: still fields.
* `SeibergWitten.HeegaardPlug.exists_holds_hasOneMonopole_turn`: the fields of a turn.
-/

open Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

variable (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
include hD hz hF hcl hv hwind hm hm1 hw hA

/-- **One monopole near each generator**, for still fields. -/
theorem exists_holds_hasOneMonopole_of_isStill (hE : IsGenericDiagram E) (ht : (F 0).HasTime) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (x : E.spinGenerators s) (x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x' j) ∈ points x.1.1) →
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G₀ : ExactField (-o)) Q,
      N.IsStill η x' G → G₀.frame = N.frame → G₀.form = (F n).form → IsFieldPath Q G₀ →
      N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ᶠ r in atTop, ∀ k : ℕ, k < T →
        (F n).HasOneMonopole m ε₁ r x.1.1 k G := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_exists_monopole_of_isStill (s := s) hE hD hz hF hcl ht hv
    hwind hm hm1 hw hA
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine x x' hx' => (h ε₁ hε₁ hfine x x' hx').mono
    fun {n _ _ _ _} η N _ h G G₀ Q hG hG₀ hf hQ hfit hQm hs => ?_⟩
  subst hQm
  filter_upwards [h G G₀ Q hG hG₀ hf hQ hfit rfl hs] with r hr k hk
  obtain ⟨z, -, -, h1⟩ := hr k hk
  refine PlugField.hasOneMonopole_of_forall (Q := Q.opposite) (v := r) (funext₂ fun i y => ?_) hm1
    h1
  change -Q.frame r i y = _
  rw [hQ.frame_eq, hG₀, hG.frame_eq]

/-- **One monopole near each generator**, for the fields of a turn about a handle. -/
theorem exists_holds_hasOneMonopole_turn : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (y : E.spinGenerators s) (x : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x j) ∈ points y.1.1) → ∀ j,
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G₀ G₁ : ExactField (-o)) Q,
      G.frame = N.frame → IsFieldPath Q G → N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → N.IsStill η x G₀ →
      N.IsStill η (Function.update x j (x j + w)) G₁ → ∀ ζ Θ K K',
      N.IsTurnWay y.1.1 x j ζ G G₀ G₁ Θ K K' → ∀ u ∈ Icc (0 : ℝ) 6, ∀ᶠ r in atTop,
        ∀ k : ℕ, k < T → (F n).HasOneMonopole m ε₁ r y.1.1 k (K (u, 0)) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_exists_monopole_turn (s := s) hD hz hF hcl hv hwind hm hm1 hw
    hA
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine y x hx j => (h ε₁ hε₁ hfine y x hx j).mono
    fun {n _ _ _ _} η N _ h G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK u hu => ?_⟩
  have hm0 (y : Y) : m y ≠ 0 := fun h => by simpa [h] using hm1 y
  filter_upwards [h G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK K (u, 0) (.inl ⟨rfl, hu, rfl⟩)]
    with r hr k hk
  obtain ⟨X, hX, rfl, hXf⟩ := hK.isVariantFamily.exists_dataPath hm hm0 r
  obtain ⟨z, -, -, h1⟩ := hr k hk X ⟨rfl, fun p => ⟨hX p, hXf p⟩⟩
  have h2 : (X.datum (u, 0)).perturbation = fun _ => (r • (K (u, 0)).field, 0) :=
    funext fun _ => Prod.ext (hXf (u, 0)) rfl
  exact PlugField.hasOneMonopole_of_forall (hX (u, 0)) hm1 (h2 ▸ h1)

end SeibergWitten.HeegaardPlug
