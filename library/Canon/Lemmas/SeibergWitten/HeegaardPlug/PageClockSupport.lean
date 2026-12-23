/-
Where the clocks of a page are in a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeUnit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSolutions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStillSet

/-!
# The supports of the clocks of a page

The surface of a generator and a page outside the plug has two clocks. They are near the page, so
they meet neither the handles of the plug nor the lines of the generator.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsPage.disjoint_tsupport`
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsPage.notMem_tsupport`
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exchangeUnit_eq`: off the handles the
  direction of a moving field is the one which belongs to the exchange.
-/

open Complex Metric SeibergWitten.MovingPath SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin thin' : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {u : (y : M) → TangentSpace (𝓡 3) y} {k : ℕ} {δ₁ η₁ : ℝ}

section Page

variable {K κ ℓ η : ℝ} {C : ℕ → ℝ} {G : ExactField o} {x : SymmetricProductSpace S g}
  {F' : PlugField o ι a b c thin' T L} {X : F'.PageDisc} {O : Set (ℝ × M)}
  {R : N.RigidSurface K κ ℓ C η (fun _ => x) u G G x k (k + 1) 2 δ₁ η₁ (some X.time)}
  {x' : Fin g ⊕ Fin g → ℝ} {Z : X.Clocks O} (hR : R.IsPage x' Z) (hT : 0 < T)
  (hO : ∀ p ∈ O, ∃ z : ℂ, z.im ∈ Ioo (5 / 2) (T + 1 / 2) ∧ F.winding p.2 = exp (2 * π / T * z))
  (hA : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
    F.winding y = exp (2 * π / T * (t * I)))
include hR hO

/-- The clocks of a page are at the times outside the plug. -/
theorem RigidSurface.IsPage.exists_mem_slice {i : Fin 2} {y : M} (hy : y ∈ tsupport (R.test i)) :
    ∃ t ∈ Ioo (5 / 2) (T + 1 / 2), y ∈ F.slice t := by
  rw [hR.test_eq] at hy
  have h1 : (tsupport (Z.weight i.castSucc).1).Nonempty := by
    by_contra h1
    rw [not_nonempty_iff_eq_empty, tsupport_eq_empty_iff] at h1
    refine Z.linearIndependent.ne_zero i ?_
    simp [clockDensity, h1]
  obtain ⟨t, ht⟩ := h1
  obtain ⟨z, hz, h2⟩ :=
    hO (t, y) (Z.prod_subset i.castSucc ⟨ht, tsupport_gradientForm_subset _ _ _ hy⟩)
  exact ⟨z.im, hz, PlugField.mem_slice_of_mem_plane (p := (0, y))
    (PlugField.mem_plane_iff.2 (by simpa using h2))⟩

include hT hA

/-- **The clocks of a page do not meet the handles.** -/
theorem RigidSurface.IsPage.disjoint_tsupport (i : Fin 2) : Disjoint (tsupport (R.test i)) A :=
  disjoint_left.2 fun _ hy =>
    let ⟨_, ht, h⟩ := hR.exists_mem_slice hO hy
    F.notMem_of_mem_slice hT hA ht h

/-- **The clocks of a page do not meet the lines of the generator.** -/
theorem RigidSurface.IsPage.notMem_tsupport (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 2))
    (hB : H.radius 0 < B) (i : Fin 2) {p : ℝ × M} (hp : p ∈ N.surface (fun _ => x) R.curve) :
    p.2 ∉ tsupport (R.test i) := fun hy =>
  let ⟨_, ht, h⟩ := hR.exists_mem_slice hO hy
  R.isGuided.notMem_slice hμ hε hB hA hT ht hp h

end Page

/-- **Off the handles the direction of the moving field is that of the exchange.** -/
theorem SolvableSurface.exchangeUnit_eq {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {G₁ G₂ : ExactField o}
    {m n : ℕ} (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) (hB : 1 / 10 < B) {y : M}
    (hy : y ∉ R.ends) (hyA : y ∉ A) (t : ℝ) : N.exchangeUnit (R.field t).field y = R.unit t y := by
  have h := R.isFilled t
  rw [exchangeUnit_congr (h.pos y) (h.field_eq y hy), exchangeUnit, h.dotProduct_self,
    N.zeroCutoff_eq_one fun j hj => hyA (N.handle_subset j ?_), Real.sqrt_one, div_one, one_smul]
  obtain ⟨p, hp, rfl⟩ := hj
  exact (N.handle j).map_source ((N.isScaled j).source_eq ▸ ball_subset_ball hB.le hp)

end SeibergWitten.HeegaardPlug.AlignedField
