/-
The late sheets of the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.SmallSection

/-!
# The late sheets tend to the short orbit

The surface of a holomorphic disc that meets the basepoint has sheets which tend to the short orbit
of the plug at late times. So each point of this orbit is a limit of points of the surface, when the
surface is moved back in time.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_tendsto_short`.
-/

open Filter HeegaardFloer Manifold Set Topology
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

/-- **The late sheets** of the surface of a disc tend to the short orbit. -/
theorem AlignedField.RigidSurface.exists_tendsto_short {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {f : ℂ → SymmetricProductSpace S g}
    {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
    {k m n : ℕ} {σ₀ : Option ℂ} (R : N.RigidSurface K κ ℓ C η f u G₁ G₂ x k m n δ₁ η₁ σ₀)
    (hk : k = 0) (hm : m ≠ 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (t t' : ℝ) : ∃ p : ℕ → ℝ × M,
      Tendsto p atTop (𝓝 (t, F.short (t', 0))) ∧
        ∀ᶠ i in atTop, ((p i).1 + s i, (p i).2) ∈ N.surfaceWith f R.curve σ₀ := by
  subst hk
  obtain ⟨z, hz, h1⟩ := VortexEnd.IsSheetedEnd.exists_tendsto_zero R.hasSurface.isSheetedEnd_right
    (i := ()) hm t'
  have h2 : Tendsto (fun i => t + s i) atTop atTop := tendsto_atTop_add_const_left _ _ hs
  have h3 := (F.short.contMDiffAt (p := (t', 0)) (by simpa using F.short.radius_pos)).continuousAt
  refine ⟨fun i => (t, F.short (t', z (t + s i))), tendsto_const_nhds.prodMk_nhds (h3.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (hz.comp h2))), ?_⟩
  filter_upwards [h2.eventually h1, (hz.comp h2).norm.eventually_lt_const (u := R.radius)
    (by simpa using R.radius_pos)] with i hi hi'
  rw [one_mul] at hi
  have h4 : F.short (t', z (t + s i)) ∉ R.ends := fun h => disjoint_left.1
    (R.hasSurface.disjoint_domain ()) (.inl h) ⟨(t', z (t + s i)), hi', rfl⟩
  obtain h5 | ⟨-, -, h5, -⟩ := (R.hasSurface.isMovingSectionAt (t + s i, F.short (t', z (t + s i)))
    h4).eventually_eq_zero_iff.self_of_nhds.1 hi
  exacts [h5, (h5 rfl).elim]

end SeibergWitten.HeegaardPlug
