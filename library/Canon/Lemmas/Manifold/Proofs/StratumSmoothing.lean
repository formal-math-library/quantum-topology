/-
A homeomorphism of a stratum becomes smooth after an isotopy of the ambient space.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Proofs.SmoothingStep
import Canon.Lemmas.Topology.ProductIsotopy

/-!
# Smoothing along a stratum

Let a stratum of a compact space be a smooth manifold of dimension at most three and let the space
be near it a product along the stratum.  Then a homeomorphism of the stratum to a smooth manifold
becomes a local diffeomorphism after an isotopy of the whole space that keeps all strata and rests
on a given closed set off the stratum and on a closed set near which nothing is to be done.

## Main definition

* `DecompositionSpace.SupportedIsotopy.Keeps.restrict`: the end of an isotopy on a kept set.

## Main result

* `Manifold.exists_isotopy_isLocalDiffeomorph_stratum`
-/

open Set Function Filter DecompositionSpace Topology
open scoped Manifold ContDiff

/-- The homeomorphism of a kept set at the end of an isotopy. -/
def DecompositionSpace.SupportedIsotopy.Keeps.restrict {X ι : Type*} [TopologicalSpace X]
    {O : Set X} {Φ : SupportedIsotopy X O} {D : ι → Set X} (h : Φ.Keeps D) (i : ι) : D i ≃ₜ D i :=
  (Φ.slice 1).subtype fun x => (h 1 i x).symm

namespace Manifold

/-- **Smoothing along a stratum.**  A homeomorphism `h` of a stratum `D i` of a compact space to a
smooth manifold of dimension at most three, a local diffeomorphism near the closed set `A`, becomes
a local diffeomorphism everywhere after an isotopy of the space that keeps the strata and rests on
`A` and on the closed set `F`, if the stratum is closed off `F` and the space is a product along
it. -/
theorem exists_isotopy_isLocalDiffeomorph_stratum {X ι N : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace N] {D : ι → Set X} {i : ι} {j : ℕ} (hj : j ≤ 3)
    [ChartedSpace (EuclideanSpace ℝ (Fin j)) (D i)] [IsManifold (𝓡 j) ∞ (D i)]
    [ChartedSpace (EuclideanSpace ℝ (Fin j)) N] [IsManifold (𝓡 j) ∞ N] {k : ℕ} {e : X → Fin k → ℝ}
    (he : Continuous e) (hei : Injective e) (h : D i ≃ₜ N) {F A P : Set X} (hF : IsClosed F)
    (hDF : IsClosed (D i ∪ F)) (hd : Disjoint (D i) F) (hloc : ∀ x ∈ D i, IsProductAlong (D i) D x)
    (hA : IsClosed A) (hP : IsClosed P) (hAP : A ⊆ interior P)
    (hPr : ∀ x : D i, (x : X) ∈ P → IsLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞ h x) :
    ∃ (Φ : SupportedIsotopy X (F ∪ A)ᶜ) (hΦ : Φ.Keeps D),
      IsLocalDiffeomorph (𝓡 j) (𝓡 j) ∞ (h ∘ hΦ.restrict i) := by
  -- near `x` the map `u` of the space is on the stratum a map that `h` makes smooth
  let reg (u : X → X) (x : X) : Prop := ∀ hx : x ∈ D i, ∃ φ : D i → D i,
    (∀ᶠ w in 𝓝 ⟨x, hx⟩, (φ w : X) = u w) ∧ IsLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞ (h ∘ φ) ⟨x, hx⟩
  have hreg : ∀ ⦃f g : X → X⦄ ⦃x : X⦄, f =ᶠ[𝓝 x] g → reg g x → reg f x := by
    intro f g x hfg hg hx
    obtain ⟨φ, hφ, hφd⟩ := hg hx
    refine ⟨φ, ?_, hφd⟩
    filter_upwards [hφ, continuous_subtype_val.continuousAt.eventually hfg] with w hw hw'
    exact hw.trans hw'.symm
  have hlocal : ∀ {O : Set X} {Φ : SupportedIsotopy X O} (hΦ : Φ.Keeps D) (x : D i),
      reg (Φ.slice 1) x → IsLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞ (h ∘ hΦ.restrict i) x :=
    fun hΦ x hx => by
      obtain ⟨φ, hφ, hφd⟩ := hx x.2
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq hφd ?_
      filter_upwards [hφ] with w hw
      exact congrArg h (Subtype.ext hw)
  have hsteps : HasStepsOff reg F D id := by
    refine hasStepsOff_of_product hDF hd (fun _ x hx hx' => absurd hx' hx) hloc
      fun Θ hΘ P R U hP hPr hR hU hRU => ?_
    obtain ⟨C, φ, hC, hCU, hφ⟩ := exists_isotopy_isLocalDiffeomorphAt hj ((hΘ.restrict i).trans h)
      hP (fun x hx => hlocal hΘ x (hPr x hx)) hR hU hRU
    exact ⟨C, φ, hC, hCU, fun g hg x hx hx' => ⟨hΘ.restrict i ∘ φ.slice 1,
      .of_forall fun w => congrArg (Θ.slice 1) (hg w).symm, hφ x hx⟩⟩
  obtain ⟨Φ, hΦ, hΦr⟩ := hsteps.exists_isotopy (he.isClosedEmbedding hei) hreg hF hA hP hAP
    fun x hx hxD => ⟨id, .of_forall fun _ => rfl, hPr ⟨x, hxD⟩ hx.1⟩
  exact ⟨Φ, hΦ, fun x => hlocal hΦ x (hΦr x (disjoint_left.1 hd x.2))⟩

end Manifold
