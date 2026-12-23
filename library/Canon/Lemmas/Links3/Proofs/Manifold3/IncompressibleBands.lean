/-
Bicollars of tori whose fundamental groups inject.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.TorusBands
import Canon.Published3.Manifold3.ThickenedTori

/-!
# Bands of incompressible tori

The proofs on cyclic surgery cut a 3-manifold along disjoint topological bicollars of tori whose
fundamental groups inject into that of the manifold.

## Main results

* `IncompressibleBands.isTorusBands_iff`: the condition on the tori is the official one.
* `IncompressibleBands.isThickenedTorusSystem_iff`: the official systems of thickened incompressible
  tori are the finite families of smooth bands.
-/

open Set Topology Function
open scoped Manifold ContDiff

namespace Published3.Links.IncompressibleBands

/-- The image of an embedding is injective on fundamental groups exactly when the embedding is. -/
theorem isPi1Injective_range_iff {T M : Type*} [TopologicalSpace T] [TopologicalSpace M]
    {f : C(T, M)} (hf : IsEmbedding f) :
    Manifold3.IsPi1Injective (range f) ↔ ∀ x, Injective (FundamentalGroup.map f x) := by
  let e := hf.toHomeomorph
  let i : C(range f, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have key (x : T) : Injective (FundamentalGroup.map f x) ↔
      Injective (FundamentalGroup.map i (e x)) := by
    have h : ⇑(FundamentalGroup.map f x) =
        FundamentalGroup.map i (e x) ∘ FundamentalGroup.map (e : C(T, range f)) x :=
      funext fun a => FundamentalGroup.map_comp_apply i (e : C(T, range f)) x a
    rw [h]
    exact Injective.of_comp_iff' _ (FundamentalGroup.map_homeomorph_bijective e x)
  exact ⟨fun h x => (key x).2 (h (e x)), fun h y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (key x).1 (h x)⟩

variable {M : Type} [TopologicalSpace M] {ι : Type} {b : ι → (Circle × Circle) × ℝ → M}

/-- The middles of bicollars are injective on fundamental groups in either sense. -/
theorem isPi1Injective_iff (hb : ∀ i, IsOpenEmbedding (b i)) (i : ι) :
    Manifold3.IsPi1Injective (b i '' {p | p.2 = 0}) ↔
      ∀ x, Injective (FundamentalGroup.map (Manifold3.CyclicSurgery.bandTorus (hb i) 0) x) := by
  have h : b i '' {p | p.2 = 0} = range (Manifold3.CyclicSurgery.bandTorus (hb i) 0) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, rfl, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), rfl, rfl⟩
  rw [h]
  exact isPi1Injective_range_iff ((hb i).isEmbedding.comp (isEmbedding_prodMkLeft 0))

/-- **Bands of tori.** Bands in the sense of the proofs are disjoint bicollars whose middles are
`π₁`-injective in the official sense. -/
theorem isTorusBands_iff : Manifold3.CyclicSurgery.IsTorusBands b ↔ (∀ i, IsOpenEmbedding (b i)) ∧
    (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) ∧
      ∀ i, Manifold3.IsPi1Injective (b i '' {p | p.2 = 0}) :=
  ⟨fun h => ⟨h.isOpenEmbedding, h.pairwise_disjoint, fun i =>
    (isPi1Injective_iff h.isOpenEmbedding i).2 (h.injective i)⟩, fun h => ⟨h.1, h.2.1, fun i =>
    (isPi1Injective_iff h.1 i).1 (h.2.2 i)⟩⟩

/-- **Systems of thickened incompressible tori** are the finite families of bands with a smooth
product structure. -/
theorem isThickenedTorusSystem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] :
    IsThickenedTorusSystem I b ↔ Manifold3.CyclicSurgery.IsTorusBands b ∧ Finite ι ∧
      ∀ i, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ (b i) := by
  rw [isTorusBands_iff]
  constructor
  · intro h
    have hi (i : ι) : Injective (b i) := fun p q hpq =>
      (Prod.ext_iff.1 (@h.injective (i, p) (i, q) hpq)).2
    exact ⟨⟨fun i => .of_continuous_injective_isOpenMap
      (h.isLocalDiffeomorph i).contMDiff.continuous (hi i) (h.isLocalDiffeomorph i).isOpenMap,
      fun i j hij => disjoint_left.2 (by
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        exact hij (Prod.ext_iff.1 (@h.injective (i, p) (j, q) hq.symm)).1), h.isPi1Injective⟩,
      h.finite, h.isLocalDiffeomorph⟩
  · rintro ⟨⟨he, hd, hp⟩, hf, hl⟩
    refine ⟨hf, hl, ?_, hp⟩
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hd hij) ⟨p, rfl⟩ ⟨q, h.symm⟩
    exact Prod.ext rfl ((he i).injective h)

end Published3.Links.IncompressibleBands
