/-
Maps read in given coordinates.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Sum

/-!
# Maps read in given coordinates

A map of an oriented manifold into a space is read at a point by the coordinates `ι` on a domain
when near the point it is `ι` after an orientation-preserving local diffeomorphism into the
domain.  Points read by the same injective coordinates with the same value are joined by
transition maps.

## Main definitions

* `FarTopology.ConformalBlocks.Reads`.

## Main results

* `Reads.exists_transition`, `Reads.image_mem_nhds`, `Reads.inl`, `Reads.inr`.
-/

open Function Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X]
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Z : Type} [TopologicalSpace Z] [ChartedSpace H' Z]
  [IsManifold J 1 Z] {Y : Type}

/-- Near `x` the map `f` is `ι` after a positive local diffeomorphism taking `x` into `D`. -/
def Reads (o : Manifold.Orientation I X) (oZ : Manifold.Orientation J Z) (ι : Z → Y) (D : Set Z)
    (f : X → Y) (x : X) : Prop :=
  ∃ g : X → Z, g x ∈ D ∧ (∀ᶠ z in 𝓝 x, f z = ι (g z)) ∧
    IsLocalDiffeomorphAt I J ∞ g x ∧ o.PreservesAt oZ g x

namespace Reads

variable {o : Manifold.Orientation I X} {oZ : Manifold.Orientation J Z} {ι : Z → Y} {D : Set Z}
  {f : X → Y} {x y : X}

/-- The value lies over the domain. -/
theorem exists_eq (h : Reads o oZ ι D f x) : ∃ v ∈ D, f x = ι v := by
  obtain ⟨g, hg, he, -⟩ := h
  exact ⟨g x, hg, he.self_of_nhds⟩

/-- The domain of a reading may be enlarged. -/
theorem mono {D' : Set Z} (h : Reads o oZ ι D f x) (hD : D ⊆ D') : Reads o oZ ι D' f x := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hD hg, he⟩

/-- Near a read point the map takes neighbourhoods to neighbourhoods, when the coordinates do. -/
theorem image_mem_nhds [TopologicalSpace Y] (h : Reads o oZ ι D f x) (hD : IsOpen D)
    (hι : ∀ O, IsOpen O → O ⊆ D → IsOpen (ι '' O)) {s : Set X} (hs : s ∈ 𝓝 x) :
    f '' s ∈ 𝓝 (f x) := by
  obtain ⟨g, hg, he, hd, -⟩ := h
  have h1 : g '' (s ∩ {z | f z = ι (g z)}) ∈ 𝓝 (g x) := by
    rw [← hd.map_nhds_eq']
    exact image_mem_map (inter_mem hs he)
  obtain ⟨O, hO, hOo, hgO⟩ := mem_nhds_iff.1 (inter_mem h1 (hD.mem_nhds hg))
  rw [he.self_of_nhds]
  refine mem_of_superset ((hι O hOo fun v hv => (hO hv).2).mem_nhds (mem_image_of_mem ι hgO)) ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := (hO hv).1
  exact ⟨z, hz, hz'⟩

/-- **Two read points with one value are joined by a positive transition.** -/
theorem exists_transition (hx : Reads o oZ ι D f x) (hy : Reads o oZ ι D f y) (hι : InjOn ι D)
    (hxy : f x = f y) :
    ∃ φ : X → X, ContMDiffAt I I ∞ φ x ∧ φ x = y ∧ (∀ᶠ z in 𝓝 x, f (φ z) = f z) ∧
      o.PreservesAt o φ x := by
  obtain ⟨g, hg, he, hd, hp⟩ := hx
  obtain ⟨g', hg', he', hd', hp'⟩ := hy
  have e : g x = g' y := hι hg hg' (by rw [← he.self_of_nhds, ← he'.self_of_nhds, hxy])
  have h1 : (hd'.localInverse ∘ g) x = y := by
    rw [comp_apply, e]
    exact hd'.localInverse_left_inv hd'.localInverse_mem_target
  have hφ : ContMDiffAt I I ∞ (hd'.localInverse ∘ g) x :=
    ContMDiffAt.comp x (by rw [e]; exact hd'.localInverse_contMDiffAt) hd.contMDiffAt
  have h2 : ∀ᶠ z in 𝓝 x, g' (hd'.localInverse (g z)) = g z := by
    have h3 : ∀ᶠ w in 𝓝 (g x), g' (hd'.localInverse w) = w := by
      rw [e]
      exact hd'.localInverse_eventuallyEq_right
    exact hd.contMDiffAt.continuousAt.eventually h3
  have h4 : ∀ᶠ z in 𝓝 x, f (hd'.localInverse (g z)) = ι (g' (hd'.localInverse (g z))) := by
    have := hφ.continuousAt.tendsto
    rw [h1] at this
    exact this.eventually he'
  refine ⟨hd'.localInverse ∘ g, hφ, h1, ?_, ?_⟩
  · filter_upwards [he, h2, h4] with z a b c
    rw [comp_apply, c, b, a]
  · refine Manifold.Orientation.PreservesAt.of_comp_left (g := g') (o' := o) (o'' := oZ) ?_ ?_ ?_
      (hφ.mdifferentiableAt (by simp))
    · rw [h1]
      exact hp'
    · exact hp.congr_of_eventuallyEq (h2.mono fun z hz => hz.symm)
    · rw [h1]
      exact hd'.contMDiffAt.mdifferentiableAt (by simp)

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I 1 X']
  {o' : Manifold.Orientation I X'}

/-- A reading on the left summand. -/
theorem inl {f : X ⊕ X' → Y} (h : Reads o oZ ι D (f ∘ Sum.inl) x) :
    Reads (o.sum o') oZ ι D f (Sum.inl x) := by
  obtain ⟨g, hg, he, hd, hp⟩ := h
  refine ⟨Sum.elim g fun _ => g x, hg, ?_, ?_, ?_⟩
  · rw [← IsOpenEmbedding.inl.map_nhds_eq, eventually_map]
    exact he
  · exact isLocalDiffeomorphAt_comp_inl_iff.1 hd
  · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ x).1 hp

/-- A reading on the right summand. -/
theorem inr {f : X ⊕ X' → Y} {x : X'} (h : Reads o' oZ ι D (f ∘ Sum.inr) x) :
    Reads (o.sum o') oZ ι D f (Sum.inr x) := by
  obtain ⟨g, hg, he, hd, hp⟩ := h
  refine ⟨Sum.elim (fun _ => g x) g, hg, ?_, ?_, ?_⟩
  · rw [← IsOpenEmbedding.inr.map_nhds_eq, eventually_map]
    exact he
  · exact isLocalDiffeomorphAt_comp_inr_iff.1 hd
  · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ x).1 hp

end Reads

end FarTopology.ConformalBlocks

end
