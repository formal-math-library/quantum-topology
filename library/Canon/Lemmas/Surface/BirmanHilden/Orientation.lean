/-
Orientation of a lift and of the map of the sphere below it.
-/
import Canon.Lemmas.Surface.BirmanHilden.Deck
import Canon.Lemmas.Topology.SphereIsotopyLocalSign

/-!
# Lifts and orientation

Let `q` be the double covering of the sphere branched at the marked points by a connected oriented
surface `S`.  Off the branch points `q` is a local homeomorphism of surfaces, and its local sign
is the same at all points, as these form a connected set.  Hence a homeomorphism of `S` over a
homeomorphism `g` of the sphere has the same local sign as `g`: it preserves the orientation of
`S` exactly when `g` is isotopic to the identity.

## Main results

* `Surface.BirmanHilden.IsBranchedOver.isotopicB_refl_iff`: the statement above.
-/

open OnePoint Set Filter Topology Module
open scoped Manifold unitInterval ComplexConjugate

noncomputable section

namespace Surface.BirmanHilden

open Manifold

variable {n : ℕ} {S : Type*} [TopologicalSpace S] {q : S → OnePoint ℂ}

omit [TopologicalSpace S] in
/-- An unmarked point is finite. -/
theorem IsBranchedOver.apply_ne_infty {x : S} (hx : q x ∉ branchSet n) : q x ≠ ∞ := fun h =>
  hx (h.symm ▸ mem_insert _ _)

/-- The part over the unmarked points is open and preconnected. -/
theorem IsBranchedOver.isOpen_isPreconnected_over (hq : IsBranchedOver n q) :
    IsOpen (q ⁻¹' (branchSet n)ᶜ) ∧ IsPreconnected (q ⁻¹' (branchSet n)ᶜ) := by
  have := pathConnectedSpace_over hq
  have h : q ⁻¹' (branchSet n)ᶜ =
      Prod.fst '' (Prod.map q (id : ℝ → ℝ) ⁻¹' (lineBranch n)ᶜ) := by
    ext x
    exact ⟨fun hx => ⟨(x, 0), fun h => hx h.1, rfl⟩,
      by rintro ⟨y, hy, rfl⟩ h; exact hy ⟨h, mem_univ _⟩⟩
  refine ⟨?_, h ▸ (isPathConnected_iff_pathConnectedSpace.2 this).isConnected.isPreconnected.image
    _ continuous_fst.continuousOn⟩
  rw [h]
  exact isOpenMap_fst _ (BranchedCover.isOpen_preimage_compl hq)

/-- Near a point over an unmarked point `q` is injective. -/
theorem IsBranchedOver.exists_isOpen_injOn (hq : IsBranchedOver n q) {x : S}
    (hx : q x ∉ branchSet n) : ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ q ⁻¹' (branchSet n)ᶜ ∧ InjOn q U := by
  have hc : IsCoveringMapOn (Prod.map q (id : ℝ → ℝ)) (lineBranch n)ᶜ := fun b hb =>
    (hq.1 b hb).to_isEvenlyCovered_preimage
  obtain ⟨e, he, hqe⟩ := hc.isLocalHomeomorphOn (x, 0) fun h => hx h.1
  refine ⟨q ⁻¹' (branchSet n)ᶜ ∩ {y | (y, (0 : ℝ)) ∈ e.source}, hq.isOpen_isPreconnected_over.1.inter
    (e.open_source.preimage (by fun_prop)), ⟨hx, he⟩, inter_subset_left, fun a ha b hb hab => ?_⟩
  have h := e.injOn ha.2 hb.2 (by rw [← hqe]; exact Prod.ext hab rfl)
  exact congrArg Prod.fst h

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]

/-- **Orientation of lifts.**  A homeomorphism of the connected oriented surface over a
homeomorphism `g` of the sphere preserves orientation exactly when `g` is isotopic to the
identity. -/
theorem IsBranchedOver.isotopicB_refl_iff [PreconnectedSpace S] (hq : IsBranchedOver n q)
    (o : Orientation (𝓡 2) S) (f : S ≃ₜ S) (g : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hfg : ∀ x, q (f x) = g (q x)) :
    g.IsotopicB (Homeomorph.refl _) ↔ o.HomeomorphPreserves o f := by
  obtain ⟨x, hx⟩ := hq.surjective (basePoint n : OnePoint ℂ)
  have hxB : q x ∉ branchSet n := hx ▸ (basePoint n).2
  have hfxB : q (f x) ∉ branchSet n := by
    rw [hfg, ← hq.image_branchSet f g hfg, g.injective.mem_set_image]
    exact hxB
  refine (o.homeomorphPreserves_iff_isotopicB_refl hq.continuous_fun
    hq.isOpen_isPreconnected_over.1 hq.isOpen_isPreconnected_over.2
    (fun y hy => IsBranchedOver.apply_ne_infty hy) (fun y hy => ?_) f g hfg hxB hfxB).symm
  obtain ⟨U, hU, hyU, -, hUi⟩ := hq.exists_isOpen_injOn hy
  exact ⟨U, hU.mem_nhds hyU, hUi⟩

end Surface.BirmanHilden

end
