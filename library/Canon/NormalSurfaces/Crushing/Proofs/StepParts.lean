/-
The parts of a filling in a crushing step.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Fibres
import Canon.Lemmas.TopManifold.Closed
import Canon.NormalSurfaces.Crushing.Proofs.FibredFilling
import Canon.NormalSurfaces.Crushing.Proofs.FillingSplit

/-!
# The parts of a filling in a crushing step

A part whose core is the image of a bundle of straight fibres is a union of spheres once it has
potentials of order two.  A part whose core maps onto that of another filling, union of strips to
union of strips and horizontal part to horizontal part, is homeomorphic to that filling, so the
latter is a closed manifold if the former is an open and closed part of one.

## Main results

* `NormalSurfaces.Filling.isSphereUnion_of_fibreFamily`.
* `NormalSurfaces.Filling.nonempty_homeomorph_of_cores`.
* `NormalSurfaces.Filling.isClosedManifold_of_cores`.
-/

open Set Metric Topology Function TopManifold NormalSurface TetrahedralGluing
open scoped unitInterval

namespace NormalSurfaces

/-- An open and closed part of a closed manifold is a closed manifold. -/
theorem isClosedManifold_of_isClopen {X : Type*} [TopologicalSpace X] {n : ℕ}
    (hX : IsClosedManifold n X) {U : Set X} (hU : IsClopen U) : IsClosedManifold n U := by
  have := hX.compactSpace
  have := hX.t2Space
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
  refine isClosedManifold_of_compactSpace fun x => ?_
  obtain ⟨Φ, hΦ⟩ := hX.exists_chart x
  have : Nonempty U := ⟨x⟩
  refine ⟨(hU.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : U → X)).trans Φ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨trivial, hΦ⟩

namespace Filling

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι κ : Type*} (F : Filling X ι κ)

/-- **A filling of straight fibres with potentials of order two is a union of spheres.** -/
theorem isSphereUnion_of_fibreFamily [Finite ι] [Finite κ]
    (hreg : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k))
    {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {ι₀ : Type} [Finite ι₀]
    (Fam : FibreFamily g ι₀) (hinj : g.InjectiveOnInteriors) {j : g.space → X}
    (hj : ContinuousOn j Fam.bundle) (hji : InjOn j Fam.bundle) (hcore : F.core = j '' Fam.bundle)
    (hhor : F.horizontal = j '' Fam.endSet) {C : ι → Set Fam.endSet}
    (hstrip : ∀ i, F.strip i = (j ∘ Fam.fibrePoint) '' (C i ×ˢ univ))
    (hcircle : ∀ i, F.circle i false = (j ∘ Fam.fibrePoint) '' (C i ×ˢ {0}) ∧
      F.circle i true = (j ∘ Fam.fibrePoint) '' (C i ×ˢ {1}))
    (hpot : HasPotentials (Multiplicative (ZMod 2)) X) : IsSphereUnion X := by
  have := g.t2Space_space
  have := g.compactSpace_space
  have : CompactSpace Fam.endSet := isCompact_iff_compactSpace.1 Fam.isClosed_endSet.isCompact
  have hrange := Fam.range_fibrePoint hinj
  have hmem : ∀ p, Fam.fibrePoint p ∈ Fam.bundle := fun p => hrange.subset (mem_range_self p)
  let flip : Fam.endSet → Fam.endSet := fun r => ⟨Fam.flip r, Fam.flip_mem hinj r⟩
  refine F.isSphereUnion_of_fibred hreg (flip := flip) (Φ := j ∘ Fam.fibrePoint)
    (fun r => Subtype.ext ?_) (fun r h => Fam.flip_ne hinj r (congrArg Subtype.val h))
    (hj.comp_continuous (Fam.continuous_fibrePoint hinj) hmem)
    (by rw [range_comp, hrange, hcore]) (fun p p' => ?_) ?_ hstrip hcircle hpot
  · show Fam.fibrePoint (flip r, 1) = r
    rw [Fam.fibrePoint_flip hinj, unitInterval.symm_one, Fam.fibrePoint_zero]
  · constructor
    · intro h
      rcases (Fam.fibrePoint_eq_iff hinj).1 (hji (hmem p) (hmem p') h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [.inl (Prod.ext h₁.symm h₂.symm), .inr (Prod.ext (Subtype.ext h₁) h₂)]
    · rintro (rfl | rfl)
      · rfl
      · exact congrArg j ((Fam.fibrePoint_eq_iff hinj).2 (.inr ⟨rfl, rfl⟩))
  · rw [hhor]
    ext x
    simp [Fam.fibrePoint_zero]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι' κ' : Type*} (F' : Filling Y ι' κ')
  {h : X → Y}

/-- **Fillings over cores matched as wholes are homeomorphic.** -/
theorem nonempty_homeomorph_of_cores [CompactSpace X] [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    (hball : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k))
    (hcone : ∀ k, IsConeOn (F'.region k) (F'.rim k))
    (hc : ContinuousOn h F.core) (hb : BijOn h F.core F'.core)
    (hs : h '' (⋃ i, F.strip i) = ⋃ i, F'.strip i) (hh : h '' F.horizontal = F'.horizontal) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨e, he⟩ := F.exists_equiv_strip F' hc hb.injOn hs
  exact nonempty_homeomorph_of_fillings F F' hball hcone hc hb e he hh

/-- The space of a filling over the core of a closed manifold is a closed manifold. -/
theorem isClosedManifold_of_cores [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    (hX : IsClosedManifold 3 X)
        (hball : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k))
    (hcone : ∀ k, IsConeOn (F'.region k) (F'.rim k))
    (hc : ContinuousOn h F.core) (hb : BijOn h F.core F'.core)
    (hs : h '' (⋃ i, F.strip i) = ⋃ i, F'.strip i) (hh : h '' F.horizontal = F'.horizontal) :
    IsClosedManifold 3 Y := by
  have := hX.compactSpace
  exact hX.of_homeomorph (F.nonempty_homeomorph_of_cores F' hball hcone hc hb hs hh).some

/-- **All components are spheres in both or in neither.** -/
theorem isSphereUnion_iff_of_cores [CompactSpace X] [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    (hball : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k))
    (hcone : ∀ k, IsConeOn (F'.region k) (F'.rim k))
    (hc : ContinuousOn h F.core) (hb : BijOn h F.core F'.core)
    (hs : h '' (⋃ i, F.strip i) = ⋃ i, F'.strip i) (hh : h '' F.horizontal = F'.horizontal) :
    IsSphereUnion X ↔ IsSphereUnion Y := by
  obtain ⟨e⟩ := F.nonempty_homeomorph_of_cores F' hball hcone hc hb hs hh
  exact ⟨fun hX => hX.of_homeomorph e, fun hY => hY.of_homeomorph e.symm⟩

end Filling

end NormalSurfaces
