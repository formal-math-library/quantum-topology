/-
Definiteness of the first piece of a cut of a negative definite four-manifold.
-/
import Canon.Lemmas.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Radical

/-!
# The form of a piece of a cut

Let `W` be cut into `W₁` and `W₂`, and let every rational class of degree two of `W₁` come from
`W`, those of `W₂` and of the incoming end being zero.  Then the classes of `W₁` lift relative to
its boundary, and where lifts are unique its form is that of `W`.

## Main results

* `FloerAnalysis.forget_surjective_left`: relative lifts on the first piece.
* `FloerAnalysis.isNegativeDefinite_left`, `FloerAnalysis.isNegativeDefinite_right`: definiteness
  of a piece.
-/

open scoped Manifold ContDiff
open Set Function AlgebraicTopology

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- A manifold whose squares come, along a surjection of classes, from a negative definite one
with unique lifts is negative definite when its lifts are unique. -/
theorem isNegativeDefinite_of_forall_isCupSquare {U : Type} [TopologicalSpace U] [T2Space U]
    [CompactSpace U] [ChartedSpace (EuclideanHalfSpace 4) U] [IsManifold (𝓡∂ 4) ∞ U]
    {oU : Manifold.Orientation (𝓡∂ 4) U}
    (hz : ∃ z : singularChain U (2 + 2), Manifold.IsFundamentalCycle oU z)
    (hbX : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2)
    (hbU : IsRelativeRestrictionBijective ℚ U ℚ ((𝓡∂ 4).boundary U) 2)
    (hX : IsNegativeDefinite oX)
    (res : relativeCohomology ℚ X ℚ (∅ : Set X) 2 →ₗ[ℚ] relativeCohomology ℚ U ℚ (∅ : Set U) 2)
    (hres : Surjective res)
    (hsq : ∀ c, ∃ q, IsCupSquare oX c q ∧ IsCupSquare oU (res c) q) :
    IsNegativeDefinite oU := by
  refine ⟨hz, fun a ha q hq => ?_⟩
  obtain ⟨c, hc⟩ := hres (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id U) (mapsTo_empty _ _) a)
  obtain ⟨q', hX', hU'⟩ := hsq c
  rw [hc] at hU'
  obtain rfl := hq.unique hbU hU'
  obtain ⟨d, hd⟩ := hbX.2 (relativeCohomology.forget ℚ X ℚ ∅ 2 c)
  have hd' : relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (mapsTo_empty _ _) d = c :=
    (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).1
      ((relativeCohomology.forget_map_id ℚ ℚ 2 (mapsTo_empty _ _) d).trans hd)
  refine hX.2 d (fun h0 => ha (hbU.1 ?_)) q (hd' ▸ hX')
  rw [h0, map_zero] at hd'
  rw [← hd', map_zero] at hc
  rw [map_zero, ← relativeCohomology.forget_map_id ℚ ℚ 2 (mapsTo_empty _ _) a, ← hc, map_zero]

variable {M N P : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {W : BordismB M P} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- A class with a square has a lift relative to the boundary. -/
theorem forget_surjective_of_forall_isCupSquare
    (h : ∀ c : relativeCohomology ℚ X ℚ (∅ : Set X) 2, ∃ q, IsCupSquare oX c q) :
    Surjective (relativeCohomology.forget ℚ X ℚ ((𝓡∂ 4).boundary X) 2) := fun a => by
  obtain ⟨c, rfl⟩ := (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).2 a
  obtain ⟨q, z, φ, -, hφ, -⟩ := h c
  exact ⟨_, ((relativeCohomology.forget_map_id ℚ ℚ 2 (mapsTo_empty _ _) _).symm.trans
    (congrArg _ hφ))⟩

variable (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
include h

/-- Every class of the first piece has a lift relative to its boundary. -/
theorem forget_surjective_left (hM : Disjoint (range W.inEnd) (range j₂))
    [Subsingleton (relativeCohomology ℚ W₂.carrier ℚ ∅ 2)]
    [Subsingleton (relativeCohomology ℚ M.carrier ℚ ∅ 2)]
    (hres : Surjective (relativeCohomology.map ℚ ℚ 2 (⟨j₁, h.continuous_left⟩ : C(_, W.carrier))
      (mapsTo_empty _ (∅ : Set W.carrier)))) :
    Surjective (relativeCohomology.forget ℚ W₁.carrier ℚ ((𝓡∂ 4).boundary W₁.carrier) 2) :=
  forget_surjective_of_forall_isCupSquare (oX := W₁.orientation) fun c => by
    obtain ⟨c, rfl⟩ := hres c
    obtain ⟨q, -, hq⟩ :=
      exists_isCupSquare_left h hM c (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    exact ⟨q, hq⟩

/-- **The first piece is negative definite.** -/
theorem isNegativeDefinite_left (hM : Disjoint (range W.inEnd) (range j₂))
    [Subsingleton (relativeCohomology ℚ W₂.carrier ℚ ∅ 2)]
    [Subsingleton (relativeCohomology ℚ M.carrier ℚ ∅ 2)]
    (hres : Surjective (relativeCohomology.map ℚ ℚ 2 (⟨j₁, h.continuous_left⟩ : C(_, W.carrier))
      (mapsTo_empty _ (∅ : Set W.carrier))))
    (hb : IsRelativeRestrictionBijective ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2)
    (hb₁ : IsRelativeRestrictionBijective ℚ W₁.carrier ℚ ((𝓡∂ 4).boundary W₁.carrier) 2)
    (hW : IsNegativeDefinite W.orientation) : IsNegativeDefinite W₁.orientation :=
  isNegativeDefinite_of_forall_isCupSquare W₁.exists_isFundamentalCycle hb hb₁ hW _ hres fun c =>
    exists_isCupSquare_left h hM c (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- **The second piece is negative definite.** -/
theorem isNegativeDefinite_right (hP : Disjoint (range j₁) (range W.outEnd))
    [Subsingleton (relativeCohomology ℚ W₁.carrier ℚ ∅ 2)]
    [Subsingleton (relativeCohomology ℚ P.carrier ℚ ∅ 2)]
    (hres : Surjective (relativeCohomology.map ℚ ℚ 2 (⟨j₂, h.continuous_right⟩ : C(_, W.carrier))
      (mapsTo_empty _ (∅ : Set W.carrier))))
    (hb : IsRelativeRestrictionBijective ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2)
    (hb₂ : IsRelativeRestrictionBijective ℚ W₂.carrier ℚ ((𝓡∂ 4).boundary W₂.carrier) 2)
    (hW : IsNegativeDefinite W.orientation) : IsNegativeDefinite W₂.orientation :=
  isNegativeDefinite_of_forall_isCupSquare W₂.exists_isFundamentalCycle hb hb₂ hW _ hres fun c =>
    exists_isCupSquare_right h hP c (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end FloerAnalysis

end
