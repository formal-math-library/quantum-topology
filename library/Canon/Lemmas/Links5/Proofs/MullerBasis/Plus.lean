/-
The two versions of Muller's skein algebra in the reduced stated skein algebra.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Reduced
import Canon.Published5.PlusSubalgebra

/-!
# Muller's skein algebra in the reduced stated skein algebra

* `Links5.map_reducedPlusSubalgebra`: the isomorphism of the two reduced stated skein algebras
  carries the span of the tangles with positive states to the span of these tangles.
-/

noncomputable section

open Set Skein
open scoped Manifold ContDiff

namespace Links5

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A label is not used exactly if no end has it. -/
theorem bandEnds_eq_empty_iff {M L : Type*} {m : ℕ} {a : Fin m → ℝ × ℝ → M} {σ : Fin m → Bool → L}
    {l : L} : bandEnds a σ l = ∅ ↔ ∀ j b, σ j b ≠ l := by
  refine ⟨fun h j b e => ?_, fun h => eq_empty_of_forall_notMem ?_⟩
  · cases b
    · exact h.subset (show a j (0, 0) ∈ _ from ⟨j, 0, by simp, .inl ⟨e, rfl⟩⟩)
    · exact h.subset (show a j (1, 0) ∈ _ from ⟨j, 0, by simp, .inr ⟨e, rfl⟩⟩)
  · rintro p ⟨j, s, -, ⟨e, -⟩ | ⟨e, -⟩⟩
    exacts [h j _ e, h j _ e]

/-- Isotopic tangles use the same labels. -/
theorem snd_eq_empty_of_isotopicB {T T' : StatedSurfaceTangle (𝓡∂ 2) F} (h : T.IsotopicB T')
    {l : ℤˣ} (hT : T.1.2 l = ∅) : T'.1.2 l = ∅ := by
  obtain ⟨n, m, c, a, σ, -, -, h0, h1⟩ := h
  rw [show T'.1.2 l = _ from congrFun (congrArg Prod.snd h1) l, bandEnds_eq_empty_iff]
  exact bandEnds_eq_empty_iff.1 ((congrFun (congrArg Prod.snd h0) l).symm.trans hT)

/-- A tangle of framed curves has all states `+` exactly if its thickening has. -/
theorem Thickens.isPlus_iff {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}
    (h : Thickens α T) : α.IsPlus ↔ T.1.2 (-1) = ∅ := by
  obtain ⟨c, a, -, -, hT⟩ := h
  rw [show T.1.2 (-1) = _ from congrFun (congrArg Prod.snd hT) _, bandEnds_eq_empty_iff]
  refine ⟨fun h j b => by rw [h (j, b)]; decide, fun h p => ?_⟩
  exact (Int.units_eq_one_or _).resolve_right (h p.1 p.2)

end Surface

variable {S : Canon.MarkedSurface} {R : Type*} [CommRing R] {r : Rˣ}
  (h : HasSameRelations (puncturedOrientation S) r)
  (hb : statedSkeinEquiv h '' Skein.StatedSkein.badArcs (puncturedOrientation S) R r =
    {x | ∃ α, Canon.Skein.IsBadArc S α ∧
      x = Canon.Skein.StatedSkeinAlgebra.mk S.puncturedOrientation r α})

/-- **The two versions of Muller's skein algebra agree.** -/
theorem map_reducedPlusSubalgebra :
    (Published5.reducedPlusSubalgebra (puncturedOrientation S) R r).map
        (reducedSkeinEquiv h hb : _ →ₐ[R] _) =
      Canon.Skein.ReducedStatedSkeinAlgebra.plusSubalgebra S r := by
  refine Subalgebra.toSubmodule_injective ?_
  change Submodule.map (reducedSkeinEquiv h hb).toLinearMap (Submodule.map
      (Skein.ReducedStatedSkein.ofStatedSkein (puncturedOrientation S) R r).toLinearMap
        (Submodule.span R (Published5.plusClasses (puncturedOrientation S) R r))) =
    Submodule.span R {x | ∃ α : Canon.Skein.StatedTangle S.punctured, α.IsPlus ∧
      x = Canon.Skein.ReducedStatedSkeinAlgebra.mk S r α}
  rw [Submodule.map_span, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨T, hT, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨α, T', hT', hi⟩ := exists_thickens_isotopicB T
    refine ⟨α, hT'.isPlus_iff.2 (snd_eq_empty_of_isotopicB hi hT), ?_⟩
    rw [Skein.StatedSkein.mk_eq_of_isotopic hi]
    exact reducedSkeinEquiv_mk h hb hT'
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨T, hT⟩ := exists_thickens α
    exact ⟨_, ⟨_, ⟨T, hT.isPlus_iff.1 hα, rfl⟩, rfl⟩, reducedSkeinEquiv_mk h hb hT⟩

end Links5
