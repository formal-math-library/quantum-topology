/-
Characters of the images of discs on a nearby surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.ImageCharacters
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.MarkedFamilies

/-!
# Characters of discs on nearby surfaces

A map of the surface to the circle is carried to the nearby marked surfaces.  Its character takes
the same value at a class of discs and at the image of this class.

## Main results

* `RefinedNotions.SignedNaturality.disc_classTwist_imageClass`: the values.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Degeneration (Cls)

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {M : MultiDiagram N} {i j : Fin N} {Δ : MultiAnalyticData M}
  {c : ℝ → MarkedSurface M.Surface} (T : NearbyMulti Δ c) (a : ℝ)
  {A : Set (Fin M.d → Circle → (c 0).Carrier)}
  {A' : Set (Fin M.d → Circle → (c (T.time a)).Carrier)} {x y : M.Generator i j}

/-- **The character of the image of a class of discs.** -/
theorem disc_classTwist_imageClass (V : C(M.Surface, Circle))
    (hi : (markedMulti M (c 0)).curve i ∈ A ↔ (markedMulti M (c (T.time a))).curve i ∈ A')
    (hj : (markedMulti M (c 0)).curve j ∈ A ↔ (markedMulti M (c (T.time a))).curve j ∈ A')
    (φ : Cls ((markedMulti M (c 0)).curve i) ((markedMulti M (c 0)).curve j)
      (markedPoint M (c 0) i j x) (markedPoint M (c 0) i j y)) :
    (classTwist (V.comp ((c (T.time a)).map.toHomeomorph.symm :
        C((c (T.time a)).Carrier, M.Surface))) A').disc (x := markedPoint M _ i j x)
        (x' := markedPoint M _ i j y) (T.imageClass a φ) =
      (classTwist (V.comp ((c 0).map.toHomeomorph.symm : C((c 0).Carrier, M.Surface))) A).disc
        φ := by
  have : CompactSpace (c 0).Carrier := (markedMulti M (c 0)).isOfType.compactSpace
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  have hoff : ∀ i, Disjoint (torus (range ∘ (markedMulti M (c 0)).curve i)) T.support := fun i =>
    disjoint_left.2 fun s hs hsW => disjoint_left.1 ((markedMultiData (c 0) Δ).disjoint_closure i)
      (subset_closure (T.support_subset hsW)) hs
  obtain ⟨w, hw, hwW, hwu⟩ := T.isTrivialisedFamily.exists_homotopicWith_comparisonMap
    (subset_univ (ball 0 (dist a 0 + 1))) (mem_ball.2 (lt_add_one _)) (hoff i) (hoff j) hu
  let h := (c 0).map.symm.trans (c (T.time a)).map
  let V₀ := V.comp ((c 0).map.toHomeomorph.symm : C((c 0).Carrier, M.Surface))
  have e : ((T.map a).toHomeomorph : C(SymmetricProductSpace (c 0).Carrier M.d,
      SymmetricProductSpace (c (T.time a)).Carrier M.d)).comp u = (symmetricMap h).comp w :=
    ContinuousMap.ext fun z => by
      show T.map a (u z) = SymmetricProductSpace.map h (w z)
      rw [hw z]
      exact (map_comparisonMap (h := fun a => (c 0).map.symm.trans (c (T.time a)).map) a _).symm
  have hu' := MaslovTransport.isWhitneyDisk_comp ((T.map a).toHomeomorph :
      C(SymmetricProductSpace (c 0).Carrier M.d, SymmetricProductSpace (c (T.time a)).Carrier M.d))
    (mapsTo_iff_image_subset.2 (T.image_torus a i).le)
    (mapsTo_iff_image_subset.2 (T.image_torus a j).le) (T.map_markedPoint a i j x)
    (T.map_markedPoint a i j y) hu
  have hV : V₀.comp (h.toHomeomorph.symm : C((c (T.time a)).Carrier, (c 0).Carrier)) =
      V.comp ((c (T.time a)).map.toHomeomorph.symm : C((c (T.time a)).Carrier, M.Surface)) :=
    ContinuousMap.ext fun z => congrArg V ((c 0).map.symm_apply_apply _)
  have key := disc_classTwist_comp (x := markedPoint M (c 0) i j x)
    (x' := markedPoint M (c 0) i j y) (y := markedPoint M (c (T.time a)) i j x)
    (y' := markedPoint M (c (T.time a)) i j y)
    (F := symmetricMap h) (productMap_symmetricMap h V₀) hi hj hwW (e ▸ hu')
  rw [hV] at key
  refine Eq.trans (congrArg (ClassCharacter.disc _) ?_) (key.trans (congrArg (ClassCharacter.disc _)
    (Quot.sound hwu).symm))
  exact congrArg (Quot.mk _) (Subtype.ext e)

end RefinedNotions.SignedNaturality
