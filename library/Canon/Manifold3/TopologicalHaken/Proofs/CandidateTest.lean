/-
The test of one candidate surface from a test for discs.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.BoundedSearch
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex
import Canon.Lemmas.NormalSurfaces.Haken.SurfaceTest
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.CoverSpace
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.NotInjective

/-!
# The test of one candidate

The sides of a candidate surface are given by lists of tetrahedra.  A side passes when no disc is
found in it, in a double cover of it or in a double cover of one of these; a candidate passes when
it is connected, two-sided and no sphere and its sides pass.

## Main definitions and results

* `NormalSurfaces.Haken.towerList`, `isPassingSide`, `candidateTest`.
* `NormalSurfaces.Haken.computable_candidateTest`.
* `NormalSurfaces.Haken.isPi1Injective_boundary_of_mem_towerList`: injective boundary is inherited
  by the whole tower.
* `NormalSurfaces.Haken.isPassingSide_of_isPi1Injective`: a side with injective boundary passes.
-/

open Manifold3

namespace NormalSurfaces.Haken

/-- A list of tetrahedra with its double covers and their double covers. -/
def towerList (d : ℕ × List (List ℕ)) : List (ℕ × List (List ℕ)) :=
  d :: (cocycleList d).flatMap fun s =>
    coverList d s :: (cocycleList (coverList d s)).map (coverList (coverList d s))

/-- A member of the tower is the list itself, a cover, or a cover of a cover. -/
theorem mem_towerList {d Y : ℕ × List (List ℕ)} :
    Y ∈ towerList d ↔ Y = d ∨ ∃ s ∈ cocycleList d, Y = coverList d s ∨
      ∃ t ∈ cocycleList (coverList d s), Y = coverList (coverList d s) t := by
  simp only [towerList, List.mem_cons, List.mem_flatMap, List.mem_map, eq_comm (a := Y)]

/-- The towers are primitive recursive. -/
theorem primrec_towerList : Primrec towerList := by
  have hs : Primrec₂ fun (d : ℕ × List (List ℕ)) (s : List ℕ) =>
      coverList d s :: (cocycleList (coverList d s)).map (coverList (coverList d s)) :=
    (Primrec.list_cons.comp primrec_coverList
      (Primrec.list_map (primrec_cocycleList.comp primrec_coverList)
        (primrec_coverList.comp (primrec_coverList.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂)).to₂
  exact Primrec.list_cons.comp Primrec.id (Primrec.list_flatMap primrec_cocycleList hs)

/-- No space of the tower has a disc. -/
def isPassingSide (discTest : ℕ × List (List ℕ) → Bool) (d : ℕ × List (List ℕ)) : Bool :=
  !(towerList d).any discTest

/-- A side passes when the disc test fails on the whole tower. -/
theorem isPassingSide_iff {discTest : ℕ × List (List ℕ) → Bool} {d : ℕ × List (List ℕ)} :
    isPassingSide discTest d = true ↔ ∀ Y ∈ towerList d, discTest Y = false := by
  simp [isPassingSide, List.any_eq_false]

/-- The test of one candidate: connected, two-sided, no sphere, and both sides pass. -/
def candidateTest (sideLists : ℕ × List (List ℕ) → List ℕ → List (ℕ × List (List ℕ)))
    (discTest : ℕ × List (List ℕ) → Bool) (c : ℕ × List (List ℕ)) (l : List ℕ) : Bool :=
  isGenusList (listedGluing c) l && !(sideLists c l).any fun d => !isPassingSide discTest d

/-- A candidate passes when it passes the surface test and all its sides pass. -/
theorem candidateTest_iff {sideLists : ℕ × List (List ℕ) → List ℕ → List (ℕ × List (List ℕ))}
    {discTest : ℕ × List (List ℕ) → Bool} {c : ℕ × List (List ℕ)} {l : List ℕ} :
    candidateTest sideLists discTest c l = true ↔
      isGenusList (listedGluing c) l = true ∧
        ∀ d ∈ sideLists c l, isPassingSide discTest d = true := by
  simp [candidateTest, List.any_eq_false]

section Computability

variable {sideLists : ℕ × List (List ℕ) → List ℕ → List (ℕ × List (List ℕ))}
  {discTest : ℕ × List (List ℕ) → Bool}

/-- The test of a side is computable. -/
theorem computable_isPassingSide (hd : Computable discTest) :
    Computable (isPassingSide discTest) :=
  Primrec.not.to_comp.comp
    (Conjugacy.computable_any primrec_towerList.to_comp (hd.comp Computable.snd).to₂)

/-- The test of a candidate is computable. -/
theorem computable_candidateTest (hs : Computable₂ sideLists) (hd : Computable discTest) :
    Computable₂ (candidateTest sideLists discTest) :=
  (Primrec.and.to_comp.comp
    (primrec_isGenusList.to_comp.comp (computable_listedGluing.comp Computable.fst) Computable.snd)
    (Primrec.not.to_comp.comp (Conjugacy.computable_any hs
      (Primrec.not.to_comp.comp
        ((computable_isPassingSide hd).comp Computable.snd)).to₂))).to₂

end Computability

variable {d : ℕ × List (List ℕ)}

/-- Injective boundary is inherited by the listed double covers. -/
theorem isPi1Injective_boundary_coverList (hd : IsTetrahedronList d) {s : List ℕ}
    (hs : s ∈ cocycleList d)
    (h : Canon.IsPi1Injective (Canon.manifoldBoundary 3 (tetrahedraSpace d))) :
    Canon.IsPi1Injective (Canon.manifoldBoundary 3 (tetrahedraSpace (coverList d s))) := by
  obtain ⟨p, hp, -, -⟩ := exists_isCoveringMap_coverList hd (List.mem_filter.1 hs).2
  rw [manifoldBoundary_eq_preimage (n := 3) hp]
  exact isPi1Injective_preimage hp h

/-- Injective boundary is inherited by the whole tower. -/
theorem isPi1Injective_boundary_of_mem_towerList (hd : IsTetrahedronList d)
    {Y : ℕ × List (List ℕ)} (hY : Y ∈ towerList d)
    (h : Canon.IsPi1Injective (Canon.manifoldBoundary 3 (tetrahedraSpace d))) :
    Canon.IsPi1Injective (Canon.manifoldBoundary 3 (tetrahedraSpace Y)) := by
  rcases mem_towerList.1 hY with rfl | ⟨s, hs, rfl | ⟨t, ht, rfl⟩⟩
  · exact h
  · exact isPi1Injective_boundary_coverList hd hs h
  · exact isPi1Injective_boundary_coverList (isTetrahedronList_coverList hd s) ht
      (isPi1Injective_boundary_coverList hd hs h)

/-- The members of a tower are lists of tetrahedra. -/
theorem isTetrahedronList_of_mem_towerList (hd : IsTetrahedronList d) {Y : ℕ × List (List ℕ)}
    (hY : Y ∈ towerList d) : IsTetrahedronList Y := by
  rcases mem_towerList.1 hY with rfl | ⟨s, -, rfl | ⟨t, -, rfl⟩⟩
  exacts [hd, isTetrahedronList_coverList hd s,
    isTetrahedronList_coverList (isTetrahedronList_coverList hd s) t]

/-- **A side with injective boundary passes** a disc test that finds only discs that show a
boundary not to be injective. -/
theorem isPassingSide_of_isPi1Injective {discTest : ℕ × List (List ℕ) → Bool}
    (hd : IsTetrahedronList d)
    (hsound : ∀ Y ∈ towerList d, discTest Y = true →
      ¬ Canon.IsPi1Injective (Canon.manifoldBoundary 3 (tetrahedraSpace Y)))
    (h : Canon.IsPi1Injective (Canon.manifoldBoundary 3 (tetrahedraSpace d))) :
    isPassingSide discTest d = true :=
  isPassingSide_iff.2 fun Y hY => Bool.eq_false_iff.2 fun ht =>
    hsound Y hY ht (isPi1Injective_boundary_of_mem_towerList hd hY h)

end NormalSurfaces.Haken
