/-
The presented fundamental group of a connected listed complex.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Presentation
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Loops
import Mathlib.Topology.Connected.PathConnected

/-!
# The fundamental group of a connected list as a listed presentation

A path-connected listed complex has a certificate of walks from any of its labels, and along a
certificate the value of loops is an isomorphism with the presented group: a loop of the value of
a closed walk goes to the inverse of the word of that walk.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.exists_treeTest`: certificates exist.
* `LowDimensionalTopology.ListedGroup.loopEquiv`, `loopEquiv_mk`: the isomorphism.
-/

open Set Topology
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (wordGroup wordVal walkVal relatorSet)

noncomputable section

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)} {P : List (List ℕ)} {a : ℕ} {l : List ℕ}

/-- **A path-connected list has a certificate from each label.** -/
theorem exists_treeTest [PathConnectedSpace (tetrahedraSpace c)] (ha : SameMember c a a) :
    ∃ P, treeTest c a P = true := by
  classical
  have hw : ∀ v, SameMember c v v → ∃ l, isWalk c a v l := fun v hv =>
    (joined_iff_exists_walk ha hv).1 (PathConnectedSpace.joined _ _)
  let walk : ℕ → List ℕ := fun v =>
    if v = a then [a] else if h : SameMember c v v then (hw v h).choose else []
  refine ⟨(List.range (c.1 + 1)).map walk, treeTest_iff.2 ?_⟩
  have hget : ∀ v, v ≤ c.1 → ((List.range (c.1 + 1)).map walk).getD v [] = walk v := fun v hv => by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  refine ⟨(hget a ha.1).trans (if_pos rfl), ha, fun v hv => ?_⟩
  rw [hget v hv.1]
  by_cases hva : v = a
  · subst hva
    simp [walk, ha]
  · simp only [walk, if_neg hva, dif_pos hv]
    exact (hw v hv).choose_spec

/-- Closed walks at the base are fixed by the closing up. -/
theorem closeHom_walkVal (h : treeTest c a P = true) (hl : isWalk c a a l) :
    closeHom c P (walkVal (stepVal c) l) = walkVal (stepVal c) l := by
  rw [closeHom, treeHom_walkVal _ _ hl (Set.mem_univ a), treePath, (treeTest_iff.1 h).1]
  simp [walkVal]

/-- Every closed-up element is the value of a closed walk. -/
theorem closeHom_mem_range (h : treeTest c a P = true) (ha : SameMember c a a)
    (g : wordGroup (faceWords c)) : closeHom c P g ∈ (loopValue ha).range := by
  obtain ⟨-, -, hP⟩ := treeTest_iff.1 h
  have htop : (⊤ : Subgroup _) ≤ (loopValue ha).range.comap (closeHom c P) := by
    rw [← PresentedGroup.closure_range_of (rels := relatorSet (faceWords c)), Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    show closeHom c P (PresentedGroup.of k) ∈ (loopValue ha).range
    rw [closeHom_of, treeVal]
    split_ifs with hk
    · obtain ⟨h1, v1⟩ := isWalk_concat (hP _ hk.1.left) hk.1
      obtain ⟨h2, v2⟩ := isWalk_reverse (hP _ hk.1.right)
      obtain ⟨h3, v3⟩ := isWalk_append h1 h2
      refine mem_range_loopValue.2 ⟨_, h3, ?_⟩
      rw [v3, v1, v2, stepVal, Nat.pair_unpair]
      rfl
    · exact one_mem _
  exact htop trivial

/-- **Loops present the group of the list.** -/
theorem bijective_toListed_loopValue (h : treeTest c a P = true) (ha : SameMember c a a) :
    Function.Bijective ((toListed c P).comp (loopValue ha)) := by
  refine ⟨fun p q hpq => loopValue_injective ha ?_, fun g => ?_⟩
  · have key : ∀ p, fromListed h (toListed c P (loopValue ha p)) = loopValue ha p := fun p => by
      obtain ⟨l, hl, hlv⟩ := mem_range_loopValue.1 ⟨p, rfl⟩
      rw [fromListed_toListed, ← hlv, closeHom_walkVal h hl]
    rw [← key p, ← key q]
    exact congrArg (fromListed h) hpq
  · obtain ⟨w, rfl⟩ := exists_listedVal_eq g
    obtain ⟨p, hp⟩ := closeHom_mem_range h ha (wordVal (faceWords c) w)
    refine ⟨p, ?_⟩
    rw [MonoidHom.comp_apply, hp, toListed_treeHom h, toListed_wordVal]

/-- The isomorphism with the presented group. -/
def loopEquiv (h : treeTest c a P = true) (ha : SameMember c a a) :
    FundamentalGroup (tetrahedraSpace c) (labelVertex ha) ≃* listedGroup (listPresentation c P) :=
  MulEquiv.ofBijective ((toListed c P).comp (loopValue ha)) (bijective_toListed_loopValue h ha)

theorem loopEquiv_apply (h : treeTest c a P = true) (ha : SameMember c a a) (p) :
    loopEquiv h ha p = toListed c P (loopValue ha p) := rfl

/-- A loop of the value of a walk goes to the inverse of its word. -/
theorem loopEquiv_mk (h : treeTest c a P = true) {ha : SameMember c a a}
    {γ : Path (labelVertex ha) (labelVertex ha)}
    (hγ : (labelTransport c).toFun γ = walkVal (stepVal c) l) :
    loopEquiv h ha (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      (listedVal (listPresentation c P) (walkWord l))⁻¹ := by
  rw [loopEquiv_apply, loopValue_mk, hγ, map_inv, ← wordVal_walkWord, toListed_wordVal]

end LowDimensionalTopology.ListedGroup
