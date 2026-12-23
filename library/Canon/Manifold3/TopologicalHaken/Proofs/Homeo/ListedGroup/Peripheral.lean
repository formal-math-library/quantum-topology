/-
The boundary subgroups of a listed complex are the subgroups of closed boundary walks.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.MirrorIso
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Presented

/-!
# Peripheral subgroups as walk subgroups

For a sublist, the subgroup that it carries at one of its labels, read along a path of the value
of the certified walk, is the subgroup of its closed walks at that label; and one label can be
chosen in each class, every point of the sublist being joined in it to exactly one.

## Main results

* `LowDimensionalTopology.ListedGroup.map_peripheralSubgroupB`, `exists_path_toListed_eq_one`.
* `LowDimensionalTopology.ListedGroup.exists_classReps`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (walkVal wordGroup labelPoint_mem convex_faceSet mem_tetrahedraSpace
  mem_faceSet faceSet_subset exists_isStraight)

noncomputable section

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)} {P L : List (List ℕ)} {a v : ℕ}

/-- The part of the space of the list in the space of a sublist. -/
abbrev sublistPart (c : ℕ × List (List ℕ)) (L : List (List ℕ)) : Set (tetrahedraSpace c) :=
  {x | (x : Fin (c.1 + 1) → ℝ) ∈ tetrahedraSpace (c.1, L)}

/-- A label of the sublist as a point of its part. -/
def partVertex (hL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M) (hv : SameMember (c.1, L) v v) :
    sublistPart c L :=
  ⟨⟨(labelVertex hv : Fin (c.1 + 1) → ℝ), tetrahedraSpace_subset hL (labelVertex hv).2⟩,
    (labelVertex hv).2⟩

/-- A loop brought to the base along a path that the presented group does not see. -/
theorem loopEquiv_conjPath (h : treeTest c a P = true) (ha : SameMember c a a)
    {x : tetrahedraSpace c} (γ : Path x (labelVertex ha))
    (hγ : toListed c P ((labelTransport c).toFun γ) = 1) (δ : Path x x) :
    loopEquiv h ha (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))) =
        (toListed c P ((labelTransport c).toFun δ))⁻¹ := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, loopEquiv_apply]
  refine (congrArg (toListed c P) (loopValue_mk (ha := ha) (γ.symm.trans (δ.trans γ)))).trans ?_
  have hsymm : (labelTransport c).toFun γ.symm = ((labelTransport c).toFun γ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← (labelTransport c).map_trans,
        (labelTransport c).map_homotopic ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩,
        (labelTransport c).map_refl])
  rw [(labelTransport c).map_trans, (labelTransport c).map_trans, hsymm]
  simp [hγ]

/-- **A boundary subgroup is a walk subgroup.** -/
theorem map_peripheralSubgroupB (h : treeTest c a P = true) (hL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M)
    (hv : SameMember (c.1, L) v v) (ha : SameMember c a a)
    (γ : Path (partVertex hL hv : tetrahedraSpace c) (labelVertex ha))
    (hγ : toListed c P ((labelTransport c).toFun γ) = 1) :
    (FundamentalGroup.peripheralSubgroupB (sublistPart c L) (partVertex hL hv) γ).map
      (loopEquiv h ha).toMonoidHom = walkSubgroup c P L v := by
  have hsub : ∀ (δ : Path (labelVertex hv) (labelVertex hv)) (l : List ℕ),
      isWalk (c.1, L) v v l → (labelTransport (c.1, L)).toFun δ = walkVal (stepVal (c.1, L)) l →
      toListed c P ((labelTransport c).toFun
        (δ.map (continuous_inclusion (tetrahedraSpace_subset hL)))) = walkElt c P l :=
    fun δ l _ hδ => by rw [labelTransport_inclusion hL δ, hδ, subHom_walkVal]; rfl
  ext g
  constructor
  · rintro ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    let δ' : Path (labelVertex hv) (labelVertex hv) :=
      { toFun := fun t => ⟨((δ t : tetrahedraSpace c) : Fin (c.1 + 1) → ℝ), (δ t).2⟩
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp (continuous_subtype_val.comp δ.continuous)) _
        source' := by rw [δ.source]; rfl
        target' := by rw [δ.target]; rfl }
    obtain ⟨l, hl, hlv⟩ := exists_walk_of_path δ'
    refine (mem_walkSubgroup hL hv).2 ⟨l.reverse, (isWalk_reverse hl).1, ?_⟩
    refine Eq.trans ?_ (loopEquiv_conjPath h ha γ hγ (δ.map continuous_subtype_val)).symm
    rw [walkElt, (isWalk_reverse (isWalk_of_sublist hL hl)).2, map_inv]
    exact congrArg (·⁻¹) (hsub δ' l hl hlv).symm
  · intro hg
    obtain ⟨l, hl, rfl⟩ := (mem_walkSubgroup hL hv).1 hg
    obtain ⟨δ, hδ⟩ := exists_path_of_walk hl hv hv
    let δp : Path (partVertex hL hv) (partVertex hL hv) :=
      { toFun := fun t => ⟨⟨(δ t : Fin (c.1 + 1) → ℝ),
          tetrahedraSpace_subset hL (δ t).2⟩, (δ t).2⟩
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_subtype_val.comp δ.continuous) _) _
        source' := Subtype.ext (Subtype.ext (by rw [δ.source]; rfl))
        target' := Subtype.ext (Subtype.ext (by rw [δ.target]; rfl)) }
    refine inv_inv (walkElt c P l) ▸ inv_mem ?_
    refine ⟨_, ⟨_, ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δp), rfl⟩, rfl⟩, ?_⟩
    refine (loopEquiv_conjPath h ha γ hγ (δp.map continuous_subtype_val)).trans ?_
    exact congrArg (·⁻¹) (hsub δ l hl hδ)

/-- Some path from a label of the sublist to the base is not seen by the presented group. -/
theorem exists_path_toListed_eq_one (h : treeTest c a P = true)
    (hL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M) (hv : SameMember (c.1, L) v v) (ha : SameMember c a a) :
    ∃ γ : Path (partVertex hL hv : tetrahedraSpace c) (labelVertex ha),
      toListed c P ((labelTransport c).toFun γ) = 1 := by
  have hvc : SameMember c v v := sameMember_left (isWalk_of_sublist hL
    (show isWalk (c.1, L) v v [v] from isWalk_singleton.2 ⟨rfl, rfl, hv⟩))
  obtain ⟨hl, hlv⟩ := isWalk_reverse ((treeTest_iff.1 h).2.2 v hvc)
  obtain ⟨γ, hγ⟩ := exists_path_of_walk hl hvc ha
  refine ⟨γ, (congrArg (toListed c P) (hγ.trans hlv)).trans ?_⟩
  rw [map_inv, ← wordVal_walkWord, toListed_wordVal, inv_eq_one]
  exact listedVal_relator (P := listPresentation c P)
    (List.mem_append_right _ (mem_treeWords.2 ⟨v, hvc, rfl⟩))

/-- **One label in each class of a sublist**, each point of its space joined in it to one. -/
theorem exists_classReps (c : ℕ × List (List ℕ)) (L : List (List ℕ)) :
    ∃ (k : ℕ) (rep : Fin k → ℕ) (hmem : ∀ j, SameMember (c.1, L) (rep j) (rep j)),
      (∀ v, SameMember (c.1, L) v v → ∃! j, ∃ l, isWalk (c.1, L) (rep j) v l) ∧
      ∀ x : tetrahedraSpace (c.1, L), ∃! j, Joined (labelVertex (hmem j)) x := by
  classical
  let S := {v // SameMember (c.1, L) v v ∧ ∀ w, (∃ l, isWalk (c.1, L) v w l) → v ≤ w}
  have hfin : Finite S := Finite.of_injective (β := Fin (c.1 + 1))
    (fun v => ⟨v.1, Nat.lt_succ_of_le v.2.1.1⟩) fun v w h => Subtype.ext (Fin.mk.inj h)
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  have hcomp : ∀ {x y z : ℕ}, (∃ l, isWalk (c.1, L) x y l) → (∃ l, isWalk (c.1, L) y z l) →
      ∃ l, isWalk (c.1, L) x z l := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, (isWalk_append h h').1⟩
  have hback : ∀ {x y : ℕ}, (∃ l, isWalk (c.1, L) x y l) → ∃ l, isWalk (c.1, L) y x l :=
    fun ⟨_, h⟩ => ⟨_, (isWalk_reverse h).1⟩
  have hrep : ∀ v, SameMember (c.1, L) v v →
      ∃! j, ∃ l, isWalk (c.1, L) (e.symm j).1 v l := by
    intro v hv
    have hex : ∃ w, ∃ l, isWalk (c.1, L) v w l := ⟨v, [v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩
    obtain ⟨l, hl⟩ := Nat.find_spec hex
    let u : S := ⟨Nat.find hex, sameMember_right hl,
      fun w hw => Nat.find_min' hex (hcomp ⟨l, hl⟩ hw)⟩
    refine ⟨e u, ?_, fun j hj => ?_⟩
    · dsimp only
      rw [e.symm_apply_apply]
      exact hback ⟨l, hl⟩
    · have h1 := (e.symm j).2.2 _ (hcomp hj ⟨l, hl⟩)
      have h2 := u.2.2 _ (hcomp (hback ⟨l, hl⟩) (hback hj))
      exact (e.symm_apply_eq.1 (Subtype.ext (le_antisymm h1 h2)))
  refine ⟨k, fun j => (e.symm j).1, fun j => (e.symm j).2.1, hrep, fun x => ?_⟩
  obtain ⟨m, hm, hx, hzero⟩ := mem_tetrahedraSpace.1 x.2
  obtain ⟨i, hi⟩ : ∃ i, (x : Fin (c.1 + 1) → ℝ) i ≠ 0 := by
    by_contra! hno
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ => hno i).symm.trans hx.2)
  have him : (i : ℕ) ∈ m := by_contra fun h => hi (hzero i h)
  have hsame : SameMember (c.1, L) i i :=
    ⟨Nat.lt_succ_iff.1 i.2, Nat.lt_succ_iff.1 i.2, m, hm, him, him⟩
  have hjoin : Joined (labelVertex hsame) x :=
    ⟨(exists_isStraight (labelVertex hsame) x (((convex_faceSet c.1 m).segment_subset
      (labelPoint_mem hsame.1 him) (mem_faceSet.2 ⟨hx, hzero⟩)).trans
        (faceSet_subset (c := (c.1, L)) hm (List.Subset.refl m)))).choose⟩
  obtain ⟨j, hj, huniq⟩ := hrep i hsame
  refine ⟨j, ((joined_iff_exists_walk _ hsame).2 hj).trans hjoin, fun j' hj' => huniq j' ?_⟩
  exact (joined_iff_exists_walk _ hsame).1 (hj'.trans hjoin.symm)

end LowDimensionalTopology.ListedGroup
