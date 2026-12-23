/-
The pairing of a banded list is the sum of those of its components.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.SignChain
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscBands
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceUnion

/-!
# The pairing over a cut along discs

The cup product of two values of pairs evaluates to zero on the faces of a tetrahedron on whose
triangles both are cocycles.  So when they are cocycles on the prisms of a banded list, the
pairing on the sides of the banded list is the sum of the pairings on the sides of the components
of the list, and when it vanishes on those taken for balls, of the pieces.

## Main results

* `LowDimensionalTopology.ListedGroup.chainEval_tetraFaces_cupValue`.
* `LowDimensionalTopology.DiscDatum.pairing_bandedList_eq_sum`: the sum over the components.
* `LowDimensionalTopology.DiscDatum.pairing_bandedList_eq_sum_pieces`: the sum over the pieces.
-/

open LowDimensionalTopology.ListedGroup
open Manifold3 (IsTetrahedronList)
open NormalSurfaces (tetraList sortLabels mem_tetraList mem_sortLabels nodup_tetraList)
open NormalSurfaces.Haken (componentList mem_componentList_iff mem_of_mem_componentList)

noncomputable section

namespace LowDimensionalTopology

namespace ListedGroup

/-- **The cup product of cocycles vanishes on the faces of a tetrahedron.** -/
theorem chainEval_tetraFaces_cupValue {l : List ℕ} (h4 : l.length = 4) {C E : ℕ → ℕ → ℤ}
    (hC : ∀ a ∈ l, ∀ b ∈ l, ∀ e ∈ l, C a b + C b e = C a e)
    (hE : ∀ a ∈ l, ∀ b ∈ l, ∀ e ∈ l, E a b + E b e = E a e) (σ : Bool) :
    chainEval (tetraFaces l σ) (cupValue C E) = 0 := by
  match l, h4 with
  | [a, b, e, f], _ =>
    have h1 := hC a (by simp) b (by simp) e (by simp)
    have h2 := hE b (by simp) e (by simp) f (by simp)
    cases σ <;> simp [chainEval, tetraFaces, cupValue, signOf] <;> rw [← h1, ← h2] <;> ring

/-- The pairing is a sum over the tetrahedra. -/
theorem pairing_eq_sum_tetraFaces {T U : List (List ℕ)} {s : List Bool}
    (h : boundsTest T s U = true) (hT : T.Nodup) (C E : ℕ → ℕ → ℤ) :
    pairing T s U C E = ∑ l ∈ T.toFinset,
      chainEval (tetraFaces l (s.getD (T.idxOf l) false)) (cupValue C E) := by
  rw [pairing, chainEval_restrict h, BoundarySign.chainEval_signedFaces_eq_sum]
  refine Finset.sum_bij (fun i _ => T.getD i []) (fun i hi => ?_) (fun i hi j hj e => ?_)
    (fun l hl => ?_) fun i hi => ?_
  · rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hi)]
    exact List.mem_toFinset.2 (List.getElem_mem _)
  · rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hi),
      List.getD_eq_getElem _ _ (Finset.mem_range.1 hj)] at e
    exact hT.getElem_inj_iff.1 e
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hl)
    exact ⟨i, Finset.mem_range.2 hi, List.getD_eq_getElem _ _ hi⟩
  · rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hi), hT.idxOf_getElem]

end ListedGroup

namespace DiscDatum

variable {D : DiscDatum}

/-- **The pairing of a banded list is the sum over the components of the list.** -/
theorem pairing_bandedList_eq_sum (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hs : isSigned (bandedList D) D.2.2.1 = true) {C E : ℕ → ℕ → ℤ}
    (hC : ∀ q ∈ D.2.1, ∀ M ∈ prism q, ∀ a ∈ M, ∀ b ∈ M, ∀ e ∈ M, C a b + C b e = C a e)
    (hE : ∀ q ∈ D.2.1, ∀ M ∈ prism q, ∀ a ∈ M, ∀ b ∈ M, ∀ e ∈ M, E a b + E b e = E a e) :
    pairing (tetraList (bandedList D)) D.2.2.1 (sideList (bandedList D)) C E =
      (((componentStarts (D.1.1, tetraList D.1)).map
        (componentList (D.1.1, tetraList D.1))).map fun e =>
          pairing (tetraList e) (signsOn D e) (sideList e) C E).sum := by
  classical
  set T := tetraList (bandedList D)
  set d : ℕ × List (List ℕ) := (D.1.1, tetraList D.1) with hd
  let F : List ℕ → ℤ := fun l =>
    chainEval (tetraFaces l (D.2.2.1.getD (T.idxOf l) false)) (cupValue C E)
  rw [pairing_eq_sum_tetraFaces ((Bool.and_eq_true _ _).mp hs).1 (nodup_tetraList _)]
  have hsub : (tetraList D.1).toFinset ⊆ T.toFinset := fun l hl =>
    List.mem_toFinset.2 (mem_tetraList_bandedList.2 (.inl (List.mem_toFinset.1 hl)))
  rw [← Finset.sum_subset hsub fun l hl hlP => ?_]
  swap
  · obtain hl' | ⟨q, hq, M, hM, rfl⟩ := mem_tetraList_bandedList.1 (List.mem_toFinset.1 hl)
    · exact absurd (List.mem_toFinset.2 hl') hlP
    have hR := isTetrahedronList_bandedList hP hB
    obtain ⟨-, -, -, -, h4⟩ := exists_member_of_mem_tetraList hR (List.mem_toFinset.1 hl)
    exact chainEval_tetraFaces_cupValue h4
      (fun a ha b hb e he => hC q hq M hM a (mem_sortLabels.1 ha).2 b (mem_sortLabels.1 hb).2 e
        (mem_sortLabels.1 he).2)
      (fun a ha b hb e he => hE q hq M hM a (mem_sortLabels.1 ha).2 b (mem_sortLabels.1 hb).2 e
        (mem_sortLabels.1 he).2) _
  show ∑ l ∈ (tetraList D.1).toFinset, F l = _
  -- each component keeps its signs
  have hterm : ∀ r ∈ componentStarts d,
      pairing (tetraList (componentList d r)) (signsOn D (componentList d r))
        (sideList (componentList d r)) C E = ∑ l ∈ (componentList d r).2.toFinset, F l := by
    intro r hr
    have hr' : r ∈ tetraList D.1 := mem_of_mem_componentStarts hr
    rw [pairing_eq_sum_tetraFaces (boundsTest_piece hP hB hs hr') (nodup_tetraList _)]
    refine Finset.sum_congr (Finset.ext fun l => ?_) fun l hl => ?_
    · rw [List.mem_toFinset, List.mem_toFinset]
      exact mem_tetraList_componentList hP hr'
    · have hl' := (mem_tetraList_componentList hP hr').2 (List.mem_toFinset.1 hl)
      simp only [F]
      rw [getD_signsOn hl']
  rw [List.map_map, List.map_congr_left (f := _ ∘ componentList d)
    (g := fun r => ∑ l ∈ (componentList d r).2.toFinset, F l) hterm,
    ← List.sum_toFinset _ (show (componentStarts d).Nodup from (nodup_tetraList D.1).filter _)]
  rw [← Finset.sum_biUnion fun r hr r' hr' hne => Finset.disjoint_left.2 fun l hl hl' => hne ?_]
  · refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
    simp only [List.mem_toFinset, Finset.mem_biUnion]
    constructor
    · intro hl
      obtain ⟨r, hr, he⟩ := exists_componentStart_eq (d := d) hl
      refine ⟨r, hr, ?_⟩
      show l ∈ (componentList d r).2
      rw [he]
      exact (mem_componentList_iff (d := d) hl).2 .refl
    · rintro ⟨r, hr, hl⟩
      exact mem_of_mem_componentList (d := d) (mem_of_mem_componentStarts hr) hl
  · rw [Finset.mem_coe, List.mem_toFinset] at hr hr'
    rw [List.mem_toFinset] at hl hl'
    have he := (componentList_eq_of_mem (mem_of_mem_componentStarts hr) hl).symm.trans
      (componentList_eq_of_mem (mem_of_mem_componentStarts hr') hl')
    exact List.inj_on_of_nodup_map
      (nodup_map_componentStarts (d := d) (nodup_tetraList D.1)) hr hr' he

/-- **The pairing of a banded list is the sum over the pieces** when it vanishes on the components
taken for balls. -/
theorem pairing_bandedList_eq_sum_pieces (hP : IsTetrahedronList D.1)
    (hB : isBands D.1 D.2.1 = true) (hs : isSigned (bandedList D) D.2.2.1 = true)
    {C E : ℕ → ℕ → ℤ}
    (hC : ∀ q ∈ D.2.1, ∀ M ∈ prism q, ∀ a ∈ M, ∀ b ∈ M, ∀ e ∈ M, C a b + C b e = C a e)
    (hE : ∀ q ∈ D.2.1, ∀ M ∈ prism q, ∀ a ∈ M, ∀ b ∈ M, ∀ e ∈ M, E a b + E b e = E a e)
    (hball : ∀ r ∈ componentStarts (D.1.1, tetraList D.1),
      isBallLike (componentList (D.1.1, tetraList D.1) r) = true →
        pairing (tetraList (componentList (D.1.1, tetraList D.1) r))
          (signsOn D (componentList (D.1.1, tetraList D.1) r))
          (sideList (componentList (D.1.1, tetraList D.1) r)) C E = 0) :
    pairing (tetraList (bandedList D)) D.2.2.1 (sideList (bandedList D)) C E =
      ∑ i : Fin (pieceLists D).length, pairing (tetraList (pieceLists D)[i])
        (signsOn D (pieceLists D)[i]) (sideList (pieceLists D)[i]) C E := by
  rw [pairing_bandedList_eq_sum hP hB hs hC hE]
  refine Eq.trans ?_ (Fin.sum_univ_fun_getElem (pieceLists D) fun e =>
    pairing (tetraList e) (signsOn D e) (sideList e) C E).symm
  rw [pieceLists]
  set L := (componentStarts (D.1.1, tetraList D.1)).map (componentList (D.1.1, tetraList D.1))
  have hL : ∀ e ∈ L, isBallLike e = true →
      pairing (tetraList e) (signsOn D e) (sideList e) C E = 0 := fun e he hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
    exact hball r hr hb
  clear_value L
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons,
      ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]
    cases hb : isBallLike e
    · simp
    · simp [hL e List.mem_cons_self hb]

end DiscDatum

end LowDimensionalTopology

end
