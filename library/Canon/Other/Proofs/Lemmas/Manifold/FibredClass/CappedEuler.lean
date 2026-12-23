import Canon.Other.Proofs.Lemmas.Manifold.CollapsedBoundary
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedOrientation
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedPunctured
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity

/-!
# The Euler characteristic of a capped surface

The open caps are discs, and without their tips they are homotopy equivalent to circles: so
capping raises the Euler characteristic by one for each circle.

## Main results

* `Canon.CircleBoundary.hasEulerChar_cappedSet`
-/

noncomputable section

open Set Function Topology Metric

namespace Canon

/-- The Euler characteristic of the union of two disjoint open sets is the sum. -/
theorem HasEulerChar.union_of_disjoint {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) {a b : ℤ} (ha : HasEulerChar U a)
    (hb : HasEulerChar V b) : HasEulerChar ↥(U ∪ V) (a + b) := by
  refine HasEulerChar.of_disjoint (U := Subtype.val ⁻¹' U) (V := Subtype.val ⁻¹' V)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x ↦ x.2) (hd.preimage _) (ha.of_homeomorph ?_) (hb.of_homeomorph ?_)
  · exact (IsEmbedding.inclusion subset_union_left).toHomeomorph.trans
      (Homeomorph.setCongr (range_inclusion subset_union_left))
  · exact (IsEmbedding.inclusion subset_union_right).toHomeomorph.trans
      (Homeomorph.setCongr (range_inclusion subset_union_right))

/-- The Euler characteristic of a finite union of disjoint open sets with the same one. -/
theorem HasEulerChar.iUnion_finset {X : Type} [TopologicalSpace X] {ι : Type*} (A : ι → Set X)
    (hA : ∀ i, IsOpen (A i)) (hd : Pairwise fun i j ↦ Disjoint (A i) (A j)) {a : ℤ}
    (ha : ∀ i, HasEulerChar (A i) a) (s : Finset ι) :
    HasEulerChar ↥(⋃ i ∈ s, A i) (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), A i) := (isEmpty_subtype _).2 (by simp)
    simpa using hasEulerChar_of_isEmpty
  | insert j s hj ih =>
    have h := (ha j).union_of_disjoint (hA j) (isOpen_biUnion fun i _ ↦ hA i)
      (disjoint_iUnion₂_right.2 fun i hi ↦ hd fun e ↦ hj (e ▸ hi)) ih
    rw [Finset.card_insert_of_notMem hj, Finset.set_biUnion_insert]
    exact (show a + (s.card : ℤ) * a = ((s.card + 1 : ℕ) : ℤ) * a by push_cast; ring) ▸ h

namespace CircleBoundary

variable {S : Type} [TopologicalSpace S] [CompactSpace S] {κ : Type} [Fintype κ]
  (B : CircleBoundary S κ)

/-- An open cap is a disc. -/
theorem exists_homeomorph_capInterior (i : κ) :
    ∃ e : ball (0 : ℂ) 1 ≃ₜ B.capInterior i, ∀ w, (e w).1 ∈ B.puncturedSet ↔ (w : ℂ) ≠ 0 := by
  let g : ball (0 : ℂ) 1 → B.cappedSet := fun w ↦
    B.cap i (Set.inclusion ball_subset_closedBall w)
  have hg : IsEmbedding g :=
    (B.isEmbedding_cap i).comp (IsEmbedding.inclusion ball_subset_closedBall)
  have hr : range g = B.capInterior i := by
    classical
    ext p
    constructor
    · rintro ⟨w, rfl⟩
      have := mem_ball_zero_iff.1 w.2
      simp [g, capInterior, cap, capPoint, this]
    · intro hp
      rcases B.exists_inclusion_or_cap p with ⟨x, rfl⟩ | ⟨j, d, rfl⟩
      · exact absurd hp (B.inclusion_notMem_capInterior x i)
      · have hp' : 0 < (B.capPoint j d).2 i := hp
        obtain rfl : i = j := by
          by_contra hij
          simp [capPoint, Pi.single_eq_of_ne hij] at hp'
        simp [capPoint] at hp'
        exact ⟨⟨d, mem_ball_zero_iff.2 hp'⟩, rfl⟩
  refine ⟨hg.toHomeomorph.trans (Homeomorph.setCongr hr), fun w ↦ ?_⟩
  change ∑ j, (B.capPoint i w).2 j < 1 ↔ _
  simp [B.sum_capPoint]

omit [CompactSpace S] [Fintype κ] in
/-- The open caps are open. -/
theorem isOpen_capInterior (i : κ) : IsOpen (B.capInterior i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp
    (continuous_snd.comp continuous_subtype_val))

/-- An open cap without its tip has the Euler characteristic of the circle. -/
theorem hasEulerChar_capInterior_inter (i : κ) :
    HasEulerChar ↥(B.capInterior i ∩ B.puncturedSet) 0 := by
  obtain ⟨e, he⟩ := B.exists_homeomorph_capInterior i
  obtain ⟨h⟩ := nonempty_homotopyEquiv_punctured_ball
  have hcirc : HasEulerChar ↥(sphere (0 : ℂ) 1) 0 := hasEulerChar_circle
  refine (hcirc.of_homotopyEquiv h.symm).of_homeomorph
    { toFun := fun w ↦ ⟨e ⟨w, w.2.1⟩, (e ⟨w, w.2.1⟩).2, (he _).2 w.2.2⟩
      invFun := fun p ↦ ⟨e.symm ⟨p, p.2.1⟩, (e.symm ⟨p, p.2.1⟩).2,
        (he _).1 (by simpa using p.2.2)⟩
      left_inv := fun w ↦ by simp
      right_inv := fun p ↦ by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- Capping raises the Euler characteristic by one for each circle. -/
theorem hasEulerChar_cappedSet {χ : ℤ} (hχ : HasEulerChar B.puncturedSet χ) :
    HasEulerChar B.cappedSet (χ + Fintype.card κ) := by
  have hdisc : ∀ i, HasEulerChar ↥(B.capInterior i) 1 := fun i ↦ by
    obtain ⟨e, -⟩ := B.exists_homeomorph_capInterior i
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    exact hasEulerChar_of_contractible.of_homeomorph e
  have hcaps := HasEulerChar.iUnion_finset B.capInterior B.isOpen_capInterior
    (fun i j h ↦ B.disjoint_capInterior h) hdisc Finset.univ
  have hann := HasEulerChar.iUnion_finset (fun i ↦ B.capInterior i ∩ B.puncturedSet)
    (fun i ↦ (B.isOpen_capInterior i).inter B.isOpen_puncturedSet)
    (fun i j h ↦ (B.disjoint_capInterior h).mono inter_subset_left inter_subset_left)
    B.hasEulerChar_capInterior_inter Finset.univ
  have hcover : B.puncturedSet ∪ ⋃ i ∈ Finset.univ, B.capInterior i = univ := by
    refine eq_univ_of_forall fun p ↦ ?_
    rcases B.exists_inclusion_or_cap p with ⟨x, rfl⟩ | ⟨i, d, rfl⟩
    · exact Or.inl (B.inclusion_mem_puncturedSet x)
    · by_cases hd : (d : ℂ) = 0
      · exact Or.inr (mem_iUnion₂.2
          ⟨i, Finset.mem_univ i, by simp [capInterior, cap, capPoint, hd]⟩)
      · exact Or.inl (by simp [puncturedSet, cap, B.sum_capPoint, hd])
  have h := hχ.of_cover (V := ⋃ i ∈ Finset.univ, B.capInterior i) B.isOpen_puncturedSet
    (isOpen_biUnion fun i _ ↦ B.isOpen_capInterior i) hcover hcaps
    (hann.of_homeomorph (Homeomorph.setCongr (by
      rw [inter_iUnion₂]; simp [inter_comm])))
  simpa using h

end CircleBoundary

end Canon

end
