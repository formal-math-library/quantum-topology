import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-!
# Crossing surfaces

Two sets cross in an open set when each has a band there, the place where they meet is compact and
has a tube in which the first set is the middle of one coordinate and the second that of the other,
and in the tube each band moves the other coordinate alone. A crossing can be read with the two
sets exchanged, with the coordinates turned over, and carried by a homeomorphism that fixes the
tube of a part of the meeting place.

## Main definitions

* `Canon.Crossing`
* `Canon.Crossing.swap`, `Canon.Crossing.flipLeft`

## Main results

* `Canon.Crossing.tube_mem_left`, `Canon.Crossing.tube_mem_right`
* `Canon.Crossing.exists_map`: a crossing carried by an open embedding of its open set.
-/

noncomputable section

open Set Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

/-- Bands of `S` and `T` in `O` and a tube of their common part there, compatible with the bands. -/
structure Crossing (S T O : Set X) where
  /-- The band of the first set. -/
  left : (S ∩ O : Set X) × Ioo (-1 : ℝ) 1 → X
  /-- The band of the second set. -/
  right : (T ∩ O : Set X) × Ioo (-1 : ℝ) 1 → X
  /-- The tube of the common part. -/
  tube : (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 → X
  /-- The common part is compact. -/
  isCompact_inter : IsCompact (S ∩ T ∩ O)
  /-- The band of the first set is an open embedding. -/
  isOpenEmbedding_left : IsOpenEmbedding left
  /-- The band of the second set is an open embedding. -/
  isOpenEmbedding_right : IsOpenEmbedding right
  /-- The tube is an open embedding. -/
  isOpenEmbedding_tube : IsOpenEmbedding tube
  /-- The middle of the first band is the first set. -/
  left_zero : ∀ x, left (x, ⟨0, by simp⟩) = x
  /-- The middle of the second band is the second set. -/
  right_zero : ∀ x, right (x, ⟨0, by simp⟩) = x
  /-- The middle of the tube is the common part. -/
  tube_zero : ∀ p, tube (p, ⟨0, by simp⟩, ⟨0, by simp⟩) = p
  /-- The first band lies in the open set. -/
  range_left : range left ⊆ O
  /-- The second band lies in the open set. -/
  range_right : range right ⊆ O
  /-- In the tube the first band moves the first coordinate alone. -/
  left_tube : ∀ p a b, ∃ h : tube (p, ⟨0, by simp⟩, b) ∈ S ∩ O,
    left (⟨_, h⟩, a) = tube (p, a, b)
  /-- In the tube the second band moves the second coordinate alone. -/
  right_tube : ∀ p a b, ∃ h : tube (p, a, ⟨0, by simp⟩) ∈ T ∩ O,
    right (⟨_, h⟩, b) = tube (p, a, b)

/-- The reflection of the open interval about its middle. -/
def negIoo : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun t := ⟨-t, neg_lt_neg t.2.2, neg_lt.1 t.2.1⟩
  invFun t := ⟨-t, neg_lt_neg t.2.2, neg_lt.1 t.2.1⟩
  left_inv t := Subtype.ext (neg_neg _)
  right_inv t := Subtype.ext (neg_neg _)
  continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk fun t =>
    ⟨neg_lt_neg t.2.2, neg_lt.1 t.2.1⟩
  continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk fun t =>
    ⟨neg_lt_neg t.2.2, neg_lt.1 t.2.1⟩

@[simp]
theorem coe_negIoo (t : Ioo (-1 : ℝ) 1) : (negIoo t : ℝ) = -t := rfl

namespace Crossing

variable (C : Crossing S T O)

/-- The tube lies in the open set. -/
theorem tube_mem (p) : C.tube p ∈ O := by
  obtain ⟨h, he⟩ := C.left_tube p.1 p.2.1 p.2.2
  exact he ▸ C.range_left (mem_range_self _)

/-- A point of the first band is on the first set only in the middle. -/
theorem left_mem_iff (q) : C.left q ∈ S ↔ (q.2 : ℝ) = 0 := by
  obtain ⟨x, t⟩ := q
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := C.isOpenEmbedding_left.injective ((C.left_zero ⟨_, h, C.range_left ⟨_, rfl⟩⟩).trans rfl)
    exact (congrArg (fun q => ((q.2 : Ioo (-1 : ℝ) 1) : ℝ)) this).symm
  · rw [show t = ⟨0, by simp⟩ from Subtype.ext h, C.left_zero]
    exact x.2.1

/-- A point of the second band is on the second set only in the middle. -/
theorem right_mem_iff (q) : C.right q ∈ T ↔ (q.2 : ℝ) = 0 := by
  obtain ⟨x, t⟩ := q
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := C.isOpenEmbedding_right.injective
      ((C.right_zero ⟨_, h, C.range_right ⟨_, rfl⟩⟩).trans rfl)
    exact (congrArg (fun q => ((q.2 : Ioo (-1 : ℝ) 1) : ℝ)) this).symm
  · rw [show t = ⟨0, by simp⟩ from Subtype.ext h, C.right_zero]
    exact x.2.1

/-- A point of the tube is on the first set when its first coordinate is zero. -/
theorem tube_mem_left (p a b) : C.tube (p, a, b) ∈ S ↔ (a : ℝ) = 0 := by
  obtain ⟨h, he⟩ := C.left_tube p a b
  rw [← he, C.left_mem_iff]

/-- A point of the tube is on the second set when its second coordinate is zero. -/
theorem tube_mem_right (p a b) : C.tube (p, a, b) ∈ T ↔ (b : ℝ) = 0 := by
  obtain ⟨h, he⟩ := C.right_tube p a b
  rw [← he, C.right_mem_iff]

/-- A crossing read with the two sets exchanged. -/
def swap : Crossing T S O where
  left := C.right
  right := C.left
  tube q := C.tube (⟨q.1, q.1.2.1.symm, q.1.2.2⟩, q.2.2, q.2.1)
  isCompact_inter := by rw [inter_comm T S]; exact C.isCompact_inter
  isOpenEmbedding_left := C.isOpenEmbedding_right
  isOpenEmbedding_right := C.isOpenEmbedding_left
  isOpenEmbedding_tube := C.isOpenEmbedding_tube.comp
    ((Homeomorph.setCongr (by rw [inter_comm T S])).prodCongr
      (Homeomorph.prodComm _ _)).isOpenEmbedding
  left_zero := C.right_zero
  right_zero := C.left_zero
  tube_zero p := C.tube_zero ⟨p, p.2.1.symm, p.2.2⟩
  range_left := C.range_right
  range_right := C.range_left
  left_tube p a b := C.right_tube ⟨p, p.2.1.symm, p.2.2⟩ b a
  right_tube p a b := C.left_tube ⟨p, p.2.1.symm, p.2.2⟩ b a

/-- A crossing with the band of the first set turned over. -/
def flipLeft : Crossing S T O where
  left q := C.left (q.1, negIoo q.2)
  right := C.right
  tube q := C.tube (q.1, negIoo q.2.1, q.2.2)
  isCompact_inter := C.isCompact_inter
  isOpenEmbedding_left := C.isOpenEmbedding_left.comp
    ((Homeomorph.refl _).prodCongr negIoo).isOpenEmbedding
  isOpenEmbedding_right := C.isOpenEmbedding_right
  isOpenEmbedding_tube := C.isOpenEmbedding_tube.comp
    ((Homeomorph.refl _).prodCongr (negIoo.prodCongr (Homeomorph.refl _))).isOpenEmbedding
  left_zero x := by
    rw [show negIoo ⟨0, by simp⟩ = ⟨0, by simp⟩ from Subtype.ext neg_zero]
    exact C.left_zero x
  right_zero := C.right_zero
  tube_zero p := by
    rw [show negIoo ⟨0, by simp⟩ = ⟨0, by simp⟩ from Subtype.ext neg_zero]
    exact C.tube_zero p
  range_left := fun _ ⟨q, hq⟩ => C.range_left ⟨_, hq⟩
  range_right := C.range_right
  left_tube p a b := by
    obtain ⟨h, he⟩ := C.left_tube p (negIoo a) b
    have e0 : negIoo ⟨0, by simp⟩ = ⟨0, by simp⟩ := Subtype.ext neg_zero
    simp only [e0]
    exact ⟨h, he⟩
  right_tube p a b := C.right_tube p (negIoo a) b

/-- A crossing is carried by a map that is an open embedding of its open set. -/
theorem exists_map {Y : Type*} [TopologicalSpace Y] (hO : IsOpen O) {F : X → Y}
    (hF : IsOpenEmbedding fun x : O => F x) :
    ∃ C' : Crossing (F '' (S ∩ O)) (F '' (T ∩ O)) (F '' O),
      ∀ p : (F '' (S ∩ O) ∩ F '' (T ∩ O) ∩ F '' O : Set Y), ∃ q : (S ∩ T ∩ O : Set X),
        F q = p ∧ ∀ a b, C'.tube (p, a, b) = F (C.tube (q, a, b)) := by
  have hinj : InjOn F O := fun x hx y hy h =>
    congrArg Subtype.val (hF.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  have hG : ∀ {A : Set X}, A ⊆ O → IsEmbedding fun x : A => F x := fun hA =>
    hF.isEmbedding.comp (IsEmbedding.inclusion hA)
  have hcar : ∀ {A : Set X} {B : Set Y} (hA : A ⊆ O), range (fun x : A => F x) = B →
      ∃ e : B ≃ₜ A, ∀ x : B, F (e x) = x := fun hA hB =>
    ⟨((hG hA).toHomeomorph.trans (Homeomorph.setCongr hB)).symm, fun x =>
      congrArg Subtype.val
        (((hG hA).toHomeomorph.trans (Homeomorph.setCongr hB)).apply_symm_apply x)⟩
  have hmid : ∀ A : Set X, F '' (A ∩ O) ∩ F '' O = F '' (A ∩ O) := fun A =>
    inter_eq_left.2 (image_mono inter_subset_right)
  have hST : F '' (S ∩ O) ∩ F '' (T ∩ O) ∩ F '' O = F '' (S ∩ T ∩ O) := by
    rw [← hinj.image_inter inter_subset_right inter_subset_right,
      inter_eq_left.2 (image_mono (inter_subset_left.trans inter_subset_right))]
    congr 1
    ext x
    simp only [mem_inter_iff]
    tauto
  have hrg : ∀ A : Set X, range (fun x : A => F x) = F '' A := fun A => (image_eq_range F A).symm
  obtain ⟨eS, heS⟩ := hcar inter_subset_right ((hrg (S ∩ O)).trans (hmid S).symm)
  obtain ⟨eT, heT⟩ := hcar inter_subset_right ((hrg (T ∩ O)).trans (hmid T).symm)
  obtain ⟨eC, heC⟩ := hcar inter_subset_right ((hrg (S ∩ T ∩ O)).trans hST.symm)
  have hemb : ∀ {Z : Type _} [TopologicalSpace Z] {u : Z → X}, IsOpenEmbedding u →
      range u ⊆ O → IsOpenEmbedding fun z => F (u z) := fun hu hm =>
    hF.comp (IsOpenEmbedding.of_comp (fun z => (⟨_, hm (mem_range_self z)⟩ : O))
      hO.isOpenEmbedding_subtypeVal hu)
  refine ⟨{
    left := fun q => F (C.left (eS q.1, q.2))
    right := fun q => F (C.right (eT q.1, q.2))
    tube := fun q => F (C.tube (eC q.1, q.2))
    isCompact_inter := by
      rw [hST, ← hrg]
      have := isCompact_iff_compactSpace.1 C.isCompact_inter
      exact isCompact_range (hG inter_subset_right).continuous
    isOpenEmbedding_left := hemb (C.isOpenEmbedding_left.comp
      (eS.isOpenEmbedding.prodMap IsOpenEmbedding.id)) ((range_comp_subset_range _ _).trans
        C.range_left)
    isOpenEmbedding_right := hemb (C.isOpenEmbedding_right.comp
      (eT.isOpenEmbedding.prodMap IsOpenEmbedding.id)) ((range_comp_subset_range _ _).trans
        C.range_right)
    isOpenEmbedding_tube := hemb (C.isOpenEmbedding_tube.comp
      (eC.isOpenEmbedding.prodMap IsOpenEmbedding.id)) (range_subset_iff.2 fun _ => C.tube_mem _)
    left_zero := fun x => (congrArg F (C.left_zero _)).trans (heS x)
    right_zero := fun x => (congrArg F (C.right_zero _)).trans (heT x)
    tube_zero := fun p => (congrArg F (C.tube_zero _)).trans (heC p)
    range_left := range_subset_iff.2 fun q =>
      mem_image_of_mem F (C.range_left (mem_range_self _))
    range_right := range_subset_iff.2 fun q =>
      mem_image_of_mem F (C.range_right (mem_range_self _))
    left_tube := fun p a b => ?_
    right_tube := fun p a b => ?_ }, fun p => ⟨eC p, heC p, fun _ _ => rfl⟩⟩
  · obtain ⟨h, he⟩ := C.left_tube (eC p) a b
    have h' : F (C.tube (eC p, ⟨0, by simp⟩, b)) ∈ F '' (S ∩ O) ∩ F '' O :=
      (hmid S).symm.subset (mem_image_of_mem F h)
    refine ⟨h', congrArg F ((congrArg (fun x => C.left (x, a)) ?_).trans he)⟩
    exact Subtype.ext (hinj (eS _).2.2 h.2 (heS ⟨_, h'⟩))
  · obtain ⟨h, he⟩ := C.right_tube (eC p) a b
    have h' : F (C.tube (eC p, a, ⟨0, by simp⟩)) ∈ F '' (T ∩ O) ∩ F '' O :=
      (hmid T).symm.subset (mem_image_of_mem F h)
    refine ⟨h', congrArg F ((congrArg (fun x => C.right (x, b)) ?_).trans he)⟩
    exact Subtype.ext (hinj (eT _).2.2 h.2 (heT ⟨_, h'⟩))

end Crossing

end Canon

end
