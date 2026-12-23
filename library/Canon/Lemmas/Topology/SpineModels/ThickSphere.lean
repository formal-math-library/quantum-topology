/-
The product of a tetrahedral sphere and a segment.
-/
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.Topology.SpineModels.AbstractLinks
import Canon.Lemmas.Topology.SpineModels.TetraBoundary
import Canon.Lemmas.Topology.SpineModels.ToggleCollapse

/-!
# A thick tetrahedral sphere

Two layers of prisms over the boundary of a tetrahedron.  The labels `0` to `3` are the corners on
one side, `4` to `7` those in the middle and `8` to `11` those on the other side.  The thick sphere
collapses onto the sphere in the middle.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry

namespace SpineModels.ThickSphere

/-- The tetrahedra: three in each prism over a triangle. -/
def tetrahedron : Fin 24 → Fin 4 → Fin 12 :=
  ![![0, 4, 5, 6], ![0, 1, 5, 6], ![0, 1, 2, 6], ![0, 4, 5, 7], ![0, 1, 5, 7], ![0, 1, 3, 7],
    ![0, 4, 6, 7], ![0, 2, 6, 7], ![0, 2, 3, 7], ![1, 5, 6, 7], ![1, 2, 6, 7], ![1, 2, 3, 7],
    ![4, 5, 6, 8], ![5, 6, 8, 9], ![6, 8, 9, 10], ![4, 5, 7, 8], ![5, 7, 8, 9], ![7, 8, 9, 11],
    ![4, 6, 7, 8], ![6, 7, 8, 10], ![7, 8, 10, 11], ![5, 6, 7, 9], ![6, 7, 9, 10], ![7, 9, 10, 11]]

/-- The label lies in the middle. -/
def IsMiddle (v : Fin 12) : Prop := 4 ≤ v ∧ v ≤ 7

instance : DecidablePred IsMiddle := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The thick sphere. -/
def whole : PreAbstractSimplicialComplex (Fin 12) where
  faces := {a | a.Nonempty ∧ ∃ i, a ⊆ Finset.univ.image (tetrahedron i)}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1, fun _ hba hb => ⟨hb, ha.2.imp fun _ => hba.trans⟩⟩

/-- The sphere in the middle. -/
def core : PreAbstractSimplicialComplex (Fin 12) where
  faces := {a | a ∈ whole.faces ∧ ∀ v ∈ a, IsMiddle v}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1.1, fun _ hba hb =>
    ⟨(whole.isRelLowerSet_faces ha.1).2 hba hb, fun v hv => ha.2 v (hba hv)⟩⟩

/-- The largest corner under the labels off the middle. -/
def level (s : Finset (Fin 12)) : ℕ := (s.filter fun v => ¬IsMiddle v).sup fun v => v % 4

/-- The label in the middle over that corner. -/
def push (s : Finset (Fin 12)) : Fin 12 := Fin.ofNat 12 (level s + 4)

/-- A face off the middle lies in one that contains the label pushed to. -/
theorem exists_insert_push : ∀ i, ∀ b : Finset (Fin 4),
    ¬(∀ v ∈ b.image (tetrahedron i), IsMiddle v) → IsMiddle (push (b.image (tetrahedron i))) ∧
      ∃ j, insert (push (b.image (tetrahedron i))) (b.image (tetrahedron i)) ⊆
        Finset.univ.image (tetrahedron j) := by
  decide +kernel

/-- A triangle with a label in the middle lies in two tetrahedra. -/
theorem exists_other : ∀ i, ∀ b : Finset (Fin 4), b.card = 3 →
    (∃ v ∈ b, IsMiddle (tetrahedron i v)) →
      ∃ j, i ≠ j ∧ b.image (tetrahedron i) ⊆ Finset.univ.image (tetrahedron j) := by
  decide +kernel

/-- The labels of a tetrahedron differ, and no two tetrahedra have the same labels. -/
theorem tetrahedron_injective : (∀ i, Function.Injective (tetrahedron i)) ∧
    Function.Injective fun i => Finset.univ.image (tetrahedron i) := by
  decide +kernel

/-- The thick sphere is a manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_whole :
    (realise whole).IsCombinatorialManifoldWithBoundary 3 :=
  isCombinatorialManifoldWithBoundary_realise (Equiv.refl _)
    (Q := List.ofFn fun i => List.ofFn fun k => (tetrahedron i k : ℕ))
    (fun a => by simp only [whole, mem_ofPred_eq, Finset.subset_iff, Finset.mem_image,
      Finset.mem_univ, true_and, List.mem_ofFn, Fin.ext_iff, exists_exists_eq_and,
      Equiv.refl_apply])
    (by decide +kernel) (by decide +kernel)

/-- **The thick sphere collapses onto the sphere in the middle.** -/
theorem polyhedronCollapses_whole :
    SimplicialComplex.PolyhedronCollapses (realise whole).space (realise core).space := by
  have hpush : ∀ s ∈ whole.faces, s ∉ core.faces → IsMiddle (push s) ∧
      insert (push s) s ∈ whole.faces := by
    rintro s ⟨hne, i, hi⟩ hs
    obtain ⟨b, -, rfl⟩ := Finset.subset_image_iff.1 hi
    obtain ⟨h, h'⟩ := exists_insert_push i b fun h => hs ⟨⟨hne, i, hi⟩, h⟩
    exact ⟨h, Finset.insert_nonempty _ _, h'⟩
  have hlevel : ∀ s t : Finset (Fin 12), (s.filter fun v => ¬IsMiddle v) =
      (t.filter fun v => ¬IsMiddle v) → push s = push t ∧ level s = level t :=
    fun s t h => by simp only [push, level, h, and_self]
  refine ⟨realise whole, realise core, finite_faces_realise _, rfl, rfl,
    reflTransGen_collapse_realise (fun s hs => hs.1) push level (fun s hs hs' => ?_)
      (fun s hs hs' _ => ?_) fun s _ t _ _ _ hst =>
        ⟨Finset.sup_mono (Finset.filter_subset_filter _ hst), fun h => by rw [push, push, h]⟩⟩
  · obtain ⟨h, h'⟩ := hpush s hs hs'
    exact ⟨h', hlevel _ _ (by simp [Finset.filter_insert, h])⟩
  · have h := (hpush s hs hs').1
    have he : ((s.erase (push s)).filter fun v => ¬IsMiddle v) = s.filter fun v => ¬IsMiddle v := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem fun h' => (Finset.mem_filter.1 h').2 h
    obtain ⟨v, hv, hvm⟩ : ∃ v ∈ s, ¬IsMiddle v := by
      by_contra! hall
      exact hs' ⟨hs, hall⟩
    have hv' : v ∈ s.erase (push s) := Finset.mem_erase.2 ⟨fun e => hvm (e ▸ h), hv⟩
    exact ⟨(whole.isRelLowerSet_faces hs).2 (Finset.erase_subset _ _) ⟨v, hv'⟩,
      fun hc => hvm (hc.2 v hv'), hlevel _ _ he⟩

/-- The boundary of the thick sphere is not empty and misses the middle. -/
theorem boundary_whole : ((realise whole).boundary 3).space.Nonempty ∧
    (realise core).space ⊆ (realise whole).space \ ((realise whole).boundary 3).space := by
  have hcard : ∀ i, (Finset.univ.image (tetrahedron i)).card = 4 := fun i =>
    (Finset.card_image_of_injective _ (tetrahedron_injective.1 i)).trans (by simp)
  have htop : ∀ w ∈ whole.faces, w.card = 3 + 1 → ∃ i, w = Finset.univ.image (tetrahedron i) :=
    fun w hw hc => hw.2.imp fun i hi => Finset.eq_of_subset_of_card_le hi (by rw [hc, hcard])
  have hface : ∀ i, Finset.univ.image (tetrahedron i) ∈ whole.faces := fun i =>
    ⟨Finset.univ_nonempty.image _, i, subset_rfl⟩
  rw [boundary_realise]
  constructor
  · refine ⟨corner 0, (realise _).convexHull_subset_space (image_corner_mem_faces_iff.2
      (show ({0} : Finset (Fin 12)) ∈ (freePart whole 3).faces from
        ⟨⟨by simp, 0, by decide +kernel⟩, {0, 1, 2}, ⟨by simp, 2, by decide +kernel⟩, by simp, rfl,
          _, ⟨hface 2, by decide +kernel, hcard 2⟩, fun w hw => ?_⟩))
      (subset_convexHull ℝ _ (by simp))⟩
    obtain ⟨i, rfl⟩ := htop w hw.1 hw.2.2
    have key : ∀ i, {0, 1, 2} ⊆ Finset.univ.image (tetrahedron i) → i = 2 := by decide +kernel
    rw [key i hw.2.1]
  · intro x hx
    obtain ⟨h0, h1, hs⟩ := mem_space_realise_iff.1 hx
    refine ⟨mem_space_realise_iff.2 ⟨h0, h1, hs.1⟩, fun h => ?_⟩
    obtain ⟨-, u, ⟨-, i, hi⟩, hau, hc, w, -, hw⟩ := (mem_space_realise_iff.1 h).2.2
    obtain ⟨b, -, rfl⟩ := Finset.subset_image_iff.1 hi
    obtain ⟨v, hv⟩ := hs.1.1
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hau hv)
    obtain ⟨j, hij, hj⟩ := exists_other i b
      (by rwa [Finset.card_image_of_injective _ (tetrahedron_injective.1 i)] at hc)
      ⟨k, hk, hs.2 _ hv⟩
    exact hij (tetrahedron_injective.2 ((hw _ ⟨hface i, hi, hcard i⟩).trans
      (hw _ ⟨hface j, hj, hcard j⟩).symm))

/-- The labels in the middle. -/
def middleLabel : Fin 4 → Fin 12 := ![4, 5, 6, 7]

/-- The sphere in the middle is the boundary of a tetrahedron. -/
theorem bijOn_core : BijOn (LinearMap.funLeft ℝ ℝ middleLabel) (realise core).space
    (realise tetraBoundary).space := by
  have hinj : Function.Injective middleLabel := by decide +kernel
  have hmem : ∀ v, IsMiddle v → ∃ k, middleLabel k = v := by decide +kernel
  have hmid : ∀ k, IsMiddle (middleLabel k) := by decide +kernel
  have hoff : ∀ y ∈ (realise core).space, ∀ v, (∀ k, middleLabel k ≠ v) → y v = 0 := by
    intro y hy v hv
    by_contra h
    obtain ⟨k, hk⟩ := hmem v ((mem_space_realise_iff.1 hy).2.2.2 v
      (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩))
    exact hv k hk
  have hsum : ∀ y : Fin 12 → ℝ, (∀ v, (∀ k, middleLabel k ≠ v) → y v = 0) →
      ∑ v, y v = ∑ k, y (middleLabel k) := fun y hy =>
    (Finset.sum_image (fun k _ l _ h => hinj h)).symm.trans (Finset.sum_subset
      (Finset.subset_univ (Finset.univ.image middleLabel)) fun v _ hv => hy v fun k hk =>
        hv (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)) |>.symm
  refine ⟨fun y hy => ?_, fun y hy z hz h => funext fun v => ?_, fun x hx => ?_⟩
  · obtain ⟨h0, h1, ⟨-, i, hi⟩, -⟩ := mem_space_realise_iff.1 hy
    refine mem_space_tetraBoundary_iff.2 ⟨⟨fun k => h0 _, (hsum y (hoff y hy)).symm.trans h1⟩, ?_⟩
    obtain ⟨k, hk⟩ := (by decide +kernel : ∀ i, ∃ k, middleLabel k ∉
      Finset.univ.image (tetrahedron i)) i
    exact ⟨k, by_contra fun h => hk (hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))⟩
  · by_cases hv : ∃ k, middleLabel k = v
    · obtain ⟨k, rfl⟩ := hv
      exact congrFun h k
    · push Not at hv
      rw [hoff y hy v hv, hoff z hz v hv]
  · obtain ⟨⟨h0, h1⟩, k, hk⟩ := mem_space_tetraBoundary_iff.1 hx
    have happ : ∀ l, Function.extend middleLabel x 0 (middleLabel l) = x l := hinj.extend_apply x 0
    have hzero : ∀ v, (∀ l, middleLabel l ≠ v) → Function.extend middleLabel x 0 v = 0 :=
      fun v hv => Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => hv l hl
    refine ⟨Function.extend middleLabel x 0, mem_space_realise_iff.2 ⟨fun v => ?_, ?_, ?_⟩,
      funext happ⟩
    · by_cases hv : ∃ l, middleLabel l = v
      · obtain ⟨l, rfl⟩ := hv
        exact (happ l).symm ▸ h0 l
      · push Not at hv
        rw [hzero v hv]
    · rw [hsum _ hzero]
      simpa only [happ] using h1
    · have hsupp : ∀ v ∈ Finset.univ.filter fun v => Function.extend middleLabel x 0 v ≠ 0,
          ∃ l, x l ≠ 0 ∧ middleLabel l = v := fun v hv => by
        have h := (Finset.mem_filter.1 hv).2
        by_contra! hne
        by_cases hv : ∃ l, middleLabel l = v
        · obtain ⟨l, rfl⟩ := hv
          exact hne l (happ l ▸ h) rfl
        · push Not at hv
          exact h (hzero v hv)
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
      obtain ⟨i, hi⟩ := (by decide +kernel : ∀ k, ∃ i, ∀ l, l ≠ k → middleLabel l ∈
        Finset.univ.image (tetrahedron i)) k
      refine ⟨⟨⟨middleLabel l, Finset.mem_filter.2 ⟨Finset.mem_univ _, (happ l).symm ▸ hl⟩⟩, i,
        fun v hv => ?_⟩, fun v hv => ?_⟩ <;> obtain ⟨m, hm, rfl⟩ := hsupp v hv
      exacts [hi m fun e => hm (e ▸ hk), hmid m]

end SpineModels.ThickSphere

end
