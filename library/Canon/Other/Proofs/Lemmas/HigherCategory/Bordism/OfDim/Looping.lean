import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OuterGaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PrependTimes
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Squash

/-!
# Loopings and families in a gap

A family of bordisms in all directions whose parts avoid the intervals of the first `d` directions
has a looping, a family in the other directions. Conversely a family in the remaining directions,
with its first `d` coordinates squashed into `(-1, 1)`, is a family in all directions in the gap
between `[-3, -1]` and `[1, 3]`, whose looping is the squashed family. Both constructions commute
with reindexing in the remaining directions and of the parameter.

## Main definitions

* `Canon.Bordism.BordismFamily.looping`, `Canon.Bordism.BordismFamilyOfDim.intoGap`

## Main results

* `Canon.Bordism.BordismFamily.looping_reindex`
* `Canon.Bordism.BordismFamilyOfDim.intoGap_reindex`, `looping_intoGap`
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {d r m m' l : ℕ} {K K' : Fin (d + r) → ℕ} {a b : SimplexCategory}

section Part

/-- The empty set is a family of bordisms of any dimension. -/
theorem isBordismFamilyOfDim_empty (D : ℕ) {n : ℕ} {k : Fin n → ℕ} (I : IntervalGrid k l) :
    IsBordismFamilyOfDim D I (∅ : Set (Point n l)) :=
  .intro (fun _ h ↦ h.elim) ⟨0, fun _ h ↦ h.elim, by rw [preimage_empty]; exact .empty⟩
    (fun p hp ↦ by simp at hp) (fun _ _ _ ↦ by simp) (by simp) (fun _ h ↦ h.elim)

/-- A monotone bijection of finite ordinals keeps the first and the last element. -/
theorem map_zero_last_of_bijective {k k' : ℕ} {g : Fin (k' + 1) →o Fin (k + 1)}
    (hg : Function.Bijective g) : g 0 = 0 ∧ g (Fin.last k') = Fin.last k := by
  obtain ⟨x, hx⟩ := hg.2 0
  obtain ⟨y, hy⟩ := hg.2 (Fin.last k)
  exact ⟨le_antisymm ((g.monotone (Fin.zero_le x)).trans hx.le) (Fin.zero_le _),
    le_antisymm (Fin.le_last _) (hy.ge.trans (g.monotone (Fin.le_last y)))⟩

/-- The first coordinates of a point with its first times prepended are those times. -/
theorem prependTimesHomeomorph_apply_coord (p : Point (d + r) l) (i : Fin d) :
    (prependTimesHomeomorph d r l p).1.1 i = p.1.2 (Fin.castAdd r i) :=
  prependTimes_fst_castAdd p.1 i

/-- Taking the first coordinates for times keeps the other times. -/
theorem prependTimesHomeomorph_symm_apply_natAdd (q : Point r l) (i : Fin r) :
    ((prependTimesHomeomorph d r l).symm q).1.2 (Fin.natAdd d i) = q.1.2 i :=
  Fin.append_right (fun i : Fin d ↦ q.1.1 i) q.1.2 i

end Part

/-- The intervals `[-3, -1]`, `[1, 3]`, the second repeated. -/
noncomputable def gapFamily (k l : ℕ) : IntervalFamily k l where
  lo j _ := if j = 0 then -3 else 1
  hi j _ := if j = 0 then -1 else 3
  continuous_lo _ := continuous_const
  continuous_hi _ := continuous_const
  lo_lt_hi j _ := by split_ifs <;> norm_num
  monotone_lo _ i j h := by
    by_cases hi : i = 0
    · simp only [hi, if_true]
      split_ifs <;> norm_num
    · simp only [hi, if_false,
        show j ≠ 0 from fun hj ↦ hi (le_antisymm (hj ▸ h) (Fin.zero_le _))]
      exact le_rfl
  monotone_hi _ i j h := by
    by_cases hi : i = 0
    · simp only [hi, if_true]
      split_ifs <;> norm_num
    · simp only [hi, if_false,
        show j ≠ 0 from fun hj ↦ hi (le_antisymm (hj ▸ h) (Fin.zero_le _))]
      exact le_rfl

/-- The families of gaps correspond under bijective reindexing. -/
theorem gapFamily_reindex {k k' : ℕ} (g : Fin (k' + 1) →o Fin (k + 1))
    (hg : Function.Bijective g) (f : a ⟶ b) :
    (gapFamily k b.len).reindex g f = gapFamily k' a.len := by
  have h : ∀ j, g j = 0 ↔ j = 0 := fun j ↦
    ⟨fun hj ↦ hg.1 (hj.trans (map_zero_last_of_bijective hg).1.symm),
      fun hj ↦ hj ▸ (map_zero_last_of_bijective hg).1⟩
  ext j s <;> simp [IntervalFamily.reindex, gapFamily, h]

namespace BordismFamily

/-- The looping of each part which avoids the intervals of the first `d` directions, the other
parts being left out. -/
def looping (w : BordismFamily (d + r) m K l) :
    BordismFamilyOfDim (d + r) r m (fun i ↦ K (Fin.natAdd d i)) l where
  intervals i := w.intervals (Fin.natAdd d i)
  part β := {q | w.intervals.AvoidsFirst d (w.part β) ∧
    q ∈ prependTimesHomeomorph d r l '' w.part β}
  isBordismFamily β := by
    by_cases h : w.intervals.AvoidsFirst d (w.part β)
    · simp only [h, true_and, ofPred_mem_eq]
      exact (w.isBordismFamily β).image_prependTimes h
    · simp only [h, false_and]
      exact isBordismFamilyOfDim_empty _ _
  disjoint β γ hne := Set.disjoint_left.2 fun q ⟨_, hq⟩ ⟨_, hq'⟩ ↦
    Set.disjoint_left.1 ((disjoint_image_iff (prependTimesHomeomorph d r l).injective).2
      (w.disjoint hne)) hq hq'

/-- The looping consists of the moved points of the parts which avoid the first intervals. -/
theorem mem_looping_part {w : BordismFamily (d + r) m K l} {β : Fin m} {q : Point r l} :
    q ∈ w.looping.part β ↔ w.intervals.AvoidsFirst d (w.part β) ∧
      (prependTimesHomeomorph d r l).symm q ∈ w.part β := by
  show _ ∧ _ ↔ _
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage]

/-- Taking loopings commutes with reindexing the remaining directions and the parameter, along
maps of labels under which each label has at most one source. -/
theorem looping_reindex (w : BordismFamily (d + r) m K b.len) (φ : Fin m → Option (Fin m'))
    (hφ : ∀ β γ β', φ β = some β' → φ γ = some β' → β = γ)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (hg : ∀ i : Fin d, Function.Bijective (g (Fin.castAdd r i))) (f : a ⟶ b) :
    (w.reindex φ g f).looping = w.looping.reindex φ (fun i ↦ g (Fin.natAdd d i)) f := by
  refine BordismFamilyOfDim.ext rfl (funext fun β' ↦ Set.ext fun q ↦ ?_)
  rw [mem_looping_part]
  constructor
  · rintro ⟨hA, hbox, β, hβ, hp⟩
    refine ⟨fun i ↦ ?_, β, hβ, mem_looping_part.2 ⟨?_, hp⟩⟩
    · show q.1.2 i ∈ Ioo _ _
      rw [← prependTimesHomeomorph_symm_apply_natAdd (d := d) q i]
      exact hbox (Fin.natAdd d i)
    · exact ((w.isBordismFamily β).avoidsFirst_reindex_iff g hg f).1
        fun p hp ↦ hA p ⟨hp.1, β, hβ, hp.2⟩
  · rintro ⟨hbox, β, hβ, hq⟩
    obtain ⟨hA, hp⟩ := mem_looping_part.1 hq
    refine ⟨?_, fun i ↦ ?_, β, hβ, hp⟩
    · rintro p ⟨hpb, γ, hγ, hp'⟩
      obtain rfl := hφ γ β β' hγ hβ
      exact ((w.isBordismFamily γ).avoidsFirst_reindex_iff g hg f).2 hA p ⟨hpb, hp'⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · obtain ⟨h₀, h₁⟩ := map_zero_last_of_bijective (hg i)
        show _ ∈ Ioo ((w.intervals (Fin.castAdd r i)).lo (g (Fin.castAdd r i) 0)
            (TopologicalSimplex.map f q.2))
          ((w.intervals (Fin.castAdd r i)).hi (g (Fin.castAdd r i) (Fin.last _))
            (TopologicalSimplex.map f q.2))
        rw [h₀, h₁]
        exact (w.isBordismFamily β).mem_box _ hp (Fin.castAdd r i)
      · show ((prependTimesHomeomorph d r a.len).symm q).1.2 (Fin.natAdd d i) ∈ Ioo _ _
        rw [prependTimesHomeomorph_symm_apply_natAdd]
        exact hbox i

end BordismFamily

namespace BordismFamilyOfDim

/-- The grid with the gaps of `[-3, -1]`, `[1, 3]` in the first `d` directions and given intervals
in the others. -/
noncomputable def gapGrid (K : Fin (d + r) → ℕ)
    (J : IntervalGrid (fun i ↦ K (Fin.natAdd d i)) l) : IntervalGrid K l :=
  Fin.addCases (fun _ ↦ gapFamily _ l) J

/-- A grid is the tail of its grid of gaps. -/
theorem isTailOf_gapGrid (J : IntervalGrid (fun i ↦ K (Fin.natAdd d i)) l) :
    J.IsTailOf (gapGrid K J) := fun i ↦ ⟨rfl, fun _ _ ↦ by simp [gapGrid]⟩

/-- Times in `(-1, 1)` avoid the closed intervals of the gaps. -/
theorem notMem_Icc_gapFamily {k : ℕ} (j : Fin (k + 1)) {t : ℝ} (ht : |t| < 1)
    (s : TopologicalSimplex l) :
    t ∉ Icc ((gapFamily k l).lo j s) ((gapFamily k l).hi j s) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  simp only [gapFamily, mem_Icc, not_and, not_le]
  split_ifs <;> intro _ <;> linarith

/-- Times in `(-1, 1)` lie between the first and the last interval of the gaps. -/
theorem mem_Ioo_gapFamily {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : |t| < 1)
    (s : TopologicalSimplex l) :
    t ∈ Ioo ((gapFamily k l).lo 0 s) ((gapFamily k l).hi (Fin.last k) s) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  have hlast : Fin.last k ≠ 0 := by simp [Fin.ext_iff, hk]
  simp only [gapFamily, if_pos, if_neg hlast, mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- A family with the first `d` coordinates squashed into `(-1, 1)`, as a family in all directions
in the gaps of `[-3, -1]`, `[1, 3]`. -/
noncomputable def intoGap (v : BordismFamilyOfDim (d + r) r m (fun i ↦ K (Fin.natAdd d i)) l) :
    BordismFamily (d + r) m K l :=
  (v.squash d (ContinuousMap.const _ 1)).unprepend (gapGrid K v.intervals)
    (isTailOf_gapGrid v.intervals) fun β p hp i j ↦ by
      simp only [gapGrid, Fin.addCases_left]
      exact notMem_Icc_gapFamily j (abs_lt_one_of_mem_squash (fun _ ↦ rfl) hp i.isLt) p.2

/-- In the first directions a family put into gaps has the intervals of the gaps. -/
theorem intervals_intoGap_castAdd
    (v : BordismFamilyOfDim (d + r) r m (fun i ↦ K (Fin.natAdd d i)) l)
    (i : Fin d) : v.intoGap.intervals (Fin.castAdd r i) = gapFamily _ l := by
  show gapGrid K v.intervals _ = _
  simp [gapGrid]

/-- In the other directions a family put into gaps keeps its intervals. -/
theorem intervals_intoGap_natAdd
    (v : BordismFamilyOfDim (d + r) r m (fun i ↦ K (Fin.natAdd d i)) l)
    (i : Fin r) : v.intoGap.intervals (Fin.natAdd d i) = v.intervals i := by
  show gapGrid K v.intervals _ = _
  simp [gapGrid]

/-- A family put into gaps is the moved image of its squash. -/
theorem mem_intoGap_part {v : BordismFamilyOfDim (d + r) r m (fun i ↦ K (Fin.natAdd d i)) l}
    (hK : ∀ i : Fin d, K (Fin.castAdd r i) ≠ 0) {β : Fin m} {p : Point (d + r) l} :
    p ∈ v.intoGap.part β ↔
      prependTimesHomeomorph d r l p ∈ (v.squash d (ContinuousMap.const _ 1)).part β := by
  refine mem_unprepend_part.trans (and_iff_right_of_imp fun hp ↦
    (isTailOf_gapGrid v.intervals).mem_box_iff.2 ⟨fun i ↦ ?_,
      ((v.squash d _).isBordismFamily β).mem_box _ hp⟩)
  have h := abs_lt_one_of_mem_squash (fun _ ↦ rfl) hp i.isLt
  rw [prependTimesHomeomorph_apply_coord] at h
  simp only [gapGrid, Fin.addCases_left]
  exact mem_Ioo_gapFamily (hK i) h p.2

/-- A family put into the gaps avoids the intervals of the first `d` directions. -/
theorem avoidsFirst_intoGap (v : BordismFamilyOfDim (d + r) r m (fun i ↦ K (Fin.natAdd d i)) l)
    (β : Fin m) : v.intoGap.intervals.AvoidsFirst d (v.intoGap.part β) := fun p hp i j ↦ by
  have h := abs_lt_one_of_mem_squash (fun _ ↦ rfl) (mem_unprepend_part.1 hp).2 i.isLt
  rw [prependTimesHomeomorph_apply_coord] at h
  rw [intervals_intoGap_castAdd]
  exact notMem_Icc_gapFamily j h p.2

/-- The looping of a family put into the gaps is the squashed family. -/
theorem looping_intoGap (v : BordismFamilyOfDim (d + r) r m (fun i ↦ K (Fin.natAdd d i)) l)
    (hK : ∀ i : Fin d, K (Fin.castAdd r i) ≠ 0) :
    v.intoGap.looping = v.squash d (ContinuousMap.const _ 1) := by
  refine BordismFamilyOfDim.ext (funext fun i ↦ intervals_intoGap_natAdd v i)
    (funext fun β ↦ Set.ext fun q ↦ ?_)
  rw [BordismFamily.mem_looping_part, mem_intoGap_part hK, Homeomorph.apply_symm_apply]
  exact and_iff_right (avoidsFirst_intoGap v β)

/-- The squashed family is the looping of the family put into the gaps. -/
theorem isLoopingOf_intoGap (v : BordismFamilyOfDim (d + r) r m (fun i ↦ K (Fin.natAdd d i)) l)
    (hK : ∀ i : Fin d, K (Fin.castAdd r i) = 1) :
    IsLoopingOf (v.squash d (ContinuousMap.const _ 1)) v.intoGap.toOfDim :=
  isLoopingOf_unprepend hK fun β p hp i ↦ by
    simp only [gapGrid, Fin.addCases_left]
    exact mem_Ioo_gapFamily (hK i ▸ one_ne_zero)
      (abs_lt_one_of_mem_squash (fun _ ↦ rfl) hp i.isLt) p.2

/-- Putting into the gaps commutes with reindexing. -/
theorem intoGap_reindex
    (v : BordismFamilyOfDim (d + r) r m (fun i ↦ K (Fin.natAdd d i)) b.len)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (hg : ∀ i : Fin d, Function.Bijective (g (Fin.castAdd r i))) (f : a ⟶ b) :
    (v.reindex φ (fun i ↦ g (Fin.natAdd d i)) f).intoGap = v.intoGap.reindex φ g f := by
  have hI : v.intoGap.intervals.reindex g f =
      (v.reindex φ (fun i ↦ g (Fin.natAdd d i)) f).intoGap.intervals := by
    refine funext fun i ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · show IntervalFamily.reindex _ _ f = _
      rw [intervals_intoGap_castAdd, intervals_intoGap_castAdd, gapFamily_reindex _ (hg i)]
    · show IntervalFamily.reindex _ _ f = _
      rw [intervals_intoGap_natAdd, intervals_intoGap_natAdd]
      rfl
  refine BordismFamily.ext hI.symm (funext fun β' ↦ Set.ext fun p ↦ ?_)
  show timeParam p ∈ (v.reindex φ (fun i ↦ g (Fin.natAdd d i)) f).intoGap.intervals.box ∧
    prependTimesHomeomorph d r a.len p ∈
      ((v.reindex φ (fun i ↦ g (Fin.natAdd d i)) f).squash d (ContinuousMap.const _ 1)).part β' ↔
      _
  rw [show ContinuousMap.const (TopologicalSimplex a.len) (1 : unitInterval) =
    (ContinuousMap.const _ 1).comp (TopologicalSimplex.map f) from rfl,
    ← squash_reindex v d (ContinuousMap.const _ 1) φ (fun i ↦ g (Fin.natAdd d i)) f]
  constructor
  · rintro ⟨hb, -, β, hβ, hp⟩
    have hb' : timeParam p ∈ (v.intoGap.intervals.reindex g f).box := hI ▸ hb
    exact ⟨hb', β, hβ,
      v.intoGap.intervals.mapsTo_box_reindex g f (x := timeParam p) hb', hp⟩
  · rintro ⟨hb, β, hβ, -, hp⟩
    have hb' : timeParam p ∈
        (v.reindex φ (fun i ↦ g (Fin.natAdd d i)) f).intoGap.intervals.box := hI ▸ hb
    exact ⟨hb', fun i ↦ ((isTailOf_gapGrid _).mem_box_iff.1 hb').2 i, β, hβ, hp⟩

end BordismFamilyOfDim

end Canon.Bordism
