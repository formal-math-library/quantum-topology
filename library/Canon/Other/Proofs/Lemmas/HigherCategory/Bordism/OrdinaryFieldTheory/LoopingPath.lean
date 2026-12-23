import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Looping
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.TopologicalSimplexZero

/-!
# The path from a family to the squashed family in the gaps

Let `v` be the looping of `w`, a family lying in the gaps of its two intervals in each of the first
`d` directions. First `v` is squashed, the intervals of the first `d` directions with it; then
these intervals are moved to `[-3, -1]` and `[1, 3]`. This is a path of families with empty
boundary from `w` to the squashed `v` in the gaps, natural in the remaining directions and in the
labels.

## Main definitions

* `Canon.Bordism.BordismFamily.loopingPath`

## Main results

* `Canon.Bordism.BordismFamily.loopingPath_zero`, `Canon.Bordism.BordismFamily.loopingPath_one`
* `Canon.Bordism.BordismFamily.reindex_loopingPath`
-/

open CategoryTheory Set Simplicial
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace Canon.Bordism

/-- Squashing is strictly monotone. -/
theorem strictMono_squashCoord (u : ℝ) : StrictMono (squashCoord u) :=
  strictMono_of_deriv_pos fun x ↦ deriv_squashCoord_pos u x

variable {k k' l : ℕ}

/-- The intervals with squashed end points. -/
def IntervalFamily.squash (I : IntervalFamily k l) (u : C(TopologicalSimplex l, unitInterval)) :
    IntervalFamily k l where
  lo j s := squashCoord (u s) (I.lo j s)
  hi j s := squashCoord (u s) (I.hi j s)
  continuous_lo j := contDiff_squashCoord.continuous.comp
    ((continuous_subtype_val.comp u.continuous).prodMk (I.continuous_lo j))
  continuous_hi j := contDiff_squashCoord.continuous.comp
    ((continuous_subtype_val.comp u.continuous).prodMk (I.continuous_hi j))
  lo_lt_hi j s := strictMono_squashCoord _ (I.lo_lt_hi j s)
  monotone_lo s := (strictMono_squashCoord _).monotone.comp (I.monotone_lo s)
  monotone_hi s := (strictMono_squashCoord _).monotone.comp (I.monotone_hi s)

/-- The strength of squashing along the first half of a path. -/
def squashStage : C(TopologicalSimplex 1, unitInterval) :=
  ⟨fun s ↦ projIcc 0 1 zero_le_one (2 * s.1 1), continuous_projIcc.comp
    (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩

/-- The share of the standard intervals along the second half of a path. -/
def moveStage : C(TopologicalSimplex 1, unitInterval) :=
  ⟨fun s ↦ projIcc 0 1 zero_le_one (2 * s.1 1 - 1), continuous_projIcc.comp
    ((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).sub
      continuous_const)⟩

/-- The intervals only move after the squashing is over. -/
theorem squashStage_eq_one {s : TopologicalSimplex 1} (h : (moveStage s : ℝ) ≠ 0) :
    (squashStage s : ℝ) = 1 := by
  have : 0 ≤ 2 * s.1 1 - 1 := by
    by_contra h'
    exact h (by simp [moveStage, projIcc_of_le_left _ (not_le.1 h').le])
  simp [squashStage, projIcc_of_right_le _ (show (1 : ℝ) ≤ 2 * s.1 1 by linarith)]

/-- The intervals along the path in a first direction. -/
def loopingIntervals (I : IntervalFamily k 0) : IntervalFamily k 1 :=
  ((I.reindex (a := ⦋1⦌) (b := ⦋0⦌) OrderHom.id (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).squash
    squashStage).combine (gapFamily k 1) moveStage

/-- The intervals along the path commute with bijective changes of the index. -/
theorem loopingIntervals_reindex (I : IntervalFamily k 0) (g : Fin (k' + 1) →o Fin (k + 1))
    (hg : Function.Bijective g) :
    (loopingIntervals I).reindex (a := ⦋1⦌) (b := ⦋1⦌) g (𝟙 _) =
      loopingIntervals (I.reindex (a := ⦋0⦌) (b := ⦋0⦌) g (𝟙 _)) := by
  have h : ∀ j, g j = 0 ↔ j = 0 := fun j ↦
    ⟨fun hj ↦ hg.1 (hj.trans (map_zero_last_of_bijective hg).1.symm),
      fun hj ↦ hj ▸ (map_zero_last_of_bijective hg).1⟩
  ext j s <;>
    simp [loopingIntervals, IntervalFamily.reindex, IntervalFamily.combine, IntervalFamily.squash,
      TopologicalSimplex.map_id, gapFamily, h]

variable {d r m m' : ℕ} {kk kk' : Fin r → ℕ} {K K' : Fin (d + r) → ℕ}

/-- The grid along the path: only the intervals of the first `d` directions move. -/
def loopingGrid (I : IntervalGrid K 0) : IntervalGrid K 1 :=
  Fin.addCases (fun i ↦ loopingIntervals (I (Fin.castAdd r i))) fun i ↦
    (I (Fin.natAdd d i)).reindex (a := ⦋1⦌) (b := ⦋0⦌) OrderHom.id
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

/-- The grid along the path commutes with changes of the index. -/
theorem loopingGrid_reindex (I : IntervalGrid K 0) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (hg : ∀ i : Fin d, Function.Bijective (g (Fin.castAdd r i))) :
    (loopingGrid I).reindex (a := ⦋1⦌) (b := ⦋1⦌) g (𝟙 _) =
      loopingGrid (I.reindex (a := ⦋0⦌) (b := ⦋0⦌) g (𝟙 _)) := by
  refine funext fun i ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · show IntervalFamily.reindex _ _ _ = _
    simp only [loopingGrid, Fin.addCases_left]
    exact loopingIntervals_reindex _ _ (hg i)
  · show IntervalFamily.reindex _ _ _ = _
    simp only [loopingGrid, Fin.addCases_right]
    ext j s <;> simp [IntervalGrid.reindex, IntervalFamily.reindex, TopologicalSimplex.map_id]

/-- Equal families read in all directions on equal grids are equal. -/
theorem BordismFamilyOfDim.unprepend_congr {v v' : BordismFamilyOfDim (d + r) r m kk l}
    {I I' : IntervalGrid K l} {hI : v.intervals.IsTailOf I} {hgap}
    {hI' : v'.intervals.IsTailOf I'} {hgap'} (hv : v = v') (h : I = I') :
    v.unprepend I hI hgap = v'.unprepend I' hI' hgap' := by
  subst hv h
  rfl

namespace BordismFamily

variable {v : BordismFamilyOfDim (d + r) r m kk 0} {w : BordismFamily (d + r) m K 0}

variable (d) in
/-- The family, constant along the path but for the squashing, of which the path is made. -/
def squashedPath (v : BordismFamilyOfDim (d + r) r m kk 0) :
    BordismFamilyOfDim (d + r) r m kk 1 :=
  (v.reindex (a := ⦋1⦌) (b := ⦋0⦌) some (fun _ ↦ OrderHom.id)
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).squash d squashStage

/-- The squashed family has the remaining intervals of the grid. -/
theorem isTailOf_loopingGrid (h : IsLoopingOf v (BordismFamily.toOfDim w)) :
    (squashedPath d v).intervals.IsTailOf (loopingGrid w.intervals) := fun i ↦ by
  obtain ⟨hk, e⟩ := h.1 i
  refine ⟨hk, fun j s ↦ ?_⟩
  simpa [squashedPath, BordismFamilyOfDim.squash_intervals, BordismFamilyOfDim.reindex,
    IntervalGrid.reindex, IntervalFamily.reindex, loopingGrid] using
    e j (TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) s)

/-- A first coordinate of the squashed family avoids the two moving intervals. -/
theorem notMem_loopingGrid (h : IsLoopingOf v (BordismFamily.toOfDim w))
    (β : Fin m) (q : Point r 1) (hq : q ∈ (squashedPath d v).part β) (i : Fin d)
    (j : Fin (K (Fin.castAdd r i) + 1)) :
    q.1.1 i ∉ Icc ((loopingGrid w.intervals (Fin.castAdd r i)).lo j q.2)
      ((loopingGrid w.intervals (Fin.castAdd r i)).hi j q.2) := by
  obtain ⟨q₀, ⟨-, γ, hγ, hq₀⟩, rfl⟩ := hq
  cases Option.some_injective _ hγ
  rw [h.2.2.1] at hq₀
  obtain ⟨p, hp, hpq⟩ := hq₀
  have hx : q₀.1.1 i = p.1.2 (Fin.castAdd r i) := by
    rw [← prependTimes_fst_castAdd p.1 i]
    exact congrArg (fun x : Point r 0 ↦ x.1.1 i) hpq.symm
  have hs : p.2 = TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) q₀.2 :=
    congrArg (fun x : Point r 0 ↦ x.2) hpq
  have hmem := ((w.isBordismFamily β).mem_box p hp (Fin.castAdd r i))
  have hout := h.2.1 β p hp i
  simp only [timeParam, mem_Ioo, hs] at hmem
  simp only [hs, mem_Icc, not_and, not_le, BordismFamily.toOfDim_intervals] at hout
  show (if (i : ℕ) < d then squashCoord (squashStage q₀.2) (q₀.1.1 i) else _) ∉
    Icc ((loopingGrid w.intervals (Fin.castAdd r i)).lo j q₀.2)
      ((loopingGrid w.intervals (Fin.castAdd r i)).hi j q₀.2)
  rw [if_pos i.isLt, hx]
  simp only [loopingGrid, Fin.addCases_left, loopingIntervals, IntervalFamily.combine,
    IntervalFamily.squash, IntervalFamily.reindex, Function.comp_apply, gapFamily, mem_Icc,
    not_and, not_le, OrderHom.id_coe, id]
  have ht0 : 0 ≤ (moveStage q₀.2 : ℝ) := (moveStage q₀.2).2.1
  have ht1 : (moveStage q₀.2 : ℝ) ≤ 1 := (moveStage q₀.2).2.2
  have hbd : (moveStage q₀.2 : ℝ) ≠ 0 →
      |squashCoord (squashStage q₀.2) (p.1.2 (Fin.castAdd r i))| < 1 :=
    fun hne ↦ by
      rw [squashStage_eq_one hne]
      exact abs_squashCoord_one_lt _
  set x := p.1.2 (Fin.castAdd r i)
  generalize (squashStage q₀.2 : ℝ) = u at hbd ⊢
  generalize (moveStage q₀.2 : ℝ) = t at ht0 ht1 hbd ⊢
  intro hlo
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [if_true] at hlo ⊢
    have hgt := strictMono_squashCoord u (hout 0 hmem.1.le)
    rcases ht0.eq_or_lt with h0 | h0
    · simpa [← h0] using hgt
    · have := (abs_lt.1 (hbd h0.ne')).1
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hgt.le)]
  · have hlast : j = Fin.last _ := by
      have := j.isLt
      have : (j : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 hj
      exact Fin.ext (by simp only [h.2.2.2 i, Fin.val_last] at *; omega)
    simp only [if_neg hj] at hlo ⊢
    subst hlast
    exfalso
    have hlt : x < (w.intervals (Fin.castAdd r i)).lo (Fin.last _)
        (TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) q₀.2) := by
      by_contra h'
      exact absurd (hout _ (not_lt.1 h')) (not_lt.2 hmem.2.le)
    have hgt := strictMono_squashCoord u hlt
    rcases ht0.eq_or_lt with h0 | h0
    · simp [← h0] at hlo
      exact absurd hlo (not_le.2 hgt)
    · have := (abs_lt.1 (hbd h0.ne')).2
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hgt.le)]

/-- The path from a family to the squashed looping in the gaps. -/
def loopingPath (h : IsLoopingOf v (BordismFamily.toOfDim w)) :
    BordismFamily (d + r) m K 1 :=
  (squashedPath d v).unprepend (loopingGrid w.intervals) (isTailOf_loopingGrid h)
    (notMem_loopingGrid h)

/-- The path lies in the gaps of its intervals. -/
theorem avoidsFirst_loopingPath (h : IsLoopingOf v (BordismFamily.toOfDim w))
    (β : Fin m) :
    (loopingPath h).intervals.AvoidsFirst d ((loopingPath h).part β) := fun p hp i j ↦ by
  have := notMem_loopingGrid h β _ hp.2 i j
  rwa [prependTimesHomeomorph_apply_coord] at this

/-- The path starts at the family. -/
theorem loopingPath_zero (h : IsLoopingOf v (BordismFamily.toOfDim w)) :
    (loopingPath h).reindex (a := ⦋0⦌) (b := ⦋1⦌) some (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ 1) = w := by
  let δ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.δ 1
  have hs : ∀ s, (TopologicalSimplex.map δ s).1 1 = 0 := fun s ↦ by
    show (stdSimplex.map _ s).1 1 = 0
    simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, δ]
    decide
  have hm : ∀ s, (moveStage (TopologicalSimplex.map δ s) : ℝ) = 0 := fun s ↦ by
    simp [moveStage, hs, projIcc_of_le_left _ (show (-1 : ℝ) ≤ 0 by norm_num)]
  have hu : ∀ s, ((squashStage.comp (TopologicalSimplex.map δ)) s : ℝ) = 0 := fun s ↦ by
    simp [squashStage, hs]
  have hv : (squashedPath d v).reindex (a := ⦋0⦌) (b := ⦋1⦌) some (fun _ ↦ OrderHom.id) δ =
      v := by
    rw [squashedPath, BordismFamilyOfDim.squash_reindex, BordismFamilyOfDim.squash_eq_self _ d hu,
      BordismFamilyOfDim.reindex_reindex, Subsingleton.elim (δ ≫ _) (𝟙 (⦋0⦌ : SimplexCategory))]
    exact v.reindex_id
  have hI : (loopingGrid w.intervals).reindex (a := ⦋0⦌) (b := ⦋1⦌) (fun _ ↦ OrderHom.id) δ =
      w.intervals := by
    refine funext fun i ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · ext j s <;>
        simp [IntervalGrid.reindex, IntervalFamily.reindex, loopingGrid, loopingIntervals,
          IntervalFamily.combine, IntervalFamily.squash, squashStage, hm, hs,
          squashCoord_zero, Subsingleton.elim _ s]
    · ext j s <;>
        simp [IntervalGrid.reindex, IntervalFamily.reindex, loopingGrid, Subsingleton.elim _ s]
  rw [loopingPath, BordismFamilyOfDim.reindex_unprepend (g' := fun _ ↦ OrderHom.id)
    (hI' := by rw [hv, hI]; exact h.1)
    (hgap' := BordismFamilyOfDim.notMem_Icc_reindex (notMem_loopingGrid h) _ _ _ _)]
  exact (BordismFamilyOfDim.unprepend_congr (hI' := h.1)
    (hgap' := fun β q hq i j ↦ by
      rw [h.2.2.1 β] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      simpa [prependTimes_fst_castAdd] using h.2.1 β p hp i j) hv hI).trans
    (BordismFamilyOfDim.eq_unprepend_of_isLoopingOf h)

/-- The path ends at the squashed family in the gaps. -/
theorem loopingPath_one (h : IsLoopingOf v (BordismFamily.toOfDim w))
    {w' : BordismFamily (d + r) m K 0}
    (h' : IsLoopingOf (v.squash d (ContinuousMap.const _ 1)) (BordismFamily.toOfDim w'))
    (hw' : ∀ i : Fin d, w'.intervals (Fin.castAdd r i) = gapFamily _ 0) :
    (loopingPath h).reindex (a := ⦋0⦌) (b := ⦋1⦌) some (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ 0) = w' := by
  let δ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.δ 0
  have hs : ∀ s, (TopologicalSimplex.map δ s).1 1 = 1 := fun s ↦ by
    show (stdSimplex.map _ s).1 1 = 1
    simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, δ, Subsingleton.elim s default]
    rfl
  have hm : ∀ s, (moveStage (TopologicalSimplex.map δ s) : ℝ) = 1 := fun s ↦ by
    simp [moveStage, hs]; norm_num
  have hu : squashStage.comp (TopologicalSimplex.map δ) = ContinuousMap.const _ 1 :=
    ContinuousMap.ext fun s ↦ Subtype.ext (by
      simp [squashStage, hs, projIcc_of_right_le _ (show (1 : ℝ) ≤ 2 by norm_num)])
  have hv : (squashedPath d v).reindex (a := ⦋0⦌) (b := ⦋1⦌) some (fun _ ↦ OrderHom.id) δ =
      v.squash d (ContinuousMap.const _ 1) := by
    rw [squashedPath, BordismFamilyOfDim.squash_reindex, hu,
      BordismFamilyOfDim.reindex_reindex, Subsingleton.elim (δ ≫ _) (𝟙 (⦋0⦌ : SimplexCategory))]
    exact congrArg (fun u ↦ BordismFamilyOfDim.squash u d _) v.reindex_id
  have hI : (loopingGrid w.intervals).reindex (a := ⦋0⦌) (b := ⦋1⦌) (fun _ ↦ OrderHom.id) δ =
      w'.intervals := by
    refine funext fun i ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [hw']
      ext j s <;>
        simp [IntervalGrid.reindex, IntervalFamily.reindex, loopingGrid, loopingIntervals,
          IntervalFamily.combine, hm, gapFamily]
    · obtain ⟨hk, e⟩ := h.1 i
      obtain ⟨_, e'⟩ := h'.1 i
      ext j s <;>
        simp only [IntervalGrid.reindex, IntervalFamily.reindex, loopingGrid, Fin.addCases_right,
          Function.comp_apply, OrderHom.id_coe, id, Subsingleton.elim _ s]
      · exact ((e (Fin.cast (by rw [hk]) j) s).1.symm.trans (e' _ s).1)
      · exact ((e (Fin.cast (by rw [hk]) j) s).2.symm.trans (e' _ s).2)
  rw [loopingPath, BordismFamilyOfDim.reindex_unprepend (g' := fun _ ↦ OrderHom.id)
    (hI' := by rw [hv, hI]; exact h'.1)
    (hgap' := BordismFamilyOfDim.notMem_Icc_reindex (notMem_loopingGrid h) _ _ _ _)]
  exact (BordismFamilyOfDim.unprepend_congr (hI' := h'.1)
    (hgap' := fun β q hq i j ↦ by
      rw [h'.2.2.1 β] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      simpa [prependTimes_fst_castAdd] using h'.2.1 β p hp i j) hv hI).trans
    (BordismFamilyOfDim.eq_unprepend_of_isLoopingOf h')

/-- The path commutes with reindexing. -/
theorem reindex_loopingPath (h : IsLoopingOf v (BordismFamily.toOfDim w))
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (hg : ∀ i : Fin d, Function.Bijective (g (Fin.castAdd r i)))
    (g' : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    {v' : BordismFamilyOfDim (d + r) r m' kk' 0} {w' : BordismFamily (d + r) m' K' 0}
    (h' : IsLoopingOf v' (BordismFamily.toOfDim w'))
    (hv : v.reindex (a := ⦋0⦌) (b := ⦋0⦌) φ g' (𝟙 _) = v')
    (hw : w.reindex (a := ⦋0⦌) (b := ⦋0⦌) φ g (𝟙 _) = w') :
    (loopingPath h).reindex (a := ⦋1⦌) (b := ⦋1⦌) φ g (𝟙 _) = loopingPath h' := by
  have hsv : (squashedPath d v).reindex (a := ⦋1⦌) (b := ⦋1⦌) φ g' (𝟙 _) = squashedPath d v' := by
    rw [← hv, squashedPath, squashedPath, BordismFamilyOfDim.squash_reindex,
      BordismFamilyOfDim.reindex_reindex, BordismFamilyOfDim.reindex_reindex,
      TopologicalSimplex.map_id, Category.id_comp, Category.comp_id]
    congr 2
    funext β
    cases hφ : φ β <;> simp [hφ]
  have hsI : (loopingGrid w.intervals).reindex (a := ⦋1⦌) (b := ⦋1⦌) g (𝟙 _) =
      loopingGrid w'.intervals :=
    (loopingGrid_reindex _ g hg).trans (by rw [← hw]; rfl)
  rw [loopingPath, BordismFamilyOfDim.reindex_unprepend (g' := g')
    (hI' := by rw [hsv, hsI]; exact isTailOf_loopingGrid h')
    (hgap' := BordismFamilyOfDim.notMem_Icc_reindex (notMem_loopingGrid h) _ _ _ _)]
  exact BordismFamilyOfDim.unprepend_congr hsv hsI

end BordismFamily

end Canon.Bordism
