import Canon.Other.Proofs.HigherCategory.SegalSpace.Stabilisation
import Canon.Other.Proofs.HigherCategory.Tangle.Framing
import Canon.Other.Proofs.Lemmas.HigherCategory.Tangle.AffineImage
import Canon.Other.Proofs.Lemmas.HigherCategory.Tangle.Tangent

/-!
# Stabilisation of framed tangles

A tangle in `ℝ^(k + n)` is one in `ℝ^(k + 1 + n)` along the linear inclusion. In boxes the new
disc coordinate is `1/2`, between the intervals `[0, 1/4]` and `[3/4, 1]`.
-/

open CategoryTheory Opposite Set Simplicial

namespace Canon.HigherTangle

open Bordism

variable {k n l : ℕ} {a b : SimplexCategory} {lev : Fin (k + n) → ℕ} {lev' : Fin (k + 1 + n) → ℕ}

/-- The place of an old coordinate after stabilisation: the new one is at place `k`. -/
def oldCoord (k n : ℕ) : Fin (k + n) → Fin (k + 1 + n) :=
  Fin.addCases (fun i ↦ Fin.castAdd n i.castSucc) (Fin.natAdd (k + 1))

/-- The place of the new coordinate. -/
def newCoord (k n : ℕ) : Fin (k + 1 + n) := Fin.castAdd n (Fin.last k)

/-- The first `k` coordinates keep their places. -/
@[simp]
theorem oldCoord_castAdd (i : Fin k) :
    oldCoord k n (Fin.castAdd n i) = Fin.castAdd n i.castSucc :=
  Fin.addCases_left i

/-- The last `n` coordinates move up by one place. -/
@[simp]
theorem oldCoord_natAdd (i : Fin n) : oldCoord k n (Fin.natAdd k i) = Fin.natAdd (k + 1) i :=
  Fin.addCases_right i

/-- Every place is an old one or the new one. -/
theorem oldCoord_or_newCoord (j : Fin (k + 1 + n)) :
    (∃ i, oldCoord k n i = j) ∨ j = newCoord k n := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ Or.inl ⟨_, oldCoord_natAdd j⟩) j
  exact Fin.lastCases (Or.inr rfl) (fun j ↦ Or.inl ⟨_, oldCoord_castAdd j⟩) j

/-- The linear inclusion `ℝ^(k + n) → ℝ^(k + 1 + n)`. -/
noncomputable def stabilisationMap (k n : ℕ) : (Fin (k + n) → ℝ) →L[ℝ] Fin (k + 1 + n) → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        Fin.addCases (Fin.lastCases 0 fun i ↦ x (Fin.castAdd n i)) fun i ↦ x (Fin.natAdd k i)
      map_add' := fun x y ↦ funext fun j ↦ Fin.addCases
        (fun j ↦ Fin.lastCases (by simp) (fun j ↦ by simp) j) (fun j ↦ by simp) j
      map_smul' := fun c x ↦ funext fun j ↦ Fin.addCases
        (fun j ↦ Fin.lastCases (by simp) (fun j ↦ by simp) j) (fun j ↦ by simp) j }

/-- The projection forgetting the new coordinate. -/
noncomputable def forgetCoord (k n : ℕ) : (Fin (k + 1 + n) → ℝ) →L[ℝ] Fin (k + n) → ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℝ (oldCoord k n))

/-- Forgetting the new coordinate reads off the old places. -/
@[simp]
theorem forgetCoord_apply (y : Fin (k + 1 + n) → ℝ) (i : Fin (k + n)) :
    forgetCoord k n y i = y (oldCoord k n i) :=
  rfl

/-- The inclusion keeps the old coordinates. -/
@[simp]
theorem stabilisationMap_oldCoord (x : Fin (k + n) → ℝ) (i : Fin (k + n)) :
    stabilisationMap k n x (oldCoord k n i) = x i := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp [stabilisationMap]

/-- The inclusion has new coordinate `0`. -/
@[simp]
theorem stabilisationMap_newCoord (x : Fin (k + n) → ℝ) :
    stabilisationMap k n x (newCoord k n) = 0 := by
  simp [stabilisationMap, newCoord]

/-- Forgetting the new coordinate is a retraction of the inclusion. -/
theorem forgetCoord_stabilisationMap (x : Fin (k + n) → ℝ) :
    forgetCoord k n (stabilisationMap k n x) = x :=
  funext fun i ↦ by simp

/-- The centre of the new coordinate. -/
noncomputable def newCentre (k n : ℕ) : Fin (k + 1 + n) → ℝ := Pi.single (newCoord k n) (1 / 2)

/-- The new place is none of the old ones. -/
theorem oldCoord_ne_newCoord (i : Fin (k + n)) : oldCoord k n i ≠ newCoord k n := fun h ↦ by
  have := stabilisationMap_oldCoord (fun _ : Fin (k + n) ↦ (1 : ℝ)) i
  rw [h, stabilisationMap_newCoord] at this
  exact zero_ne_one this

/-- A family of intervals with its index renamed along an equality. -/
def castIntervals {c c' : ℕ} (h : c = c') (I : IntervalFamily c l) : IntervalFamily c' l where
  lo j := I.lo (Fin.cast (congrArg (· + 1) h.symm) j)
  hi j := I.hi (Fin.cast (congrArg (· + 1) h.symm) j)
  continuous_lo _ := I.continuous_lo _
  continuous_hi _ := I.continuous_hi _
  lo_lt_hi _ := I.lo_lt_hi _
  monotone_lo s := (I.monotone_lo s).comp fun _ _ h ↦ h
  monotone_hi s := (I.monotone_hi s).comp fun _ _ h ↦ h

/-- The intervals `[0, 1/4] ≤ [3/4, 1]`. -/
noncomputable def endIntervals (l : ℕ) : IntervalFamily 1 l where
  lo j _ := if (j : ℕ) = 0 then 0 else 3 / 4
  hi j _ := if (j : ℕ) = 0 then 1 / 4 else 1
  continuous_lo _ := continuous_const
  continuous_hi _ := continuous_const
  lo_lt_hi j _ := by fin_cases j <;> norm_num
  monotone_lo _ := Fin.monotone_iff_le_succ.2 fun j ↦ by fin_cases j; norm_num
  monotone_hi _ := Fin.monotone_iff_le_succ.2 fun j ↦ by fin_cases j; norm_num

/-- The left ends `0` and `3/4`. -/
theorem endIntervals_lo (j : Fin 2) (s : TopologicalSimplex l) :
    (endIntervals l).lo j s = if (j : ℕ) = 0 then 0 else 3 / 4 :=
  rfl

/-- The right ends `1/4` and `1`. -/
theorem endIntervals_hi (j : Fin 2) (s : TopologicalSimplex l) :
    (endIntervals l).hi j s = if (j : ℕ) = 0 then 1 / 4 else 1 :=
  rfl

/-- The stabilised grid. -/
noncomputable def stabiliseGrid (hold : ∀ i, lev' (oldCoord k n i) = lev i)
    (hnew : lev' (newCoord k n) = 1) (I : IntervalGrid lev l) : IntervalGrid lev' l :=
  Fin.addCases (motive := fun j ↦ IntervalFamily (lev' j) l)
    (Fin.lastCases (motive := fun i ↦ IntervalFamily (lev' (Fin.castAdd n i)) l)
      (castIntervals hnew.symm (endIntervals l)) fun i ↦
        castIntervals ((hold (Fin.castAdd n i)).symm.trans (congrArg lev' (oldCoord_castAdd i)))
          (I (Fin.castAdd n i)))
    fun i ↦ castIntervals ((hold (Fin.natAdd k i)).symm.trans (congrArg lev' (oldCoord_natAdd i)))
      (I (Fin.natAdd k i))

section Grid

variable (hold : ∀ i, lev' (oldCoord k n i) = lev i) (hnew : lev' (newCoord k n) = 1)
  (I : IntervalGrid lev l)

/-- In an old direction the stabilised grid is the old one. -/
theorem stabiliseGrid_oldCoord (i : Fin (k + n)) :
    stabiliseGrid hold hnew I (oldCoord k n i) = castIntervals (hold i).symm (I i) := by
  have key : ∀ {j j' : Fin (k + 1 + n)} (e : j' = j) (h : lev i = lev' j) (h' : lev i = lev' j'),
      stabiliseGrid hold hnew I j = castIntervals h (I i) →
        stabiliseGrid hold hnew I j' = castIntervals h' (I i) := by
    intro j j' e h h' H
    subst e
    exact H
  revert key
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · exact fun key ↦ key (oldCoord_castAdd i)
      ((hold _).symm.trans (congrArg lev' (oldCoord_castAdd i))) (hold _).symm
      ((Fin.addCases_left _).trans (Fin.lastCases_castSucc _))
  · exact fun key ↦ key (oldCoord_natAdd i)
      ((hold _).symm.trans (congrArg lev' (oldCoord_natAdd i))) (hold _).symm
      (Fin.addCases_right _)

/-- In the new direction the stabilised grid is `[0, 1/4] ≤ [3/4, 1]`. -/
theorem stabiliseGrid_newCoord :
    stabiliseGrid hold hnew I (newCoord k n) = castIntervals hnew.symm (endIntervals l) :=
  (Fin.addCases_left _).trans Fin.lastCases_last

/-- The left side of the box in an old direction is unchanged. -/
theorem lo_zero_oldCoord (i : Fin (k + n)) (s : TopologicalSimplex l) :
    (stabiliseGrid hold hnew I (oldCoord k n i)).lo 0 s = (I i).lo 0 s := by
  rw [stabiliseGrid_oldCoord]
  exact congrFun (congrArg (I i).lo (Fin.ext rfl)) s

/-- The right side of the box in an old direction is unchanged. -/
theorem hi_last_oldCoord (i : Fin (k + n)) (s : TopologicalSimplex l) :
    (stabiliseGrid hold hnew I (oldCoord k n i)).hi (Fin.last _) s =
      (I i).hi (Fin.last _) s := by
  rw [stabiliseGrid_oldCoord]
  exact congrFun (congrArg (I i).hi (Fin.ext (hold i))) s

/-- The stabilised box is the old one times `(0, 1)`. -/
theorem mem_box_stabiliseGrid (q : Point (k + 1 + n) l) :
    q ∈ (stabiliseGrid hold hnew I).box ↔
      q.1 (newCoord k n) ∈ Ioo (0 : ℝ) 1 ∧ (forgetCoord k n q.1, q.2) ∈ I.box := by
  have hn : (stabiliseGrid hold hnew I (newCoord k n)).lo 0 q.2 = 0 ∧
      (stabiliseGrid hold hnew I (newCoord k n)).hi (Fin.last _) q.2 = 1 := by
    rw [stabiliseGrid_newCoord]
    simp only [castIntervals, endIntervals_lo, endIntervals_hi]
    exact ⟨if_pos rfl, if_neg (by simp)⟩
  constructor
  · intro h
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa only [hn.1, hn.2] using h (newCoord k n)
    · simpa only [lo_zero_oldCoord, hi_last_oldCoord, forgetCoord_apply] using h (oldCoord k n i)
  · rintro ⟨h, h'⟩ j
    rcases oldCoord_or_newCoord j with ⟨i, rfl⟩ | rfl
    · simpa only [lo_zero_oldCoord, hi_last_oldCoord, forgetCoord_apply] using h' i
    · simpa only [hn.1, hn.2] using h

end Grid

/-- A family in the hyperplane where the new coordinate is `1/2`. -/
def stabiliseSet (M : Set (Point (k + n) l)) : Set (Point (k + 1 + n) l) :=
  {p | p.1 (newCoord k n) = 1 / 2 ∧ (forgetCoord k n p.1, p.2) ∈ M}

/-- A point with new coordinate `1/2` is the image of its projection. -/
theorem eq_stabilisationMap_add {y : Fin (k + 1 + n) → ℝ} (h : y (newCoord k n) = 1 / 2) :
    y = stabilisationMap k n (forgetCoord k n y) + newCentre k n := funext fun j ↦ by
  rcases oldCoord_or_newCoord j with ⟨i, rfl⟩ | rfl
  · simp [newCentre, oldCoord_ne_newCoord]
  · simp [newCentre, h]

/-- The stabilised family is the image of the family under the affine inclusion. -/
theorem stabiliseSet_eq_image (M : Set (Point (k + n) l)) :
    stabiliseSet M = (fun q ↦ (stabilisationMap k n q.1 + newCentre k n, q.2)) '' M := by
  ext p
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨_, hp, Prod.ext (eq_stabilisationMap_add h).symm rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨by simp [newCentre], ?_⟩
    convert hq
    exact funext fun i ↦ by simp [newCentre, oldCoord_ne_newCoord]

/-- The tangent spaces of the stabilised family are the images of the old ones. -/
theorem tangentSpace_stabiliseSet (M : Set (Point (k + n) l)) {p : Point (k + 1 + n) l}
    (hp : p.1 (newCoord k n) = 1 / 2) :
    tangentSpace (stabiliseSet M) p =
      (tangentSpace M (forgetCoord k n p.1, p.2)).map (stabilisationMap k n).toLinearMap := by
  have hf : fibre (stabiliseSet M) p.2 =
      (fun x ↦ stabilisationMap k n x + newCentre k n) '' fibre M p.2 := by
    ext y
    constructor
    · exact fun ⟨h, hy⟩ ↦ ⟨_, hy, (eq_stabilisationMap_add h).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact (stabiliseSet_eq_image M).symm ▸ ⟨(x, p.2), hx, rfl⟩
  rw [tangentSpace, hf]
  conv_lhs => rw [eq_stabilisationMap_add hp]
  rw [tangentConeAt_image_affine _ _ forgetCoord_stabilisationMap]
  exact Submodule.span_image _

/-- Stabilisation preserves families of tangles. -/
theorem IsTangleFamily.stabilise {I : IntervalGrid lev l} {M : Set (Point (k + n) l)}
    (hM : IsTangleFamily 0 n I M) (hold : ∀ i, lev' (oldCoord k n i) = lev i)
    (hnew : lev' (newCoord k n) = 1) :
    IsTangleFamily 0 n (stabiliseGrid hold hnew I) (stabiliseSet M) where
  subset_box p hp := (mem_box_stabiliseGrid hold hnew I p).2
    ⟨by rw [hp.1]; norm_num, hM.subset_box hp.2⟩
  isSubmanifold := by
    rw [stabiliseSet_eq_image]
    have hsub : IsFibrewiseSubmanifold n M := hM.isSubmanifold
    exact hsub.image_affine _ _ forgetCoord_stabilisationMap _
  isClosed p hp hbox := ⟨closure_minimal (fun q (hq : q ∈ stabiliseSet M) ↦ hq.1)
    (isClosed_eq ((continuous_apply _).comp continuous_fst) continuous_const) hp,
    hM.isClosed _ (map_mem_closure (f := fun q : Point (k + 1 + n) l ↦ (forgetCoord k n q.1, q.2))
      (by fun_prop) hp fun _ h ↦ h.2) ((mem_box_stabiliseGrid hold hnew I p).1 hbox).2⟩
  bounded := Bornology.IsBounded.all _
  transverse p hp j t ht := by
    change p.1 j ∈ _ at ht
    rcases oldCoord_or_newCoord j with ⟨i, rfl⟩ | rfl
    · rw [stabiliseGrid_oldCoord] at ht
      revert t
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> intro t ht
      · exact absurd ht (hM.notMem_interval hp.2 (i := Fin.castAdd n i)
          (by simp only [Fin.val_castAdd]; omega) _)
      · intro w
        obtain ⟨v, hv, hvw⟩ := hM.transverse _ hp.2 (Fin.natAdd k i) _ ht (forgetCoord k n w)
        have hvw : ∀ a, Fin.natAdd k i ≤ a → v a = forgetCoord k n w a := hvw
        refine ⟨stabilisationMap k n v, ?_, fun j hj ↦ ?_⟩
        · rw [tangentSpace_stabiliseSet M hp.1]
          exact Submodule.mem_map_of_mem hv
        · rw [oldCoord_natAdd] at hj
          revert hj
          refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j <;> intro hj
          · simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at hj
            omega
          · show stabilisationMap k n v (Fin.natAdd (k + 1) j) = _
            rw [← oldCoord_natAdd, stabilisationMap_oldCoord, hvw _ ?_, forgetCoord_apply]
            simp only [Fin.le_def, Fin.val_natAdd] at hj ⊢
            omega
    · rw [stabiliseGrid_newCoord, hp.1] at ht
      simp only [castIntervals, endIntervals_lo, endIntervals_hi, mem_Icc] at ht
      split_ifs at ht <;> linarith [ht.1, ht.2]

/-- The stabilised family of tangles. -/
noncomputable def TangleFamily.stabilise (σ : TangleFamily (k + n) n lev l)
    (hold : ∀ i, lev' (oldCoord k n i) = lev i) (hnew : lev' (newCoord k n) = 1) :
    TangleFamily (k + 1 + n) n lev' l :=
  ⟨stabiliseGrid hold hnew σ.intervals, stabiliseSet σ.carrier,
    σ.isTangleFamily.stabilise hold hnew⟩

/-- The inclusion carries the last `n` basis vectors to the last `n`. -/
theorem stabilisationMap_lastVectors (j : Fin n) :
    stabilisationMap k n (lastVectors n k j) = lastVectors n (k + 1) j := funext fun i ↦ by
  rcases oldCoord_or_newCoord i with ⟨i, rfl⟩ | rfl
  · rw [stabilisationMap_oldCoord]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;>
      simp [lastVectors, Pi.single_apply, Fin.ext_iff]
    rw [if_neg (by omega), if_neg (by omega)]
  · rw [stabilisationMap_newCoord]
    simp [lastVectors, newCoord, Pi.single_apply, Fin.ext_iff]
    omega

/-- The stabilised splitting: the linear inclusion applied to the paths of frames. -/
noncomputable def Splitting.stabilise {T : Set (Point (k + n) a.len)} (φ : Splitting T) :
    Splitting (stabiliseSet T) where
  vec p t j := stabilisationMap k n (φ.vec ⟨(forgetCoord k n p.1.1, p.1.2), p.2.2⟩ t j)
  continuous_vec := by
    have h : Continuous fun p : stabiliseSet T ↦
        (⟨(forgetCoord k n p.1.1, p.1.2), p.2.2⟩ : T) :=
      (((forgetCoord k n).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    exact continuous_pi fun j ↦ (stabilisationMap k n).continuous.comp
      ((continuous_apply j).comp (φ.continuous_vec.comp (h.prodMap continuous_id)))
  linearIndependent p t := (φ.linearIndependent _ t).map' (stabilisationMap k n).toLinearMap
    (LinearMap.ker_eq_bot.2
      (Function.LeftInverse.injective forgetCoord_stabilisationMap))
  vec_zero p := funext fun j ↦ by rw [φ.vec_zero]; exact stabilisationMap_lastVectors j
  span_one p := by
    rw [tangentSpace_stabiliseSet T p.2.1]
    refine Eq.trans ?_ (congrArg (Submodule.map (stabilisationMap k n).toLinearMap)
      (φ.span_one ⟨(forgetCoord k n p.1.1, p.1.2), p.2.2⟩))
    rw [← Submodule.span_image, ← range_comp]
    rfl

/-- Stabilisation of grids commutes with reindexing. -/
theorem stabiliseGrid_reindex {lev₂ : Fin (k + n) → ℕ} {lev₂' : Fin (k + 1 + n) → ℕ}
    (hold : ∀ i, lev' (oldCoord k n i) = lev i) (hnew : lev' (newCoord k n) = 1)
    (hold₂ : ∀ i, lev₂' (oldCoord k n i) = lev₂ i) (hnew₂ : lev₂' (newCoord k n) = 1)
    (I : IntervalGrid lev b.len) (g : ∀ i, Fin (lev₂ i + 1) →o Fin (lev i + 1))
    (g' : ∀ j, Fin (lev₂' j + 1) →o Fin (lev' j + 1))
    (hg : ∀ i t, (g' (oldCoord k n i) t : ℕ) = g i (Fin.cast (congrArg (· + 1) (hold₂ i)) t))
    (hg' : ∀ t, (g' (newCoord k n) t : ℕ) = t) (f : a ⟶ b) :
    stabiliseGrid hold₂ hnew₂ (I.reindex g f) = (stabiliseGrid hold hnew I).reindex g' f := by
  funext j
  rcases oldCoord_or_newCoord j with ⟨i, rfl⟩ | rfl
  · simp only [IntervalGrid.reindex, stabiliseGrid_oldCoord]
    ext t s <;> simp only [castIntervals, IntervalFamily.reindex, Function.comp_apply]
    · exact congrFun (congrArg (I i).lo (Fin.ext (hg i t).symm)) _
    · exact congrFun (congrArg (I i).hi (Fin.ext (hg i t).symm)) _
  · simp only [IntervalGrid.reindex, stabiliseGrid_newCoord]
    ext t s <;> simp [castIntervals, IntervalFamily.reindex, endIntervals_lo, endIntervals_hi, hg']

/-- Families with splittings are equal when the families and the frames are. -/
theorem mk_splitting_ext {σ τ : StructuredFamily n (splittingStructure n k) lev a}
    (h : σ.1 = τ.1) (hv : ∀ p hp hp', Splitting.vec σ.2 ⟨p, hp⟩ = Splitting.vec τ.2 ⟨p, hp'⟩) :
    σ = τ := by
  obtain ⟨σ, φ⟩ := σ
  obtain ⟨τ, ψ⟩ := τ
  obtain rfl := h
  exact congrArg (Sigma.mk σ) (Splitting.ext (funext fun p ↦ hv p.1 p.2 p.2))

/-- The stabilised family with its splitting. -/
noncomputable def stabiliseFramed (σ : StructuredFamily n (splittingStructure n k) lev a)
    (hold : ∀ i, lev' (oldCoord k n i) = lev i) (hnew : lev' (newCoord k n) = 1) :
    StructuredFamily n (splittingStructure n (k + 1)) lev' a :=
  ⟨σ.1.stabilise hold hnew, Splitting.stabilise σ.2⟩

/-- Stabilisation commutes with reindexing. -/
theorem stabiliseFramed_reindex {lev₂ : Fin (k + n) → ℕ} {lev₂' : Fin (k + 1 + n) → ℕ}
    (σ : StructuredFamily n (splittingStructure n k) lev b)
    (hold : ∀ i, lev' (oldCoord k n i) = lev i) (hnew : lev' (newCoord k n) = 1)
    (hold₂ : ∀ i, lev₂' (oldCoord k n i) = lev₂ i) (hnew₂ : lev₂' (newCoord k n) = 1)
    (g : ∀ i, Fin (lev₂ i + 1) →o Fin (lev i + 1))
    (g' : ∀ j, Fin (lev₂' j + 1) →o Fin (lev' j + 1))
    (hg : ∀ i t, (g' (oldCoord k n i) t : ℕ) = g i (Fin.cast (congrArg (· + 1) (hold₂ i)) t))
    (hg' : ∀ t, (g' (newCoord k n) t : ℕ) = t) (f : a ⟶ b) :
    stabiliseFramed (σ.reindex g f) hold₂ hnew₂ =
      (stabiliseFramed σ hold hnew).reindex g' f := by
  have hI := stabiliseGrid_reindex hold hnew hold₂ hnew₂ σ.1.intervals g g' hg hg' f
  refine mk_splitting_ext (TangleFamily.ext hI (Set.ext fun p ↦ ?_)) fun p hp hp' ↦ rfl
  show p.1 (newCoord k n) = 1 / 2 ∧ _ ↔ p ∈ ((stabiliseGrid hold hnew σ.1.intervals).reindex g' f).box ∧
    (p.1 (newCoord k n) = 1 / 2 ∧ _)
  rw [← hI, mem_box_stabiliseGrid]
  exact ⟨fun ⟨h, hbox, hm⟩ ↦ ⟨⟨by rw [h]; norm_num, hbox⟩, h, hm⟩,
    fun ⟨⟨_, hbox⟩, h, hm⟩ ↦ ⟨h, hbox, hm⟩⟩

/-- Inserting `[1]` keeps the index at an old place. -/
theorem insertOne_eval_oldCoord (i : Fin (k + n)) :
    MultiSimplex.insertOne k n ⋙ Pi.eval _ (oldCoord k n i) =
      Pi.eval (fun _ : Fin (k + n) ↦ SimplexCategory) i := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · rw [oldCoord_castAdd, MultiSimplex.insertOne_eval_castSucc]
  · rw [oldCoord_natAdd, MultiSimplex.insertOne_eval_natAdd]

/-- The values of a map of simplices given by a functor only depend on the functor up to
equality. -/
theorem toOrderHom_map_congr {C : Type*} [Category C] {F G : C ⥤ SimplexCategory} (h : F = G)
    {x y : C} (θ : x ⟶ y) {t : Fin ((F.obj x).len + 1)} {t' : Fin ((G.obj x).len + 1)}
    (ht : (t : ℕ) = t') :
    ((F.map θ).toOrderHom t : ℕ) = (G.map θ).toOrderHom t' := by
  subst h
  obtain rfl := Fin.ext ht
  rfl

/-- Inserting `[1]` keeps the length at an old place. -/
theorem len_insertOne_oldCoord (v : MultiSimplex (k + n)) (i : Fin (k + n)) :
    ((MultiSimplex.insertOne k n).obj v (oldCoord k n i)).len = (v i).len :=
  congrArg SimplexCategory.len (Functor.congr_obj (insertOne_eval_oldCoord i) v)

/-- The length at the new place is `1`. -/
theorem len_insertOne_newCoord (v : MultiSimplex (k + n)) :
    ((MultiSimplex.insertOne k n).obj v (newCoord k n)).len = 1 :=
  congrArg SimplexCategory.len (Functor.congr_obj MultiSimplex.insertOne_eval_last v)

end Canon.HigherTangle

namespace Canon

open HigherTangle

/-- The stabilisation functor of framed tangles along the linear inclusion
`ℝ^(k + n) ⊆ ℝ^(k + 1 + n)`, the new coordinate following the first `k`: the `E_k`-monoidal functor
from tangles in codimension `k` to the underlying `E_k`-monoidal category of those in codimension
`k + 1`, before completion.


-/
noncomputable def PTangFr.stabilise (n k : ℕ) :
    PTangFr n k ⟶ (MultiSimplex.insertOne k n).op ⋙ PTangFr n (k + 1) where
  app A :=
    { app := fun L ↦ ↾fun σ ↦
        stabiliseFramed σ (len_insertOne_oldCoord A.unop) (len_insertOne_newCoord A.unop)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        exact stabiliseFramed_reindex σ (len_insertOne_oldCoord A.unop)
          (len_insertOne_newCoord A.unop) (len_insertOne_oldCoord A.unop)
          (len_insertOne_newCoord A.unop) (fun _ ↦ OrderHom.id) (fun _ ↦ OrderHom.id)
          (fun _ _ ↦ rfl) (fun _ ↦ rfl) f.unop }
  naturality A B u := by
    refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    refine stabiliseFramed_reindex σ _ _ _ _ _ _ (fun i t ↦ ?_) (fun t ↦ ?_) (𝟙 _)
    · exact toOrderHom_map_congr (insertOne_eval_oldCoord i) u.unop rfl
    · exact toOrderHom_map_congr MultiSimplex.insertOne_eval_last u.unop
        (t' := Fin.cast (congrArg (· + 1) (len_insertOne_newCoord B.unop)) t) rfl

end Canon
