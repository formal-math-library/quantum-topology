import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.MovedField
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.RestrictFields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalGrid

/-!
# Deforming families of bordisms to normal grids

In a direction with a marked interval a grid is normalised by standardising it in the other
directions and, in the given one, by the affine change of time taking the marked interval to
`[0, 1]`. Interpolated and followed by shrinking, this gives a path from each family with a field
to one on a shrunk normal grid. The path is natural in the simplex and commutes with reindexing in
the given direction along maps keeping the marked interval.

## Main definitions

* `Canon.Bordism.IntervalGrid.normalize`: the grids at a stage of normalising.
* `Canon.Bordism.StructuredFamily.normalize`: the families at a stage of normalising.
* `Canon.Bordism.StructuredFamily.normalPath`: normalising and shrinking at the same stage.
-/

open CategoryTheory Set
open scoped ContDiff

namespace Canon.Bordism

variable {n m l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

namespace IntervalFamily

variable {k : ℕ} (I : IntervalFamily k l) (t : Fin (k + 1))
  (u : C(TopologicalSimplex l, unitInterval))

/-- The slope of the affine change of time at the stage `u` of normalising the `t`-th interval. -/
noncomputable def normalSlope (s : TopologicalSimplex l) : ℝ :=
  1 - (u s : ℝ) + (u s : ℝ) / (I.hi t s - I.lo t s)

/-- The slope of normalising is positive. -/
theorem normalSlope_pos (s : TopologicalSimplex l) : 0 < I.normalSlope t u s := by
  have h := sub_pos.2 (I.lo_lt_hi t s)
  rcases (u s).2.2.lt_or_eq with hu | hu
  · exact add_pos_of_pos_of_nonneg (sub_pos.2 hu) (div_nonneg (u s).2.1 h.le)
  · simp [normalSlope, hu, I.lo_lt_hi t s]

/-- The slope of normalising is continuous. -/
theorem continuous_normalSlope : Continuous (I.normalSlope t u) := by
  have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
  exact (continuous_const.sub hu).add
    (hu.div ((I.continuous_hi t).sub (I.continuous_lo t)) fun s ↦ (sub_pos.2 (I.lo_lt_hi t s)).ne')

/-- The affine change of time at the stage `u` of taking the `t`-th interval to `[0, 1]`. -/
noncomputable def normalTime (q : ℝ × TopologicalSimplex l) : ℝ :=
  I.normalSlope t u q.2 * q.1 - (u q.2 : ℝ) * I.lo t q.2 / (I.hi t q.2 - I.lo t q.2)

/-- Normalising is smooth along the line. -/
theorem isSmoothAlongFibres_normalTime : IsSmoothAlongFibres (I.normalTime t u) univ := by
  have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
  have hp : Continuous fun s ↦
      (I.normalSlope t u s, (u s : ℝ) * I.lo t s / (I.hi t s - I.lo t s)) :=
    (I.continuous_normalSlope t u).prodMk ((hu.mul (I.continuous_lo t)).div
      ((I.continuous_hi t).sub (I.continuous_lo t)) fun s ↦ (sub_pos.2 (I.lo_lt_hi t s)).ne')
  exact IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : ℝ × ℝ × ℝ ↦ x.2.1 * x.1 - x.2.2) (by fun_prop) hp univ

/-- Normalising increases at positive rate. -/
theorem deriv_normalTime_pos (x : ℝ) (s : TopologicalSimplex l) :
    0 < deriv (fun y ↦ I.normalTime t u (y, s)) x := by
  have h : HasDerivAt (fun y ↦ I.normalTime t u (y, s)) (I.normalSlope t u s) x :=
    by
    simpa [normalTime] using (((hasDerivAt_id x).const_mul (I.normalSlope t u s)).sub_const
      ((u s : ℝ) * I.lo t s / (I.hi t s - I.lo t s)))
  rw [h.deriv]
  exact I.normalSlope_pos t u s

/-- Normalising is increasing. -/
theorem strictMono_normalTime (s : TopologicalSimplex l) :
    StrictMono fun y ↦ I.normalTime t u (y, s) :=
  strictMono_of_deriv_pos (I.deriv_normalTime_pos t u · s)

/-- The configuration at the stage `u` of normalising. -/
noncomputable def normalize : IntervalFamily k l where
  lo j s := I.normalTime t u (I.lo j s, s)
  hi j s := I.normalTime t u (I.hi j s, s)
  continuous_lo j := (continuousOn_univ.1 (I.isSmoothAlongFibres_normalTime t u).continuousOn).comp
    ((I.continuous_lo j).prodMk continuous_id)
  continuous_hi j := (continuousOn_univ.1 (I.isSmoothAlongFibres_normalTime t u).continuousOn).comp
    ((I.continuous_hi j).prodMk continuous_id)
  lo_lt_hi j s := I.strictMono_normalTime t u s (I.lo_lt_hi j s)
  monotone_lo s := (I.strictMono_normalTime t u s).monotone.comp (I.monotone_lo s)
  monotone_hi s := (I.strictMono_normalTime t u s).monotone.comp (I.monotone_hi s)

/-- Before normalising starts the line is unchanged. -/
theorem normalTime_of_eq_zero {s : TopologicalSimplex l} (h : u s = 0) (x : ℝ) :
    I.normalTime t u (x, s) = x := by
  simp [normalTime, normalSlope, h]

/-- Before normalising starts the intervals are unchanged. -/
theorem normalize_eq_self (h : ∀ s, u s = 0) : I.normalize t u = I := by
  ext j s <;> exact I.normalTime_of_eq_zero t u (h s) _

/-- At the end of normalising the marked interval is `[0, 1]`. -/
theorem normalize_of_eq_one {s : TopologicalSimplex l} (h : u s = 1) :
    (I.normalize t u).lo t s = 0 ∧ (I.normalize t u).hi t s = 1 := by
  have := (sub_pos.2 (I.lo_lt_hi t s)).ne'
  simp only [normalize, normalTime, normalSlope, h, Set.Icc.coe_one]
  constructor <;> field_simp <;> ring

/-- Standardising commutes with changes of the parameter and relabellings keeping the indices. -/
theorem standardize_reindex_of_val {k₁ : ℕ} (I : IntervalFamily k b.len)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) (g : Fin (k₁ + 1) →o Fin (k + 1))
    (hk : k₁ = k) (hg : ∀ x, (g x : ℕ) = x) :
    (I.reindex g f).standardize (u.comp (TopologicalSimplex.map f)) =
      (I.standardize u).reindex g f := by
  subst hk
  obtain rfl : g = OrderHom.id := OrderHom.ext _ _ (funext fun x ↦ Fin.ext (hg x))
  rfl

/-- The standardising changes of time commute with changes of the parameter and relabellings
keeping the indices. -/
theorem timeMap_reindex_of_val {k₁ : ℕ} (I : IntervalFamily k b.len)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) (g : Fin (k₁ + 1) →o Fin (k + 1))
    (hk : k₁ = k) (hg : ∀ x, (g x : ℕ) = x) (y : ℝ) (s : TopologicalSimplex a.len) :
    (I.reindex g f).timeMap (u.comp (TopologicalSimplex.map f)) (y, s) =
      I.timeMap u (y, TopologicalSimplex.map f s) := by
  subst hk
  obtain rfl : g = OrderHom.id := OrderHom.ext _ _ (funext fun x ↦ Fin.ext (hg x))
  rfl

end IntervalFamily

namespace IntervalGrid

variable (I : IntervalGrid k l) (i : Fin n) (t : Fin (k i + 1))
  (u : C(TopologicalSimplex l, unitInterval))

/-- The grid at the stage `u` of normalising at the `t`-th interval in the direction `i`. -/
noncomputable def normalize : IntervalGrid k l :=
  Function.update (I.standardize u) i ((I i).normalize t u)

/-- At the end of normalising the grid is normal. -/
theorem isNormal_normalize (hu : ∀ s, u s = 1) : (I.normalize i t u).IsNormal i t := by
  refine ⟨fun j hj ↦ ?_, fun s ↦ ?_⟩
  · rw [normalize, Function.update_of_ne hj]
    exact (I j).standardize_eq_standard u hu
  · rw [normalize, Function.update_self]
    exact (I i).normalize_of_eq_one t u (hu s)

/-- Before normalising starts the grid is unchanged. -/
theorem normalize_eq_self (hu : ∀ s, u s = 0) : I.normalize i t u = I := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [normalize, Function.update_self]
    exact (I j).normalize_eq_self t u hu
  · rw [normalize, Function.update_of_ne hj]
    exact (I j).standardize_eq_self u hu

/-- Normalising commutes with changes of the parameter and with reindexing in the direction alone
along a map keeping the marked interval. -/
theorem normalize_reindex (I : IntervalGrid k b.len)
    (u : C(TopologicalSimplex b.len, unitInterval)) (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1))
    (f : a ⟶ b) (t' : Fin (k' i + 1)) (ht : g i t' = t)
    (hg : ∀ j, j ≠ i → k' j = k j ∧ ∀ x, (g j x : ℕ) = x) :
    (I.reindex g f).normalize i t' (u.comp (TopologicalSimplex.map f)) =
      (I.normalize i t u).reindex g f := by
  subst ht
  funext j
  simp only [normalize, IntervalGrid.reindex]
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact IntervalFamily.standardize_reindex_of_val (I j) u f (g j) (hg j hj).1 (hg j hj).2

end IntervalGrid

namespace AmbientMove

variable (I : IntervalGrid k l) (i : Fin n) (t : Fin (k i + 1))
  (u : C(TopologicalSimplex l, unitInterval))

/-- The move normalising a grid at the stage `u`: only times change. -/
noncomputable def normalize : AmbientMove n l where
  mix := .const _ 0
  shift := .const _ 0
  time := Function.update (fun j ↦ (I j).timeMap u) i ((I i).normalTime t u)
  smooth_time j := by
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact (I j).isSmoothAlongFibres_normalTime t u
    · rw [Function.update_of_ne hj]
      exact (I j).isSmoothAlongFibres_timeMap u
  deriv_time_pos j := by
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact (I j).deriv_normalTime_pos t u
    · rw [Function.update_of_ne hj]
      exact (I j).deriv_timeMap_pos u

/-- The normalising move maps a grid to the normalised grid. -/
theorem mapsGrid_normalize : (normalize I i t u).MapsGrid I (I.normalize i t u) := by
  refine ⟨fun j s ↦ ?_, fun j s ↦ ?_, fun j e s x _ ↦ ?_⟩
  all_goals
    simp only [normalize, IntervalGrid.normalize]
    rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact (I j).standardize_lo_zero u s
  · rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact (I j).standardize_hi_last u s
  · rw [Function.update_self, Function.update_self]
    exact fun h ↦ ⟨((I j).strictMono_normalTime t u s).le_iff_le.1 h.1,
      ((I j).strictMono_normalTime t u s).le_iff_le.1 h.2⟩
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact (I j).mem_Icc_of_timeMap_mem u e

/-- Before normalising starts times are unchanged. -/
theorem time_normalize_of_eq_zero {s : TopologicalSimplex l} (hu : u s = 0) (j : Fin n) (x : ℝ) :
    (normalize I i t u).time j (x, s) = x := by
  simp only [normalize]
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]
    exact (I j).normalTime_of_eq_zero t u hu x
  · rw [Function.update_of_ne hj]
    exact (I j).timeMap_of_eq_zero u hu x

/-- Normalising moves of a grid and of its reindexing in the direction alone are alike. -/
theorem time_normalize_reindex (I : IntervalGrid k b.len)
    (u : C(TopologicalSimplex b.len, unitInterval)) (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1))
    (f : a ⟶ b) (t' : Fin (k' i + 1)) (ht : g i t' = t)
    (hg : ∀ j, j ≠ i → k' j = k j ∧ ∀ x, (g j x : ℕ) = x) (j : Fin n) (x : ℝ)
    (s : TopologicalSimplex a.len) :
    (normalize (I.reindex g f) i t' (u.comp (TopologicalSimplex.map f))).time j (x, s) =
      (normalize I i t u).time j (x, TopologicalSimplex.map f s) := by
  subst ht
  simp only [normalize, IntervalGrid.reindex]
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact IntervalFamily.timeMap_reindex_of_val (I j) u f (g j) (hg j hj).1 (hg j hj).2 x s

end AmbientMove

namespace StructuredFamily

variable {D : FieldType n}

/-- Restricting to a finer grid over the same parameters commutes with reindexing. -/
theorem restrict_id_reindex (σ : StructuredFamily (fieldStructure D) m k b)
    (J : IntervalGrid k b.len) (h : J.Refines σ.family.intervals (ContinuousMap.id _))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) {J' : IntervalGrid k' a.len}
    (h' : J'.Refines (σ.reindex some g f).family.intervals (ContinuousMap.id _))
    (hJ : J' = J.reindex g f) :
    (σ.reindex some g f).restrict (ContinuousMap.id _) J' h' =
      (σ.restrict (ContinuousMap.id _) J h).reindex some g f := by
  subst hJ
  refine eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ rfl
  simp only [restrict, BordismFamily.restrict, BordismFamily.restrictPart, reindex, family,
    mem_ofPred_eq, BordismFamily.mem_reindex_part]
  exact ⟨fun hp ↦ ⟨hp.1, J.mapsTo_box_reindex g f (x := timeParam p) hp.1, hp.2.2⟩,
    fun hp ↦ ⟨hp.1, h'.mapsTo_box (q := timeParam p) hp.1, hp.2.2⟩⟩

variable (x : StructuredFamily (fieldStructure D) m k a) (i : Fin n) (t : Fin (k i + 1))
  (u : C(TopologicalSimplex a.len, unitInterval))

/-- A family at the stage `u` of normalising, its field carried along by the derivative. -/
noncomputable def normalize : StructuredFamily (fieldStructure D) m k a :=
  x.move (.normalize x.family.intervals i t u) (x.family.intervals.normalize i t u)
    (AmbientMove.mapsGrid_normalize _ i t u)

/-- The path from a family to its normalisation shrunk: normalising and shrinking at the stage
`u`. -/
noncomputable def normalPath : StructuredFamily (fieldStructure D) m k a :=
  (x.normalize i t u).restrict (ContinuousMap.id _)
    ((x.family.intervals.normalize i t u).shrink u) (IntervalGrid.refines_shrink _ u)

/-- The normalisation lies on a normal grid. -/
theorem isNormal_normalize (hu : ∀ s, (u s : ℝ) = 1) :
    (x.normalize i t u).family.intervals.IsNormal i t :=
  IntervalGrid.isNormal_normalize _ i t u fun s ↦ Subtype.ext (hu s)

/-- The normalising path starts at the family. -/
theorem normalPath_eq_self (hu : ∀ s, (u s : ℝ) = 0) : x.normalPath i t u = x := by
  have hu' : ∀ s, u s = 0 := fun s ↦ Subtype.ext (hu s)
  have hJ := x.family.intervals.normalize_eq_self i t u hu'
  have hI : (x.family.intervals.normalize i t u).shrink u = x.family.intervals := by
    rw [hJ, IntervalGrid.shrink_eq_self _ hu]
  have h₀ : x.normalize i t u = x :=
    move_eq_self hJ (fun _ ↦ rfl) (fun _ ↦ rfl)
      fun j y s ↦ AmbientMove.time_normalize_of_eq_zero _ i t u (hu' s) j y
  refine eq_of_value_eq ?_ fun p hp hp' ↦ ?_
  · refine BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ ?_)
    show timeParam p ∈ _ ∧ p ∈ (x.normalize i t u).family.part β ↔ _
    rw [h₀, hI]
    exact and_iff_right_of_imp fun hp ↦ (x.family.isBordismFamily β).mem_box p hp
  · refine (value_restrict _ _ _ _ hp).trans ?_
    exact value_congr h₀ _ hp'

/-- Normalising is natural in the simplex and commutes with reindexing in the direction alone
along maps keeping the marked interval. -/
theorem normalize_reindex (x : StructuredFamily (fieldStructure D) m k b)
    (u : C(TopologicalSimplex b.len, unitInterval)) (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1))
    (f : a ⟶ b) (t' : Fin (k' i + 1)) (ht : g i t' = t)
    (hg : ∀ j, j ≠ i → k' j = k j ∧ ∀ y, (g j y : ℕ) = y) :
    (x.reindex some g f).normalize i t' (u.comp (TopologicalSimplex.map f)) =
      (x.normalize i t u).reindex some g f :=
  move_reindex x _ _ _ g f _ _ _
    (IntervalGrid.normalize_reindex i t x.family.intervals u g f t' ht hg) (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun j y s ↦
      AmbientMove.time_normalize_reindex i t x.family.intervals u g f t' ht hg j y s

/-- The normalising path is natural in the simplex and commutes with reindexing in the direction
alone along maps keeping the marked interval. -/
theorem normalPath_reindex (x : StructuredFamily (fieldStructure D) m k b)
    (u : C(TopologicalSimplex b.len, unitInterval)) (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1))
    (f : a ⟶ b) (t' : Fin (k' i + 1)) (ht : g i t' = t)
    (hg : ∀ j, j ≠ i → k' j = k j ∧ ∀ y, (g j y : ℕ) = y) :
    (x.reindex some g f).normalPath i t' (u.comp (TopologicalSimplex.map f)) =
      (x.normalPath i t u).reindex some g f := by
  have hgrid : ((x.reindex some g f).family.intervals.normalize i t'
      (u.comp (TopologicalSimplex.map f))).shrink (u.comp (TopologicalSimplex.map f)) =
      ((x.family.intervals.normalize i t u).shrink u).reindex g f := by
    show ((x.family.intervals.reindex g f).normalize i t' _).shrink _ = _
    rw [IntervalGrid.normalize_reindex i t x.family.intervals u g f t' ht hg,
      IntervalGrid.shrink_reindex]
  unfold normalPath
  simp only [normalize_reindex i t x u g f t' ht hg]
  exact restrict_id_reindex _ _ _ g f _ hgrid

end StructuredFamily

end Canon.Bordism
