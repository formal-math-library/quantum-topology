import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarAdjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarBands

/-!
# Adjointable cells of planar types

The steep step over the grid of bands, rising or falling, is a `(j + 1)`-cell of planar types with
`j` banded directions. The falling one has a right adjoint and the rising one a left adjoint: for
`j = 0` this is the adjunction of steps, and a banded direction in front moves it up one level.

## Main definitions

* `Canon.Bordism.bandStep`: the steep profile on the grid of bands.
* `Canon.Bordism.stepCell`: its type at the index of `(j + 1)`-cells.

## Main results

* `Canon.Bordism.hasRightAdjointAt_stepCell`, `hasLeftAdjointAt_stepCell`.
-/

open CategoryTheory Opposite Simplicial Set
open scoped ContDiff

namespace Canon.Bordism

open MultiSimplicialSpace

variable {j r : ℕ}

/-- The bands read in natural numbers. -/
theorem bandIntervals_eq (a l : ℕ) (p : Fin (a + 1)) (s : TopologicalSimplex l) :
    (bandIntervals a l).lo p s = (if (p : ℕ) = 0 then 0 else 3 / 4) ∧
      (bandIntervals a l).hi p s = if (p : ℕ) = 0 ∧ a ≠ 0 then 1 / 4 else 1 := by
  simp only [bandIntervals, Fin.val_eq_zero_iff, and_self]

/-- The line through `(1/2, 1/2)` of slope `4 ε`. -/
noncomputable def steepLine (ε t : ℝ) : ℝ := 1 / 2 + 4 * ε * (t - 1 / 2)

theorem deriv_steepLine (ε t : ℝ) : deriv (steepLine ε) t = 4 * ε := by
  have h : HasDerivAt (steepLine ε) (4 * ε * 1) t :=
    (((hasDerivAt_id' t).sub_const (1 / 2)).const_mul (4 * ε)).const_add (1 / 2)
  rw [h.deriv, mul_one]

/-- The steep profile on the grid of bands, for `ε = 1` rising and for `ε = -1` falling. -/
noncomputable def bandStep (j r : ℕ) {k : Fin (r + 2 + j) → ℕ}
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j → k i ≠ 0) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    PlanarGrid j r k 0 where
  grid := bandGrid k 0
  banded i hi _ p s := by
    rcases eq_or_ne p 0 with hp | hp <;> simp [bandGrid, bandIntervals, hp, hk i hi.le]
  profile _ :=
    { width := ContinuousMap.const _ (1 / 8)
      fn := fun x ↦ steepLine ε x.1
      width_pos := fun _ ↦ by norm_num
      smooth := IsSmoothAlongFibres.of_contDiff (by unfold steepLine; fun_prop)
      regular := fun s t _ _ _ _ _ ↦ by
        rw [deriv_steepLine]
        rcases hε with rfl | rfl <;> norm_num
      side := fun s i ↦ by
        have hk' := hk (planarFst j r) le_rfl
        simp only [bandGrid, bandIntervals_lo_zero, bandIntervals_hi_last,
          ContinuousMap.const_apply, steepLine]
        rcases eq_or_ne i 0 with hi | hi <;> rcases hε with rfl | rfl <;>
          simp only [bandIntervals, hi, hk', ne_eq, not_false_eq_true, and_true, ↓reduceIte,
            mem_Icc]
        · exact Or.inr fun t ht ↦ by linarith
        · exact Or.inl fun t ht ↦ by linarith
        · exact Or.inl fun t ht ↦ by linarith
        · exact Or.inr fun t ht ↦ by linarith }

/-- The type of the steep step at the index of `(j + 1)`-cells. -/
noncomputable def stepCell (j r : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ((planarTypes j r).obj (op (MultiSimplex.cell (j + 1) (r + 2 + j)))) _⦋0⦌ :=
  SSet.π₀.mk (X := (planarGrids j r).obj (op (MultiSimplex.cell (j + 1) (r + 2 + j))))
    (bandStep j r (fun i hi ↦ by simp [MultiSimplex.cell_len, Nat.lt_succ_of_le hi]) ε hε)

/-- The bands in front of a step give the step one level up. -/
theorem prependBandTypes_stepCell (j r : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ((prependBandTypes j r).app (op (MultiSimplex.cell (j + 1) (r + 2 + j)))).app _
        (stepCell j r ε hε) = stepCell (j + 1) r ε hε := by
  refine congrArg SSet.π₀.mk (PlanarGrid.ext (funext fun i ↦ ?_) (fun _ _ ↦ rfl) fun _ _ ↦ rfl)
  cases i using Fin.cases <;> rfl

/-- The centres of the bands in the time `t`, and `0` in the other directions. -/
noncomputable def bandCentres (r : ℕ) : ∀ i, Fin ((lineIndex r 1 i).len + 1) → ℝ :=
  fun i p ↦ if (i : ℕ) = 0 then if (p : ℕ) = 0 then 1 / 8 else 7 / 8 else 0

theorem isSketch_bandCentres (r : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsSketch (fun t ↦ 4 * ε * (t - 1 / 2)) (bandCentres r) := by
  refine ⟨fun i p q hpq ↦ ?_, fun t _ _ _ ↦ ?_, fun i ↦ ?_⟩
  · simp only [bandCentres]
    split_ifs with h₀ h₁ h₂ <;> norm_num
    all_goals exact absurd (Fin.le_def.1 hpq) (by omega)
  · have h : HasDerivAt (fun t ↦ 4 * ε * (t - 1 / 2)) (4 * ε * 1) t :=
      ((hasDerivAt_id' t).sub_const (1 / 2)).const_mul (4 * ε)
    rw [h.deriv]
    rcases hε with rfl | rfl <;> norm_num
  · simp only [bandCentres, planarFst, planarSnd, ↓reduceIte, one_ne_zero, zero_add, mem_Icc]
    rcases eq_or_ne (i : ℕ) 0 with hi | hi <;> rcases hε with rfl | rfl <;>
      simp only [hi, ↓reduceIte]
    · exact Or.inr fun t ht _ ↦ by linarith
    · exact Or.inl fun t ht _ ↦ by linarith
    · exact Or.inl fun t ht _ ↦ by linarith
    · exact Or.inr fun t ht _ ↦ by linarith

/-- With no banded direction the step can be deformed into a sketch. -/
theorem stepCell_zero_eq_sketchType (r : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    stepCell 0 r ε hε = sketchType (lineIndex r 1) (fun t ↦ 4 * ε * (t - 1 / 2)) (by fun_prop)
      (bandCentres r) (isSketch_bandCentres r hε) := by
  let φ : C(TopologicalSimplex 1, ℝ) :=
    ⟨fun s ↦ s.1 1, (continuous_apply 1).comp continuous_subtype_val⟩
  have hφ : ∀ s, φ s ∈ Icc (0 : ℝ) 1 := fun s ↦ ⟨s.2.1 1, stdSimplex.le_one s 1⟩
  -- the windows `[-u/2, u/2]` moved up to `[0, 1]`
  let lo : Fin (r + 2 + 0) → ℕ → ℝ → ℝ := fun i p τ ↦
    if (i : ℕ) = 0 then (if p = 0 then 0 else 3 / 4) else -τ / 8
  let hi : Fin (r + 2 + 0) → ℕ → ℝ → ℝ := fun i p τ ↦
    if (i : ℕ) = 0 then (if p = 0 then 1 / 4 else 1) else 1 - 7 * τ / 8
  let σ : PlanarGrid 0 r (fun i ↦ (lineIndex r 1 i).len) 1 :=
    { grid := fun i ↦
        { lo := fun p s ↦ lo i p (φ s)
          hi := fun p s ↦ hi i p (φ s)
          continuous_lo := fun p ↦ by simp only [lo]; split_ifs <;> fun_prop
          continuous_hi := fun p ↦ by simp only [hi]; split_ifs <;> fun_prop
          lo_lt_hi := fun p s ↦ by
            have := hφ s
            simp only [lo, hi, mem_Icc] at this ⊢
            split_ifs <;> linarith
          monotone_lo := fun s p q hpq ↦ by
            have : (p : ℕ) ≤ q := hpq
            simp only [lo]
            split_ifs <;> first | omega | linarith
          monotone_hi := fun s p q hpq ↦ by
            have : (p : ℕ) ≤ q := hpq
            simp only [hi]
            split_ifs <;> first | omega | linarith }
      banded := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      profile := fun _ ↦
        { width := ContinuousMap.const _ (1 / 8)
          fn := fun x ↦ steepLine ε x.1 - φ x.2 / 2
          width_pos := fun _ ↦ by norm_num
          smooth := IsSmoothAlongFibres.of_contDiff_param
            (g := fun x : ℝ × ℝ ↦ steepLine ε x.1 - x.2 / 2) (by unfold steepLine; fun_prop)
            φ.continuous univ
          regular := fun s t _ _ _ _ _ ↦ by
            dsimp only
            rw [deriv_sub_const, deriv_steepLine]
            rcases hε with rfl | rfl <;> norm_num
          side := fun s i ↦ by
            have := hφ s
            simp only [lo, hi, planarFst, planarSnd, ContinuousMap.const_apply, steepLine,
              zero_add, one_ne_zero, ↓reduceIte, mem_Icc] at this ⊢
            rcases eq_or_ne (i : ℕ) 0 with hi | hi <;> rcases hε with rfl | rfl <;>
              simp only [hi, ↓reduceIte]
            · exact Or.inr fun t ht ↦ by linarith
            · exact Or.inl fun t ht ↦ by linarith
            · exact Or.inl fun t ht ↦ by linarith
            · exact Or.inr fun t ht ↦ by linarith } }
  have hv : ∀ (i : Fin 2) (s : TopologicalSimplex 0),
      φ (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) = if i = 0 then 1 else 0 :=
    map_δ_apply_one
  refine SSet.π₀.sound (X := (planarGrids 0 r).obj (op (lineIndex r 1))) (SSet.Edge.mk σ ?_ ?_)
  · change σ.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1) = _
    refine PlanarGrid.ext (funext fun i ↦ IntervalFamily.ext (funext fun p ↦ funext fun s ↦ ?_)
      (funext fun p ↦ funext fun s ↦ ?_)) (fun _ _ ↦ rfl) fun _ _ ↦ funext fun x ↦ ?_
    all_goals
      simp only [σ, lo, hi, PlanarGrid.reindex, IntervalGrid.reindex, IntervalFamily.reindex,
        PlanarProfile.reindex, OrderHom.id_coe, id, Function.comp_apply, bandStep, bandGrid, hv]
    · refine Eq.trans ?_ (bandIntervals_eq _ _ _ _).1.symm
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        have hp : (p : ℕ) = 0 := Fin.val_eq_zero (show Fin 1 from p)
        simp [hp]
    · refine Eq.trans ?_ (bandIntervals_eq _ _ _ _).2.symm
      cases i using Fin.cases with
      | zero => simp [show (lineIndex r 1 0).len = 1 from rfl]
      | succ i =>
        have hp : (p : ℕ) = 0 := Fin.val_eq_zero (show Fin 1 from p)
        simp [hp, lineIndex, MultiSimplex.cons, MultiSimplex.zero]
    · simp
  · change σ.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0) = _
    refine PlanarGrid.ext (funext fun i ↦ IntervalFamily.ext (funext fun p ↦ funext fun s ↦ ?_)
      (funext fun p ↦ funext fun s ↦ ?_)) (fun _ _ ↦ rfl) fun _ _ ↦ funext fun x ↦ ?_
    all_goals
      simp only [σ, lo, hi, PlanarGrid.reindex, IntervalGrid.reindex, IntervalFamily.reindex,
        PlanarProfile.reindex, OrderHom.id_coe, id, Function.comp_apply, sketchGrid, bandCentres,
        ContinuousMap.const_apply, steepLine, hv]
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · norm_num

/-- A monotone walk through the bands is the step. -/
theorem lineWalk_eq_stepCell (r : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {R μ : ℕ → ℕ}
    (h : IsWalk 1 0 R μ) (hm : ∀ p < μ 1, 0 ≤ ε * ((R (p + 1) : ℝ) - R p))
    (h₀ : R (μ 0) = 0 ↔ ε = 1) (h₁ : R (μ 1) = 0 ↔ ε = -1) :
    lineWalk r 1 R μ h = stepCell 0 r ε hε := by
  rw [stepCell_zero_eq_sketchType]
  refine sketchType_eq_of_monotone (hq := contDiff_heightFn _ _) (ε := ε) hε
    (monotone_heightFn fun p hp ↦ ?_) ?_ ?_
    (fun t j _ ↦ ?_) (fun i hi ↦ funext fun p ↦ ?_) fun i ↦ ?_
  · rcases (Nat.lt_succ_iff.1 hp).eq_or_lt with rfl | hp'
    · simp [walkHeight]
    · simpa [walkHeight, min_eq_left hp'.le, min_eq_left (Nat.succ_le_of_lt hp')] using hm p hp'
  · rcases hε with rfl | rfl <;> intro s t hst <;> dsimp only <;> linarith
  · exact fun t j ↦ deriv_heightFn_ne_zero _ _ fun p ↦ by
      rw [walkCentres_snd]; exact abs_nat_sub_half _ _
  · have hd : HasDerivAt (fun t ↦ 4 * ε * (t - 1 / 2)) (4 * ε * 1) t :=
      ((hasDerivAt_id' t).sub_const (1 / 2)).const_mul (4 * ε)
    rw [hd.deriv]
    rcases hε with rfl | rfl <;> norm_num
  · have hi₀ : (i : ℕ) ≠ 0 := fun e ↦ hi (Fin.ext e)
    simp only [bandCentres, walkCentres, hi₀, ↓reduceIte]
    split_ifs with h'
    · have : (p : ℕ) = 0 := by
        obtain rfl : i = planarSnd 0 r := Fin.ext h'
        exact Nat.lt_one_iff.1 p.isLt
      simp [this]
    · rfl
  · have hi : μ i ≤ μ 1 := h.monotone_marks i.is_le le_rfl
    show walkFn R (μ 1) (walkCentres (lineIndex r 1) μ (planarFst 0 r) i) ≤ _ ↔ _
    rw [walkCentres_fst, walkCentres_snd, walkFn_eq_smoothStep R hi
      ⟨by linarith, by linarith⟩, smoothStep_of_le _ _ _ (by linarith), walkHeight, min_eq_left hi]
    simp only [bandCentres, planarFst, ↓reduceIte, Fin.val_zero, Nat.cast_zero]
    have hR : ((R (μ i) : ℝ) - 1 / 2 ≤ 0) ↔ R (μ i) = 0 := by
      constructor
      · intro h'
        by_contra hne
        have : (1 : ℝ) ≤ R (μ i) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
        linarith
      · intro h'; simp [h']
    rw [hR]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 i.is_le with e | e <;> rw [e] <;>
      rcases hε with rfl | rfl <;> norm_num at h₀ h₁ ⊢ <;> simp [h₀, h₁]

/-- The falling step is the falling cell. -/
theorem fallingStep_eq_stepCell (r : ℕ) :
    (fallingStep r).1 = stepCell 0 r (-1) (Or.inr rfl) :=
  lineWalk_eq_stepCell r _ (by decide : IsWalk 1 0 zigzag (seq [0, 1]))
    (fun p hp ↦ by
      obtain rfl : p = 0 := Nat.lt_one_iff.1 hp
      norm_num [zigzag, seq])
    (by norm_num [zigzag, seq]) (by norm_num [zigzag, seq])

/-- The rising step is the rising cell. -/
theorem risingStep_eq_stepCell (r : ℕ) :
    (risingStep r).1 = stepCell 0 r 1 (Or.inl rfl) := by
  have h : IsWalk 1 0 (seq [0, 0, 1]) (seq [1, 2]) := by decide
  have e := map_lineWalk (r := r) (𝟙 (⦋1⦌ : SimplexCategory))
    (h := (by decide : IsWalk 1 0 zigzag (seq [1, 2]))) h 0 (by decide)
  simp only [op_id, CategoryTheory.Functor.map_id, Object.map, NatTrans.id_app] at e
  refine Eq.trans e (lineWalk_eq_stepCell r _ h (fun p hp ↦ ?_) (by norm_num [seq])
    (by norm_num [seq]))
  obtain rfl | rfl : p = 0 ∨ p = 1 := by
    have : p < 2 := hp
    omega
  all_goals norm_num [seq]

/-- The falling cell has a right adjoint. -/
theorem hasRightAdjointAt_stepCell (j r : ℕ) :
    HasRightAdjointAt (j + 1) (planarTypes j r) (stepCell j r (-1) (Or.inr rfl)) := by
  induction j with
  | zero => exact fallingStep_eq_stepCell r ▸ hasRightAdjointAt_fallingStep r
  | succ j ih =>
    exact (holdsAt_succ_iff (n := r + 2 + j)).2 ⟨lowEnd j r, highEnd j r, _,
      congrArg SSet.π₀.mk (prependBandTypes_stepCell j r (-1) (Or.inr rfl)),
      HoldsAt.map isPairStable_right (prependBandHom j r) ih⟩

/-- The rising cell has a left adjoint. -/
theorem hasLeftAdjointAt_stepCell (j r : ℕ) :
    HasLeftAdjointAt (j + 1) (planarTypes j r) (stepCell j r 1 (Or.inl rfl)) := by
  induction j with
  | zero => exact risingStep_eq_stepCell r ▸ hasLeftAdjointAt_risingStep r
  | succ j ih =>
    exact (holdsAt_succ_iff (n := r + 2 + j)).2 ⟨lowEnd j r, highEnd j r, _,
      congrArg SSet.π₀.mk (prependBandTypes_stepCell j r 1 (Or.inl rfl)),
      HoldsAt.map isPairStable_left (prependBandHom j r) ih⟩

end Canon.Bordism
