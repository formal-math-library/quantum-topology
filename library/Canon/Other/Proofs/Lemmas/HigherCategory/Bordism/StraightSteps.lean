import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarAdjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PointShear

/-!
# Straight steps acting on points

A straight line of slope `±1` between two marks, far from its one level, is a falling or rising
step. Widened until the level becomes the interval `[0, 1]`, it takes framed points to their
sheared object, so a step takes them to their object up to a path.

## Main definitions

* `Canon.Bordism.straightGrid`: straight profiles between two marks, widened by a parameter.

## Main results

* `Canon.Bordism.FramedPoints.exists_fallingStep_grid`, `exists_risingStep_grid`: a planar grid of
  the type of a step goes to the object of the points up to a path.
-/

open CategoryTheory Opposite Set Simplicial
open scoped ContDiff

namespace Canon.Bordism

variable {r l : ℕ}

/-- The half length of the intervals of a straight step widened by `u`. -/
noncomputable def straightRadius (u : ℝ) : ℝ := 1 / 8 + 3 * u / 8

/-- The centres of a straight step widened by `u`: the marks `∓(1 + u / 2)`, and `u / 2` in the
other directions. -/
noncomputable def straightCentre {k : Fin (r + 2 + 0) → ℕ} (u : ℝ) (i : Fin (r + 2 + 0))
    (p : Fin (k i + 1)) : ℝ :=
  if (i : ℕ) = 0 then (if (p : ℕ) = 0 then -(1 + u / 2) else 1 + u / 2) else u / 2

theorem monotone_straightCentre {k : Fin (r + 2 + 0) → ℕ} {u : ℝ} (hu : 0 ≤ u)
    (i : Fin (r + 2 + 0)) : Monotone (straightCentre (k := k) u i) := by
  intro p q h
  unfold straightCentre
  split_ifs with h₀ hp hq hq <;> try linarith
  exact absurd (Nat.le_zero.1 (hq ▸ Fin.le_def.1 h)) hp

/-- The straight profile `t ↦ ε t + u / 2` over the widened marks. -/
noncomputable def straightGrid (k : Fin (r + 2 + 0) → ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (u : C(TopologicalSimplex l, unitInterval)) : PlanarGrid 0 r k l where
  grid i :=
    { lo := fun p s ↦ straightCentre (u s) i p - straightRadius (u s)
      hi := fun p s ↦ straightCentre (u s) i p + straightRadius (u s)
      continuous_lo := fun p ↦ by unfold straightCentre straightRadius; split_ifs <;> fun_prop
      continuous_hi := fun p ↦ by unfold straightCentre straightRadius; split_ifs <;> fun_prop
      lo_lt_hi := fun p s ↦ by
        unfold straightRadius
        linarith [(u s).2.1]
      monotone_lo := fun s p q h ↦
        sub_le_sub_right (monotone_straightCentre (u s).2.1 i h) _
      monotone_hi := fun s p q h ↦ by
        dsimp only
        linarith [monotone_straightCentre (u s).2.1 i h] }
  banded i hi := absurd hi (Nat.not_lt_zero _)
  profile _ :=
    { width := ContinuousMap.const _ (1 / 8)
      fn := fun x ↦ ε * x.1 + u x.2 / 2
      width_pos := fun _ ↦ by norm_num
      smooth := IsSmoothAlongFibres.of_contDiff_param
        (g := fun x : ℝ × ℝ ↦ ε * x.1 + x.2 / 2) (by fun_prop)
        (continuous_subtype_val.comp u.continuous) univ
      regular := fun s t _ _ _ _ _ ↦ by
        rcases hε with rfl | rfl <;> simp
      side := fun s i ↦ by
        obtain ⟨h₀, h₁⟩ := (u s).2
        simp only [straightCentre, straightRadius, planarFst, planarSnd, ↓reduceIte, zero_add,
          one_ne_zero, ContinuousMap.const_apply, mem_Icc]
        rcases hε with rfl | rfl <;> split_ifs
        · exact Or.inr fun t ht ↦ by linarith [ht.2]
        · exact Or.inl fun t ht ↦ by linarith [ht.1]
        · exact Or.inl fun t ht ↦ by linarith [ht.2]
        · exact Or.inr fun t ht ↦ by linarith [ht.1] }

/-- The steps with marks at distance one from the level. -/
theorem isSketch_straight (k : Fin (r + 2 + 0) → ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsSketch (fun t ↦ ε * t) (straightCentre (k := k) 0) := by
  refine ⟨monotone_straightCentre le_rfl, fun t _ _ _ ↦ ?_, fun i ↦ ?_⟩
  · rcases hε with rfl | rfl <;> simp
  · simp only [straightCentre, planarFst, planarSnd, ↓reduceIte, zero_add, one_ne_zero, mem_Icc]
    rcases hε with rfl | rfl <;> split_ifs
    · exact Or.inr fun t ht _ ↦ by linarith [ht.2]
    · exact Or.inl fun t ht _ ↦ by linarith [ht.1]
    · exact Or.inl fun t ht _ ↦ by linarith [ht.2]
    · exact Or.inr fun t ht _ ↦ by linarith [ht.1]

/-- Restriction of the parameter of a straight step restricts the widening. -/
theorem straightGrid_reindex (k : Fin (r + 2 + 0) → ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {A B : SimplexCategory} (u : C(TopologicalSimplex B.len, unitInterval)) (f : A ⟶ B) :
    (straightGrid k hε u).reindex (fun _ ↦ OrderHom.id) f =
      straightGrid k hε (u.comp (TopologicalSimplex.map f)) :=
  PlanarGrid.ext rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- A straight profile, not widened, has the type of the walk crossing the level its way. -/
theorem π₀_mk_straightGrid {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {R : ℕ → ℕ}
    (h : IsWalk 1 0 R (seq [0, 1]))
    (hR : (ε = -1 ∧ R 0 = 1 ∧ R 1 = 0) ∨ (ε = 1 ∧ R 0 = 0 ∧ R 1 = 1)) :
    SSet.π₀.mk (X := (planarGrids 0 r).obj (op (lineIndex r 1)))
        (straightGrid _ hε (ContinuousMap.const _ 0)) = lineWalk r 1 R (seq [0, 1]) h := by
  refine Eq.trans (congrArg SSet.π₀.mk (PlanarGrid.ext (funext fun i ↦ IntervalFamily.ext
    (funext fun p ↦ funext fun s ↦ ?_) (funext fun p ↦ funext fun s ↦ ?_))
    (fun _ _ ↦ ?_) fun _ _ ↦ funext fun x ↦ ?_ :
      straightGrid _ hε (ContinuousMap.const _ 0) =
        sketchGrid (fun i p ↦ ContinuousMap.const _ (straightCentre 0 i p))
          (fun x ↦ ε * x.1) (contDiff_const.mul contDiff_fst) (ContinuousMap.const _ 0)
          fun _ ↦ isSketch_straight (fun i ↦ (lineIndex r 1 i).len) hε))
    (sketchType_eq_of_monotone (v := lineIndex r 1) (hq := contDiff_const.mul contDiff_id)
      (hq' := contDiff_heightFn _ _) (h := isSketch_straight _ hε) (h' := isSketch_walk _ h) hε
      (fun a b hab ↦ ?_) ?_ (fun t _ _ ↦ ?_)
      (fun t j ↦ deriv_heightFn_ne_zero _ _ fun p ↦ ?_) (fun i hi ↦ ?_) fun i ↦ ?_)
  · simp [straightGrid, straightRadius, sketchGrid]
  · simp [straightGrid, straightRadius, sketchGrid]
  · rfl
  · simp [straightGrid, sketchGrid]
  · rcases hε with rfl | rfl <;> simp [hab]
  · refine monotone_heightFn fun p hp ↦ ?_
    have hp' : p = 0 ∨ p = 1 := by
      have : p < seq [0, 1] 1 + 1 := hp
      simp only [seq, List.getD_cons_succ, List.getD_cons_zero] at this
      omega
    have hM : seq [0, 1] (lineIndex r 1 (planarFst 0 r)).len = 1 := rfl
    rw [hM]
    rcases hR with ⟨rfl, h₀, h₁⟩ | ⟨rfl, h₀, h₁⟩ <;> rcases hp' with rfl | rfl <;>
      simp [walkHeight, h₀, h₁]
  · rcases hε with rfl | rfl <;> simp
  · simpa [straightCentre, planarFst, planarSnd, walkHeight] using abs_nat_sub_half _ 0
  · have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    funext p
    simp only [straightCentre, walkCentres, this, ↓reduceIte, zero_div]
    split_ifs with h₁
    · obtain rfl : i = planarSnd 0 r := Fin.ext h₁
      have : (p : ℕ) = 0 := Nat.lt_one_iff.1 p.2
      simp [this]
    · rfl
  · simp only [straightCentre, walkCentres, planarFst, planarSnd, ↓reduceIte, zero_add,
      one_ne_zero, zero_div, add_zero]
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by
      have : (i : ℕ) < 2 := i.2
      omega
    change _ ↔ walkFn R 1 _ ≤ _
    rcases hi with hi | hi <;> simp only [hi, seq, List.getD_cons_succ, List.getD_cons_zero,
      one_ne_zero, ↓reduceIte]
    · rw [walkFn, heightFn_of_le _ _ (by norm_num)]
      rcases hR with ⟨rfl, h₀, h₁⟩ | ⟨rfl, h₀, h₁⟩ <;>
        simp [walkHeight, h₀]
      all_goals norm_num
    · rw [walkFn, heightFn_eq_smoothStep _ (p := 1) (by norm_num) (by norm_num),
        smoothStep_of_le _ _ _ (by norm_num)]
      rcases hR with ⟨rfl, h₀, h₁⟩ | ⟨rfl, h₀, h₁⟩ <;>
        simp [walkHeight, h₁]
      all_goals norm_num

namespace FramedPoints

variable (X : FramedPoints r) {ε : ℝ}

/-- The straight step widened fully takes points to their sheared object. -/
theorem planarFamily_straightGrid (hε : ε = 1 ∨ ε = -1) (hne : ε ≠ 0) :
    X.planarFamily hne
        (straightGrid (fun i ↦ (lineIndex r 1 i).len) hε (ContinuousMap.const _ 1)) =
      X.shearObject 1 ε := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hgrid : (fun i : Fin (r + 1) ↦ (straightGrid (l := 0) (fun i ↦ (lineIndex r 1 i).len) hε
      (ContinuousMap.const _ 1)).grid i.succ) = unitGrid (fun _ ↦ 0) 0 :=
    funext fun i ↦ IntervalFamily.ext (funext fun p ↦ funext fun s ↦ by
      simp [straightGrid, straightCentre, straightRadius, unitGrid]; norm_num)
      (funext fun p ↦ funext fun s ↦ by
      simp [straightGrid, straightCentre, straightRadius, unitGrid]; norm_num)
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext hgrid
    (funext fun γ ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · constructor
    · rintro ⟨hbox, -, hq, hF⟩
      refine ⟨?_, tailCoord p.1.1, hF, funext fun j ↦ ?_⟩
      · exact hgrid ▸ hbox
      · cases j with
        | zero =>
          simp only [straightGrid, ContinuousMap.const_apply, Set.Icc.coe_one] at hq
          simp only [shearHeight, shiftMix, ContinuousMap.const_apply, Set.Icc.coe_one,
            sub_self, zero_mul, zero_add, timeParam]
          rw [hq, add_sub_cancel_right, ← mul_assoc, hεε, one_mul]
        | succ j => simp [shearHeight, shiftMix, tailCoord]
    · rintro ⟨hbox, x, hx, h⟩
      have h0 : p.1.1 0 = ε * (p.1.2 0 - 1 / 2) := by
        simpa [shearHeight, shiftMix, timeParam] using congrFun h 0
      have ht : p.1.2 0 ∈ Ioo (0 : ℝ) 1 := by simpa [unitGrid, timeParam] using hbox 0
      refine ⟨hgrid.symm ▸ hbox, ?_, ?_, ?_⟩
      · have hγ : (γ : ℕ) = 0 := Nat.lt_one_iff.1 γ.2
        simp only [straightGrid, straightCentre, straightRadius, planarFst, ↓reduceIte,
          Fin.val_castSucc, Fin.val_succ, hγ, zero_add, one_ne_zero,
          ContinuousMap.const_apply, Set.Icc.coe_one, mem_Ioo]
        rcases hε with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
      · simp only [straightGrid, ContinuousMap.const_apply, Set.Icc.coe_one]
        rw [h0, ← mul_assoc, hεε, one_mul]
        ring
      · convert hx using 1
        exact funext fun j ↦ by simp [tailCoord, h, shearHeight, shiftMix]
  · obtain ⟨γ, -, x, hx, h⟩ := mem_iUnion.1 hp'
    refine funext fun i ↦ ?_
    have e : shearPoint (ContinuousMap.const _ 1) (ContinuousMap.const _ ε) p =
        tailCoord p.1.1 := by
      rw [shearPoint_eq h]
      exact funext fun j ↦ by simp [tailCoord, h, shearHeight, shiftMix]
    show graphTangent _ p (scaleFirst ε (X.frame (tailCoord p.1.1) i)) = _
    simp only [shearObject, shear, e, shearTangent, graphTangent, scaleFirst, straightGrid,
      LinearMap.coe_mk, AddHom.coe_mk, Function.update_self, Function.update_idem,
      ContinuousMap.const_apply]
    rw [deriv_add_const, deriv_const_mul_field, deriv_id'', mul_one, mul_right_comm, hεε, one_mul,
      Function.update_eq_self]

/-- The straight step takes points to their object up to a path. -/
theorem π₀_mk_planarMap_straight (hε : ε = 1 ∨ ε = -1) (hne : ε ≠ 0) :
    SSet.π₀.mk (((X.planarMap hne).app (op (lineIndex r 1))).app (op ⦋0⦌)
        (straightGrid _ hε (ContinuousMap.const _ 0))) =
      SSet.π₀.mk (X.shearObject 0 0) := by
  let u : C(TopologicalSimplex 1, unitInterval) :=
    ⟨fun s ↦ ⟨s.1 1, s.2.1 1, stdSimplex.le_one s 1⟩,
      ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩
  have hv : ∀ (i : Fin 2) (s : TopologicalSimplex 0),
      u (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) = if i = 0 then 1 else 0 :=
    fun i s ↦ Subtype.ext (by
      rw [show s = stdSimplex.vertex 0 from Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _]
      fin_cases i <;> simp [u, TopologicalSimplex.map, SimplexCategory.toTop₀, SimplexCategory.δ,
        stdSimplex.map_vertex, Pi.single_apply] <;> decide)
  have h : SSet.π₀.mk (X := (planarGrids 0 r).obj (op (lineIndex r 1)))
      (straightGrid _ hε (ContinuousMap.const _ 0)) =
        SSet.π₀.mk (straightGrid _ hε (ContinuousMap.const _ 1)) := by
    refine SSet.π₀.sound (SSet.Edge.mk (straightGrid _ hε u) ?_ ?_)
    · exact (straightGrid_reindex _ hε u (SimplexCategory.δ 1)).trans
        (congrArg _ (ContinuousMap.ext fun s ↦ by simp [hv]))
    · exact (straightGrid_reindex _ hε u (SimplexCategory.δ 0)).trans
        (congrArg _ (ContinuousMap.ext fun s ↦ by simp [hv]))
  exact (congrArg (SSet.mapπ₀ ((X.planarMap hne).app (op (lineIndex r 1)))) h).trans
    ((congrArg SSet.π₀.mk (X.planarFamily_straightGrid hε hne)).trans
      (X.π₀_mk_shearObject 1 0 ε 0))

/-- A planar grid of the type of a falling step goes to the object of the points up to a path. -/
theorem exists_fallingStep_grid :
    ∃ P : ((planarGrids 0 r).obj (op (lineIndex r 1))) _⦋0⦌,
      SSet.π₀.mk P = (fallingStep r).1 ∧
        SSet.π₀.mk (((X.planarMap (neg_ne_zero.2 one_ne_zero)).app _).app _ P) =
          SSet.π₀.mk (X.shearObject 0 0) := by
  exact ⟨straightGrid _ (Or.inr rfl) (ContinuousMap.const _ 0),
    π₀_mk_straightGrid (R := zigzag) _ (by decide) (Or.inl ⟨rfl, rfl, rfl⟩),
    X.π₀_mk_planarMap_straight _ _⟩

/-- A planar grid of the type of a rising step goes to the object of the points up to a path. -/
theorem exists_risingStep_grid :
    ∃ P : ((planarGrids 0 r).obj (op (lineIndex r 1))) _⦋0⦌,
      SSet.π₀.mk P = (risingStep r).1 ∧
        SSet.π₀.mk (((X.planarMap one_ne_zero).app _).app _ P) =
          SSet.π₀.mk (X.shearObject 0 0) := by
  refine ⟨straightGrid _ (Or.inl rfl) (ContinuousMap.const _ 0),
    (π₀_mk_straightGrid (R := seq [0, 1]) _ (by decide) (Or.inr ⟨rfl, rfl, rfl⟩)).trans ?_,
    X.π₀_mk_planarMap_straight _ _⟩
  refine (map_walk (v := lineIndex r 1) (v' := lineIndex r 1) (𝟙 _) (R := zigzag)
    (μ := seq [1, 2]) (by decide : IsWalk 1 0 zigzag (seq [1, 2])) _ 1
    (show Sends (a := 1) (b := 0) (a' := 1) (b' := 0) id id zigzag (seq [1, 2]) (seq [0, 1])
      (seq [0, 1]) 1 by decide)).symm.trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

end FramedPoints

end Canon.Bordism
