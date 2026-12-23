import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.IsNormalCell
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarSketch
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Rectification

/-!
# A banded direction in front of planar grids

Putting a direction with the intervals `[0, 1/4]` and `[3/4, 1]` in front makes a planar grid into
one with one more banded direction. Over either band alone there is no profile and all grids are
deformed into one another, so on types this is a map into the morphisms between the two ends.

## Main definitions

* `Canon.Bordism.prependBand`: the map on planar grids.
* `Canon.Bordism.lowEnd`, `Canon.Bordism.highEnd`: the ends.
* `Canon.Bordism.prependBandHom`: the map on types into the morphisms between the ends.
-/

open CategoryTheory Opposite Simplicial Set

namespace Canon.Bordism

open MultiSimplicialSpace

variable {j r : ℕ}

/-- A planar grid with the two bands in a new first direction. -/
noncomputable def PlanarGrid.prepend {v : MultiSimplex (r + 2 + j)} {l : ℕ}
    (P : PlanarGrid j r (fun i ↦ (v i).len) l) :
    PlanarGrid (j + 1) r
      (fun i ↦ ((MultiSimplex.cons (r + 2 + j)).obj (⦋1⦌, v) i).len) l where
  grid := Fin.cases (motive := fun i ↦ IntervalFamily
    ((MultiSimplex.cons (r + 2 + j)).obj (⦋1⦌, v) i).len l) (bandIntervals 1 l) P.grid
  banded i hi hm p s := by
    cases i using Fin.cases with
    | zero =>
      change (bandIntervals 1 l).hi p s ≤ 1 / 4 ∨ 3 / 4 ≤ (bandIntervals 1 l).lo p s
      rcases eq_or_ne (α := Fin 2) p 0 with hp | hp <;> simp [bandIntervals, hp]
    | succ i =>
      exact P.banded i (Nat.lt_of_succ_lt_succ hi)
        (fun i' hi' ↦ hm i'.succ (Nat.succ_lt_succ hi')) p s
  profile h := P.profile fun i hi ↦ h i.succ (Nat.succ_lt_succ hi)

/-- Restriction commutes with putting the bands in front. -/
theorem PlanarGrid.prepend_reindex {v v' : MultiSimplex (r + 2 + j)} {c d : SimplexCategory}
    (P : PlanarGrid j r (fun i ↦ (v i).len) d.len) (u : v' ⟶ v) (f : c ⟶ d) :
    (P.reindex (fun i ↦ (u i).toOrderHom) f).prepend = P.prepend.reindex
      (fun i ↦ (((MultiSimplex.cons (r + 2 + j)).map (𝟙 (⦋1⦌ : SimplexCategory), u)) i).toOrderHom)
      f := by
  refine PlanarGrid.ext (funext fun i ↦ ?_) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Putting the bands in front, as a map of multi-simplicial spaces. -/
noncomputable def prependBand (j r : ℕ) :
    planarGrids j r ⟶ (slice (n := r + 2 + j) (planarGrids (j + 1) r)).obj (op ⦋1⦌) where
  app v :=
    { app := fun L ↦ ↾fun P ↦ PlanarGrid.prepend (v := v.unop) P
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun P ↦
        (PlanarGrid.prepend_reindex (v := v.unop) (v' := v.unop) (c := L'.unop) (d := L.unop) P
          (𝟙 v.unop) f.unop).trans (by
            refine congrArg (fun g ↦ PlanarGrid.reindex (PlanarGrid.prepend (v := v.unop) P) g _)
              (funext fun i ↦ ?_)
            cases i using Fin.cases <;> rfl) }
  naturality v v' u := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun P ↦
    PlanarGrid.prepend_reindex (v := v.unop) (v' := v'.unop) (c := L.unop) (d := L.unop) P
      u.unop (𝟙 L.unop)

/-- Grids over one band have one type: all intervals of the first direction in one band. -/
theorem π₀_mk_eq_of_band {v : MultiSimplex (r + 2 + (j + 1))}
    (P Q : PlanarGrid (j + 1) r (fun i ↦ (v i).len) 0) (h₀ : P.grid 0 = Q.grid 0)
    (hband : ∀ s, (P.grid 0).hi (Fin.last _) s ≤ 1 / 4 ∨ 3 / 4 ≤ (P.grid 0).lo 0 s) :
    SSet.π₀.mk (X := (planarGrids (j + 1) r).obj (op v)) P = SSet.π₀.mk Q := by
  let φ : C(TopologicalSimplex 1, ℝ) :=
    ⟨fun s ↦ s.1 1, (continuous_apply 1).comp continuous_subtype_val⟩
  let pt : TopologicalSimplex 0 := Classical.arbitrary _
  have hφ : ∀ s, φ s ∈ Icc (0 : ℝ) 1 := fun s ↦ ⟨s.2.1 1, stdSimplex.le_one s 1⟩
  let I : IntervalGrid (fun i ↦ (v i).len) 1 := fun i ↦
    { lo := fun p s ↦ (1 - φ s) * (P.grid i).lo p pt + φ s * (Q.grid i).lo p pt
      hi := fun p s ↦ (1 - φ s) * (P.grid i).hi p pt + φ s * (Q.grid i).hi p pt
      continuous_lo := fun p ↦ ((continuous_const.sub φ.continuous).mul continuous_const).add
        (φ.continuous.mul continuous_const)
      continuous_hi := fun p ↦ ((continuous_const.sub φ.continuous).mul continuous_const).add
        (φ.continuous.mul continuous_const)
      lo_lt_hi := fun p s ↦ by
        rcases (hφ s).2.eq_or_lt with h | h
        · simp [h, (Q.grid i).lo_lt_hi p pt]
        · nlinarith [mul_lt_mul_of_pos_left ((P.grid i).lo_lt_hi p pt) (sub_pos.2 h),
            mul_le_mul_of_nonneg_left ((Q.grid i).lo_lt_hi p pt).le (hφ s).1]
      monotone_lo := fun s ↦ (((P.grid i).monotone_lo pt).const_mul
        (sub_nonneg.2 (hφ s).2)).add (((Q.grid i).monotone_lo pt).const_mul (hφ s).1)
      monotone_hi := fun s ↦ (((P.grid i).monotone_hi pt).const_mul
        (sub_nonneg.2 (hφ s).2)).add (((Q.grid i).monotone_hi pt).const_mul (hφ s).1) }
  have hI₀ : ∀ p s, (I 0).lo p s = (P.grid 0).lo p pt ∧ (I 0).hi p s = (P.grid 0).hi p pt :=
    fun p s ↦ by constructor <;> simp only [I, ← h₀] <;> ring
  have hone : ¬ MeetsBands 1 I := fun hm ↦ by
    have hm' := hm 0 Nat.one_pos (stdSimplex.vertex 0)
    rw [(hI₀ _ _).2, (hI₀ _ _).1] at hm'
    rcases hband pt with h | h
    · linarith [hm'.2, (P.grid 0).lo_lt_hi (Fin.last _) pt]
    · linarith [hm'.1, (P.grid 0).lo_lt_hi 0 pt]
  have hbanded : IsBanded I := fun i hi hm p s ↦ by
    cases i using Fin.cases with
    | zero =>
      rw [(hI₀ p s).2, (hI₀ p s).1]
      exact (hband pt).imp (((P.grid 0).monotone_hi pt (Fin.le_last p)).trans ·)
        (·.trans ((P.grid 0).monotone_lo pt (Fin.zero_le p)))
    | succ i => exact absurd (fun i' hi' ↦ hm i' (hi'.trans_le (Nat.succ_pos _))) hone
  let σ : PlanarGrid (j + 1) r (fun i ↦ (v i).len) 1 :=
    ⟨I, hbanded, fun hm ↦ absurd (fun i hi ↦ hm i (hi.trans_le (Nat.succ_pos _))) hone⟩
  have hnone : ∀ R : PlanarGrid (j + 1) r (fun i ↦ (v i).len) 0, R.grid 0 = P.grid 0 →
      ¬ MeetsBothBands R.grid := fun R hR hm ↦ by
    have hm' := hm 0 (Nat.succ_pos _) pt
    rw [hR] at hm'
    rcases hband pt with h | h
    · linarith [hm'.2, (P.grid 0).lo_lt_hi (Fin.last _) pt]
    · linarith [hm'.1, (P.grid 0).lo_lt_hi 0 pt]
  have hv : ∀ (i : Fin 2) (s : TopologicalSimplex 0),
      φ (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) = if i = 0 then 1 else 0 :=
    map_δ_apply_one
  have hpt : ∀ s : TopologicalSimplex 0, pt = s := fun s ↦
    Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  refine SSet.π₀.sound (X := (planarGrids (j + 1) r).obj (op v)) (SSet.Edge.mk σ ?_ ?_)
  · change σ.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1) = P
    refine PlanarGrid.ext (funext fun i ↦ IntervalFamily.ext (funext fun p ↦ funext fun s ↦ ?_)
      (funext fun p ↦ funext fun s ↦ ?_)) (fun _ hm ↦ absurd hm (hnone P rfl))
        fun _ hm ↦ absurd hm (hnone P rfl)
    · simp [σ, I, PlanarGrid.reindex, IntervalGrid.reindex, IntervalFamily.reindex, hv, hpt s]
    · simp [σ, I, PlanarGrid.reindex, IntervalGrid.reindex, IntervalFamily.reindex, hv, hpt s]
  · change σ.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0) = Q
    refine PlanarGrid.ext (funext fun i ↦ IntervalFamily.ext (funext fun p ↦ funext fun s ↦ ?_)
      (funext fun p ↦ funext fun s ↦ ?_)) (fun _ hm ↦ absurd hm (hnone Q h₀.symm))
        fun _ hm ↦ absurd hm (hnone Q h₀.symm)
    · simp [σ, I, PlanarGrid.reindex, IntervalGrid.reindex, IntervalFamily.reindex, hv, hpt s]
    · simp [σ, I, PlanarGrid.reindex, IntervalGrid.reindex, IntervalFamily.reindex, hv, hpt s]

/-- The grid over one band: the first interval of the two, or the last. -/
noncomputable def endGrid (j r : ℕ) (e : Fin 2) :
    PlanarGrid (j + 1) r (fun i ↦ (MultiSimplex.zero (r + 2 + (j + 1)) i).len) 0 where
  grid := Fin.cases ((bandIntervals 1 0).reindex (OrderHom.const _ e) (𝟙 ⦋0⦌))
    fun _ ↦ bandIntervals 0 0
  banded i hi hm p s := by
    cases i using Fin.cases with
    | zero =>
      change (bandIntervals 1 0).hi e s ≤ 1 / 4 ∨ 3 / 4 ≤ (bandIntervals 1 0).lo e s
      rcases eq_or_ne e 0 with he | he <;> simp [bandIntervals, he]
    | succ i =>
      have hm' : (bandIntervals 1 0).hi e s ≤ 1 / 4 ∧ 3 / 4 ≤ (bandIntervals 1 0).lo e s :=
        hm 0 (Nat.succ_pos _) s
      revert hm'
      rcases eq_or_ne e 0 with he | he <;> simp [bandIntervals, he]
      all_goals norm_num
  profile hm := False.elim (by
    have hm' : (bandIntervals 1 0).hi e (Classical.arbitrary _) ≤ 1 / 4 ∧
        3 / 4 ≤ (bandIntervals 1 0).lo e (Classical.arbitrary _) :=
      hm 0 (Nat.succ_pos _) (Classical.arbitrary _)
    revert hm'
    rcases eq_or_ne e 0 with he | he <;> simp [bandIntervals, he]
    all_goals norm_num)

/-- The object over the band of small times. -/
noncomputable def lowEnd (j r : ℕ) : Object (planarTypes (j + 1) r) :=
  SSet.π₀.mk (X := (planarGrids (j + 1) r).obj (op (MultiSimplex.zero _))) (endGrid j r 0)

/-- The object over the band of large times. -/
noncomputable def highEnd (j r : ℕ) : Object (planarTypes (j + 1) r) :=
  SSet.π₀.mk (X := (planarGrids (j + 1) r).obj (op (MultiSimplex.zero _))) (endGrid j r 1)

/-- Putting the bands in front, on types. -/
noncomputable def prependBandTypes (j r : ℕ) :
    planarTypes j r ⟶ (slice (n := r + 2 + j) (planarTypes (j + 1) r)).obj (op ⦋1⦌) :=
  Functor.whiskerRight (Functor.whiskerRight (prependBand j r) SSet.π₀Functor)
    (Functor.const SimplexCategoryᵒᵖ)

theorem prependBandTypes_source (j r : ℕ) (k : MultiSimplex (r + 2 + j))
    (z : ((planarTypes j r).obj (op k)) _⦋0⦌) :
    ((sourceMap (n := r + 2 + j) (planarTypes (j + 1) r)).app (op k)).app _
        (((prependBandTypes j r).app (op k)).app _ z) =
      objectSimplex (lowEnd j r) k := by
  obtain ⟨P, rfl⟩ :=
    (show SSet.π₀ ((planarGrids j r).obj (op k)) from z).mk_surjective
  refine π₀_mk_eq_of_band (j := j) (r := r) (v := (MultiSimplex.cons (r + 2 + j)).obj (⦋0⦌, k))
    _ _ ?_ fun s ↦ Or.inl ?_
  · refine IntervalFamily.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_) <;>
      obtain rfl : p = (0 : Fin 1) := Fin.fin_one_eq_zero p <;> rfl
  · change (bandIntervals 1 0).hi 0 s ≤ _
    simp [bandIntervals]

theorem prependBandTypes_target (j r : ℕ) (k : MultiSimplex (r + 2 + j))
    (z : ((planarTypes j r).obj (op k)) _⦋0⦌) :
    ((targetMap (n := r + 2 + j) (planarTypes (j + 1) r)).app (op k)).app _
        (((prependBandTypes j r).app (op k)).app _ z) =
      objectSimplex (highEnd j r) k := by
  obtain ⟨P, rfl⟩ :=
    (show SSet.π₀ ((planarGrids j r).obj (op k)) from z).mk_surjective
  refine π₀_mk_eq_of_band (j := j) (r := r) (v := (MultiSimplex.cons (r + 2 + j)).obj (⦋0⦌, k))
    _ _ ?_ fun s ↦ Or.inr ?_
  · refine IntervalFamily.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_) <;>
      obtain rfl : p = (0 : Fin 1) := Fin.fin_one_eq_zero p <;> rfl
  · change _ ≤ (bandIntervals 1 0).lo 1 s
    simp [bandIntervals]

/-- Putting the bands in front sends types to morphisms between the two ends. -/
noncomputable def prependBandHom (j r : ℕ) :
    planarTypes j r ⟶ Hom (n := r + 2 + j) (lowEnd j r) (highEnd j r) :=
  liftHom (n := r + 2 + j) (S := planarGrids (j + 1) r ⋙ SSet.π₀Functor)
    (prependBandTypes j r) (prependBandTypes_source j r) (prependBandTypes_target j r)

end Canon.Bordism
