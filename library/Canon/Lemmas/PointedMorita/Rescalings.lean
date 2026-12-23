import Canon.Lemmas.PointedMorita.CoverCollapse
import Canon.Lemmas.PointedMorita.MovingPositions
import Canon.Lemmas.PointedMorita.OpenCube

/-!
# Rescalings between positions of hyperplanes

Let `s` and `t` be two families of hyperplanes in `ℝⁿ`, perpendicular to the axes, with equally many
members in every direction.  In the coordinates of the open cube `(0, 1)ⁿ` there is one map that
carries the hyperplanes of `s` to those of `t`, preserves the ends of the axes and is linear between
neighbouring hyperplanes.  These rescalings compose, so they make the positions of the hyperplanes a
groupoid with one map between any two objects.

See more: Gwilliam and Scheimbauer, *Duals and adjoints in higher Morita categories*, Section 3.

## Main definitions

* `PointedMorita.rescale`: the piecewise linear map that carries given points to others.
* `FactorizationHomology.Stratification.Positions.rescaling`: the rescaling between two positions.
* `FactorizationHomology.Stratification.Positions.rescalings`: the groupoid of the rescalings.
-/

open Set CategoryTheory

noncomputable section

namespace PointedMorita

variable {k : ℕ} {p q r : Fin (k + 2) → ℝ}

/-- The piecewise linear map that sends the points `p i` to the points `q i` and is linear between
them. -/
def rescale (p q : Fin (k + 2) → ℝ) (x : ℝ) : ℝ :=
  q 0 + ∑ i : Fin (k + 1), (q i.succ - q i.castSucc) *
    max 0 (min 1 ((x - p i.castSucc) / (p i.succ - p i.castSucc)))

theorem sum_ite_succ_sub (q : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    ∑ j : Fin (k + 1), (if j.castSucc < i then q j.succ - q j.castSucc else 0) = q i - q 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h (j : Fin (k + 1)) : (if j.castSucc < i.succ then q j.succ - q j.castSucc else 0) =
        (if j.castSucc < i.castSucc then q j.succ - q j.castSucc else 0) +
          if j = i then q j.succ - q j.castSucc else 0 := by
      rcases lt_trichotomy j i with h | h | h
      · rw [if_pos (Fin.castSucc_lt_succ_iff.2 h.le), if_pos (Fin.castSucc_lt_castSucc_iff.2 h),
          if_neg h.ne, add_zero]
      · subst h
        rw [if_pos Fin.castSucc_lt_succ, if_neg (lt_irrefl _), if_pos rfl, zero_add]
      · rw [if_neg (by rw [Fin.castSucc_lt_succ_iff]; exact h.not_ge), if_neg (by
          rw [Fin.castSucc_lt_castSucc_iff]; exact h.le.not_gt), if_neg h.ne', add_zero]
    simp only [h, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

/-- Between two neighbouring points the rescaling is linear. -/
theorem rescale_eq (hp : StrictMono p) (i : Fin (k + 1)) {x : ℝ}
    (hx : x ∈ Icc (p i.castSucc) (p i.succ)) : rescale p q x = q i.castSucc +
      (q i.succ - q i.castSucc) * ((x - p i.castSucc) / (p i.succ - p i.castSucc)) := by
  have hpos (j : Fin (k + 1)) : 0 < p j.succ - p j.castSucc := sub_pos.2 (hp Fin.castSucc_lt_succ)
  have h (j : Fin (k + 1)) : (q j.succ - q j.castSucc) *
      max 0 (min 1 ((x - p j.castSucc) / (p j.succ - p j.castSucc))) =
        (if j.castSucc < i.castSucc then q j.succ - q j.castSucc else 0) +
          if j = i then (q j.succ - q j.castSucc) *
            ((x - p j.castSucc) / (p j.succ - p j.castSucc)) else 0 := by
    rcases lt_trichotomy j i with h | h | h
    · have h' : 1 ≤ (x - p j.castSucc) / (p j.succ - p j.castSucc) := by
        rw [one_le_div (hpos j), sub_le_sub_iff_right]
        exact (hp.monotone (Fin.succ_le_castSucc_iff.2 h)).trans hx.1
      rw [if_pos (Fin.castSucc_lt_castSucc_iff.2 h), if_neg h.ne, min_eq_left h',
        max_eq_right zero_le_one, mul_one, add_zero]
    · subst h
      have h₀ : 0 ≤ (x - p j.castSucc) / (p j.succ - p j.castSucc) :=
        div_nonneg (sub_nonneg.2 hx.1) (hpos j).le
      have h₁ : (x - p j.castSucc) / (p j.succ - p j.castSucc) ≤ 1 := by
        rw [div_le_one (hpos j), sub_le_sub_iff_right]
        exact hx.2
      rw [if_neg (lt_irrefl _), if_pos rfl, min_eq_right h₁, max_eq_right h₀, zero_add]
    · have h' : (x - p j.castSucc) / (p j.succ - p j.castSucc) ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (hpos j).le
        exact hx.2.trans (hp.monotone (Fin.succ_le_castSucc_iff.2 h))
      rw [if_neg (by rw [Fin.castSucc_lt_castSucc_iff]; exact h.le.not_gt), if_neg h.ne',
        max_eq_left ((min_le_right _ _).trans h'), mul_zero, add_zero]
  rw [rescale]
  simp only [h, Finset.sum_add_distrib, sum_ite_succ_sub, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

/-- Every number lies between two neighbouring points. -/
theorem exists_mem_Icc {x : ℝ} (hx : x ∈ Icc (p 0) (p (Fin.last _))) :
    ∃ i : Fin (k + 1), x ∈ Icc (p i.castSucc) (p i.succ) := by
  by_contra! h
  have key (i : Fin (k + 2)) : p i ≤ x := by
    induction i using Fin.induction with
    | zero => exact hx.1
    | succ i ih => exact le_of_not_ge fun h' => h i ⟨ih, h'⟩
  exact h (Fin.last k) ⟨key _, hx.2⟩

theorem rescale_apply (hp : StrictMono p) (i : Fin (k + 2)) : rescale p q (p i) = q i := by
  have hpos (j : Fin (k + 1)) : p j.succ - p j.castSucc ≠ 0 :=
    (sub_pos.2 (hp Fin.castSucc_lt_succ)).ne'
  induction i using Fin.lastCases with
  | last =>
    rw [← Fin.succ_last, rescale_eq hp (Fin.last k) ⟨hp.monotone Fin.castSucc_lt_succ.le, le_rfl⟩,
      div_self (hpos _)]
    ring
  | cast i =>
    rw [rescale_eq hp i ⟨le_rfl, hp.monotone Fin.castSucc_lt_succ.le⟩, sub_self]
    simp

theorem rescale_mem_Icc (hp : StrictMono p) (hq : StrictMono q) (i : Fin (k + 1)) {x : ℝ}
    (hx : x ∈ Icc (p i.castSucc) (p i.succ)) : rescale p q x ∈ Icc (q i.castSucc) (q i.succ) := by
  have h₁ := sub_pos.2 (hp (Fin.castSucc_lt_succ (i := i)))
  have h₂ := sub_pos.2 (hq (Fin.castSucc_lt_succ (i := i)))
  have h₃ : 0 ≤ (x - p i.castSucc) / (p i.succ - p i.castSucc) :=
    div_nonneg (sub_nonneg.2 hx.1) h₁.le
  have h₄ : (x - p i.castSucc) / (p i.succ - p i.castSucc) ≤ 1 := by
    rw [div_le_one h₁, sub_le_sub_iff_right]
    exact hx.2
  rw [rescale_eq hp i hx]
  constructor
  · nlinarith
  · nlinarith

/-- Rescalings compose. -/
theorem rescale_rescale (hp : StrictMono p) (hq : StrictMono q) {x : ℝ}
    (hx : x ∈ Icc (p 0) (p (Fin.last _))) : rescale q r (rescale p q x) = rescale p r x := by
  obtain ⟨i, hi⟩ := exists_mem_Icc hx
  have h₁ := sub_pos.2 (hp (Fin.castSucc_lt_succ (i := i)))
  have h₂ := sub_pos.2 (hq (Fin.castSucc_lt_succ (i := i)))
  rw [rescale_eq hq i (rescale_mem_Icc hp hq i hi), rescale_eq hp i hi, rescale_eq hp i hi,
    add_sub_cancel_left, mul_div_cancel_left₀ _ h₂.ne']

theorem rescale_self (hp : StrictMono p) {x : ℝ} (hx : x ∈ Icc (p 0) (p (Fin.last _))) :
    rescale p p x = x := by
  obtain ⟨i, hi⟩ := exists_mem_Icc hx
  rw [rescale_eq hp i hi, mul_div_cancel₀ _ (sub_pos.2 (hp Fin.castSucc_lt_succ)).ne']
  ring

theorem monotone_rescale (hp : StrictMono p) (hq : Monotone q) : Monotone (rescale p q) :=
  fun _ _ h => add_le_add_right (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right (sub_le_sub_right h _)
      (sub_pos.2 (hp Fin.castSucc_lt_succ)).le))) (sub_nonneg.2 (hq Fin.castSucc_lt_succ.le))) _

variable {c c' c'' : Fin k → ℝ}

/-- Points on the line, with its two ends, as points of the unit interval. -/
def unitPoints (c : Fin k → ℝ) : Fin (k + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc (α := fun _ => ℝ) (fun i => (unitLine (c i) : ℝ)) 1)

theorem unitPoints_last (c : Fin k → ℝ) : unitPoints c (Fin.last _) = 1 := by
  rw [unitPoints, ← Fin.succ_last, Fin.cons_succ]
  exact Fin.snoc_last (α := fun _ => ℝ) _ _

theorem unitPoints_succ (c : Fin k → ℝ) (i : Fin k) :
    unitPoints c i.castSucc.succ = unitLine (c i) := by
  rw [unitPoints, Fin.cons_succ]
  exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

theorem strictMono_unitPoints (hc : StrictMono c) : StrictMono (unitPoints c) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, unitPoints_last]
    cases k with
    | zero => exact zero_lt_one
    | succ k =>
      rw [← Fin.succ_last, ← Fin.succ_castSucc, unitPoints_succ]
      exact (unitLine_mem_Ioo _).2
  | cast i =>
    rw [unitPoints_succ]
    cases k with
    | zero => exact i.elim0
    | succ k =>
      induction i using Fin.cases with
      | zero => exact (unitLine_mem_Ioo _).1
      | succ i =>
        rw [← Fin.succ_castSucc, ← Fin.succ_castSucc, unitPoints_succ]
        exact unitLine.lt_iff_lt.2 (EReal.coe_lt_coe_iff.2 (hc Fin.castSucc_lt_succ))

theorem rescale_unitPoints_mem (hc : StrictMono c) (hc' : StrictMono c') {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : rescale (unitPoints c) (unitPoints c') x ∈ Icc (0 : ℝ) 1 := by
  have h := monotone_rescale (strictMono_unitPoints hc) (strictMono_unitPoints hc').monotone
  have h₀ := rescale_apply (q := unitPoints c') (strictMono_unitPoints hc) 0
  have h₁ := rescale_apply (q := unitPoints c') (strictMono_unitPoints hc) (Fin.last _)
  rw [unitPoints_last, unitPoints_last] at h₁
  exact ⟨h₀.ge.trans (h hx.1), (h hx.2).trans h₁.le⟩

/-- The rescaling of the extended line that carries the points `c` to the points `c'` and is
piecewise linear in the coordinate of the unit interval. -/
def rescaleLine (hc : StrictMono c) (hc' : StrictMono c') : EReal →o EReal where
  toFun x := unitLine.symm ⟨rescale (unitPoints c) (unitPoints c') (unitLine x),
    rescale_unitPoints_mem hc hc' (unitLine x).2⟩
  monotone' _ _ h := unitLine.symm.monotone (Subtype.mk_le_mk.2 (monotone_rescale
    (strictMono_unitPoints hc) (strictMono_unitPoints hc').monotone (unitLine.monotone h)))

theorem unitLine_rescaleLine (hc : StrictMono c) (hc' : StrictMono c') (x : EReal) :
    (unitLine (rescaleLine hc hc' x) : ℝ) =
      rescale (unitPoints c) (unitPoints c') (unitLine x) :=
  congrArg Subtype.val (unitLine.apply_symm_apply _)

theorem unitLine_mem (x : EReal) :
    (unitLine x : ℝ) ∈ Icc (unitPoints c 0) (unitPoints c (Fin.last _)) := by
  rw [unitPoints_last]
  exact (unitLine x).2

theorem rescaleLine_rescaleLine (hc : StrictMono c) (hc' : StrictMono c') (hc'' : StrictMono c'')
    (x : EReal) : rescaleLine hc' hc'' (rescaleLine hc hc' x) = rescaleLine hc hc'' x := by
  refine unitLine.injective (Subtype.ext ?_)
  rw [unitLine_rescaleLine, unitLine_rescaleLine, unitLine_rescaleLine]
  exact rescale_rescale (strictMono_unitPoints hc) (strictMono_unitPoints hc') (unitLine_mem x)

theorem rescaleLine_self (hc : StrictMono c) (x : EReal) : rescaleLine hc hc x = x := by
  refine unitLine.injective (Subtype.ext ?_)
  rw [unitLine_rescaleLine]
  exact rescale_self (strictMono_unitPoints hc) (unitLine_mem x)

theorem rescaleLine_apply (hc : StrictMono c) (hc' : StrictMono c') (i : Fin k) :
    rescaleLine hc hc' (c i) = c' i := by
  refine unitLine.injective (Subtype.ext ?_)
  rw [unitLine_rescaleLine, ← unitPoints_succ, ← unitPoints_succ]
  exact rescale_apply (strictMono_unitPoints hc) _

theorem rescaleLine_lt_iff (hc : StrictMono c) (hc' : StrictMono c') {x y : EReal} :
    rescaleLine hc hc' x < rescaleLine hc hc' y ↔ x < y := by
  refine ((rescaleLine hc hc').monotone.strictMono_of_injective fun x y h => ?_).lt_iff_lt
  rw [← rescaleLine_self hc x, ← rescaleLine_rescaleLine hc hc' hc, h, rescaleLine_rescaleLine,
    rescaleLine_self]

end PointedMorita

namespace FactorizationHomology.Stratification.Positions

open PointedMorita

variable {n m : ℕ} {K : Fin (n + 1 + m) → SimplexCategory}

/-- The rescaling between two positions of the hyperplanes: in every direction the piecewise linear
map of the unit interval. -/
def rescaling (s t : Positions K) : s.toStratification ⟶ t.toStratification where
  index := 𝟙 K
  collapse d := rescaleLine (s.strictMono_cut d) (t.strictMono_cut d)
  surjective d x := ⟨rescaleLine (t.strictMono_cut d) (s.strictMono_cut d) x, by
    rw [rescaleLine_rescaleLine, rescaleLine_self]⟩
  mem_region d x y j h hy i := by
    have hs := s.strictMono_cut d
    have ht := t.strictMono_cut d
    rw [← EReal.coe_lt_coe_iff, ← EReal.coe_lt_coe_iff (x := x), ← rescaleLine_lt_iff hs ht,
      ← rescaleLine_lt_iff hs ht (x := x), h]
    have e : rescaleLine hs ht (s.toStratification.cut d i) = t.cut d i := rescaleLine_apply hs ht i
    rw [e, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    exact hy i

/-- The positions of the hyperplanes and the rescalings between them, as stratifications. -/
def rescalings (K : Fin (n + 1 + m) → SimplexCategory) :
    Codiscrete (Positions K) ⥤ Stratification n m where
  obj s := s.as.toStratification
  map {s t} _ := rescaling s.as t.as
  map_id s := Cover.stratification_hom_ext rfl (funext fun d => OrderHom.ext _ _ (funext fun x =>
    rescaleLine_self (s.as.strictMono_cut d) x))
  map_comp {s t v} _ _ := Cover.stratification_hom_ext (Category.comp_id _).symm
    (funext fun d => OrderHom.ext _ _ (funext fun x => (rescaleLine_rescaleLine
      (s.as.strictMono_cut d) (t.as.strictMono_cut d) (v.as.strictMono_cut d) x).symm))

end FactorizationHomology.Stratification.Positions
