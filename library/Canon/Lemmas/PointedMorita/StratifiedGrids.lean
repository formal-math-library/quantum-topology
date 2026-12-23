import Canon.FactorizationHomology.Grid
import Canon.Lemmas.PointedMorita.Stratification

/-!
# Grids of boxes in a stratified Euclidean space

The hyperplanes of a stratification cut every coordinate axis into open intervals.  A grid of boxes
over the shape of the stratification has the ends of its intervals in these open intervals.  Its
preimage under a collapse map is again such a grid, so the grids form a functor on the category of
stratifications.

The library has grids with ends in bounded intervals.  So the line is replaced by the open interval
from `-1` to `1`.

## Main definitions

* `FactorizationHomology.Stratification.Grids X`: the category of grids over the stratification `X`.
* `FactorizationHomology.Stratification.gridsMap f`: the preimages of grids under a collapse map.

## Main results

* `FactorizationHomology.Stratification.gridsMap_id`,
  `FactorizationHomology.Stratification.gridsMap_comp`: this is a functor.
-/

universe u

open CategoryTheory HigherCat Opposite InfinityCat Simplicial

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m : ℕ} {X Y Z : Stratification n m}

/-- The shape of a stratification: the entries of its multi-index that belong to directions of
space. -/
abbrev shape (X : Stratification n m) : Fin n → SimplexCategory :=
  fun d => X.index (Fin.castAdd m d.castSucc)

section Ends

variable {d : Fin n} {j : Fin ((X.shape d).len + 1)} {x t : ℝ}

/-- The left ends of the open intervals between hyperplanes, in the interval from `-1` to `1`. -/
def leftEnd (X : Stratification n m) (d : Fin n) : Fin ((X.shape d).len + 1) → ℝ :=
  Fin.cases (-1) fun i => shrink (X.cut d i)

/-- The right ends of the open intervals between hyperplanes, in the interval from `-1` to `1`. -/
def rightEnd (X : Stratification n m) (d : Fin n) : Fin ((X.shape d).len + 1) → ℝ :=
  Fin.lastCases 1 fun i => shrink (X.cut d i)

theorem leftEnd_lt_iff : X.leftEnd d j < shrink x ↔ ∀ i, i.castSucc < j → X.cut d i < x := by
  induction j using Fin.cases with
  | zero => exact iff_of_true (neg_one_lt_shrink x) fun i h => (Fin.not_lt_zero _ h).elim
  | succ i => exact strictMono_shrink.lt_iff_lt.trans ⟨fun h i' h' =>
      ((X.strictMono_cut d).monotone (Fin.castSucc_lt_succ_iff.1 h')).trans_lt h,
      fun h => h i Fin.castSucc_lt_succ⟩

theorem lt_rightEnd_iff : shrink x < X.rightEnd d j ↔ ∀ i, j ≤ i.castSucc → x < X.cut d i := by
  unfold rightEnd
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last]
    exact iff_of_true (shrink_lt_one x) fun i h => ((Fin.castSucc_lt_last i).not_ge h).elim
  | cast i =>
    rw [Fin.lastCases_castSucc]
    exact strictMono_shrink.lt_iff_lt.trans ⟨fun h i' h' =>
      h.trans_le ((X.strictMono_cut d).monotone (Fin.castSucc_le_castSucc_iff.1 h')),
      fun h => h i le_rfl⟩

theorem mem_region_iff :
    x ∈ X.region d j ↔ X.leftEnd d j < shrink x ∧ shrink x < X.rightEnd d j := by
  rw [leftEnd_lt_iff, lt_rightEnd_iff]
  exact forall_and

theorem monotone_leftEnd (X : Stratification n m) (d : Fin n) : Monotone (X.leftEnd d) := by
  intro j j' h
  induction j using Fin.cases with
  | zero =>
    induction j' using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact (neg_one_lt_shrink _).le
  | succ i =>
    induction j' using Fin.cases with
    | zero => exact (Fin.succ_ne_zero _ (Fin.le_zero_iff.1 h)).elim
    | succ i' =>
      exact strictMono_shrink.monotone ((X.strictMono_cut d).monotone (Fin.succ_le_succ_iff.1 h))

theorem monotone_rightEnd (X : Stratification n m) (d : Fin n) : Monotone (X.rightEnd d) := by
  intro j j' h
  unfold rightEnd
  induction j' using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact le_rfl
    | cast i =>
      rw [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact (shrink_lt_one _).le
  | cast i' =>
    induction j using Fin.lastCases with
    | last => exact ((Fin.castSucc_lt_last i').not_ge h).elim
    | cast i =>
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact strictMono_shrink.monotone
        ((X.strictMono_cut d).monotone (Fin.castSucc_le_castSucc_iff.1 h))

theorem leftEnd_lt_rightEnd (X : Stratification n m) (d : Fin n) (j : Fin ((X.shape d).len + 1)) :
    X.leftEnd d j < X.rightEnd d j := by
  unfold rightEnd
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last]
    generalize Fin.last _ = j
    induction j using Fin.cases with
    | zero => exact neg_lt_self one_pos
    | succ i => exact shrink_lt_one _
  | cast i =>
    rw [Fin.lastCases_castSucc]
    exact leftEnd_lt_iff.2 fun i' h => X.strictMono_cut d (Fin.castSucc_lt_castSucc_iff.1 h)

theorem neg_one_le_leftEnd (X : Stratification n m) (d : Fin n) (j : Fin ((X.shape d).len + 1)) :
    -1 ≤ X.leftEnd d j :=
  X.monotone_leftEnd d (Fin.zero_le j)

theorem rightEnd_le_one (X : Stratification n m) (d : Fin n) (j : Fin ((X.shape d).len + 1)) :
    X.rightEnd d j ≤ 1 :=
  (X.monotone_rightEnd d (Fin.le_last j)).trans_eq Fin.lastCases_last

theorem exists_shrink_eq (h : -1 < t) (h' : t < 1) : ∃ x, shrink x = t := by
  have h1 : 0 < 1 - |t| := sub_pos.2 (abs_lt.2 ⟨h, h'⟩)
  refine ⟨t / (1 - |t|), ?_⟩
  rw [shrink, abs_div, abs_of_pos h1]
  field_simp
  ring

theorem exists_mem_region_eq (h : X.leftEnd d j < t) (h' : t < X.rightEnd d j) :
    ∃ x ∈ X.region d j, shrink x = t := by
  obtain ⟨x, rfl⟩ := exists_shrink_eq ((X.neg_one_le_leftEnd d j).trans_lt h)
    (h'.trans_le (X.rightEnd_le_one d j))
  exact ⟨x, mem_region_iff.2 ⟨h, h'⟩, rfl⟩

end Ends

section Points

variable {d : Fin n} {y z : ℝ}

/-- The largest point of the line that a collapse map sends to a given point. -/
def upperPoint (f : X ⟶ Y) (d : Fin n) (y : ℝ) : ℝ := (exists_le_iff (f.surjective d) y).choose

/-- The smallest point of the line that a collapse map sends to a given point. -/
def lowerPoint (f : X ⟶ Y) (d : Fin n) (y : ℝ) : ℝ := (exists_ge_iff (f.surjective d) y).choose

theorem collapse_upperPoint (f : X ⟶ Y) (d : Fin n) (y : ℝ) : f.collapse d (upperPoint f d y) = y :=
  (exists_le_iff (f.surjective d) y).choose_spec.1

theorem collapse_lowerPoint (f : X ⟶ Y) (d : Fin n) (y : ℝ) : f.collapse d (lowerPoint f d y) = y :=
  (exists_ge_iff (f.surjective d) y).choose_spec.1

theorem collapse_le_iff {f : X ⟶ Y} {x : EReal} : f.collapse d x ≤ y ↔ x ≤ upperPoint f d y :=
  (exists_le_iff (f.surjective d) y).choose_spec.2 x

theorem le_collapse_iff {f : X ⟶ Y} {x : EReal} : y ≤ f.collapse d x ↔ lowerPoint f d y ≤ x :=
  (exists_ge_iff (f.surjective d) y).choose_spec.2 x

theorem upperPoint_lt_iff {f : X ⟶ Y} {x : ℝ} :
    upperPoint f d y < x ↔ (y : EReal) < f.collapse d x := by
  rw [← not_le, ← not_le, ← EReal.coe_le_coe_iff, collapse_le_iff]

theorem lt_lowerPoint_iff {f : X ⟶ Y} {x : ℝ} : x < lowerPoint f d y ↔ f.collapse d x < y := by
  rw [← not_le, ← not_le, ← EReal.coe_le_coe_iff, le_collapse_iff]

theorem upperPoint_lt_lowerPoint (f : X ⟶ Y) (h : y < z) : upperPoint f d y < lowerPoint f d z := by
  rw [upperPoint_lt_iff, collapse_lowerPoint]
  exact EReal.coe_lt_coe_iff.2 h

theorem lowerPoint_lt_upperPoint (f : X ⟶ Y) (h : y < z) : lowerPoint f d y < upperPoint f d z := by
  rw [← not_le]
  intro h'
  have := (f.collapse d).monotone (EReal.coe_le_coe_iff.2 h')
  rw [collapse_upperPoint, collapse_lowerPoint, EReal.coe_le_coe_iff] at this
  exact this.not_gt h

theorem monotone_upperPoint (f : X ⟶ Y) (d : Fin n) : Monotone (upperPoint f d) := fun y z h => by
  rw [← not_lt, upperPoint_lt_iff, collapse_upperPoint, EReal.coe_lt_coe_iff]
  exact h.not_gt

theorem monotone_lowerPoint (f : X ⟶ Y) (d : Fin n) : Monotone (lowerPoint f d) := fun y z h => by
  rw [← not_lt, lt_lowerPoint_iff, collapse_lowerPoint, EReal.coe_lt_coe_iff]
  exact h.not_gt

theorem upperPoint_comp (f : X ⟶ Y) (g : Y ⟶ Z) (d : Fin n) (z : ℝ) :
    upperPoint (f ≫ g) d z = upperPoint f d (upperPoint g d z) :=
  EReal.coe_injective (eq_of_forall_le_iff fun x => by
    rw [← collapse_le_iff, ← collapse_le_iff, ← collapse_le_iff]
    rfl)

theorem lowerPoint_comp (f : X ⟶ Y) (g : Y ⟶ Z) (d : Fin n) (z : ℝ) :
    lowerPoint (f ≫ g) d z = lowerPoint f d (lowerPoint g d z) :=
  EReal.coe_injective (eq_of_forall_ge_iff fun x => by
    rw [← le_collapse_iff, ← le_collapse_iff, ← le_collapse_iff]
    rfl)

theorem upperPoint_id (d : Fin n) (y : ℝ) : upperPoint (𝟙 X) d y = y :=
  EReal.coe_injective (eq_of_forall_le_iff fun x => by
    rw [← collapse_le_iff]
    rfl)

theorem lowerPoint_id (d : Fin n) (y : ℝ) : lowerPoint (𝟙 X) d y = y :=
  EReal.coe_injective (eq_of_forall_ge_iff fun x => by
    rw [← le_collapse_iff]
    rfl)

end Points

section Shrunk

variable {φ ψ : ℝ → ℝ} {s t : ℝ}

/-- The map of the open interval from `-1` to `1` that a map of the line gives. -/
def shrunk (φ : ℝ → ℝ) (t : ℝ) : ℝ := shrink (φ (Function.invFun shrink t))

theorem shrunk_shrink (φ : ℝ → ℝ) (x : ℝ) : shrunk φ (shrink x) = shrink (φ x) :=
  congrArg (fun x => shrink (φ x)) (Function.leftInverse_invFun strictMono_shrink.injective x)

theorem shrunk_shrunk (φ ψ : ℝ → ℝ) (t : ℝ) : shrunk φ (shrunk ψ t) = shrunk (φ ∘ ψ) t :=
  shrunk_shrink _ _

theorem shrunk_lt_shrunk (h : ∀ y z, y < z → φ y < ψ z) (hs : -1 < s) (hst : s < t) (ht : t < 1) :
    shrunk φ s < shrunk ψ t := by
  obtain ⟨y, rfl⟩ := exists_shrink_eq hs (hst.trans ht)
  obtain ⟨z, rfl⟩ := exists_shrink_eq (hs.trans hst) ht
  rw [shrunk_shrink, shrunk_shrink]
  exact strictMono_shrink (h y z (strictMono_shrink.lt_iff_lt.1 hst))

theorem shrunk_le_shrunk (h : Monotone φ) (hs : -1 < s) (hst : s ≤ t) (ht : t < 1) :
    shrunk φ s ≤ shrunk φ t := by
  obtain ⟨y, rfl⟩ := exists_shrink_eq hs (hst.trans_lt ht)
  obtain ⟨z, rfl⟩ := exists_shrink_eq (hs.trans_le hst) ht
  rw [shrunk_shrink, shrunk_shrink]
  exact strictMono_shrink.monotone (h (strictMono_shrink.le_iff_le.1 hst))

theorem shrunk_eq_self (h : ∀ y, φ y = y) (ht : -1 < t) (ht' : t < 1) : shrunk φ t = t := by
  obtain ⟨y, rfl⟩ := exists_shrink_eq ht ht'
  rw [shrunk_shrink, h]

theorem shrunk_mem {f : X ⟶ Y} {d : Fin n} (hφ : ∀ y : ℝ, f.collapse d (φ y) = y)
    {j : Fin ((Y.shape d).len + 1)} (h : Y.leftEnd d j < t) (h' : t < Y.rightEnd d j) :
    X.leftEnd d ((f.index (Fin.castAdd m d.castSucc)).toOrderHom j) < shrunk φ t ∧
      shrunk φ t < X.rightEnd d ((f.index (Fin.castAdd m d.castSucc)).toOrderHom j) := by
  obtain ⟨y, hy, rfl⟩ := exists_mem_region_eq h h'
  rw [shrunk_shrink]
  exact mem_region_iff.1 (f.mem_region d _ _ j (hφ y) hy)

end Shrunk

/-- The category of grids over a stratification. -/
abbrev Grids (X : Stratification n m) : Type u := Grid.{u} X.shape X.leftEnd X.rightEnd

/-- The map of shapes under a collapse map. -/
abbrev shapeMap (f : X ⟶ Y) : DeltaN.of.{u} Y.shape ⟶ DeltaN.of.{u} X.shape :=
  (DeltaN.lift.{u} n).map fun d => f.index (Fin.castAdd m d.castSucc)

/-- The functor that sends a grid to its preimage under a collapse map. -/
def gridsMap (f : X ⟶ Y) : Grids.{u} Y ⥤ Grids.{u} X where
  obj g := ⟨⟨(Over.map (shapeMap f)).obj g.over, fun d l => shrunk (upperPoint f d) (g.lo d l),
      fun d l => shrunk (lowerPoint f d) (g.hi d l)⟩, fun d l => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := g.2.1 d l
        have h := shrunk_mem (collapse_upperPoint f d) h₁ h₂
        have h' := shrunk_mem (collapse_lowerPoint f d) h₃ h₄
        exact ⟨h.1, h.2, h'.1, h'.2, shrunk_lt_shrunk (fun _ _ => upperPoint_lt_lowerPoint f)
          ((Y.neg_one_le_leftEnd d _).trans_lt h₁) h₅ (h₄.trans_le (Y.rightEnd_le_one d _))⟩,
      fun d l l' hl => shrunk_lt_shrunk (fun _ _ => lowerPoint_lt_upperPoint f)
        ((Y.neg_one_le_leftEnd d _).trans_lt (g.2.1 d l).2.2.1) (g.2.2 d l l' hl)
          ((g.2.1 d l').2.1.trans_le (Y.rightEnd_le_one d _))⟩
  map {g g'} φ := ⟨(Over.map (shapeMap f)).map φ.1, fun d l l' h =>
    ⟨shrunk_le_shrunk (monotone_upperPoint f d)
        ((Y.neg_one_le_leftEnd d _).trans_lt (g'.2.1 d l').1) (φ.2 d l l' h).1
          ((g.2.1 d l).2.1.trans_le (Y.rightEnd_le_one d _)),
      shrunk_le_shrunk (monotone_lowerPoint f d)
        ((Y.neg_one_le_leftEnd d _).trans_lt (g.2.1 d l).2.2.1) (φ.2 d l l' h).2
          ((g'.2.1 d l').2.2.2.1.trans_le (Y.rightEnd_le_one d _))⟩⟩
  map_id _ := Subtype.ext ((Over.map (shapeMap f)).map_id _)
  map_comp φ ψ := Subtype.ext ((Over.map (shapeMap f)).map_comp ψ.1 φ.1)

theorem grids_ext {g g' : Grids.{u} X} (h : g.over = g'.over) (h₁ : HEq g.1.2.1 g'.1.2.1)
    (h₂ : HEq g.1.2.2 g'.1.2.2) : g = g' := by
  obtain ⟨⟨o, lo, hi⟩, hg⟩ := g
  obtain ⟨⟨o', lo', hi'⟩, hg'⟩ := g'
  obtain rfl : o = o' := h
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rfl

theorem grids_eqToHom_val {g g' : Grids.{u} X} (h : g = g') :
    (eqToHom h).1 = eqToHom (congrArg Grid.over h).symm := by
  subst h
  rfl

theorem grids_comp_val {g g' g'' : Grids.{u} X} (φ : g ⟶ g') (ψ : g' ⟶ g'') :
    (φ ≫ ψ).1 = ψ.1 ≫ φ.1 :=
  rfl

theorem gridsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    gridsMap.{u} (f ≫ g) = gridsMap g ⋙ gridsMap f := by
  refine CategoryTheory.Functor.ext (fun x => grids_ext rfl ?_ ?_) fun x y φ => Subtype.ext ?_
  · refine heq_of_eq (funext fun d => funext fun l => ?_)
    refine Eq.trans ?_ (shrunk_shrunk _ _ _).symm
    exact congrArg (fun φ => shrunk φ _) (funext (upperPoint_comp f g d))
  · refine heq_of_eq (funext fun d => funext fun l => ?_)
    refine Eq.trans ?_ (shrunk_shrunk _ _ _).symm
    exact congrArg (fun φ => shrunk φ _) (funext (lowerPoint_comp f g d))
  · rw [grids_comp_val, grids_comp_val, grids_eqToHom_val, grids_eqToHom_val]
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
    exact ((Category.comp_id _).trans (Category.id_comp _)).symm

theorem gridsMap_id (X : Stratification n m) : gridsMap.{u} (𝟙 X) = 𝟭 _ := by
  have e : ∀ g : Grids.{u} X, (gridsMap (𝟙 X)).obj g = g := fun g => by
    refine grids_ext (congrArg (fun F => F.obj g.over) (Over.mapId_eq _)) ?_ ?_
    · exact heq_of_eq (funext fun d => funext fun l => shrunk_eq_self (upperPoint_id d)
        ((X.neg_one_le_leftEnd d _).trans_lt (g.2.1 d l).1)
        ((g.2.1 d l).2.1.trans_le (X.rightEnd_le_one d _)))
    · exact heq_of_eq (funext fun d => funext fun l => shrunk_eq_self (lowerPoint_id d)
        ((X.neg_one_le_leftEnd d _).trans_lt (g.2.1 d l).2.2.1)
        ((g.2.1 d l).2.2.2.1.trans_le (X.rightEnd_le_one d _)))
  refine CategoryTheory.Functor.ext e fun x y φ => Subtype.ext ?_
  rw [grids_comp_val, grids_comp_val, grids_eqToHom_val, grids_eqToHom_val]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
  exact ((Category.comp_id _).trans (Category.id_comp _)).symm

end FactorizationHomology.Stratification
