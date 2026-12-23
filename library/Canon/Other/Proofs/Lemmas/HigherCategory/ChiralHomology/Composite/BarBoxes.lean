import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces
import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Gaps

/-!
# Boxes over the bar index

Inside the cut intervals of a bordism lie separated windows. The boxes between the systems of gaps
in the windows form a preordered category of cut boxes lying over the bar index of a map from the
unit cell, all of them inside one box over that map.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {n : ℕ} {k : MultiSimplex n} (I : IntervalGrid (fun i ↦ (k i).len) 0)

/-- The position of a window inside a cut interval. -/
noncomputable def windowEnd (i : Fin n) (c : ℕ) (j : Fin ((k i).len + 1)) : ℝ :=
  (I i).lo j point₀ +
    ((2 * (j : ℝ) + c) / (2 * (k i).len + 4)) * ((I i).hi j point₀ - (I i).lo j point₀)

theorem windowEnd_lt_windowEnd (i : Fin n) {c c' : ℕ} (hc' : c' ≤ 2) {j j' : Fin ((k i).len + 1)}
    (hj : j ≤ j') (h : 2 * (j : ℕ) + c < 2 * (j' : ℕ) + c') :
    windowEnd I i c j < windowEnd I i c' j' := by
  have hd : (0 : ℝ) < 2 * (k i).len + 4 := by positivity
  have hu : ((2 * (j : ℝ) + c) / (2 * (k i).len + 4)) <
      ((2 * (j' : ℝ) + c') / (2 * (k i).len + 4)) :=
    (div_lt_div_iff_of_pos_right hd).2 (by exact_mod_cast h)
  have hu' : ((2 * (j' : ℝ) + c') / (2 * (k i).len + 4)) ≤ 1 := by
    rw [div_le_one hd]
    exact_mod_cast show 2 * (j' : ℕ) + c' ≤ 2 * (k i).len + 4 by
      have := Nat.le_of_lt_succ j'.2
      omega
  have hu₀ : 0 ≤ ((2 * (j : ℝ) + c) / (2 * (k i).len + 4)) := by positivity
  have hlo := (I i).monotone_lo point₀ hj
  have hhi := (I i).monotone_hi point₀ hj
  have hlh := (I i).lo_lt_hi j point₀
  simp only [windowEnd]
  nlinarith [mul_le_mul_of_nonneg_left hhi (hu₀.trans hu.le),
    mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 hu'), mul_lt_mul_of_pos_right hu (sub_pos.2 hlh)]

theorem lo_lt_windowEnd (i : Fin n) {c : ℕ} (hc : 0 < c) (j : Fin ((k i).len + 1)) :
    (I i).lo j point₀ < windowEnd I i c j := by
  have hd : (0 : ℝ) < (2 * (j : ℝ) + c) / (2 * (k i).len + 4) :=
    div_pos (by positivity) (by positivity)
  simp only [windowEnd, lt_add_iff_pos_right]
  exact mul_pos hd (sub_pos.2 ((I i).lo_lt_hi j point₀))

theorem windowEnd_lt_hi (i : Fin n) {c : ℕ} (hc : c ≤ 2) (j : Fin ((k i).len + 1)) :
    windowEnd I i c j < (I i).hi j point₀ := by
  have hd : (2 * (j : ℝ) + c) / (2 * (k i).len + 4) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast show 2 * (j : ℕ) + c < 2 * (k i).len + 4 by
      have := Nat.le_of_lt_succ j.2
      omega
  simp only [windowEnd]
  nlinarith [mul_lt_mul_of_pos_right hd (sub_pos.2 ((I i).lo_lt_hi j point₀))]

/-- Separated windows inside the cut intervals. -/
noncomputable def windows (i : Fin n) : CutWindows (k i).len where
  lo := windowEnd I i 1
  hi := windowEnd I i 2
  lo_lt_hi j := windowEnd_lt_windowEnd I i le_rfl le_rfl (by omega)
  separated j j' h := windowEnd_lt_windowEnd I i (by omega) h.le (by
    have := Fin.lt_def.1 h
    omega)

theorem lo_lt_windows_lo (i : Fin n) (j : Fin ((k i).len + 1)) :
    (I i).lo j point₀ < (windows I i).lo j :=
  lo_lt_windowEnd I i one_pos j

theorem windows_hi_lt_hi (i : Fin n) (j : Fin ((k i).len + 1)) :
    (windows I i).hi j < (I i).hi j point₀ :=
  windowEnd_lt_hi I i le_rfl j

/-- The vertex at which a map from the unit cell starts. -/
abbrev firstVertex (φ : MultiSimplex.one n ⟶ k) (i : Fin n) : Fin ((k i).len + 1) :=
  (φ i).toOrderHom 0

/-- The vertex at which a map from the unit cell ends. -/
abbrev lastVertex (φ : MultiSimplex.one n ⟶ k) (i : Fin n) : Fin ((k i).len + 1) :=
  (φ i).toOrderHom 1

theorem firstVertex_le_lastVertex (φ : MultiSimplex.one n ⟶ k) (i : Fin n) :
    firstVertex φ i ≤ lastVertex φ i :=
  (φ i).toOrderHom.monotone (Fin.zero_le _)

/-- The boxes between systems of gaps in the windows between the ends of `φ`, ordered by
inclusion of their unions. -/
def BarBoxes (φ : MultiSimplex.one n ⟶ k) : Type :=
  ∀ i, GapSystem (windows I i) (firstVertex φ i) (lastVertex φ i)

noncomputable instance (φ : MultiSimplex.one n ⟶ k) : Preorder (BarBoxes I φ) :=
  inferInstanceAs (Preorder (∀ i, GapSystem (windows I i) (firstVertex φ i) (lastVertex φ i)))

namespace BarBoxes

variable {I} {φ : MultiSimplex.one n ⟶ k} (X : BarBoxes I φ)

/-- The multi-simplex indexing the boxes. -/
noncomputable def index : MultiSimplex n := fun i ↦ SimplexCategory.mk (X i).len

/-- Its map to `k`. -/
noncomputable def over : X.index ⟶ k := fun i ↦ SimplexCategory.Hom.mk (X i).vertLabel

theorem endsMap_comp_over : MultiSimplex.endsMap X.index ≫ X.over = φ := by
  funext i
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
  match x with
  | 0 => exact (X i).vertLabel_zero (firstVertex_le_lastVertex φ i)
  | 1 => exact (X i).vertLabel_last (firstVertex_le_lastVertex φ i)

theorem isCellular_over : MultiSimplex.IsCellular X.over := fun i e ↦ (X i).vertLabel_succ_le e

/-- The boxes as cut boxes. -/
noncomputable def cutBoxes : CutBoxes k I where
  index := X.index
  over := X.over
  left i := (X i).left
  right i := (X i).right
  left_lt_right i e := ((X i).right_mem e).2.1
  left_mem i e :=
    have h := (X i).left_mem_window e
    ⟨(lo_lt_windows_lo I i _).le.trans h.2.2.1, h.2.2.2.1.trans_lt (windows_hi_lt_hi I i _)⟩
  right_mem i e :=
    have h := (X i).right_mem_window e
    ⟨(lo_lt_windows_lo I i _).trans_le h.2.2.1, h.2.2.2.1.trans (windows_hi_lt_hi I i _).le⟩
  ordered i _ _ h := (X i).right_le_left h

variable {X} {Y : BarBoxes I φ}

/-- The map of indices of a refinement. -/
noncomputable def indexMap (h : X ≤ Y) : Y.index ⟶ X.index :=
  fun i ↦ SimplexCategory.Hom.mk (GapSystem.vertMap (h i))

theorem indexMap_comp_over (h : X ≤ Y) : indexMap h ≫ X.over = Y.over := by
  funext i
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (GapSystem.vertLabel_vertMap (h i))))

theorem isActive_indexMap (h : X ≤ Y) : MultiSimplex.IsActive (indexMap h) :=
  fun i ↦ ⟨GapSystem.vertMap_zero (h i), GapSystem.vertMap_last (h i)⟩

theorem nests_indexMap (h : X ≤ Y) : CutBoxes.Nests X.cutBoxes Y.cutBoxes (indexMap h) :=
  ⟨indexMap_comp_over h, fun i _ _ hc ↦ GapSystem.box_subset_box (h i) hc.1 hc.2⟩

theorem indexMap_refl (X : BarBoxes I φ) : indexMap (le_refl X) = 𝟙 X.index := by
  funext i
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (X i).vertMap_refl))

theorem indexMap_trans {Z : BarBoxes I φ} (h : X ≤ Y) (h' : Y ≤ Z) :
    indexMap h' ≫ indexMap h = indexMap (h.trans h') := by
  funext i
  exact SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext (GapSystem.vertMap_trans (h i) (h' i))))

variable (I φ) in
/-- The boxes as a functor to cut boxes. -/
noncomputable def toCutBoxes : BarBoxes I φ ⥤ CutBoxes k I where
  obj X := X.cutBoxes
  map f := ⟨indexMap (leOfHom f), nests_indexMap _⟩
  map_id X := Subtype.ext (indexMap_refl X)
  map_comp f g := Subtype.ext (indexMap_trans (leOfHom f) (leOfHom g)).symm

/-- The boxes as an object of the bar index. -/
noncomputable def barIndex (X : BarBoxes I φ) : MultiSimplex.BarIndex φ :=
  ⟨⟨Over.mk X.over⟩, X.isCellular_over, X.endsMap_comp_over⟩

/-- The map of the bar index of a refinement. -/
noncomputable def barIndexMap (h : X ≤ Y) : Y.barIndex ⟶ X.barIndex :=
  ObjectProperty.homMk ⟨Over.homMk (indexMap h) (indexMap_comp_over h), isActive_indexMap h⟩

variable (I φ) in
/-- The map of boxes to the bar index. -/
noncomputable def toBarIndex : BarBoxes I φ ⥤ (MultiSimplex.BarIndex φ)ᵒᵖ where
  obj X := op X.barIndex
  map f := (barIndexMap (leOfHom f)).op
  map_id X := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
    (Over.OverMorphism.ext (indexMap_refl X))))
  map_comp f g := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
    (Over.OverMorphism.ext (indexMap_trans (leOfHom f) (leOfHom g)).symm)))

variable (I φ) in
/-- The box from the first window to the last one, over `φ`. -/
noncomputable def top : CutBoxes k I where
  index := MultiSimplex.one n
  over := φ
  left i _ := (windows I i).lo (firstVertex φ i)
  right i _ := (windows I i).hi (lastVertex φ i)
  left_lt_right i _ := by
    rcases (firstVertex_le_lastVertex φ i).eq_or_lt with h | h
    · rw [← h]
      exact (windows I i).lo_lt_hi _
    · linarith [(windows I i).separated _ _ h, (windows I i).lo_lt_hi (firstVertex φ i),
        (windows I i).lo_lt_hi (lastVertex φ i)]
  left_mem i e := by
    obtain rfl : e = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(lo_lt_windows_lo I i _).le,
      ((windows I i).lo_lt_hi _).trans (windows_hi_lt_hi I i _)⟩
  right_mem i e := by
    obtain rfl : e = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(lo_lt_windows_lo I i _).trans ((windows I i).lo_lt_hi _),
      (windows_hi_lt_hi I i _).le⟩
  ordered i e e' h := absurd h (by
    obtain rfl : e = e' := Subsingleton.elim (α := Fin 1) _ _
    exact lt_irrefl _)

theorem nests_top (X : BarBoxes I φ) :
    CutBoxes.Nests X.cutBoxes (top I φ) (MultiSimplex.endsMap X.index) :=
  ⟨X.endsMap_comp_over, fun i e _ _ ↦
    ⟨((X i).mem_Icc ((X i).left_mem e).1).1, ((X i).mem_Icc ((X i).right_mem e).1).2⟩⟩

variable (I φ) in
/-- All boxes nest in the box over `φ`, along the maps onto the end points. -/
noncomputable def toTop : toCutBoxes I φ ⟶ (Functor.const _).obj (top I φ) where
  app X := ⟨MultiSimplex.endsMap X.index, nests_top X⟩
  naturality X Y f := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact Subtype.ext (MultiSimplex.endsMap_comp (isActive_indexMap (leOfHom f)))

/-- The union of the boxes. -/
noncomputable def union (X : BarBoxes I φ) : Set (Fin n → ℝ) := ⋃ β, X.cutBoxes.box β

theorem isOpen_union (X : BarBoxes I φ) : IsOpen X.union :=
  isOpen_iUnion X.cutBoxes.isOpen_box

theorem mem_union_iff {t : Fin n → ℝ} :
    t ∈ X.union ↔ ∀ i, t i ∈ Icc ((windows I i).lo (firstVertex φ i))
      ((windows I i).hi (lastVertex φ i)) ∧ t i ∉ (X i).gaps := by
  refine mem_iUnion.trans ⟨fun ⟨β, hβ⟩ i ↦ ?_, fun h ↦ ?_⟩
  · have hl := ((X i).mem_Icc ((X i).left_mem (finPiFinEquiv.symm β i)).1).1
    have hr := ((X i).mem_Icc ((X i).right_mem (finPiFinEquiv.symm β i)).1).2
    have hI : t i ∈ Icc ((windows I i).lo (firstVertex φ i))
        ((windows I i).hi (lastVertex φ i)) := ⟨hl.trans (hβ i).1.le, (hβ i).2.le.trans hr⟩
    exact ⟨hI, ((X i).exists_mem_box_iff hI).1 ⟨_, hβ i⟩⟩
  · choose e he using fun i ↦ (X i).exists_mem_box (h i).1 (h i).2
    have key : ∀ (e' : ∀ i, Fin (X.cutBoxes.index i).len) (i : Fin n),
        finPiFinEquiv.symm (finPiFinEquiv e') i = e' i :=
      fun e' i ↦ congrFun (Equiv.symm_apply_apply _ e') i
    refine ⟨finPiFinEquiv (n := fun i ↦ (X.cutBoxes.index i).len) e, fun i ↦ ?_⟩
    exact (key e i).symm ▸ he i

theorem union_mono (h : X ≤ Y) : X.union ⊆ Y.union := fun _ ht ↦
  mem_union_iff.2 fun i ↦ ⟨(mem_union_iff.1 ht i).1, fun hg ↦ (mem_union_iff.1 ht i).2 (h i hg)⟩

end BarBoxes

end Canon.Bordism
