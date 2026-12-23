import Canon.Lemmas.PointedMorita.CollapseMaps

/-!
# Covers of the axes by closed intervals

A cover of the coordinate axes of `ℝⁿ` consists, in every direction, of closed intervals
`I₀ ≤ I₁ ≤ … ≤ I_k` that cover the axis.  Neighbouring intervals may overlap, and intervals may be
repeated.  Where two neighbours touch without overlapping, a hyperplane perpendicular to the axis
cuts space; so a cover determines a stratification of `ℝⁿ` with at most `k` hyperplanes in this
direction.  A map of covers collapses parts of the axes to points, pushes outer parts to infinity,
rescales the rest, and may shrink the images of the intervals.

See more: Gwilliam and Scheimbauer, *Duals and adjoints in higher Morita categories*, Section 3;
Johnson-Freyd and Scheimbauer, *(Op)lax natural transformations*, Section 8.

## Main definitions

* `FactorizationHomology.ClosedCover n m`: the category of covers.
* `FactorizationHomology.ClosedCover.toIndex`: the functor to multi-indices.
* `FactorizationHomology.ClosedCover.hyperplanes`: the hyperplanes that a cover determines.
* `FactorizationHomology.ClosedCover.toStratification`: the functor to stratifications of `ℝⁿ`.
-/

open CategoryTheory Opposite

noncomputable section

namespace FactorizationHomology

/-- A *cover* of the coordinate axes of `ℝⁿ` by closed intervals: a multi-index of length
`n + 1 + m` and, in every direction `d < n`, closed intervals `I₀ ≤ I₁ ≤ … ≤ I_k` of the extended
line, where `k` is the entry `d` of the multi-index.  Both ends of the intervals increase, every
interval has interior points, and together the intervals cover the line.  Neighbouring intervals may
touch or overlap, or be equal.  The other entries of the multi-index do not belong to directions of
space.

See more: johnson-freyd-scheimbauer-oplax-transformations p.78
See more: gwilliam-scheimbauer-duals-adjoints p.36
Convention: the axes are extended lines instead of the unit intervals, as the algebras live on `ℝⁿ`. -/
structure ClosedCover (n m : ℕ) where
  /-- The multi-index. -/
  index : Fin (n + 1 + m) → SimplexCategory
  /-- The left ends of the intervals. -/
  left : ∀ d : Fin n, Fin ((index (Fin.castAdd m d.castSucc)).len + 1) → EReal
  /-- The right ends of the intervals. -/
  right : ∀ d : Fin n, Fin ((index (Fin.castAdd m d.castSucc)).len + 1) → EReal
  monotone_left : ∀ d, Monotone (left d)
  monotone_right : ∀ d, Monotone (right d)
  left_lt_right : ∀ d j, left d j < right d j
  left_zero : ∀ d, left d 0 = ⊥
  right_last : ∀ d, right d (Fin.last _) = ⊤
  left_succ_le : ∀ d (j : Fin (index (Fin.castAdd m d.castSucc)).len),
    left d j.succ ≤ right d j.castSucc

namespace ClosedCover

variable {n m : ℕ}

/-- A map from the cover `R` to `R'` is in every direction a monotone surjection of the extended
line, together with a map `α` from the multi-index of `R'` to that of `R`, such that the interval
`j` of `R'` lies in the image of the interval `α j` of `R`.  So it collapses closed intervals to
points, pushes outer parts of the line to infinity, and rescales the rest; intervals of `R` can be
forgotten, repeated or shrunk.  Hyperplanes appear where two intervals are shrunk until they only
touch, they merge where the part between them is collapsed, and they disappear at infinity. -/
structure Hom (R R' : ClosedCover n m) where
  /-- The map between the multi-indices. -/
  index : R'.index ⟶ R.index
  /-- The monotone surjections. -/
  collapse : Fin n → EReal →o EReal
  surjective : ∀ d, Function.Surjective (collapse d)
  left_le : ∀ d j, collapse d (R.left d ((index _).toOrderHom j)) ≤ R'.left d j
  le_right : ∀ d j, R'.right d j ≤ collapse d (R.right d ((index _).toOrderHom j))

/-- The category of covers. -/
instance : Category (ClosedCover n m) where
  Hom := Hom
  id R := ⟨𝟙 _, fun _ => OrderHom.id, fun _ => Function.surjective_id, fun _ _ => le_rfl,
    fun _ _ => le_rfl⟩
  comp {R R' R''} f g := ⟨g.index ≫ f.index, fun d => (g.collapse d).comp (f.collapse d),
    fun d => (g.surjective d).comp (f.surjective d),
    fun d j => ((g.collapse d).monotone (f.left_le d _)).trans (g.left_le d j),
    fun d j => (g.le_right d j).trans ((g.collapse d).monotone (f.le_right d _))⟩

variable (n m) in
/-- The multi-index of a cover. -/
def toIndex : ClosedCover n m ⥤ (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ where
  obj R := op R.index
  map f := f.index.op

/-- The hyperplanes perpendicular to the axis `d` that a cover determines.  Their coordinates are
the points at which neighbouring intervals touch without overlapping.  Their number is at most the
entry of the multi-index: `FactorizationHomology.ClosedCover.card_hyperplanes_le`. -/
def hyperplanes (R : ClosedCover n m) (d : Fin n) : Finset ℝ :=
  ({j | R.left d (Fin.succ j) = R.right d (Fin.castSucc j)} : Finset (Fin _)).image
    fun j => (R.left d (Fin.succ j)).toReal

/-- The hyperplanes of a cover lie at the points that are inner points of no interval. -/
theorem mem_hyperplanes {R : ClosedCover n m} {d : Fin n} {x : ℝ} :
    x ∈ R.hyperplanes d ↔ ∀ j, (x : EReal) ∉ Set.Ioo (R.left d j) (R.right d j) := by
  simp only [hyperplanes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩ k hk
    rw [EReal.coe_toReal ((R.left_lt_right d _).trans_le le_top).ne
      (hj ▸ bot_le.trans_lt (R.left_lt_right d _)).ne'] at hk
    rcases le_or_gt k j.castSucc with h | h
    · exact (hk.2.trans_le (R.monotone_right d h)).ne hj
    · exact (hk.1.trans_le (R.monotone_left d (Fin.castSucc_lt_iff_succ_le.1 h))).false
  · intro h
    have h₀ : ({j | R.left d j < x} : Finset (Fin _)).Nonempty := ⟨0, by simp [R.left_zero]⟩
    obtain ⟨j, hj, hm⟩ := Finset.exists_max_image _ id h₀
    have hj' := not_lt.1 fun h' => h j ⟨(Finset.mem_filter.1 hj).2, h'⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · have h₁ : (x : EReal) ≤ R.left d j.succ := not_lt.1 fun h' =>
        (Fin.castSucc_lt_succ (i := j)).not_ge (hm _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
      have h₂ := (R.left_succ_le d j).antisymm (hj'.trans h₁)
      exact ⟨j, h₂, by rw [((h₂.le.trans hj').antisymm h₁), EReal.toReal_coe]⟩
    · rw [R.right_last] at hj'
      exact absurd (top_le_iff.1 hj') (EReal.coe_ne_top x)

theorem mem_hyperplanes_of_collapse {R R' : ClosedCover n m} (f : R ⟶ R') {d : Fin n} {x y : ℝ}
    (h : f.collapse d x = y) (hx : x ∈ R.hyperplanes d) : y ∈ R'.hyperplanes d :=
  mem_hyperplanes.2 fun j hy => mem_hyperplanes.1 hx ((f.index _).toOrderHom j)
    ⟨(f.collapse d).monotone.reflect_lt (h.symm ▸ (f.left_le d j).trans_lt hy.1),
      (f.collapse d).monotone.reflect_lt (h.symm ▸ hy.2.trans_le (f.le_right d j))⟩

/-- The entry of the multi-index that counts the hyperplanes of a cover. -/
theorem len_card (R : ClosedCover n m) (d : Fin n) :
    (if h : (Fin.castAdd m d.castSucc).1 < n then
      SimplexCategory.mk (R.hyperplanes ⟨(Fin.castAdd m d.castSucc).1, h⟩).card
      else R.index (Fin.castAdd m d.castSucc)).len = (R.hyperplanes d).card := by
  rw [dif_pos (show (Fin.castAdd m d.castSucc).1 < n from d.2)]
  rfl

/-- The stratification of `ℝⁿ` that a cover determines.  In the direction `d` its multi-index counts
the hyperplanes; the other entries are those of the cover. -/
def stratification (R : ClosedCover n m) : Stratification n m where
  index i := if h : i.1 < n then SimplexCategory.mk (R.hyperplanes ⟨i.1, h⟩).card else R.index i
  cut d i := (R.hyperplanes d).orderEmbOfFin rfl (Fin.cast (R.len_card d) i)
  strictMono_cut d _ _ h := ((R.hyperplanes d).orderEmbOfFin rfl).strictMono h

theorem range_cut (R : ClosedCover n m) (d : Fin n) :
    Set.range (R.stratification.cut d) = R.hyperplanes d := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem _ _ _
  · rw [← Finset.range_orderEmbOfFin _ rfl] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨Fin.cast (R.len_card d).symm i, rfl⟩

theorem index_stratification (R : ClosedCover n m) {i : Fin (n + 1 + m)} (hi : n ≤ i.1) :
    R.stratification.index i = R.index i :=
  dif_neg (not_lt.2 hi)

variable (n m) in
/-- The functor that sends a cover to the stratification of `ℝⁿ` that it determines. -/
def toStratification : ClosedCover n m ⥤ Stratification n m where
  obj := stratification
  map {R R'} f := Stratification.homMk f.collapse f.surjective
    (fun d x y h hx => by
      rw [range_cut] at hx ⊢
      exact mem_hyperplanes_of_collapse f h hx)
    fun i hi => eqToHom (R'.index_stratification hi) ≫ f.index i ≫
      eqToHom (R.index_stratification hi).symm
  map_id R := Stratification.hom_ext rfl fun i hi => by
    rw [Stratification.homMk_index hi]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)
  map_comp {R R' R''} f g := Stratification.hom_ext rfl fun i hi => by
    rw [Stratification.homMk_index hi]
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (Stratification.homMk_index hi).symm
      (Stratification.homMk_index hi).symm)
    change _ ≫ (g.index i ≫ f.index i) ≫ _ = _
    simp

theorem toStratification_index {R R' : ClosedCover n m} (f : R ⟶ R') {i : Fin (n + 1 + m)}
    (hi : n ≤ i.1) : ((toStratification n m).map f).index i =
      eqToHom (R'.index_stratification hi) ≫ f.index i ≫ eqToHom (R.index_stratification hi).symm :=
  dif_neg (not_lt.2 hi)

end ClosedCover

end FactorizationHomology
