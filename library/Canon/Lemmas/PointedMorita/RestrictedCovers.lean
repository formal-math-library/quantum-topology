import Canon.Lemmas.PointedMorita.ClosedCovers
import Canon.Lemmas.PointedMorita.CoverCollapse
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Restrictions of covers

Let `R` be a cover of the axes of `ℝⁿ` by closed intervals and let `α` be a map from a multi-index
`K` to that of `R`.  The intervals of `R` that belong to the vertices of `K`, repeated if `α` takes
some vertices to the same one, cover the axes after the gaps between them are collapsed to points
and the outer parts are pushed to infinity.  So faces forget intervals and collapse what they alone
cover, and degeneracies repeat intervals.  Every map from `R` over `α` factors uniquely through this
restriction, that is, the functor from covers to multi-indices has co-Cartesian lifts.

## Main definitions

* `FactorizationHomology.ClosedCover.restrict`: the restriction of a cover, with the map
  `FactorizationHomology.ClosedCover.toRestrict`.

## Main results

* `FactorizationHomology.ClosedCover.isStronglyCocartesian_toRestrict`
-/

open CategoryTheory Opposite Set PointedMorita

noncomputable section

namespace FactorizationHomology.ClosedCover

variable {n m : ℕ}

theorem hom_ext {R R' : ClosedCover n m} {f g : R ⟶ R'} (h : f.index = g.index)
    (h' : ∀ d x, f.collapse d x = g.collapse d x) : f = g := by
  obtain ⟨_, c, _, _, _⟩ := f
  obtain ⟨_, c', _, _, _⟩ := g
  obtain rfl := h
  obtain rfl : c = c' := funext fun d => OrderHom.ext _ _ (funext (h' d))
  rfl

/-- The interiors of the intervals of a cover are dense. -/
theorem exists_mem_Ioo (R : ClosedCover n m) (d : Fin n) {a b : EReal} (h : a < b) :
    ∃ j, ∃ y ∈ Ioo a b, y ∈ Ioo (R.left d j) (R.right d j) := by
  obtain ⟨j, hj⟩ := (Set.toFinite {j | a < R.right d j}).exists_minimal
    ⟨Fin.last _, (h.trans_le le_top).trans_eq (R.right_last d).symm⟩
  obtain ⟨y, hay, hy⟩ := exists_between (lt_min h hj.1)
  refine ⟨j, y, ⟨hay, hy.trans_le (min_le_left _ _)⟩, lt_of_le_of_lt ?_ hay,
    hy.trans_le (min_le_right _ _)⟩
  induction j using Fin.cases with
  | zero => exact (R.left_zero d).trans_le bot_le
  | succ i =>
    exact (R.left_succ_le d i).trans (not_lt.1 fun h' => (hj.2 h' Fin.castSucc_lt_succ.le).not_gt
      Fin.castSucc_lt_succ)

section Restrict

variable (R : ClosedCover n m) {K : Fin (n + 1 + m) → SimplexCategory} (α : K ⟶ R.index)

theorem exists_restrictCollapse (d : Fin n) : ∃ ρ : EReal →o EReal, Function.Surjective ρ ∧
    ∀ x x', x ≤ x' → (ρ x = ρ x' ↔ ∀ j : Fin ((K (Fin.castAdd m d.castSucc)).len + 1),
      min x' (R.right d ((α _).toOrderHom j)) ≤ max x (R.left d ((α _).toOrderHom j))) :=
  exists_collapse (fun j => (.toDual (R.left d ((α _).toOrderHom j)),
    R.right d ((α _).toOrderHom j))) fun _ => R.left_lt_right d _

/-- The monotone surjection of the extended line that collapses exactly what the intervals for the
vertices of `K` do not cover. -/
def restrictCollapse (d : Fin n) : EReal →o EReal :=
  (R.exists_restrictCollapse α d).choose

theorem surjective_restrictCollapse (d : Fin n) : Function.Surjective (R.restrictCollapse α d) :=
  (R.exists_restrictCollapse α d).choose_spec.1

theorem restrictCollapse_eq_iff (d : Fin n) {x x' : EReal} (h : x ≤ x') :
    R.restrictCollapse α d x = R.restrictCollapse α d x' ↔
      ∀ j : Fin ((K (Fin.castAdd m d.castSucc)).len + 1),
        min x' (R.right d ((α _).toOrderHom j)) ≤ max x (R.left d ((α _).toOrderHom j)) :=
  (R.exists_restrictCollapse α d).choose_spec.2 x x' h

theorem restrictCollapse_lt (d : Fin n) {x x' : EReal} (h : x < x')
    {j : Fin ((K (Fin.castAdd m d.castSucc)).len + 1)} (h₁ : R.left d ((α _).toOrderHom j) < x')
    (h₂ : x < R.right d ((α _).toOrderHom j)) :
    R.restrictCollapse α d x < R.restrictCollapse α d x' :=
  ((R.restrictCollapse α d).monotone h.le).lt_of_ne fun e =>
    ((R.restrictCollapse_eq_iff α d h.le).1 e j).not_gt (max_lt (lt_min h h₂)
      (lt_min h₁ (R.left_lt_right d _)))

/-- The *restriction* of a cover along a map from a multi-index to that of the cover: the intervals
for the vertices of the multi-index, after the gaps between them are collapsed. -/
def restrict : ClosedCover n m where
  index := K
  left d j := R.restrictCollapse α d (R.left d ((α _).toOrderHom j))
  right d j := R.restrictCollapse α d (R.right d ((α _).toOrderHom j))
  monotone_left d _ _ h := (R.restrictCollapse α d).monotone
    (R.monotone_left d ((α _).toOrderHom.monotone h))
  monotone_right d _ _ h := (R.restrictCollapse α d).monotone
    (R.monotone_right d ((α _).toOrderHom.monotone h))
  left_lt_right d j := R.restrictCollapse_lt α d (R.left_lt_right d _) (R.left_lt_right d _)
    (R.left_lt_right d _)
  left_zero d := by
    rw [← Stratification.map_bot (R.surjective_restrictCollapse α d), eq_comm,
      restrictCollapse_eq_iff _ _ _ bot_le]
    exact fun j => (min_le_left _ _).trans ((R.monotone_left d
      ((α _).toOrderHom.monotone (Fin.zero_le j))).trans (le_max_right _ _))
  right_last d := by
    rw [← Stratification.map_top (R.surjective_restrictCollapse α d),
      restrictCollapse_eq_iff _ _ _ le_top]
    exact fun j => (min_le_right _ _).trans ((R.monotone_right d
      ((α _).toOrderHom.monotone (Fin.le_last j))).trans (le_max_left _ _))
  left_succ_le d i := by
    rcases le_total (R.left d ((α _).toOrderHom i.succ)) (R.right d ((α _).toOrderHom i.castSucc))
      with h | h
    · exact (R.restrictCollapse α d).monotone h
    · refine ((R.restrictCollapse_eq_iff α d h).2 fun j => ?_).ge
      rcases le_or_gt j i.castSucc with hj | hj
      · exact (min_le_right _ _).trans ((R.monotone_right d ((α _).toOrderHom.monotone hj)).trans
          (le_max_left _ _))
      · exact (min_le_left _ _).trans ((R.monotone_left d ((α _).toOrderHom.monotone
          (Fin.castSucc_lt_iff_succ_le.1 hj))).trans (le_max_right _ _))

/-- The map from a cover to its restriction. -/
def toRestrict : R ⟶ R.restrict α where
  index := α
  collapse := R.restrictCollapse α
  surjective := R.surjective_restrictCollapse α
  left_le _ _ := le_rfl
  le_right _ _ := le_rfl

variable {R α}

/-- A map of covers whose map of multi-indices factors through `α` factors through the restriction
along `α`. -/
theorem exists_toRestrict_comp_eq {R' : ClosedCover n m} (f : R ⟶ R') {β : R'.index ⟶ K}
    (h : β ≫ α = f.index) : ∃ g : R.restrict α ⟶ R', g.index = β ∧ R.toRestrict α ≫ g = f := by
  have h₁ d j : f.collapse d (R.left d ((α _).toOrderHom ((β _).toOrderHom j))) ≤ R'.left d j := by
    have := f.left_le d j
    rwa [← h] at this
  have h₂ d j : R'.right d j ≤
      f.collapse d (R.right d ((α _).toOrderHom ((β _).toOrderHom j))) := by
    have := f.le_right d j
    rwa [← h] at this
  have key (d : Fin n) : ∃ σ : EReal →o EReal, σ.comp (R.restrictCollapse α d) = f.collapse d := by
    refine exists_comp_eq (R.surjective_restrictCollapse α d) fun x x' hx e => ?_
    refine ((f.collapse d).monotone hx).eq_of_not_lt fun hlt => ?_
    obtain ⟨j, y, hy, hj⟩ := R'.exists_mem_Ioo d hlt
    have hl := (f.collapse d).monotone.reflect_lt ((h₁ d j).trans_lt (hj.1.trans hy.2))
    have hr := (f.collapse d).monotone.reflect_lt ((hy.1.trans hj.2).trans_le (h₂ d j))
    exact (R.restrictCollapse_lt α d ((f.collapse d).monotone.reflect_lt hlt) hl hr).ne e
  choose σ hσ using key
  have hσ' (d : Fin n) (x : EReal) : σ d (R.restrictCollapse α d x) = f.collapse d x :=
    congrArg (fun f : EReal →o EReal => f x) (hσ d)
  refine ⟨⟨β, σ, fun d y => ?_, fun d j => (hσ' d _).trans_le (h₁ d j),
    fun d j => (h₂ d j).trans_eq (hσ' d _).symm⟩, rfl, hom_ext h hσ'⟩
  obtain ⟨x, rfl⟩ := f.surjective d y
  exact ⟨_, hσ' d x⟩

variable (R α) in
/-- The map from a cover to its restriction is a strongly co-Cartesian lift of the map of
multi-indices. -/
theorem isStronglyCocartesian_toRestrict :
    (toIndex n m).IsStronglyCocartesian α.op (R.toRestrict α) where
  toIsHomLift := .map (R.toRestrict α)
  universal_property' {R'} g f hf := by
    have h : g.unop ≫ α = f.index :=
      congrArg Quiver.Hom.unop (@IsHomLift.eq_of_isHomLift _ _ _ _ (toIndex n m) _ _ _ f hf)
    obtain ⟨k, hk, e⟩ := exists_toRestrict_comp_eq f h
    refine ⟨k, ⟨?_, e⟩, fun k' ⟨hk', e'⟩ => ?_⟩
    · obtain rfl : (toIndex n m).map k = g := Quiver.Hom.unop_inj hk
      exact .map k
    · refine hom_ext ?_ fun d y => ?_
      · exact (congrArg Quiver.Hom.unop
          (@IsHomLift.eq_of_isHomLift _ _ _ _ (toIndex n m) _ _ _ k' hk')).symm.trans hk.symm
      · obtain ⟨x, rfl⟩ := R.surjective_restrictCollapse α d y
        exact congrArg (fun f => f.collapse d x) (e'.trans e.symm)

end Restrict

end FactorizationHomology.ClosedCover
