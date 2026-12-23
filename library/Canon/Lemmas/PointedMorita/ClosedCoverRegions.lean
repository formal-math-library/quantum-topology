import Canon.Lemmas.PointedMorita.ClosedCovers

/-!
# The regions between the hyperplanes of a cover

A cover of the axes of `ℝⁿ` by closed intervals determines a stratification, with a hyperplane where
two neighbouring intervals touch without overlapping.  Every interval lies in a region between
hyperplanes.  So the multi-index of the stratification is a degeneracy of that of the cover.

## Main definitions

* `FactorizationHomology.ClosedCover.degeneracy`: the degeneracies, as a natural transformation.

## Main results

* `FactorizationHomology.ClosedCover.isIso_degeneracy_app`: the degeneracy of a cover without
  overlaps is an isomorphism.
-/

open CategoryTheory Opposite

noncomputable section

namespace FactorizationHomology.ClosedCover

variable {n m : ℕ}

/-- The inner points of an interval of a cover lie in one interval between hyperplanes. -/
theorem exists_region (R : ClosedCover n m) (d : Fin n) :
    ∃ σ : Fin ((R.index (Fin.castAdd m d.castSucc)).len + 1) →o
        Fin ((R.stratification.index (Fin.castAdd m d.castSucc)).len + 1),
      ∀ j (x : ℝ), (x : EReal) ∈ Set.Ioo (R.left d j) (R.right d j) →
        x ∈ R.stratification.region d (σ j) := by
  have hr {i j} : (R.stratification.cut d i : EReal) ∉ Set.Ioo (R.left d j) (R.right d j) :=
    mem_hyperplanes.1 (by rw [← Finset.mem_coe, ← range_cut]; exact ⟨i, rfl⟩) j
  have hb {j j' k k'} {x y : ℝ} (hx : (x : EReal) ∈ Set.Ioo (R.left d j) (R.right d j))
      (hy : (y : EReal) ∈ Set.Ioo (R.left d j') (R.right d j'))
      (hk : x ∈ R.stratification.region d k) (hk' : y ∈ R.stratification.region d k')
      (hlt : k < k') : j < j' := by
    obtain ⟨i, h₁, h₂⟩ := Stratification.exists_cut_between hk hk' hlt
    refine (R.monotone_left d).reflect_lt ((R.left_lt_right d j).trans_le (le_trans
      (not_lt.1 fun h => hr ⟨hx.1.trans (EReal.coe_lt_coe_iff.2 h₁), h⟩)
      (not_lt.1 fun h => hr ⟨h, (EReal.coe_lt_coe_iff.2 h₂).trans hy.2⟩)))
  choose x hx using fun j => EReal.lt_iff_exists_real_btwn.1 (R.left_lt_right d j)
  have hr' {j} {x : ℝ} (hx : (x : EReal) ∈ Set.Ioo (R.left d j) (R.right d j)) :
      x ∉ Set.range (R.stratification.cut d) := by
    rintro ⟨i, rfl⟩
    exact hr hx
  choose σ hσ using fun j => R.stratification.exists_mem_region d (hr' (hx j))
  refine ⟨⟨σ, fun j j' hj => not_lt.1 fun h => (hb (hx j') (hx j) (hσ j') (hσ j) h).not_ge hj⟩,
    fun j y hy => ?_⟩
  obtain ⟨k, hk⟩ := R.stratification.exists_mem_region d (hr' hy)
  obtain rfl : k = σ j := le_antisymm (not_lt.1 fun h => (hb (hx j) hy (hσ j) hk h).false)
    (not_lt.1 fun h => (hb hy (hx j) hk (hσ j) h).false)
  exact hk

/-- The map from the multi-index of a cover to that of its stratification.  It says in which
interval between hyperplanes the inner points of an interval of the cover lie. -/
def toRegion (R : ClosedCover n m) : R.index ⟶ R.stratification.index := fun i =>
  if hi : i.1 < n then SimplexCategory.Hom.mk (R.exists_region ⟨i.1, hi⟩).choose
  else eqToHom (R.index_stratification (not_lt.1 hi)).symm

theorem toRegion_of_le (R : ClosedCover n m) {i : Fin (n + 1 + m)} (hi : n ≤ i.1) :
    R.toRegion i = eqToHom (R.index_stratification hi).symm :=
  dif_neg (not_lt.2 hi)

theorem mem_region_toRegion (R : ClosedCover n m) {d : Fin n} {j} {x : ℝ}
    (h : (x : EReal) ∈ Set.Ioo (R.left d j) (R.right d j)) :
    x ∈ R.stratification.region d ((R.toRegion _).toOrderHom j) := by
  rw [toRegion, dif_pos (show (Fin.castAdd m d.castSucc).1 < n from d.2)]
  exact (R.exists_region d).choose_spec j x h

variable (n m) in
/-- The natural map from the multi-index of the stratification of a cover to the multi-index of the
cover.  It is a degeneracy: the intervals between hyperplanes are repeated. -/
def degeneracy : toStratification n m ⋙ Stratification.toIndex n m ⟶ toIndex n m where
  app R := R.toRegion.op
  naturality R R' f := by
    refine Quiver.Hom.unop_inj (funext fun i => ?_)
    change R'.toRegion i ≫ ((toStratification n m).map f).index i = f.index i ≫ R.toRegion i
    by_cases hi : i.1 < n
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
      obtain ⟨y, hy⟩ := EReal.lt_iff_exists_real_btwn.1 (R'.left_lt_right ⟨i.1, hi⟩ j)
      obtain ⟨x', hx'⟩ := f.surjective ⟨i.1, hi⟩ y
      obtain ⟨x, rfl⟩ := Stratification.exists_real (f.surjective ⟨i.1, hi⟩) hx'
      refine Stratification.eq_of_mem_region (((toStratification n m).map f).mem_region ⟨i.1, hi⟩ x
        y _ hx' (R'.mem_region_toRegion hy)) (R.mem_region_toRegion ⟨?_, ?_⟩)
      · exact (f.collapse _).monotone.reflect_lt (hx'.symm ▸ (f.left_le ⟨i.1, hi⟩ j).trans_lt hy.1)
      · exact (f.collapse _).monotone.reflect_lt (hx'.symm ▸ hy.2.trans_le (f.le_right ⟨i.1, hi⟩ j))
    · rw [toRegion_of_le _ (not_lt.1 hi), toRegion_of_le _ (not_lt.1 hi),
        toStratification_index f (not_lt.1 hi)]
      exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)

/-- The degeneracy of a cover whose intervals only touch is an isomorphism. -/
theorem isIso_degeneracy_app {R : ClosedCover n m}
    (h : ∀ d (j : Fin (R.index (Fin.castAdd m d.castSucc)).len),
      R.left d j.succ = R.right d j.castSucc) : IsIso ((degeneracy n m).app R) := by
  suffices IsIso R.toRegion from inferInstanceAs (IsIso R.toRegion.op)
  refine (isIso_pi_iff _).2 fun i => ?_
  by_cases hi : i.1 < n
  · let d : Fin n := ⟨i.1, hi⟩
    refine SimplexCategory.isIso_of_bijective ⟨fun j j' => ?_, fun k => ?_⟩
    · have key {j j'} (hj : j < j')
          (e : (R.toRegion i).toOrderHom j = (R.toRegion i).toOrderHom j') :
          False := by
        obtain ⟨x, hx, hx'⟩ := EReal.lt_iff_exists_real_btwn.1 (R.left_lt_right d j)
        obtain ⟨y, hy, hy'⟩ := EReal.lt_iff_exists_real_btwn.1 (R.left_lt_right d j')
        obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans_le (Fin.le_last _)).ne
        have hl : (R.left d l.succ).toReal ∈ Set.range (R.stratification.cut d) := by
          rw [range_cut]
          exact Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, h d l⟩, rfl⟩
        obtain ⟨k, hk⟩ := hl
        have h₁ := hx'.trans_eq (h d l).symm
        have h₂ := (R.monotone_left d (Fin.castSucc_lt_iff_succ_le.1 hj)).trans_lt hy
        have h₃ := EReal.coe_toReal (h₂.trans_le le_top).ne (bot_le.trans_lt h₁).ne'
        rw [← h₃, EReal.coe_lt_coe_iff] at h₁ h₂
        exact Stratification.cut_notMem_region _ d k _ (hk ▸ Stratification.mem_region_of_le
          (R.mem_region_toRegion ⟨hx, hx'⟩) (e ▸ R.mem_region_toRegion ⟨hy, hy'⟩) h₁.le h₂.le)
      exact fun e => (lt_trichotomy j j').elim (fun h => (key h e).elim) fun h =>
        h.elim id fun h => (key h e.symm).elim
    · obtain ⟨x, hx⟩ := R.stratification.nonempty_region d k
      have hx' : x ∉ R.hyperplanes d := fun h' => by
        rw [← Finset.mem_coe, ← range_cut] at h'
        obtain ⟨i, rfl⟩ := h'
        exact Stratification.cut_notMem_region _ d i k hx
      rw [mem_hyperplanes, not_forall_not] at hx'
      obtain ⟨j, hj⟩ := hx'
      exact ⟨j, Stratification.eq_of_mem_region (R.mem_region_toRegion hj) hx⟩
  · rw [toRegion_of_le _ (not_lt.1 hi)]
    infer_instance

end FactorizationHomology.ClosedCover
