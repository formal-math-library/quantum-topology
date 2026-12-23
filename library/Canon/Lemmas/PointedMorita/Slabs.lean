import Canon.Lemmas.HigherCat.FlagPart
import Canon.Lemmas.PointedMorita.CoverCollapse
import Canon.Lemmas.PointedMorita.Flats
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Slabs between hyperplanes, and more hyperplanes

Let `ℝⁿ` be cut by hyperplanes perpendicular to the axes.  Every slab between hyperplanes
perpendicular to an axis contains a smaller slab, which a collapse map expands to the whole of `ℝⁿ`;
afterwards there are no hyperplanes perpendicular to this axis.  Other collapse maps do not move the
points of space and only add hyperplanes.

## Main definitions

* `FactorizationHomology.Stratification.expand`: the first kind of collapse map.
* `FactorizationHomology.Stratification.remove`, `FactorizationHomology.Stratification.ofRemove`:
  fewer hyperplanes, and the second kind of collapse map.
* `FactorizationHomology.flagRefinement`: if there is no hyperplane perpendicular to the axis `d`,
  the maps that add the hyperplanes perpendicular to the axes after `d`.

## Main results

* `FactorizationHomology.exists_flagRefinement`
-/

universe u

open CategoryTheory HigherCat Opposite TopologicalSpace Simplicial Set

noncomputable section

namespace FactorizationHomology

/-- A map of the simplex category with the values of the identity is an isomorphism. -/
theorem isIso_of_val_eq {a b : SimplexCategory} (h : a = b) (θ : a ⟶ b)
    (hθ : ∀ l, (θ.toOrderHom l).1 = l.1) : IsIso θ := by
  subst h
  obtain rfl : θ = 𝟙 a := by
    ext l
    exact hθ l
  infer_instance

namespace Stratification

variable {n m : ℕ} (X : Stratification n m) (D : Set (Fin n))

/-- The entry of a multi-index that counts the hyperplanes perpendicular to the axis `d`. -/
abbrev place (m : ℕ) (d : Fin n) : Fin (n + 1 + m) :=
  Fin.castAdd m d.castSucc

theorem place_injective : Function.Injective (place (n := n) m) := fun d e h => Fin.ext (by
  simpa using congrArg Fin.val h)

open Classical in
/-- The multi-index of a stratification without the hyperplanes perpendicular to some axes. -/
def removeIndex (i : Fin (n + 1 + m)) : SimplexCategory :=
  if i ∈ place m '' D then ⦋0⦌ else X.index i

variable {D} in
theorem removeIndex_of_notMem {i : Fin (n + 1 + m)} (hi : i ∉ place m '' D) :
    X.removeIndex D i = X.index i :=
  if_neg hi

variable {D} in
theorem removeIndex_place {d : Fin n} (hd : d ∈ D) : X.removeIndex D (place m d) = ⦋0⦌ :=
  if_pos ⟨d, hd, rfl⟩

theorem len_removeIndex_le (i : Fin (n + 1 + m)) : (X.removeIndex D i).len ≤ (X.index i).len := by
  rw [removeIndex]
  split_ifs
  exacts [Nat.zero_le _, le_rfl]

/-- The stratification without the hyperplanes perpendicular to the axes in `D`. -/
def remove : Stratification n m where
  index := X.removeIndex D
  cut d := X.cut d ∘ Fin.castLE (X.len_removeIndex_le D _)
  strictMono_cut d := (X.strictMono_cut d).comp (Fin.strictMono_castLE _)

/-- The collapse map that adds the removed hyperplanes and does not move the points of space. -/
def ofRemove : X.remove D ⟶ X where
  index i := SimplexCategory.mkHom ⟨fun j => ⟨min j.1 (X.removeIndex D i).len,
    Nat.lt_succ_of_le (min_le_right _ _)⟩, fun j j' h => min_le_min_right (X.removeIndex D i).len h⟩
  collapse _ := OrderHom.id
  surjective _ := Function.surjective_id
  mem_region d x y j h hy i := by
    obtain rfl : x = y := EReal.coe_injective h
    have h' : (i.1 < j.1 → _) ∧ (j.1 ≤ i.1 → _) := hy (i.castLE (X.len_removeIndex_le D _))
    exact ⟨fun h => h'.1 (lt_min_iff.1 h).1,
      fun h => h'.2 ((min_le_iff.1 h).resolve_right i.2.not_ge)⟩

variable {D} in
theorem isIso_index_ofRemove {i : Fin (n + 1 + m)} (hi : i ∉ place m '' D) :
    IsIso ((X.ofRemove D).index i) :=
  have h := X.removeIndex_of_notMem hi
  isIso_of_val_eq h.symm _ fun l => min_eq_left (Nat.lt_succ_iff.1 (h ▸ l.2))

variable {X}

/-- A collapse map that stretches a slab in the region `j` between the hyperplanes perpendicular to
the axis `d` to the whole of space. -/
def expand (d : Fin n) (j : Fin ((X.index (place m d)).len + 1)) (ρ : EReal →o EReal)
    (hρ : Function.Surjective ρ) (h : ∀ x y : ℝ, ρ x = y → x ∈ X.region d j) :
    X ⟶ X.remove {d} where
  index i := SimplexCategory.mkHom ⟨fun l => ⟨if i = place m d then j.1 else l.1, by
      split_ifs with hi
      · exact hi ▸ j.2
      · exact l.2.trans_le (Nat.succ_le_succ (X.len_removeIndex_le _ i))⟩, fun l l' hl => by
        rw [Fin.mk_le_mk]
        split_ifs
        exacts [le_rfl, hl]⟩
  collapse := Function.update (fun _ => OrderHom.id) d ρ
  surjective e := by
    rcases eq_or_ne e d with rfl | he
    · rwa [Function.update_self]
    · rw [Function.update_of_ne he]
      exact Function.surjective_id
  mem_region e x y l hxy hy := by
    rcases eq_or_ne e d with rfl | he
    · rw [Function.update_self] at hxy
      convert h x y hxy
      exact Fin.ext (if_pos rfl)
    · rw [Function.update_of_ne he] at hxy
      obtain rfl : x = y := EReal.coe_injective hxy
      have hne : place m e ≠ place m d := place_injective.ne he
      intro i
      have := hy ⟨i.1, i.2.trans_eq (congrArg SimplexCategory.len
        (X.removeIndex_of_notMem (D := {d}) (by simpa using hne))).symm⟩
      change (i.1 < ite _ _ _ → _) ∧ (ite _ _ _ ≤ i.1 → _)
      rw [if_neg hne]
      exact this

theorem isIso_index_expand {d : Fin n} {j : Fin ((X.index (place m d)).len + 1)}
    {ρ : EReal →o EReal} {hρ : Function.Surjective ρ}
    {h : ∀ x y : ℝ, ρ x = y → x ∈ X.region d j} {i : Fin (n + 1 + m)} (hi : i ≠ place m d) :
    IsIso ((expand d j ρ hρ h).index i) :=
  isIso_of_val_eq (X.removeIndex_of_notMem (by simpa using hi)) _ fun _ => if_neg hi

/-- There is a monotone surjection of the extended line to itself that only stretches a given
interval. -/
theorem exists_stretch {a b : ℝ} (h : a < b) : ∃ ρ : EReal →o EReal, Function.Surjective ρ ∧
    (∀ x y : ℝ, ρ x = y → x ∈ Ioo a b) ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ρ x < ρ y := by
  have hS : PointedMorita.IsDisjointSystem
      fun _ : Fin (0 + 1) => (OrderDual.toDual (a : EReal), (b : EReal)) :=
    ⟨fun _ => EReal.coe_lt_coe_iff.2 h, fun i j hij =>
      absurd hij (Subsingleton.elim (α := Fin 1) i j).not_lt⟩
  refine ⟨_, PointedMorita.surjective_collapse hS, fun x y hxy => ?_, fun x hx y hy hxy => ?_⟩
  · have := (PointedMorita.mem_Ioo_iff_cut hS hxy 0).2 fun i => i.elim0
    exact ⟨EReal.coe_lt_coe_iff.1 this.1, EReal.coe_lt_coe_iff.1 this.2⟩
  · exact PointedMorita.collapse_lt hS (EReal.coe_lt_coe_iff.2 hxy) (j := 0)
      (EReal.coe_le_coe_iff.2 hx.1) (EReal.coe_le_coe_iff.2 hy.2)

variable (X) in
/-- Between the hyperplanes perpendicular to an axis there is a slab in every region. -/
theorem exists_Ioo_subset_region (d : Fin n) (j) : ∃ a b, a < b ∧ Ioo a b ⊆ X.region d j := by
  classical
  let lo := (Finset.univ.filter fun i => i.castSucc < j).image (X.cut d)
  let hi := (Finset.univ.filter fun i => j ≤ i.castSucc).image (X.cut d)
  have h : ∀ x ∈ lo, ∀ y ∈ hi, x < y := by
    simp only [lo, hi, Finset.mem_image, Finset.mem_filter_univ]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩
    exact X.strictMono_cut d (Fin.castSucc_lt_castSucc_iff.1 (hi.trans_le hi'))
  obtain ⟨a, ha, ha'⟩ := Order.exists_between_finsets lo hi h
  obtain ⟨b, hb, hb'⟩ := Order.exists_between_finsets (insert a lo) hi
    (Finset.forall_mem_insert .. |>.2 ⟨ha', h⟩)
  refine ⟨a, b, hb a (Finset.mem_insert_self _ _), fun x hx i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (ha _ (Finset.mem_image_of_mem _ (Finset.mem_filter_univ _ |>.2 h))).trans hx.1
  · exact hx.2.trans (hb' _ (Finset.mem_image_of_mem _ (Finset.mem_filter_univ _ |>.2 h)))

/-- A slab that contains no hyperplane lies in a region. -/
theorem exists_region_of_forall_notMem {d : Fin n} {a b : ℝ} (h : a < b)
    (h' : ∀ i, X.cut d i ∉ Ioo a b) : ∃ j, Ioo a b ⊆ X.region d j := by
  obtain ⟨t, ht⟩ := exists_between h
  obtain ⟨j, hj⟩ := X.exists_mem_region d (t := t) (by rintro ⟨i, rfl⟩; exact h' i ht)
  refine ⟨j, fun x hx i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra! h
    exact h' i ⟨hx.1.trans_le h, ((hj i).1 hi).trans ht.2⟩
  · by_contra! h
    exact h' i ⟨ht.1.trans ((hj i).2 hi), h.trans_lt hx.2⟩

/-- The preimage of a box under a collapse map is a box. -/
theorem comap_openSet {Y : Stratification n m} (f : X ⟶ Y) {c c' : RnBox n}
    (h : ∀ d (x : ℝ), x ∈ Ioo (c.lo d) (c.hi d) ↔
      f.collapse d x ∈ Ioo (c'.lo d : EReal) (c'.hi d)) :
    comap f c'.openSet.{u} = c.openSet := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine RnBox.mem_set.2 fun d => (h d _).2 ?_
    rw [hxy d]
    exact ⟨EReal.coe_lt_coe_iff.2 (RnBox.mem_set.1 hy d).1,
      EReal.coe_lt_coe_iff.2 (RnBox.mem_set.1 hy d).2⟩
  · intro hx
    have h' := fun d => (h d _).1 (RnBox.mem_set.1 hx d)
    have e := fun d => EReal.coe_toReal ((h' d).2.trans (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans (h' d).1).ne'
    refine ⟨⟨fun d => (f.collapse d (x.down d)).toReal⟩, RnBox.mem_set.2 fun d => ?_,
      fun d => (e d).symm⟩
    rw [← EReal.coe_lt_coe_iff, ← EReal.coe_lt_coe_iff, e]
    exact h' d

/-- Boxes in the slab that is stretched are the preimages of boxes. -/
theorem exists_comap_expand {d : Fin n} {j : Fin ((X.index (place m d)).len + 1)}
    {ρ : EReal →o EReal} {hρ : Function.Surjective ρ}
    {h : ∀ x y : ℝ, ρ x = y → x ∈ X.region d j} {lo hi : ℝ}
    (hρ' : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x < y → ρ x < ρ y) {a b : RnBox n} (hab : a ≤ b)
    (hlo : lo < b.lo d) (hhi : b.hi d < hi) : ∃ a' b' : RnBox n, a' ≤ b' ∧
      comap (expand d j ρ hρ h) a'.openSet.{u} = a.openSet ∧
      comap (expand d j ρ hρ h) b'.openSet.{u} = b.openSet ∧ ∀ e ≠ d,
        (a'.lo e = a.lo e ∧ a'.hi e = a.hi e) ∧ b'.lo e = b.lo e ∧ b'.hi e = b.hi e := by
  have hlt := b.lo_lt_hi d
  have hr : ∀ x ∈ Ioo lo hi, ∃ y : ℝ, ρ x = y := fun x hx =>
    ⟨(ρ x).toReal, (EReal.coe_toReal ((hρ' x ⟨hx.1.le, hx.2.le⟩ hi ⟨(hx.1.trans hx.2).le, le_rfl⟩
      hx.2).trans_le le_top).ne (bot_le.trans_lt (hρ' lo ⟨le_rfl, (hx.1.trans hx.2).le⟩ x
        ⟨hx.1.le, hx.2.le⟩ hx.1)).ne').symm⟩
  choose! r hr using hr
  have hr' {x y} (hx : x ∈ Ioo lo hi) (hy : y ∈ Ioo lo hi) (h : x < y) : r x < r y := by
    rw [← EReal.coe_lt_coe_iff, ← hr x hx, ← hr y hy]
    exact hρ' x ⟨hx.1.le, hx.2.le⟩ y ⟨hy.1.le, hy.2.le⟩ h
  have key (c : RnBox n) (hc : lo < c.lo d) (hc' : c.hi d < hi) :
      comap (expand d j ρ hρ h) (c.withSide d (hr' ⟨hc, (c.lo_lt_hi d).trans hc'⟩
        ⟨hc.trans (c.lo_lt_hi d), hc'⟩ (c.lo_lt_hi d))).openSet.{u} = c.openSet := by
    refine comap_openSet _ fun e x => ?_
    rcases eq_or_ne e d with rfl | he
    · have h₁ : c.lo e ∈ Ioo lo hi := ⟨hc, (c.lo_lt_hi e).trans hc'⟩
      have h₂ : c.hi e ∈ Ioo lo hi := ⟨hc.trans (c.lo_lt_hi e), hc'⟩
      simp only [expand, RnBox.withSide, RnBox.lo_ofEnds, RnBox.hi_ofEnds, Function.update_self]
      rw [← hr _ h₁, ← hr _ h₂]
      refine ⟨fun hx => ?_, fun hx => ⟨?_, ?_⟩⟩
      · have h₃ : x ∈ Icc lo hi := ⟨(h₁.1.trans hx.1).le, (hx.2.trans h₂.2).le⟩
        exact ⟨hρ' _ ⟨h₁.1.le, h₁.2.le⟩ x h₃ hx.1, hρ' x h₃ _ ⟨h₂.1.le, h₂.2.le⟩ hx.2⟩
      · exact EReal.coe_lt_coe_iff.1 (ρ.monotone.reflect_lt hx.1)
      · exact EReal.coe_lt_coe_iff.1 (ρ.monotone.reflect_lt hx.2)
    · simp [expand, RnBox.withSide, he]
  have ha : lo < a.lo d := hlo.trans_le (hab d).1
  have ha' : a.hi d < hi := (hab d).2.trans_lt hhi
  refine ⟨_, _, fun e => ?_, key a ha ha', key b hlo hhi, fun e he => by simp [RnBox.withSide, he]⟩
  rcases eq_or_ne e d with rfl | he
  · have hr'' {x y} (hx : x ∈ Ioo lo hi) (hy : y ∈ Ioo lo hi) (h : x ≤ y) : r x ≤ r y := by
      rw [← EReal.coe_le_coe_iff, ← hr x hx, ← hr y hy]
      exact ρ.monotone (EReal.coe_le_coe_iff.2 h)
    simp only [RnBox.withSide, RnBox.lo_ofEnds, RnBox.hi_ofEnds, Function.update_self]
    exact ⟨hr'' ⟨hlo, hlt.trans hhi⟩ ⟨ha, (a.lo_lt_hi e).trans ha'⟩ (hab e).1,
      hr'' ⟨ha.trans (a.lo_lt_hi e), ha'⟩ ⟨hlo.trans hlt, hhi⟩ (hab e).2⟩
  · simpa [RnBox.withSide, he] using hab e

end Stratification

open Stratification

variable {n m : ℕ}

/-- The maps that add hyperplanes to a stratification in the directions from some `d` on, if
afterwards there are still none in the direction `d`. -/
inductive flagRefinement (n m : ℕ) : MorphismProperty (SegalGamma × Stratification n m) where
  | mk (r : SegalGamma) (Y : Stratification n m) (d : Fin n) (h₀ : Y.index (place m d) = ⦋0⦌) :
      flagRefinement n m ((𝟙 r, Y.ofRemove (Ici d)) : (r, Y.remove (Ici d)) ⟶ (r, Y))

theorem flagDegeneracy_of_flagRefinement {x y : SegalGamma × Stratification n m} {g : x ⟶ y}
    (hg : flagRefinement n m g) : IsIso g.1 ∧ flagDegeneracy n ((toIndex n m).map g.2) := by
  obtain ⟨r, Y, d, h₀⟩ := hg
  refine ⟨inferInstanceAs (IsIso (𝟙 r)), place m d, d.2, h₀, fun i hi =>
    Y.isIso_index_ofRemove ?_⟩
  rintro ⟨e, he, rfl⟩
  exact hi.elim (fun h => he.not_gt h) fun h => e.2.not_ge h

/-- Every pair of maps of multi-indices, the first out of the multi-index of a stratification and
the second one that only changes entries between some `d < n` and `n`, comes from a slab
perpendicular to the axis `d` and from hyperplanes that are added to it. -/
theorem exists_flagRefinement (r : SegalGamma) {X : Stratification n m}
    {J L : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ} (f : (toIndex n m).obj X ⟶ J) (g : L ⟶ J)
    (hg : flagDegeneracy n g) : ∃ (Y Z : Stratification n m) (f' : X ⟶ Y) (g' : Z ⟶ Y)
      (a : (toIndex n m).obj Y ⟶ J) (b : (toIndex n m).obj Z ⟶ L),
      flagRefinement n m ((𝟙 r, g') : (r, Z) ⟶ (r, Y)) ∧
        (toIndex n m).map f' ≫ a = f ∧ (toIndex n m).map g' ≫ a = b ≫ g := by
  obtain ⟨d, hd, h₀, h₁⟩ := hg
  obtain ⟨d, rfl⟩ : ∃ d' : Fin n, place m d' = d := ⟨⟨d, hd⟩, rfl⟩
  obtain ⟨t, t', ht, hj⟩ := X.exists_Ioo_subset_region d ((f.unop _).toOrderHom 0)
  obtain ⟨ρ, hρ, hρ', -⟩ := exists_stretch ht
  let f' : X ⟶ X.remove {d} :=
    expand d ((f.unop _).toOrderHom 0) ρ hρ fun x y h => hj (hρ' x y h)
  have ha (i) : ∃ a : J.unop i ⟶ X.removeIndex {d} i, a ≫ f'.index i = f.unop i := by
    rcases eq_or_ne i (place m d) with rfl | hi
    · refine ⟨SimplexCategory.const _ _ 0, ?_⟩
      have (l : Fin ((J.unop (place m d)).len + 1)) : l = 0 :=
        Fin.ext (Nat.lt_one_iff.1 (l.2.trans_eq (congrArg (·.len + 1) h₀)))
      ext l
      rw [this l]
      exact if_pos rfl
    · obtain ⟨e, -, he⟩ := (isIso_index_expand hi : IsIso (f'.index i))
      exact ⟨f.unop i ≫ e, (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans
        (Category.comp_id _))⟩
  choose a ha using ha
  have hb (i) : ∃ b : L.unop i ⟶ (X.remove {d}).removeIndex (Ici d) i,
      g.unop i ≫ b = a i ≫ ((X.remove {d}).ofRemove (Ici d)).index i := by
    by_cases hi : i ∈ place m '' Ici d
    · have h : (X.remove {d}).removeIndex (Ici d) i = ⦋0⦌ := if_pos hi
      have (T : SimplexCategory) : Unique (T ⟶ (X.remove {d}).removeIndex (Ici d) i) :=
        h ▸ inferInstance
      exact ⟨default, Subsingleton.elim _ _⟩
    · have := h₁ i (by
        by_contra! h
        exact hi ⟨⟨i, h.2⟩, h.1, rfl⟩)
      exact ⟨_, IsIso.hom_inv_id_assoc _ _⟩
  choose b hb using hb
  exact ⟨_, _, f', (X.remove {d}).ofRemove (Ici d), Quiver.Hom.op a, Quiver.Hom.op b,
    .mk r _ d (X.removeIndex_place rfl), Quiver.Hom.unop_inj (funext ha),
      Quiver.Hom.unop_inj (funext fun i => (hb i).symm)⟩

end FactorizationHomology
