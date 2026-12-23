/-
The cells into which curves through both ends cut a prism.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CellMap
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CoreChildren
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PrismPieces

/-!
# The children of a prism

A curve through both ends of a prism crosses each end once and no vertical, so it crosses four
edges. Cutting along `k` such curves adds at most `24 k` to the weight, there are more than `k`
cells, as each curve has beyond it a cell of its own away from a given tail, and each of them
weighs at least 24. So the weights above 24 do not grow, and the cells that are not between
parallel discs are at most twice the weight of the prism: such a cell weighs more than 24 unless
it holds one of the old tails.

## Main definitions

* `PatternedComplex.Pattern.childCells`: the cells into which one cell is cut.

## Main results

* `Pattern.IsNormal.sum_weight_sub_le`, `Pattern.IsNormal.le_weight_child`.
* `Pattern.IsNormal.card_unparallel_children_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

/-- A crossed rim on a sphere is crossed at two darts. -/
theorem IsCrossingPotential.two_le_card {X : Finset (Fin C.size)} {s : Fin C.size → ZMod 2}
    (hs : IsCrossingPotential X s) {d : Fin C.size} (hd : C.Crosses X d) :
    2 ≤ ({x ∈ X | C.SameRegion d x} : Finset (Fin C.size)).card := by
  obtain ⟨x, hx, hdx⟩ := hd
  by_contra hlt
  have hone : ∀ y ∈ X, C.SameRegion x y → y = x := fun y hy hxy =>
    Finset.card_le_one.1 (Nat.lt_succ_iff.1 (Nat.lt_of_not_le hlt)) y
      (Finset.mem_filter.2 ⟨hy, hdx.trans hxy⟩) x
      (Finset.mem_filter.2 ⟨hx, hdx⟩)
  have hnext : ∀ y, s (C.next y) = s y + if y ∈ X then 1 else 0 := fun y => by
    rw [next_apply, hs.1, hs.2]
  have hn : C.SameRegion (C.next x) x := (sameRegion_iterate_next 1 x).symm
  have hex := SameRegion.exists_iterate hn
  -- from after the dart round to it the potential stays
  have hstay : ∀ m, (∀ j < m, C.next^[j] (C.next x) ≠ x) →
      s (C.next^[m] (C.next x)) = s (C.next x) := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      rw [iterate_succ_apply', hnext, ih fun j hj => hm j (by omega), if_neg fun hmem => ?_,
        add_zero]
      exact hm m (Nat.lt_succ_self m) (hone _ hmem
        ((sameRegion_iterate_next 1 x).trans (sameRegion_iterate_next m _)))
  have := hstay (Nat.find hex) fun j hj => Nat.find_min hex hj
  rw [Nat.find_spec hex, hnext, if_pos hx] at this
  exact one_ne_zero (add_left_cancel (this.symm.trans (add_zero _).symm))

/-- Of the edges crossed within a cell half the darts are on a side. -/
theorem IsCurveSide.two_mul_card_legs {X T : Finset (Fin C.size)} (hX : ∀ x ∈ X, C.flip x ∈ X)
    {K : Finset (Fin C.size)} (hT : C.IsCurveSide X T) (hN : C.IsCurveSide X (K \ T))
    (hsub : T ⊆ K) (hK : ∀ x ∈ K, C.flip x ∈ K) :
    2 * (legDarts X T).card = {x ∈ X | x ∈ K}.card := by
  have e : ({x ∈ X | x ∈ K} : Finset (Fin C.size)) =
      legDarts X T ∪ (legDarts X T).image C.flip := by
    ext x
    simp only [legDarts, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxK⟩
      by_cases hxT : x ∈ T
      · exact Or.inl ⟨hxT, hx⟩
      · refine Or.inr ⟨C.flip x, ⟨?_, hX x hx⟩, C.flip_flip x⟩
        by_contra hf
        exact (hN.flip_mem_iff x (Finset.mem_sdiff.2 ⟨hxK, hxT⟩)).1
          (Finset.mem_sdiff.2 ⟨hK x hxK, hf⟩) hx
    · rintro (⟨hxT, hx⟩ | ⟨y, ⟨hyT, hy⟩, rfl⟩)
      · exact ⟨hx, hsub hxT⟩
      · exact ⟨hX y hy, hK y (hsub hyT)⟩
  rw [e, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ C.flip.injective, two_mul]
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
  obtain ⟨hyT, hy⟩ := Finset.mem_filter.1 hy
  exact (hT.flip_mem_iff y hyT).1 (Finset.mem_filter.1 hx).1 hy

/-- **A curve through both ends of a prism crosses four edges.** -/
theorem IsPrism.card_crossed_eq {d : Fin C.size} {V : Finset (Fin C.size)} (h : IsPrism d V)
    (hC : C.IsSpherical) {X : Finset (Fin C.size)} (hX : C.IsNormalCrossing X)
    {s : Fin C.size → ZMod 2} (hs : IsCrossingPotential X s)
    (hcr : ∀ e, C.rot e ∈ V → C.Crosses X e) :
    {x ∈ X | x ∈ cellDarts d}.card = 8 := by
  obtain ⟨a, b, hac, hbc, hka, hkb, hab, hends, -, -⟩ := h.exists_ends hC
  let E : Finset (Fin C.size) := {x ∈ X | C.rot x ∈ V}
  have hE : E = {x ∈ X | C.SameRegion a x} ∪ {x ∈ X | C.SameRegion b x} := by
    ext x
    simp only [E, Finset.mem_filter, Finset.mem_union, hends]
    tauto
  have htwo : ∀ c, C.kind c = .lake → C.rot c ∈ V → {x ∈ X | C.SameRegion c x}.card = 2 := by
    intro c hk hc
    refine le_antisymm ?_ (hs.two_le_card (hcr c hc))
    by_contra hgt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 (Nat.lt_of_not_le hgt)
    simp only [Finset.mem_filter] at hx hy hz
    rcases hX.lake_once x hx.1 y hy.1 z hz.1 ((C.kind_eq_of_sameRegion hx.2).trans hk)
      (hx.2.symm.trans hy.2) (hx.2.symm.trans hz.2) with e | e | e
    exacts [hxy e, hxz e, hyz e]
  have hcard : E.card = 4 := by
    rw [hE, Finset.card_union_of_disjoint,
      htwo a hka ((hends a).2 (Or.inl (Perm.SameCycle.refl _ _))),
      htwo b hkb ((hends b).2 (Or.inr (Perm.SameCycle.refl _ _)))]
    exact Finset.disjoint_left.2 fun x hx hx' =>
      hab ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm)
  have e : ({x ∈ X | x ∈ cellDarts d} : Finset (Fin C.size)) = E ∪ E.image C.flip := by
    ext x
    simp only [E, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxd⟩
      rcases h.cases_of_mem hxd with hv | hv | hv
      · exact Or.inl ⟨hx, hv⟩
      · exact absurd hx (h.notMem_of_crosses hX hs hcr hv)
      · exact Or.inr ⟨C.flip x, ⟨hX.flip_mem x hx, hv⟩, C.flip_flip x⟩
    · rintro (⟨hx, hv⟩ | ⟨y, ⟨hy, hv⟩, rfl⟩)
      · exact ⟨hx, h.mem_cellDarts_of_rot_mem hv⟩
      · exact ⟨hX.flip_mem y hy, flip_mem_cellDarts (h.mem_cellDarts_of_rot_mem hv)⟩
  rw [e, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ C.flip.injective, hcard]
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
  exact h.rot_flip_notMem (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hx).2

namespace Pattern

variable (P : C.Pattern)

/-- The cells of the cut complex that come from the cell of a dart, by their darts. -/
noncomputable def childCells (d : Fin C.size) : Finset (Finset (Fin (C.cut P).size)) :=
  ({e | C.cellSetoid d (P.origin ((cutEquiv P).symm e))} : Finset _).image cellDarts

variable {P} {d : Fin C.size}

/-- The cell of a dart from a cell is one of its children. -/
theorem cellDarts_mem_childCells {u : P.CutDart} (hu : C.cellSetoid d (P.origin u)) :
    cellDarts (cutEquiv P u) ∈ P.childCells d :=
  Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hu⟩, rfl⟩

/-- A child is the cell of a dart from the cell. -/
theorem exists_eq_cellDarts {c : Finset (Fin (C.cut P).size)} (hc : c ∈ P.childCells d) :
    ∃ u, C.cellSetoid d (P.origin u) ∧ c = cellDarts (cutEquiv P u) := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hc
  exact ⟨_, (Finset.mem_filter.1 he).2, by rw [Equiv.apply_symm_apply]⟩

/-- The darts with a property that come from one cell are those of its children. -/
theorem sum_card_childCells (p : Fin (C.cut P).size → Prop) [DecidablePred p] :
    ∑ c ∈ P.childCells d, {e ∈ c | p e}.card =
      ({e | C.cellSetoid d (P.origin ((cutEquiv P).symm e)) ∧ p e} : Finset _).card := by
  rw [← Finset.filter_filter,
    Finset.card_eq_sum_card_fiberwise (t := P.childCells d) (f := cellDarts) fun e he =>
      Finset.mem_image_of_mem _ (Finset.mem_filter.1 he).1]
  refine Finset.sum_congr rfl fun c hc => congrArg Finset.card (Finset.ext fun e => ?_)
  obtain ⟨u, hu, rfl⟩ := exists_eq_cellDarts hc
  obtain ⟨v, rfl⟩ := (cutEquiv P).surjective e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  refine ⟨fun ⟨hv, hp⟩ => ⟨⟨?_, hp⟩,
    (cellDarts_eq_of_cellSetoid (PatternedComplex.mem_cellDarts.1 hv)).symm⟩,
    fun ⟨⟨_, hp⟩, hv⟩ => ⟨hv ▸ PatternedComplex.mem_cellDarts.2 (Setoid.refl' _ _), hp⟩⟩
  exact Setoid.trans' _ hu
    (SameCutCell.cellSetoid_origin (PatternedComplex.mem_cellDarts.1 hv))

/-- The darts of the cut complex with a property that come from one cell, by their names. -/
theorem card_origin_filter (p : Fin (C.cut P).size → Prop) [DecidablePred p] :
    ({e | C.cellSetoid d (P.origin ((cutEquiv P).symm e)) ∧ p e} : Finset _).card =
      ({x | x.1 ∈ cellDarts d ∧ p (cutEquiv P (.seg x))} : Finset (Place P.count)).card +
        (({q | q.1 ∈ cellDarts d ∧ p (cutEquiv P (.along q))} : Finset (Point P.count)).card +
          ({q | q.1 ∈ cellDarts d ∧ p (cutEquiv P (.beside q))} :
            Finset (Point P.count)).card) := by
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp (P.cutDartEquiv.symm.trans (cutEquiv P)), Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_) <;>
    refine Finset.sum_congr rfl fun q _ => if_congr (and_congr_left' ?_) rfl rfl <;>
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, PatternedComplex.mem_cellDarts] <;> rfl

namespace IsNormal

variable (hP : P.IsNormal) (hC : C.IsSpherical)
include hP hC

/-- Each curve at a cell has a side away from a given tail, in a cell of its own. -/
theorem exists_far_mem {d₀ : Fin C.size} {q : Point P.count} (h : C.cellSetoid q.1 d₀) :
    ∃ r, P.SameCurve q r ∧ d₀ ∈ P.farSide (.beside r) r := by
  by_cases hd : d₀ ∈ P.farSide (.beside q) q
  · exact ⟨q, SameCurve.refl q, hd⟩
  refine ⟨P.flipPoint q, P.sameCurve_flipPoint q, ?_⟩
  have hs := P.sameCurve_flipPoint q
  have hcell : C.cellSetoid (P.origin (.beside q)) (P.origin (.beside (P.flipPoint q))) := by
    simp only [origin, fst_flipPoint]
    exact circleSetoid_right C.rot C.flip q.1
  rw [← hs.farSide_eq, farSide_eq_sdiff hcell (q := q) ?_]
  · exact Finset.mem_sdiff.2 ⟨PatternedComplex.mem_cellDarts.2 h, hd⟩
  · rw [hP.label_beside_self, hs.label_eq, hP.label_beside_self, ← hs.curveDarts_eq, fst_flipPoint,
      (hP.isCrossingPotential hC q).2, if_pos (fst_mem_curveDarts (SameCurve.refl q))]
    exact fun e => one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

/-- **There are more children than curves.** -/
theorem card_curves_succ_le :
    (({q : Point P.count | q.1 ∈ cellDarts d} : Finset _).image
      (Quotient.mk (circleSetoid P.arc P.flipPoint))).card + 1 ≤ (P.childCells d).card := by
  let Q : Finset (Point P.count) := {q | q.1 ∈ cellDarts d}
  have hQ : ∀ k ∈ Q.image (Quotient.mk (circleSetoid P.arc P.flipPoint)),
      ∃ r, Quotient.mk _ r = k ∧ C.cellSetoid d r.1 ∧ d ∈ P.farSide (.beside r) r := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
    have hqd := PatternedComplex.mem_cellDarts.1 (Finset.mem_filter.1 hq).2
    obtain ⟨r, hr, hdr⟩ := hP.exists_far_mem hC (Setoid.symm' _ hqd)
    exact ⟨r, Quotient.sound (Setoid.symm' _ hr), Setoid.trans' _ hqd hr.cellSetoid, hdr⟩
  choose r hrk hrd hrf using hQ
  let base := cellDarts (cutEquiv P (.seg ⟨d, 0⟩))
  have hbase : base ∈ P.childCells d := cellDarts_mem_childCells (Setoid.refl' _ _)
  have hnot : ∀ k hk, cellDarts (cutEquiv P (.beside (r k hk))) ≠ base := fun k hk e =>
    hP.notMem_farSide_of_seg_zero hC (PatternedComplex.mem_cellDarts.1 (e ▸
      PatternedComplex.mem_cellDarts.2 (Setoid.refl' _ _) :
        cutEquiv P (.seg ⟨d, 0⟩) ∈ cellDarts (cutEquiv P (.beside (r k hk))))) _ (hrf k hk)
  rw [← Finset.card_erase_add_one hbase]
  refine Nat.add_le_add_right (Finset.card_le_card_of_injOn
    (fun k => if hk : k ∈ Q.image (Quotient.mk _) then cellDarts (cutEquiv P (.beside (r k hk)))
      else base) (fun k hk => ?_) fun k hk k' hk' e => ?_) 1
  · have hkQ : k ∈ Q.image (Quotient.mk _) := hk
    simp only [dif_pos hkQ]
    exact Finset.mem_erase.2 ⟨hnot k hkQ, cellDarts_mem_childCells (hrd k hkQ)⟩
  · replace hk : k ∈ Q.image (Quotient.mk _) := hk
    replace hk' : k' ∈ Q.image (Quotient.mk _) := hk'
    simp only [dif_pos hk, dif_pos hk'] at e
    have hb : P.Bounds (.beside (r k hk)) (r k' hk') := PatternedComplex.mem_cellDarts.1
      (e ▸ PatternedComplex.mem_cellDarts.2 (Setoid.refl' _ _))
    by_contra hne
    refine Finset.disjoint_left.1 (hP.disjoint_farSide hC (SameCutCell.refl _) hb fun h =>
      hne ((hrk k hk).symm.trans ((Quotient.sound h).trans (hrk k' hk')))) (hrf k hk) ?_
    refine (farSide_eq_of_label_eq (SameCutCell.cellSetoid_origin hb)
      (hP.label_eq_of_sameCutCell hC _ hb).symm) ▸ hrf k' hk'

variable (hV : C.IsVertexCapped) (hB : C.IsBridgeless) {V : Finset (Fin C.size)}
  (hd : IsPrism d V)
  (hcr : ∀ q : Point P.count, q.1 ∈ cellDarts d → ∀ e, C.rot e ∈ V →
    C.Crosses (P.curveDarts q) e)
include hd hcr

/-- The crossed edges of a prism are no bridges. -/
theorem not_isBridge_of_point {q : Point P.count} (hq : q.1 ∈ cellDarts d) : ¬ C.IsBridge q.1 := by
  rcases hd.cases_of_mem hq with hv | hv | hv
  · exact fun hb => by simp [IsBridge, hd.kind_end_dart hv] at hb
  · exact absurd (fst_mem_curveDarts (SameCurve.refl q)) (hd.notMem_of_crosses
      (hP.isNormalCrossing q) (hP.isCrossingPotential hC q) (hcr q hq) hv)
  · exact fun hb => by simp [IsBridge, hd.kind_end_dart hv] at hb

/-- A prism has at most eight points on each curve through its ends. -/
theorem card_points_le :
    ({q : Point P.count | q.1 ∈ cellDarts d} : Finset _).card ≤
      8 * (({q : Point P.count | q.1 ∈ cellDarts d} : Finset _).image
        (Quotient.mk (circleSetoid P.arc P.flipPoint))).card := by
  refine Finset.card_le_mul_card_image _ 8 fun k hk => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
  have hq' := (Finset.mem_filter.1 hq).2
  rw [← hd.card_crossed_eq hC (hP.isNormalCrossing q) (hP.isCrossingPotential hC q) (hcr q hq')]
  refine Finset.card_le_card_of_injOn (fun r => r.1) (fun r hr => ?_) fun r hr r' hr' e => ?_
  · obtain ⟨hr, hrk⟩ := Finset.mem_filter.1 hr
    exact Finset.mem_filter.2 ⟨fst_mem_curveDarts (SameCurve.symm (Quotient.exact hrk)),
      (Finset.mem_filter.1 hr).2⟩
  · exact hP.eq_of_sameCurve (SameCurve.trans (Quotient.exact (Finset.mem_filter.1 hr).2)
      (SameCurve.symm (Quotient.exact (Finset.mem_filter.1 hr').2))) e

/-- **Cutting a prism adds at most 24 darts for each curve, and no bridge.** -/
theorem sum_card_le_and :
    ∑ c ∈ P.childCells d, c.card ≤ (cellDarts d).card +
      24 * (({q : Point P.count | q.1 ∈ cellDarts d} : Finset _).image
        (Quotient.mk (circleSetoid P.arc P.flipPoint))).card ∧
    ∑ c ∈ P.childCells d, (bridgeDarts c).card = (bridgeDarts (cellDarts d)).card := by
  have h₁ := sum_card_childCells (P := P) (d := d) fun _ => True
  have h₂ := sum_card_childCells (P := P) (d := d) (C.cut P).IsBridge
  rw [card_origin_filter] at h₁ h₂
  simp only [Finset.filter_true, and_true] at h₁
  have hpl : ∀ π : Fin C.size → Prop,
      ({x | x.1 ∈ cellDarts d ∧ π x.1} : Finset (Place P.count)).card =
        {e ∈ cellDarts d | π e}.card +
          ({q | q.1 ∈ cellDarts d ∧ π q.1} : Finset (Point P.count)).card := fun π => by
    rw [show ({x | x.1 ∈ cellDarts d ∧ π x.1} : Finset (Place P.count)) =
        ({e ∈ cellDarts d | π e}).sigma fun _ => Finset.univ from by ext x; simp,
      show ({q | q.1 ∈ cellDarts d ∧ π q.1} : Finset (Point P.count)) =
        ({e ∈ cellDarts d | π e}).sigma fun _ => Finset.univ from by ext x; simp,
      Finset.card_sigma, Finset.card_sigma]
    simp [Finset.sum_add_distrib, add_comm]
  have hseg := hpl fun _ => True
  simp only [Finset.filter_true, and_true] at hseg
  have hbr : ({x | x.1 ∈ cellDarts d ∧ (C.cut P).IsBridge (cutEquiv P (.seg x))} :
      Finset (Place P.count)).card = (bridgeDarts (cellDarts d)).card := by
    have hiff : ∀ x : Place P.count,
        (C.cut P).IsBridge (cutEquiv P (.seg x)) ↔ C.IsBridge x.1 := fun x => by
      simp [IsBridge, cutFlip, cutKind]
    have hno : ({q | q.1 ∈ cellDarts d ∧ C.IsBridge q.1} : Finset (Point P.count)) = ∅ :=
      Finset.filter_false_of_mem fun q _ h => hP.not_isBridge_of_point hC hd hcr h.1 h.2
    simp only [hiff]
    rw [hpl C.IsBridge, hno, Finset.card_empty, add_zero]
    rfl
  have ha : ({q | q.1 ∈ cellDarts d ∧ (C.cut P).IsBridge (cutEquiv P (.along q))} :
      Finset (Point P.count)) = ∅ :=
    Finset.filter_false_of_mem fun q _ h => by simp [IsBridge, cutFlip, cutKind] at h
  have hb : ({q | q.1 ∈ cellDarts d ∧ (C.cut P).IsBridge (cutEquiv P (.beside q))} :
      Finset (Point P.count)) = ∅ :=
    Finset.filter_false_of_mem fun q _ h => by simp [IsBridge, cut_kind, cutKind] at h
  rw [hbr, ha, hb, Finset.card_empty] at h₂
  have hp := hP.card_points_le hC hd hcr
  simp only [bridgeDarts] at h₂ ⊢
  rw [h₁, h₂, hseg]
  refine ⟨?_, by simp⟩
  omega

/-- **Cutting a prism adds at most 24 to the weight for each curve.** -/
theorem sum_weight_le :
    ∑ c ∈ P.childCells d, weight c ≤ weight (cellDarts d) +
      24 * (({q : Point P.count | q.1 ∈ cellDarts d} : Finset _).image
        (Quotient.mk (circleSetoid P.arc P.flipPoint))).card := by
  obtain ⟨h₁, h₂⟩ := hP.sum_card_le_and hC hd hcr
  simp only [weight]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₂]
  omega

include hV hB

/-- **A child of a crossed prism weighs at least 24.** -/
theorem le_weight_child {u : P.CutDart} (hu : C.cellSetoid d (P.origin u))
    (hne : ∃ q : Point P.count, q.1 ∈ cellDarts d) :
    24 ≤ weight (cellDarts (cutEquiv P u)) := by
  have hK : cellDarts (P.origin u) = cellDarts d := (cellDarts_eq_of_cellSetoid hu).symm
  obtain ⟨n, c, hc⟩ := P.exists_isBoundingFamily u
  have hpiece := hP.isPiece hC hc
  have hleg : ∀ i, (legDarts (P.curveDarts (c i)) (P.farSide u (c i))).card = 4 ∧
      (legDarts (P.curveDarts (c i)) (cellDarts d \ P.farSide u (c i))).card = 4 := fun i => by
    have hq : (c i).1 ∈ cellDarts d := hK ▸ (hP.farSide_at_point hC (hc.bounds i)).1
    have h8 := hd.card_crossed_eq hC (hP.isNormalCrossing (c i))
      (hP.isCrossingPotential hC (c i)) (hcr _ hq)
    have hT := hP.isCurveSide_farSide hC u (c i)
    have hN := hP.isCurveSide_nearSide hC u (c i)
    rw [hK] at hN
    have hflip := (hP.isNormalCrossing (c i)).flip_mem
    have hKflip : ∀ x ∈ cellDarts d, C.flip x ∈ cellDarts d := fun x hx => flip_mem_cellDarts hx
    have hsub : P.farSide u (c i) ⊆ cellDarts d := hK ▸ hpiece.subset i
    have h₁ := hT.two_mul_card_legs hflip hN hsub hKflip
    have h₂ := hN.two_mul_card_legs hflip (by rwa [Finset.sdiff_sdiff_eq_self hsub])
      Finset.sdiff_subset hKflip
    omega
  have htot := hP.card_cellDarts_cut hC hc
  have hbt := hP.card_bridgeDarts_cut hC hc
  simp only [hK, fun i => (hleg i).1, Finset.sum_const, Finset.card_fin, smul_eq_mul] at htot hbt
  have hsT : ∑ i, (P.farSide u (c i)).card ≤ (cellDarts d).card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hpiece.disjoint hij)]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => hK ▸ hpiece.subset i)
  simp only [weight]
  rcases n with - | - | n
  · obtain ⟨q, hq⟩ := hne
    have hcell : C.cellSetoid (P.origin u) q.1 :=
      Setoid.trans' _ (Setoid.symm' _ hu) (PatternedComplex.mem_cellDarts.1 hq)
    by_cases h : P.SameCutCell u (.beside q)
    · obtain ⟨i, -⟩ := hc.covers q h
      exact i.elim0
    · obtain ⟨r, hr, -⟩ := hP.exists_bounds_label_ne hC (u := u) (v := .beside q) hcell h
      obtain ⟨i, -⟩ := hc.covers r hr
      exact i.elim0
  · have e₁ : ∀ f : Fin (0 + 1) → ℕ, ∑ i, f i = f 0 := fun f => Fin.sum_univ_one f
    simp only [e₁] at htot hbt hsT
    have hN := hP.isCurveSide_nearSide hC u (c 0)
    rw [hK] at hN
    have h3 := hN.three_mul_legs_le hV hB (hP.isNormalCrossing (c 0))
    rw [(hleg 0).2, Finset.card_sdiff_of_subset (hK ▸ hpiece.subset 0)] at h3
    have hdisj : Disjoint (bridgeDarts (innerDarts (P.curveDarts (c 0)) (P.farSide u (c 0))))
        (bridgeDarts (innerDarts (P.curveDarts (c 0)) (cellDarts d \ P.farSide u (c 0)))) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx').1).1).2
          (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
    have hle : (bridgeDarts (innerDarts (P.curveDarts (c 0)) (P.farSide u (c 0)))).card +
        (bridgeDarts (innerDarts (P.curveDarts (c 0))
          (cellDarts d \ P.farSide u (c 0)))).card ≤ (bridgeDarts (cellDarts d)).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_union.1 hx with hx | hx <;> obtain ⟨hi, hb⟩ := Finset.mem_filter.1 hx <;>
        refine Finset.mem_filter.2 ⟨?_, hb⟩
      · exact hK ▸ hpiece.subset 0 (Finset.mem_filter.1 hi).1
      · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi).1).1
    omega
  · omega

/-- **The weights above 24 do not grow** when a prism is cut along curves through its ends. -/
theorem sum_weight_sub_le :
    ∑ c ∈ P.childCells d, (weight c - 24) ≤ weight (cellDarts d) - 24 := by
  by_cases hne : ∃ q : Point P.count, q.1 ∈ cellDarts d
  · have h₁ := hP.sum_weight_le hC hd hcr
    have h₂ := Nat.mul_le_mul_left 24 (hP.card_curves_succ_le hC (d := d))
    have h₃ : ∑ c ∈ P.childCells d, (weight c - 24) + 24 * (P.childCells d).card =
        ∑ c ∈ P.childCells d, weight c := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => Nat.sub_add_cancel ?_
      obtain ⟨u, hu, rfl⟩ := exists_eq_cellDarts hc
      exact hP.le_weight_child hC hV hB hd hcr hu hne
    omega
  · have h₁ := hP.sum_weight_le hC hd hcr
    rw [show ({q : Point P.count | q.1 ∈ cellDarts d} : Finset _) = ∅ from
      Finset.filter_false_of_mem fun q _ hq => hne ⟨q, hq⟩, Finset.image_empty,
      Finset.card_empty] at h₁
    refine le_trans ?_ (Nat.sub_le_sub_right (by simpa using h₁) 24)
    induction P.childCells d using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc]
      omega

/-- **A prism has boundedly many children outside the parallel cells.** -/
theorem card_unparallel_children_le (hne : ∃ q : Point P.count, q.1 ∈ cellDarts d) :
    ({c ∈ P.childCells d | ∃ e ∈ c,
      e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)}).card ≤
      2 * weight (cellDarts d) := by
  set U : Finset (Finset (Fin (C.cut P).size)) := {c ∈ P.childCells d | ∃ e ∈ c,
    e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)}
  -- a child of weight 24 has an old tail
  have key : ∀ c ∈ U, c ∈ (cellDarts d).image (fun x => cellDarts (cutEquiv P (.seg ⟨x, 0⟩))) ∨
      1 ≤ weight c - 24 := by
    intro c hc
    obtain ⟨hc, e, he, hep⟩ := Finset.mem_filter.1 hc
    obtain ⟨u, hu, rfl⟩ := exists_eq_cellDarts hc
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective e
    have hv : P.SameCutCell u v := PatternedComplex.mem_cellDarts.1 he
    by_cases htail : ∃ x, P.SameCutCell u (.seg ⟨x, 0⟩)
    · obtain ⟨x, hx⟩ := htail
      exact Or.inl (Finset.mem_image.2 ⟨x, PatternedComplex.mem_cellDarts.2
        (Setoid.trans' _ hu (SameCutCell.cellSetoid_origin hx)),
        (cellDarts_eq_of_cellSetoid hx).symm⟩)
    refine Or.inr ?_
    have h24 := hP.le_weight_child hC hV hB hd hcr hu hne
    by_contra hle
    obtain ⟨n, c, hcf⟩ := P.exists_isBoundingFamily u
    have hall : cellDarts (P.origin u) ⊆
        Finset.univ.biUnion fun i => P.farSide u (c i) := fun x hx => by
      by_contra hxf
      refine htail ⟨x, hP.sameCutCell_seg_zero hC hx fun q hq hqf => hxf ?_⟩
      obtain ⟨i, hi⟩ := hcf.covers q hq
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hi.farSide_eq u ▸ hqf⟩
    rcases n with - | - | - | n
    · have hx := hall (PatternedComplex.mem_cellDarts.2 (Setoid.refl' _ (P.origin u)))
      simp at hx
    · obtain ⟨h₁, h₂, -⟩ := hP.farSide_at_point hC (hcf.bounds 0)
      exact h₂ (by simpa using hall h₁)
    · have hsub : cellDarts (P.origin u) ⊆ P.farSide u (c 0) ∪ P.farSide u (c 1) := fun x hx => by
        simpa [Fin.exists_fin_two] using hall hx
      refine hep ?_
      rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply,
        mem_parallelGaps]
      have hne' : ¬ P.SameCurve (c 0) (c 1) := fun h => absurd (hcf.injective 0 1 h) (by decide)
      exact hP.isParallelGap_band hC (hcf.bounds 0) (hcf.bounds 1) hne'
        (fun _ => hP.sameCurve_or_of_complement hC (hcf.bounds 0) (hcf.bounds 1) hsub)
        (hP.not_sameCutCell_seg_zero_of_complement hC hsub)
        (SameCutCell.trans hv (sameCutCell_seg_dartGap v))
    · have hleg : ∀ i, 4 ≤ (legDarts (P.curveDarts (c i)) (P.farSide u (c i))).card := fun i => by
        have hq : (c i).1 ∈ cellDarts d := cellDarts_eq_of_cellSetoid hu ▸
          (hP.farSide_at_point hC (hcf.bounds i)).1
        have h8 := hd.card_crossed_eq hC (hP.isNormalCrossing (c i))
          (hP.isCrossingPotential hC (c i)) (hcr _ hq)
        have hN := hP.isCurveSide_nearSide hC u (c i)
        rw [← cellDarts_eq_of_cellSetoid hu] at hN
        have := (hP.isCurveSide_farSide hC u (c i)).two_mul_card_legs
          (hP.isNormalCrossing (c i)).flip_mem hN
          (by rw [cellDarts_eq_of_cellSetoid hu]; exact Finset.filter_subset _ _)
          fun x hx => flip_mem_cellDarts hx
        omega
      have htot := hP.card_cellDarts_cut hC hcf
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hleg i
      have hsT : ∑ i, (P.farSide u (c i)).card ≤ (cellDarts (P.origin u)).card := by
        rw [← Finset.card_biUnion (fun i _ j _ hij => (hP.isPiece hC hcf).disjoint hij)]
        exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => Finset.filter_subset _ _)
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
      simp only [weight] at hle
      omega
  let I := (cellDarts d).image fun x => cellDarts (cutEquiv P (.seg ⟨x, 0⟩))
  calc U.card ≤ (I ∪ {c ∈ U | c ∉ I}).card := Finset.card_le_card fun c hc => by
        by_cases hcI : c ∈ I
        · exact Finset.mem_union_left _ hcI
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc, hcI⟩)
    _ ≤ I.card + ∑ c ∈ {c ∈ U | c ∉ I}, 1 :=
        (Finset.card_union_le _ _).trans_eq (congrArg _ (Finset.card_eq_sum_ones _))
    _ ≤ (cellDarts d).card + ∑ c ∈ {c ∈ U | c ∉ I}, (weight c - 24) :=
        Nat.add_le_add Finset.card_image_le (Finset.sum_le_sum fun c hc =>
          (key c (Finset.mem_filter.1 hc).1).resolve_left (Finset.mem_filter.1 hc).2)
    _ ≤ (cellDarts d).card + ∑ c ∈ P.childCells d, (weight c - 24) :=
        Nat.add_le_add_left (Finset.sum_le_sum_of_subset
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) _
    _ ≤ weight (cellDarts d) + (weight (cellDarts d) - 24) :=
        Nat.add_le_add (card_le_weight _).1 (hP.sum_weight_sub_le hC hV hB hd hcr)
    _ ≤ 2 * weight (cellDarts d) := by omega

end IsNormal

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
