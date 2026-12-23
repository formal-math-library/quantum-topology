import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockSurface
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureOpen

/-!
# The height as a function on space

The picture carries the height of the dual handlebody to a function on space. It is the gauge of
the model in the block, and eight times the distance from the centre of the disc on the routes.

## Main definitions

* `Canon.ChainMail.pictureHeight`: the height as a function on space;
* `Canon.ChainMail.pictureDomain`: the image of the points of height under `2/3`.

## Main results

* `Canon.ChainMail.pictureHeight_upturn`, `Canon.ChainMail.pictureHeight_legPoint`,
  `Canon.ChainMail.pictureHeight_archPoint`: its values in the block, on a leg and on an arch.
-/

open Set Real
open scoped Topology

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

/-- The distance from the centre of a disc, eightfold. -/
def discGauge (u v : ℝ) : ℝ := 8 * √(u ^ 2 + v ^ 2)

theorem discGauge_neg (u v : ℝ) : discGauge (-u) v = discGauge u v := by
  simp [discGauge]

/-- Along a leg the gauge of the model is the distance from the axis, eightfold. -/
theorem blockGauge_axisPoint (k : Fin 4) {s u v : ℝ} (hs : 1 ≤ s) (hu : |u| ≤ 1 / 8)
    (hv : |v| ≤ 1 / 8) (h : blockGauge (axisPoint k s u v) ≤ 2 / 3 ∨ discGauge u v ≤ 2 / 3) :
    blockGauge (axisPoint k s u v) = discGauge u v := by
  set q := axisPoint k s u v with hq
  set r := √(u ^ 2 + v ^ 2) with hr
  have hr2 : r ^ 2 = u ^ 2 + v ^ 2 := sq_sqrt (by positivity)
  have hn2 : ‖q‖ ^ 2 = s ^ 2 + r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hr2]
    fin_cases k <;> simp [hq, axisPoint, axisDirection] <;> ring
  have hn : 1 ≤ ‖q‖ := by nlinarith [norm_nonneg q, sq_nonneg r]
  have hn0 : 0 < ‖q‖ := one_pos.trans_le hn
  rcases eq_or_lt_of_le (show 0 ≤ r from sqrt_nonneg _) with h0 | h0
  · have hu0 : u = 0 := by nlinarith [sq_nonneg v, sq_nonneg u]
    have hv0 : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg u]
    have ha : blockShape q = 0 := blockShape_axis (by
      subst hu0 hv0
      fin_cases k <;> simp [hq, axisPoint, axisDirection]) (norm_pos_iff.1 hn0)
    rw [blockGauge, ha, div_zero, discGauge, ← hr, ← h0, mul_zero]
  have hbig : 1 / 5 ≤ (s ^ 2 + v ^ 2) / ‖q‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity), hn2, hr2]
    have := sq_le_sq' (abs_le.1 hu).1 (abs_le.1 hu).2
    nlinarith
  have hshape : blockShape q = 1 + legBulge ((r / ‖q‖) ^ 2) := by
    have hz := legBulge_of_large hbig
    rw [blockShape, div_pow, hr2]
    fin_cases k <;> simp [hq, axisPoint, axisDirection] at hz ⊢ <;> rw [hz]
  rw [legBulge, legShare, sqrt_sq (by positivity)] at hshape
  have hle : r / ‖q‖ ≤ 1 / 10 := by
    rw [div_le_iff₀ hn0]
    rcases h with h | h
    · by_contra! hlt
      have hlt' : 1 / 10 < r / ‖q‖ := by rw [lt_div_iff₀ hn0]; linarith
      have h8 : 1 / (8 * (r / ‖q‖)) - 1 ≤ 1 / 4 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        linarith
      have hsh := smoothTransition.le_one ((r / ‖q‖ - 1 / 10) / (1 / 40))
      have hsh' := smoothTransition.nonneg ((r / ‖q‖ - 1 / 10) / (1 / 40))
      have hQ : blockShape q ≤ 5 / 4 := by
        rw [hshape]
        rcases le_or_gt 0 (1 / (8 * (r / ‖q‖)) - 1) with hp | hp <;> nlinarith
      have hQ1 : 1 ≤ blockShape q := by
        refine one_le_blockShape ?_ ?_ <;> fin_cases k <;> simp [hq, axisPoint, axisDirection] <;>
          nlinarith
      rw [blockGauge, div_le_iff₀ (one_pos.trans_le hQ1)] at h
      nlinarith
    · rw [discGauge, ← hr] at h
      nlinarith
  rw [blockGauge, hshape, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), discGauge, ← hr,
    sub_zero, one_mul, add_sub_cancel, one_div, div_inv_eq_mul]
  field_simp

variable {V : Type} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)

/-- The height as a function on space. -/
def pictureHeight : EuclideanSpace ℝ (Fin 3) → ℝ :=
  Function.extend (pictureMap T) (fun x => height x.1) 0

/-- The image of the points of height under `2/3`. -/
def pictureDomain : Set (EuclideanSpace ℝ (Fin 3)) := pictureMap T '' {x | height x.1 < 2 / 3}

variable {T} [Nontrivial V]

theorem pictureHeight_pictureMap (x : lowSet T (2 / 3)) :
    pictureHeight T (pictureMap T x) = height x.1 :=
  pictureMap_injective.extend_apply _ _ x

theorem isOpen_pictureDomain : IsOpen (pictureDomain T) :=
  isOpen_pictureMap_image
    (isOpen_lt (continuous_height.comp continuous_subtype_val) continuous_const) fun _ hx => hx

/-- The height in the coordinates of a tetrahedron round a low point. -/
theorem height_eq_blockGauge {t : T.Simplex 3} {x : lowSet T (2 / 3)} (ht : x.1 ∈ tetPart T t) :
    height x.1 = blockGauge (blockMap (isPositive T t) (tetWeights T t x.1)) := by
  rw [blockGauge_blockMap _ (tetWeights_mem ht x.2).1,
    height_eq_blockHeight (by norm_num) ht x.2]

theorem height_le_two_thirds (x : lowSet T (2 / 3)) : height x.1 ≤ 2 / 3 :=
  (mem_lowSet_iff_cutHeight (by norm_num) _).1 x.2

omit [Nontrivial V] in
theorem exists_holeSide_eq (x : T.Simplex 2 × Bool) (hx : x ∈ blockRow T) :
    ∃ t k, holeSide T t k = x := by
  obtain ⟨t, -, ht⟩ := List.mem_flatMap.1 hx
  rw [blockSides_eq, List.mem_ofFn] at ht
  exact ⟨t, ht⟩

/-- **On a route the height is the distance from the centre of the disc, eightfold.** -/
theorem height_eq_of_routePoint {x : lowSet T (2 / 3)} {z : T.Simplex 2 × Bool} {s u v : ℝ}
    (hs : s ∈ Icc (1 : ℝ) 2) (hu : |u| < 1 / 8) (hv : |v| < 1 / 8)
    (e : pictureMap T x = routePoint (blockRow T) (capRow T) z s u v) :
    height x.1 = discGauge u v := by
  obtain ⟨t, k, rfl⟩ := exists_holeSide_eq z (mem_blockRow z)
  obtain ⟨t', ht'⟩ := exists_mem_tetPart x.1 (show (2 / 3 : ℝ) < 1 by norm_num) x.2
  have hw := tetWeights_mem ht' x.2
  have hreg : axisPoint k s u v ∈ legRegion k := by
    simp only [legRegion, mem_ofPred_eq, axisCoord_axisPoint]
    exact ⟨hs.1, hu.le, hv.le⟩
  have hm : IsModelPoint (axisPoint k s u v) := by
    obtain ⟨u0, u1⟩ := abs_lt.1 hu
    refine ⟨?_, fun j hj => ?_⟩
    · have hs0 : 0 ≤ s := by linarith [hs.1]
      fin_cases k <;> simp [axisPoint, axisDirection, abs_of_nonneg hs0] <;> linarith [hs.2]
    · obtain rfl := legRegion_unique hj hreg
      rw [axisCoord_axisPoint]
      exact ⟨hs.2, hu, hv⟩
  have e' : placeBlock (blockRow T) (capRow T) (tetPlace T) (holeSide T) t'
        (blockMap (isPositive T t') (tetWeights T t' x.1)) =
      placeBlock (blockRow T) (capRow T) (tetPlace T) (holeSide T) t (axisPoint k s u v) := by
    rw [← tetPicture, ← pictureMap_eq ht', e, placeBlock_of_mem _ hreg, axisCoord_axisPoint]
  rw [height_eq_blockGauge ht']
  rcases placeBlock_inj (idxOf_holeSide (T := T)) (blockRow_perm_capRow T) capRow_nodup
      tetPlace_injective holeSide_mem (isModelPoint_blockMap _ hw) hm e' with
    ⟨rfl, eq⟩ | ⟨j, j', hj, hj', -, -, -, -, eu, ev⟩
  · rw [eq]
    refine blockGauge_axisPoint k hs.1 hu.le hv.le (.inl ?_)
    rw [← eq, ← height_eq_blockGauge ht']
    exact height_le_two_thirds x
  · obtain rfl := legRegion_unique hj' hreg
    simp only [axisCoord_axisPoint] at eu ev
    have hle : blockGauge (blockMap (isPositive T t') (tetWeights T t' x.1)) ≤ 2 / 3 :=
      height_eq_blockGauge ht' ▸ height_le_two_thirds x
    rw [← axisPoint_axisCoord j (blockMap _ _)] at hle ⊢
    rw [blockGauge_axisPoint j hj.1 hj.2.1 hj.2.2 (.inl hle), eu, ev]
    simp [discGauge]

omit [Nontrivial V] in
/-- The share of the way at which the route of a right leg reaches a parameter of the arch. -/
theorem exists_routeParameter_eq {z : T.Simplex 2 × Bool} {u v t : ℝ} (hu : |u| ≤ 1 / 8)
    (hv : |v| ≤ 1 / 8)
    (h₀ : -((archHeight (capRow T) - (joinHeight (capRow T) + v / 4)) /
      archRadius ((capRow T).idxOf z) u) ≤ t)
    (h₁ : t ≤ (archHeight (capRow T) - legHeight (holeOf (blockRow T) z) 1 u) /
      archRadius ((capRow T).idxOf z) u) :
    ∃ s ∈ Icc (1 : ℝ) 2, routeParameter (blockRow T) (capRow T) z s u v = t := by
  obtain ⟨r0, -⟩ := archRadius_mem ((capRow T).idxOf z) hu
  obtain ⟨v0, v1⟩ := abs_le.1 hv
  set a := (archHeight (capRow T) - legHeight (holeOf (blockRow T) z) 1 u) /
    archRadius ((capRow T).idxOf z) u with ha
  set b := (archHeight (capRow T) - (joinHeight (capRow T) + v / 4)) /
    archRadius ((capRow T).idxOf z) u with hb
  have hapos : 0 < a := div_pos (by
    have := (legHeight_one_mem (holeOf (blockRow T) z) hu).2
    have := twentyFive_le_stepStart (capRow T).length
    simp only [archHeight]; linarith) (by linarith)
  have hbpos : 0 < b := div_pos (by simp only [archHeight, joinHeight]; linarith) (by linarith)
  refine ⟨1 + (a - t) / (a + b), ⟨le_add_of_nonneg_right (div_nonneg (by linarith) (by linarith)),
    ?_⟩, ?_⟩
  · have : (a - t) / (a + b) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  · rw [routeParameter, ← ha, show -(archHeight (capRow T) - joinHeight (capRow T) - v / 4) /
        archRadius ((capRow T).idxOf z) u = -b by rw [hb]; ring]
    field_simp
    ring

omit [Nontrivial V] in
/-- A point of a leg up to the arch is a point of a route. -/
theorem exists_routePoint_eq_legPoint (z : T.Simplex 2 × Bool) {h u v : ℝ} (hu : |u| < 1 / 8)
    (hv : |v| < 1 / 8) (h₀ : legHeight (holeOf (blockRow T) z) 1 u ≤ h)
    (h₁ : h ≤ archHeight (capRow T) - archRadius ((capRow T).idxOf z) u) :
    ∃ z' s u', s ∈ Icc (1 : ℝ) 2 ∧ |u'| < 1 / 8 ∧ discGauge u' v = discGauge u v ∧
      legPoint (blockRow T) (capRow T) z h u v = routePoint (blockRow T) (capRow T) z' s u' v := by
  obtain ⟨r0, r1⟩ := archRadius_mem ((capRow T).idxOf z) hu.le
  obtain ⟨l0, l1⟩ := legHeight_one_mem (holeOf (blockRow T) z) hu.le
  obtain ⟨v0, v1⟩ := abs_le.1 hv.le
  have h25 := twentyFive_le_stepStart (capRow T).length
  have hJ : joinHeight (capRow T) = stepStart (capRow T).length + 1 := rfl
  have hH : archHeight (capRow T) = stepStart (capRow T).length + 16 := rfl
  set J := joinHeight (capRow T)
  set H := archHeight (capRow T)
  obtain ⟨⟨f, b⟩, rfl⟩ : ∃ w, w = z := ⟨z, rfl⟩
  obtain ⟨c₀, c₁⟩ := idxOf_capRow (T := T) f
  cases b
  · have hodd : (capRow T).idxOf (f, false) % 2 ≠ 0 := by omega
    obtain ⟨s, hs, es⟩ := exists_routeParameter_eq (z := (f, false)) (v := v)
      (t := (H - h) / archRadius ((capRow T).idxOf (f, false)) u) hu.le hv.le (by
        refine le_trans ?_ (div_nonneg (by linarith) (by linarith))
        exact neg_nonpos.2 (div_nonneg (by linarith) (by linarith)))
      (div_le_div_of_nonneg_right (by linarith) (by linarith))
    refine ⟨(f, false), s, u, hs, hu, rfl, ?_⟩
    rw [routePoint, if_neg hodd, es, if_pos ((one_le_div (by linarith)).2 (by linarith)),
      mul_div_cancel₀ _ (by linarith), sub_sub_cancel]
  rcases le_or_gt h (J + v / 4) with hle | hgt
  · set l := legHeight (holeOf (blockRow T) (f, true)) 1 u
    have hd : 0 < J + v / 4 - l := by linarith
    refine ⟨(f, true), 1 + (h - l) / (J + v / 4 - l), u,
      ⟨le_add_of_nonneg_right (div_nonneg (by linarith) hd.le), ?_⟩, hu, rfl, ?_⟩
    · have : (h - l) / (J + v / 4 - l) ≤ 1 := (div_le_one hd).2 (by linarith)
      linarith
    · rw [routePoint, if_pos c₀]
      congr 1
      show h = (2 - (1 + (h - l) / (J + v / 4 - l))) * l +
        (1 + (h - l) / (J + v / 4 - l) - 1) * (J + v / 4)
      linear_combination -div_mul_cancel₀ (h - l) hd.ne'
  · have hodd : (capRow T).idxOf (f, false) % 2 ≠ 0 := by omega
    have ec : archCentre ((capRow T).idxOf (f, false)) =
        archCentre ((capRow T).idxOf (f, true)) := by
      simp only [archCentre, show (capRow T).idxOf (f, false) / 2 =
        (capRow T).idxOf (f, true) / 2 by omega]
    have er : archRadius ((capRow T).idxOf (f, false)) (-u) =
        archRadius ((capRow T).idxOf (f, true)) u := by
      simp [archRadius, hodd, c₀, sub_eq_add_neg]
    set r := archRadius ((capRow T).idxOf (f, true)) u
    have hneg : -((H - h) / r) ≤ -1 := neg_le_neg ((one_le_div (by linarith)).2 (by linarith))
    obtain ⟨s, hs, es⟩ := exists_routeParameter_eq (z := (f, false)) (v := v)
      (t := -((H - h) / r)) (u := -u) (by rw [abs_neg]; exact hu.le) hv.le (by
        rw [er, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith))
      (by
        rw [er]
        refine (hneg.trans (by norm_num : (-1 : ℝ) ≤ 0)).trans
          (div_nonneg ?_ (by linarith))
        have := (legHeight_one_mem (holeOf (blockRow T) (f, false))
          (show |-u| ≤ 1 / 8 by rw [abs_neg]; exact hu.le)).2
        linarith)
    refine ⟨(f, false), s, -u, hs, by rwa [abs_neg], discGauge_neg u v, ?_⟩
    rw [routePoint, if_neg hodd, es, if_neg (by linarith), ec, er]
    exact legPoint_eq_archPoint_left (blockRow_perm_capRow T) c₀ hu.le (by linarith) h₁

omit [Nontrivial V] in
/-- A point of the middle of an arch is a point of a route. -/
theorem exists_routePoint_eq_archPoint (z : T.Simplex 2 × Bool) {u v t : ℝ} (hu : |u| < 1 / 8)
    (hv : |v| < 1 / 8) (ht : |t| ≤ 3 / 2) :
    ∃ z' s u', s ∈ Icc (1 : ℝ) 2 ∧ |u'| < 1 / 8 ∧ discGauge u' v = discGauge u v ∧
      archPoint (archCentre ((capRow T).idxOf z)) (archHeight (capRow T))
          (archRadius ((capRow T).idxOf z) u) v t =
        routePoint (blockRow T) (capRow T) z' s u' v := by
  obtain ⟨⟨f, b⟩, rfl⟩ : ∃ w, w = z := ⟨z, rfl⟩
  obtain ⟨c₀, c₁⟩ := idxOf_capRow (T := T) f
  have hodd : (capRow T).idxOf (f, false) % 2 ≠ 0 := by omega
  obtain ⟨u', hu', hg, hc, hr⟩ : ∃ u', |u'| < 1 / 8 ∧ discGauge u' v = discGauge u v ∧
      archCentre ((capRow T).idxOf (f, b)) = archCentre ((capRow T).idxOf (f, false)) ∧
      archRadius ((capRow T).idxOf (f, b)) u = archRadius ((capRow T).idxOf (f, false)) u' := by
    cases b
    · exact ⟨u, hu, rfl, rfl, rfl⟩
    · exact ⟨-u, by rwa [abs_neg], discGauge_neg u v, by
        simp only [archCentre, show (capRow T).idxOf (f, false) / 2 =
          (capRow T).idxOf (f, true) / 2 by omega],
        by simp [archRadius, hodd, c₀, sub_eq_add_neg]⟩
  obtain ⟨r0, r1⟩ := archRadius_mem ((capRow T).idxOf (f, false)) hu'.le
  obtain ⟨l0, l1⟩ := legHeight_one_mem (holeOf (blockRow T) (f, false)) hu'.le
  obtain ⟨v0, v1⟩ := abs_le.1 hv.le
  obtain ⟨t0, t1⟩ := abs_le.1 ht
  have h25 := twentyFive_le_stepStart (capRow T).length
  obtain ⟨s, hs, es⟩ := exists_routeParameter_eq (z := (f, false)) (v := v) (t := t) hu'.le hv.le
    (by
      refine le_trans (neg_le_neg ?_) t0
      rw [le_div_iff₀ (by linarith)]
      simp only [archHeight, joinHeight]
      linarith)
    (by
      refine t1.trans ?_
      rw [le_div_iff₀ (by linarith)]
      simp only [archHeight]
      linarith)
  refine ⟨(f, false), s, u', hs, hu', hg, ?_⟩
  rw [hc, hr, routePoint, if_neg hodd, es]
  split_ifs with h
  · refine (legPoint_eq_archPoint_right (blockRow_perm_capRow T) hodd h ?_).symm
    simp only [archHeight]
    nlinarith
  · rfl

/-- **In the block the height is the gauge of the model.** -/
theorem pictureHeight_upturn (t : T.Simplex 3) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : IsModelPoint q)
    (hy : !₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q ∈ pictureDomain T) :
    pictureHeight T (!₂[16 * (4 * (tetPlace T t : ℝ) + 3 / 2), 0, 0] + upturn q) =
      blockGauge q := by
  obtain ⟨x, hx, ex⟩ := hy
  rw [← ex, pictureHeight_pictureMap]
  obtain ⟨t', ht'⟩ := exists_mem_tetPart x.1 (show (2 / 3 : ℝ) < 1 by norm_num) x.2
  have hw := tetWeights_mem ht' x.2
  by_cases h : ∃ k, q ∈ legRegion k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨hs2, hu, hv⟩ := hq.2 k hk
    obtain ⟨s, u, v, rfl⟩ : ∃ s u v, axisPoint k s u v = q :=
      ⟨_, _, _, axisPoint_axisCoord k q⟩
    simp only [legRegion, mem_ofPred_eq, axisCoord_axisPoint] at hk hs2 hu hv
    obtain ⟨em, eh⟩ := blockMiddle_leg (idxOf_holeSide (T := T)) t k
    obtain ⟨u0, u1⟩ := abs_le.1 hu.le
    have hl : legHeight k 1 u ≤ legHeight k s u ∧ legHeight k s u ≤ 17 := by
      fin_cases k <;> simp [legHeight] <;> constructor <;> linarith [hk.1]
    have epl := translate_upturn_axisPoint (L' := capRow T) (holeSide T t k) (s := s) (u := u)
      (by linarith [hk.1, abs_le.2 ⟨u0, u1⟩]) (by rw [eh]; exact hl.2) v
    rw [eh, em] at epl
    rw [epl] at ex
    obtain ⟨z', s', u', hs', hu', hg, e'⟩ := exists_routePoint_eq_legPoint (h := legHeight k s u)
      (holeSide T t k) hu hv
      (by rw [eh]; exact hl.1) (by
        have := (archRadius_mem ((capRow T).idxOf (holeSide T t k)) hu.le).2
        have := twentyFive_le_stepStart (capRow T).length
        simp only [archHeight]
        linarith [hl.2])
    have key := height_eq_of_routePoint hs' hu' hv (ex.trans e')
    rw [key, hg, blockGauge_axisPoint k hk.1 hu.le hv.le
      (.inr (hg ▸ key ▸ height_le_two_thirds x))]
  · push Not at h
    have hcore := mem_coreRegion_of_forall_notMem h
    rw [← placeBlock_of_mem_core (idxOf_holeSide (T := T)) t hcore hq, pictureMap_eq ht',
      tetPicture] at ex
    rw [height_eq_blockGauge ht']
    rcases placeBlock_inj (idxOf_holeSide (T := T)) (blockRow_perm_capRow T) capRow_nodup
        tetPlace_injective holeSide_mem (isModelPoint_blockMap _ hw) hq ex with
      ⟨rfl, e⟩ | ⟨_, j', _, hj', _⟩
    · rw [e]
    · exact absurd hj' (h j')

/-- **On a leg the height is the distance from its middle, eightfold.** -/
theorem pictureHeight_legPoint (z : T.Simplex 2 × Bool) {h u v : ℝ} (hu : |u| < 1 / 8)
    (hv : |v| < 1 / 8) (h₀ : legHeight (holeOf (blockRow T) z) 1 u ≤ h)
    (h₁ : h ≤ archHeight (capRow T) - archRadius ((capRow T).idxOf z) u)
    (hy : legPoint (blockRow T) (capRow T) z h u v ∈ pictureDomain T) :
    pictureHeight T (legPoint (blockRow T) (capRow T) z h u v) = discGauge u v := by
  obtain ⟨z', s, u', hs, hu', hg, e⟩ := exists_routePoint_eq_legPoint z hu hv h₀ h₁
  obtain ⟨x, -, ex⟩ := hy
  rw [← ex, pictureHeight_pictureMap, height_eq_of_routePoint hs hu' hv (ex.trans e), hg]

/-- **On an arch the height is the distance from the middle of its leg, eightfold.** -/
theorem pictureHeight_archPoint (z : T.Simplex 2 × Bool) {u v t : ℝ} (hu : |u| < 1 / 8)
    (hv : |v| < 1 / 8) (ht : |t| ≤ 3 / 2)
    (hy : archPoint (archCentre ((capRow T).idxOf z)) (archHeight (capRow T))
      (archRadius ((capRow T).idxOf z) u) v t ∈ pictureDomain T) :
    pictureHeight T (archPoint (archCentre ((capRow T).idxOf z)) (archHeight (capRow T))
      (archRadius ((capRow T).idxOf z) u) v t) = discGauge u v := by
  obtain ⟨z', s, u', hs, hu', hg, e⟩ := exists_routePoint_eq_archPoint z hu hv ht
  obtain ⟨x, -, ex⟩ := hy
  rw [← ex, pictureHeight_pictureMap, height_eq_of_routePoint hs hu' hv (ex.trans e), hg]

end Canon.ChainMail

end
