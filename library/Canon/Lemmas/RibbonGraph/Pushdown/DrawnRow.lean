/-
The drawing of a row of coupons beside parallel strands as a row picture.
-/
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.Pushdown.WindowModel

/-!
# Drawn rows

For every shape `L` of a row of coupons there is an expression whose drawing is an ordered row
picture of that shape: the expressions `id W ⊗ coupon U V f` of the blocks, juxtaposed from the
left and nested to the right, so that the block `k` fills the second coordinates from
`1 - 2⁻ᵏ` to `1 - 2⁻ᵏ⁻¹`.

## Main definitions

* `RibbonGraphB.RowPicture.drawn`: this picture, over the heights of the cube.

## Main results

* `RibbonGraphB.RowPicture.exists_figure_eq_drawn`: it is the drawing of an expression.
* `RibbonGraphB.RowPicture.exists_drawn`: the same stretched over any interval of heights.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open RibbonDiagramB (signedObj listRow legShape rowY rowEnd)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace RowPicture

/-- The position of the `i`-th entry in the row of a list. -/
def rowPos (l : List (C × Bool)) (i : Fin l.length) : ℝ :=
  rowY (listRow l) (Fin.cast (congrArg List.length (RibbonDiagramB.ends_listRow l)).symm i)

/-- The point `y` of the unit interval carried to the place of the block `k`. -/
def blockPlace (k : ℕ) (y : ℝ) : ℝ :=
  1 - (1 / 2) ^ k + (1 / 2) ^ (k + 1) * y

/-- The block after the block `k` is the block `k` in the right half. -/
theorem blockPlace_succ (k : ℕ) (y : ℝ) : blockPlace (k + 1) y = 1 / 2 + blockPlace k y / 2 := by
  simp only [blockPlace, pow_succ]
  ring

/-- The first block is the left half. -/
theorem blockPlace_zero (y : ℝ) : blockPlace 0 y = y / 2 := by
  simp only [blockPlace]
  ring

/-- The place of a block is a smooth map. -/
theorem contDiff_blockPlace (k : ℕ) : ContDiff ℝ ∞ (blockPlace k) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

/-- A block keeps the order. -/
theorem strictMono_blockPlace (k : ℕ) : StrictMono (blockPlace k) := fun y y' h => by
  simp only [blockPlace]
  gcongr

/-- The points of a block lie on the left of the points of the blocks after it. -/
theorem blockPlace_lt {k k' : ℕ} (h : k < k') {y y' : ℝ} (hy : y < 1) (hy' : 0 < y') :
    blockPlace k y < blockPlace k' y' := by
  have h1 : blockPlace k y < blockPlace k 1 := strictMono_blockPlace k hy
  have h2 : blockPlace k' 0 < blockPlace k' y' := strictMono_blockPlace k' hy'
  have h3 : ((1 : ℝ) / 2) ^ k' ≤ (1 / 2) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  simp only [blockPlace, pow_succ] at h1 h2 h3 ⊢
  linarith

variable {m : ℕ}

/-- The drawn row of a shape: its block `k` is the drawing of `id W ⊗ coupon U V f` for the rows
of the block, carried to the place of the block. -/
def drawn (L : Fin m → CouponBlock C) : RowPicture L where
  left k := blockPlace k (5 / 8)
  right k := blockPlace k (7 / 8)
  through k i _ := blockPlace k (rowPos (L k).through i / 2)
  below k i h := blockPlace k (legShape false (rowPos (L k).below i) h)
  above k i h := blockPlace k (legShape true (rowPos (L k).above i) h)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem rowPos_mem (l : List (C × Bool)) (i : Fin l.length) : rowPos l i ∈ Ioo (0 : ℝ) 1 :=
  RibbonDiagramB.rowY_mem _ _

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem strictMono_rowPos (l : List (C × Bool)) : StrictMono (rowPos l) :=
  fun _ _ h => RibbonDiagramB.strictMono_rowY _ h

/-- A leg stays in the right half, over the open interval. -/
theorem legShape_mem (top : Bool) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    legShape top y u ∈ Ioo (1 / 2 : ℝ) 1 := by
  have h := RibbonDiagramB.leg_snd_mem hy top (3 * u - if top then 2 else 0)
  rw [RibbonDiagramB.leg_apply] at h
  simp only [legShape, mem_Ioo] at h ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Legs on one side keep their order. -/
theorem strictMono_legShape (top : Bool) (u : ℝ) : StrictMono fun y => legShape top y u := by
  intro y y' h
  have h1 := RibbonDiagramB.legStep_le_one top (3 * u - if top then 2 else 0)
  simp only [legShape]
  nlinarith

/-- At its base a leg is between the two edges. -/
theorem legShape_base (top : Bool) (y : ℝ) :
    legShape top y (if top then 2 / 3 else 1 / 3) = 5 / 8 + y / 4 := by
  rw [legShape, RibbonDiagramB.legStep_of_attached top (by cases top <;> norm_num)]
  ring

/-- Beyond the cube a leg does not move. -/
theorem legShape_const (top : Bool) (y : ℝ) {x x' : ℝ}
    (h : (x ≤ 0 ∧ x' ≤ 0) ∨ (1 ≤ x ∧ 1 ≤ x')) : legShape top y x = legShape top y x' := by
  have hb : ∀ {s s' : ℝ}, (s ≤ 1 / 3 ∧ s' ≤ 1 / 3) ∨ (2 / 3 ≤ s ∧ 2 / 3 ≤ s') →
      RibbonDiagramB.legStep top s = RibbonDiagramB.legStep top s' := by
    rintro s s' (⟨hs, hs'⟩ | ⟨hs, hs'⟩) <;> cases top
    · rw [RibbonDiagramB.legStep_of_free false hs, RibbonDiagramB.legStep_of_free false hs']
    · rw [RibbonDiagramB.legStep_of_attached true hs, RibbonDiagramB.legStep_of_attached true hs']
    · rw [RibbonDiagramB.legStep_of_attached false hs,
        RibbonDiagramB.legStep_of_attached false hs']
    · rw [RibbonDiagramB.legStep_of_free true hs, RibbonDiagramB.legStep_of_free true hs']
  simp only [legShape]
  rw [hb (s := 3 * x - if top then 2 else 0) (s' := 3 * x' - if top then 2 else 0)]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · left
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] <;> constructor <;> linarith
  · right
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] <;> constructor <;> linarith

/-- Beyond the cube the drawn row does not move. -/
theorem drawn_position_const (L : Fin m → CouponBlock C) (s : Slot L) {x x' : ℝ}
    (h : (x ≤ 0 ∧ x' ≤ 0) ∨ (1 ≤ x ∧ 1 ≤ x')) :
    (drawn L).position s x = (drawn L).position s x' := by
  cases s with
  | through k i => rfl
  | below k i => exact congrArg (blockPlace k) (legShape_const false _ h)
  | above k i => exact congrArg (blockPlace k) (legShape_const true _ h)
  | edge k r => rfl

/-- The drawn row is smooth. -/
theorem contDiff_drawn_position (L : Fin m → CouponBlock C) (s : Slot L) :
    ContDiff ℝ ∞ ((drawn L).position s) := by
  cases s with
  | through k i => exact contDiff_const
  | below k i => exact (contDiff_blockPlace k).comp (RibbonDiagramB.contDiff_legShape false _)
  | above k i => exact (contDiff_blockPlace k).comp (RibbonDiagramB.contDiff_legShape true _)
  | edge k r => exact contDiff_const

/-- Slots listed block by block are increasing when the values of each block increase inside the
unit interval and are carried to the places of the blocks. -/
theorem isIncreasing_flatMap {L : Fin m → CouponBlock C} (P : RowPicture L) (h : ℝ)
    (mid : Fin m → List (Slot L)) (v : Fin m → List ℝ)
    (hv : ∀ k, (blockSlots mid k).map (fun s => P.position s h) = (v k).map (blockPlace k))
    (hsort : ∀ k, (v k).Pairwise (· < ·)) (hmem : ∀ k, ∀ y ∈ v k, y ∈ Ioo (0 : ℝ) 1) :
    P.IsIncreasing ((List.finRange m).flatMap (blockSlots mid)) h := by
  have e : ((List.finRange m).flatMap (blockSlots mid)).map (fun s => P.position s h) =
      (List.finRange m).flatMap fun k => (v k).map (blockPlace k) := by
    simp only [List.map_flatMap, hv]
  unfold IsIncreasing
  rw [e, List.pairwise_append, List.pairwise_cons]
  have hin : ∀ x ∈ (List.finRange m).flatMap (fun k => (v k).map (blockPlace k)),
      x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
    obtain ⟨h0, h1⟩ := hmem k y hy
    have hp : (0 : ℝ) < (1 / 2) ^ (k : ℕ) := by positivity
    have hp1 : ((1 : ℝ) / 2) ^ (k : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [blockPlace, pow_succ, mem_Ioo]
    constructor <;> nlinarith
  refine ⟨⟨fun x hx => (hin x hx).1, List.pairwise_flatMap.2 ⟨fun k _ => ?_, ?_⟩⟩,
    List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  · exact (hsort k).map _ fun _ _ h => strictMono_blockPlace k h
  · refine (List.pairwise_lt_finRange m).imp fun {k k'} hkk x hx y hy => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact blockPlace_lt hkk (hmem k a ha).2 (hmem k' b hb).1
  · rw [List.mem_singleton] at hy
    subst hy
    rcases List.mem_cons.1 hx with rfl | hx
    · exact one_pos
    · exact (hin x hx).2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The values of the ribbons on the left of a block, followed by values in the right half. -/
theorem pairwise_through_append (l : List (C × Bool)) {r : List ℝ} (hr : r.Pairwise (· < ·))
    (hmem : ∀ y ∈ r, y ∈ Ioo (1 / 2 : ℝ) 1) :
    ((List.ofFn fun i => rowPos l i / 2) ++ r).Pairwise (· < ·) ∧
      ∀ y ∈ (List.ofFn fun i => rowPos l i / 2) ++ r, y ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun i j h => ?_, hr,
    fun x hx y hy => ?_⟩, fun y hy => ?_⟩
  · have := strictMono_rowPos l h
    linarith
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    have := (rowPos_mem l i).2
    linarith [(hmem y hy).1]
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      obtain ⟨h0, h1⟩ := rowPos_mem l i
      exact ⟨by positivity, by linarith⟩
    · exact ⟨by linarith [(hmem y hy).1], (hmem y hy).2⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs of one side with the edges around them at the base. -/
theorem pairwise_edges (l : List (C × Bool)) :
    ([(5 / 8 : ℝ)] ++ (List.ofFn fun i => 5 / 8 + rowPos l i / 4) ++ [(7 / 8 : ℝ)]).Pairwise
        (· < ·) ∧
      ∀ y ∈ [(5 / 8 : ℝ)] ++ (List.ofFn fun i => 5 / 8 + rowPos l i / 4) ++ [(7 / 8 : ℝ)],
        y ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hin : ∀ y ∈ List.ofFn fun i => 5 / 8 + rowPos l i / 4, y ∈ Ioo (5 / 8 : ℝ) (7 / 8) := by
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    obtain ⟨h0, h1⟩ := rowPos_mem l i
    exact ⟨by linarith, by linarith⟩
  simp only [List.pairwise_append, List.pairwise_singleton, List.mem_append, List.mem_singleton,
    forall_eq, true_and]
  refine ⟨⟨⟨List.pairwise_ofFn.2 fun i j h => ?_, fun y hy => (hin y hy).1⟩, ?_⟩, ?_⟩
  · have := strictMono_rowPos l h
    linarith
  · rintro x (rfl | hx)
    · norm_num
    · exact (hin x hx).2
  · rintro y ((rfl | hy) | rfl)
    · norm_num
    · exact ⟨by linarith [(hin y hy).1], by linarith [(hin y hy).2]⟩
    · norm_num

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- At every height the legs on one side of a drawn block follow each other in the right half. -/
theorem pairwise_legs (top : Bool) (l : List (C × Bool)) (h : ℝ) :
    (List.ofFn fun i => legShape top (rowPos l i) h).Pairwise (· < ·) ∧
      ∀ y ∈ List.ofFn (fun i => legShape top (rowPos l i) h), y ∈ Ioo (1 / 2 : ℝ) 1 :=
  ⟨List.pairwise_ofFn.2 fun _ _ hij => strictMono_legShape top h (strictMono_rowPos l hij),
    fun y hy => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact legShape_mem top (rowPos_mem l i) h⟩

/-- The drawn row is increasing at every height on every side, and at the bases. -/
theorem isIncreasing_drawn (L : Fin m → CouponBlock C) :
    (∀ h, (drawn L).IsIncreasing (lowSlots L) h ∧ (drawn L).IsIncreasing (midSlots L) h ∧
      (drawn L).IsIncreasing (highSlots L) h) ∧
      (drawn L).IsIncreasing (bottomSlots L) (1 / 3) ∧
      (drawn L).IsIncreasing (topSlots L) (2 / 3) := by
  have key : ∀ (h : ℝ) (mid : Fin m → List (Slot L)) (r : Fin m → List ℝ),
      (∀ k, (mid k).map (fun s => (drawn L).position s h) = (r k).map (blockPlace k)) →
      (∀ k, (r k).Pairwise (· < ·) ∧ ∀ y ∈ r k, y ∈ Ioo (1 / 2 : ℝ) 1) →
      (drawn L).IsIncreasing ((List.finRange m).flatMap (blockSlots mid)) h := by
    intro h mid r hr hr'
    refine isIncreasing_flatMap _ h mid
      (fun k => (List.ofFn fun i => rowPos (L k).through i / 2) ++ r k) (fun k => ?_)
      (fun k => (pairwise_through_append _ (hr' k).1 (hr' k).2).1)
      (fun k => (pairwise_through_append _ (hr' k).1 (hr' k).2).2)
    simp only [blockSlots, List.map_append, hr, List.map_ofFn]
    rfl
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine key h _ (fun k => List.ofFn fun i => legShape false (rowPos (L k).below i) h)
      (fun k => ?_) fun k => pairwise_legs false _ h
    simp only [List.map_ofFn]
    rfl
  · refine key h _ (fun _ => [5 / 8, 7 / 8]) (fun k => rfl) fun k => ⟨?_, ?_⟩
    · norm_num
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl) <;> norm_num
  · refine key h _ (fun k => List.ofFn fun i => legShape true (rowPos (L k).above i) h)
      (fun k => ?_) fun k => pairwise_legs true _ h
    simp only [List.map_ofFn]
    rfl
  · refine key _ _ (fun k => [(5 / 8 : ℝ)] ++ (List.ofFn fun i => 5 / 8 + rowPos (L k).below i / 4)
      ++ [(7 / 8 : ℝ)]) (fun k => ?_) fun k => pairwise_edges _
    simp only [List.map_append, List.map_ofFn]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl (congrArg List.ofFn (funext fun i => ?_))) rfl
    exact congrArg (blockPlace k) (legShape_base false _)
  · refine key _ _ (fun k => [(5 / 8 : ℝ)] ++ (List.ofFn fun i => 5 / 8 + rowPos (L k).above i / 4)
      ++ [(7 / 8 : ℝ)]) (fun k => ?_) fun k => pairwise_edges _
    simp only [List.map_append, List.map_ofFn]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl (congrArg List.ofFn (funext fun i => ?_))) rfl
    exact congrArg (blockPlace k) (legShape_base true _)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a planar ribbon under a planar map that keeps the heights increasing. -/
theorem map_planarFigure {G : ℝ → ℝ → ℝ} {υ f f' : ℝ → ℝ}
    (hG : Differentiable ℝ fun q : ℝ × ℝ => G q.1 q.2) (hυ : Differentiable ℝ υ)
    (hpos : ∀ h, 0 < deriv υ h) (hf : Differentiable ℝ f) (hf' : Differentiable ℝ f')
    (e : ∀ h, f' (υ h) = G h (f h)) (I : Set ℝ) (a : C × Bool) :
    (planarFigure I f a).map (planarMap G υ) = planarFigure (υ '' I) f' a :=
  curveFigureOn_map_planarMap hG hυ _ _ hf differentiable_fun_id
    (fun s _ => by rw [deriv_id'', mul_one]; exact hpos s)
    fun s _ => ⟨hf' _, .of_forall e⟩

/-- A morphism between the objects of two lists of signed colours colours a coupon between rows
with these entries. -/
theorem exists_coupon_arrow (U V : FreeMonoidalCategory (C × Bool)) {a b : List (C × Bool)}
    (hU : RibbonDiagramB.ends U = a) (hV : RibbonDiagramB.ends V = b)
    (g : tensorList (a.map signedObj) ⟶ tensorList (b.map signedObj)) :
    ∃ f : RibbonDiagramB.obj U ⟶ RibbonDiagramB.obj V,
      Arrow.mk ((RibbonDiagramB.rowIso U).hom ≫ f ≫ (RibbonDiagramB.rowIso V).inv) =
        Arrow.mk g := by
  have eU : tensorList (RibbonDiagramB.endObjs U) = tensorList (a.map signedObj) := by
    rw [RibbonDiagramB.endObjs_eq_map, hU]
  have eV : tensorList (b.map signedObj) = tensorList (RibbonDiagramB.endObjs V) := by
    rw [RibbonDiagramB.endObjs_eq_map, hV]
  refine ⟨(RibbonDiagramB.rowIso U).inv ≫ (eqToHom eU ≫ g ≫ eqToHom eV) ≫
    (RibbonDiagramB.rowIso V).hom, ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  exact Arrow.ext eU eV.symm (by simp)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The entries of the row of a list. -/
theorem rowEnd_listRow (l : List (C × Bool)) (i : Fin l.length) :
    rowEnd (listRow l) (Fin.cast (congrArg List.length (RibbonDiagramB.ends_listRow l)).symm i) =
      l.get i := by
  simp [rowEnd, RibbonDiagramB.ends_listRow]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Ribbons over the entries of the row of a list, indexed by the list. -/
theorem exists_rowY_iff (l : List (C × Bool)) {p : ℝ → C × Bool → Prop} :
    (∃ j, p (rowY (listRow l) j) (rowEnd (listRow l) j)) ↔ ∃ i, p (rowPos l i) (l.get i) := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨Fin.cast (congrArg List.length (RibbonDiagramB.ends_listRow l)) j, ?_⟩
    rwa [← rowEnd_listRow]
  · rintro ⟨i, hi⟩
    exact ⟨_, by rw [rowEnd_listRow]; exact hi⟩

/-- **Every shape is drawn.** -/
theorem exists_figure_eq_drawn : ∀ {m : ℕ} (L : Fin m → CouponBlock C),
    ∃ (Z₁ Z₂ : FreeMonoidalCategory (C × Bool)) (D : RibbonDiagramB C Z₁ Z₂),
      RibbonDiagramB.figure D = (drawn L).figure 0 (1 / 3) (2 / 3) 1 := by
  intro m
  induction m with
  | zero =>
    intro L
    refine ⟨_, _, RibbonDiagramB.id FreeMonoidalCategory.unit, ?_⟩
    refine Prod.ext (Set.ext fun z => iff_of_false ?_ ?_)
      ((range_eq_empty _).symm.trans rfl)
    · rintro ⟨a, ha, -⟩
      exact ha
    · rintro (⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩) <;> exact k.elim0
  | succ m ih =>
    intro L
    obtain ⟨Z₁, Z₂, D', hD'⟩ := ih fun k => L k.succ
    obtain ⟨f, hf⟩ := exists_coupon_arrow _ _ (RibbonDiagramB.ends_listRow (L 0).below)
      (RibbonDiagramB.ends_listRow (L 0).above) (L 0).coupon
    refine ⟨_, _, ((RibbonDiagramB.id (listRow (L 0).through)).tensor
      (RibbonDiagramB.coupon _ _ f)).tensor D', ?_⟩
    have e : ∀ {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} (S : RibbonDiagramB C X₁ Y₁)
        (S' : RibbonDiagramB C X₂ Y₂), (S.tensor S').figure =
          S.figure.map (planarMap (fun _ y => y / 2) fun h => h) ⊔
            S'.figure.map (planarMap (fun _ y => 1 / 2 + y / 2) fun h => h) := by
      intro X₁ Y₁ X₂ Y₂ S S'
      rw [← RibbonDiagramB.tube_lHalf_eq, ← RibbonDiagramB.tube_rHalf_eq]
      rfl
    have h0 : ∀ (I : Set ℝ) (g : ℝ → ℝ) (hg : Differentiable ℝ g) (a : C × Bool),
        (planarFigure I g a).map (planarMap (fun _ y => y / 2) fun h => h) =
          planarFigure I (fun h => blockPlace 0 (g h)) a := by
      intro I g hg a
      rw [map_planarFigure (f' := fun h => blockPlace 0 (g h)) (by fun_prop) differentiable_fun_id
        (by simp) hg ((contDiff_blockPlace 0).differentiable (by simp) |>.comp hg)
        fun h => blockPlace_zero _, image_id']
    have hs : ∀ (I : Set ℝ) (k : ℕ) (g : ℝ → ℝ) (hg : Differentiable ℝ g) (a : C × Bool),
        (planarFigure I (fun h => blockPlace k (g h)) a).map
            (planarMap (fun _ y => 1 / 2 + y / 2) fun h => h) =
          planarFigure I (fun h => blockPlace (k + 1) (g h)) a := by
      intro I k g hg a
      rw [map_planarFigure (f := fun h => blockPlace k (g h))
        (f' := fun h => blockPlace (k + 1) (g h)) (by fun_prop)
        differentiable_fun_id (by simp)
        (((contDiff_blockPlace k).differentiable (by simp)).comp hg :
          Differentiable ℝ fun h => blockPlace k (g h))
        ((contDiff_blockPlace _).differentiable (by simp) |>.comp hg)
        fun h => blockPlace_succ k _, image_id']
    refine Prod.ext ?_ ?_
    · ext z
      rw [e]
      simp only [Prod.fst_sup, sup_eq_union, mem_union, Figure.map, hD']
      simp only [RowPicture.figure, drawn, mem_ofPred_eq, mem_image,
        RibbonDiagramB.mem_figure_id_tensor_coupon_iff]
      have hl := fun top y => (RibbonDiagramB.contDiff_legShape top y).differentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      constructor
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · rcases hw with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
          · obtain ⟨i, hi⟩ := (exists_rowY_iff _
              (p := fun y a => w ∈ (planarFigure (Icc 0 1) (fun _ => y / 2) a).1)).1 ⟨j, hj⟩
            refine Or.inl ⟨0, i, ?_⟩
            exact (h0 _ _ (differentiable_const _) _).le.1 (mem_image_of_mem _ hi)
          · obtain ⟨i, hi⟩ := (exists_rowY_iff _
              (p := fun y a => w ∈ (planarFigure (Icc 0 (1 / 3)) (legShape false y) a).1)).1
                ⟨j, hj⟩
            refine Or.inr (Or.inl ⟨0, i, ?_⟩)
            exact (h0 _ _ (hl _ _) _).le.1 (mem_image_of_mem _ hi)
          · obtain ⟨i, hi⟩ := (exists_rowY_iff _
              (p := fun y a => w ∈ (planarFigure (Icc (2 / 3) 1) (legShape true y) a).1)).1
                ⟨j, hj⟩
            refine Or.inr (Or.inr ⟨0, i, ?_⟩)
            exact (h0 _ _ (hl _ _) _).le.1 (mem_image_of_mem _ hi)
        · rcases hw with ⟨k, i, hi⟩ | ⟨k, i, hi⟩ | ⟨k, i, hi⟩
          · refine Or.inl ⟨k.succ, i, ?_⟩
            exact (hs _ _ _ (differentiable_const _) _).le.1 (mem_image_of_mem _ hi)
          · refine Or.inr (Or.inl ⟨k.succ, i, ?_⟩)
            exact (hs _ _ _ (hl _ _) _).le.1 (mem_image_of_mem _ hi)
          · refine Or.inr (Or.inr ⟨k.succ, i, ?_⟩)
            exact (hs _ _ _ (hl _ _) _).le.1 (mem_image_of_mem _ hi)
      · rintro (⟨k, i, hi⟩ | ⟨k, i, hi⟩ | ⟨k, i, hi⟩) <;> revert i <;>
          refine Fin.cases ?_ (fun k => ?_) k <;> intro i hi
        · obtain ⟨w, hw, rfl⟩ := (h0 _ _ (differentiable_const _) _).ge.1 hi
          exact Or.inl ⟨w, Or.inl ((exists_rowY_iff _
            (p := fun y a => w ∈ (planarFigure (Icc 0 1) (fun _ => y / 2) a).1)).2 ⟨i, hw⟩), rfl⟩
        · obtain ⟨w, hw, rfl⟩ := (hs _ _ _ (differentiable_const _) _).ge.1 hi
          exact Or.inr ⟨w, Or.inl ⟨k, i, hw⟩, rfl⟩
        · obtain ⟨w, hw, rfl⟩ := (h0 _ _ (hl _ _) _).ge.1 hi
          exact Or.inl ⟨w, Or.inr (Or.inl ((exists_rowY_iff _
            (p := fun y a => w ∈ (planarFigure (Icc 0 (1 / 3)) (legShape false y) a).1)).2
              ⟨i, hw⟩)), rfl⟩
        · obtain ⟨w, hw, rfl⟩ := (hs _ _ _ (hl _ _) _).ge.1 hi
          exact Or.inr ⟨w, Or.inr (Or.inl ⟨k, i, hw⟩), rfl⟩
        · obtain ⟨w, hw, rfl⟩ := (h0 _ _ (hl _ _) _).ge.1 hi
          exact Or.inl ⟨w, Or.inr (Or.inr ((exists_rowY_iff _
            (p := fun y a => w ∈ (planarFigure (Icc (2 / 3) 1) (legShape true y) a).1)).2
              ⟨i, hw⟩)), rfl⟩
        · obtain ⟨w, hw, rfl⟩ := (hs _ _ _ (hl _ _) _).ge.1 hi
          exact Or.inr ⟨w, Or.inr (Or.inr ⟨k, i, hw⟩), rfl⟩
    · rw [e]
      simp only [Prod.snd_sup, sup_eq_union, Figure.map, hD',
        RibbonDiagramB.figure_id_tensor_coupon_snd, hf, image_singleton, RowPicture.figure,
        ← range_comp]
      ext w
      simp only [mem_union, mem_singleton_iff, mem_range, Fin.exists_fin_succ, eq_comm (a := w)]
      refine or_congr (Eq.congr_left (Prod.ext (funext fun q => ?_) rfl))
        (exists_congr fun k => Eq.congr_left (Prod.ext (funext fun q => ?_) rfl))
      · simp only [Function.comp_apply, domRestrict_apply, planarMap, square, drawn,
          Fin.val_zero, blockPlace_zero]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp; try ring)
      · simp only [Function.comp_apply, domRestrict_apply, planarMap, square, drawn,
          Fin.val_succ, blockPlace_succ]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        ring

/-- **Every shape is the shape of a drawn row**, stretched over the heights from
`2 * bot - top` to `2 * top - bot`, constant beyond. -/
theorem exists_drawn (L : Fin m → CouponBlock C) {bot top : ℝ} (h : bot < top) :
    ∃ (Z₁ Z₂ : FreeMonoidalCategory (C × Bool)) (D : RibbonDiagramB C Z₁ Z₂) (P : RowPicture L),
      (∀ lo hi, lo < bot → top < hi → P.IsOrdered lo bot top hi) ∧
      (∀ s x, x ≤ 2 * bot - top → ∀ y, y ≤ 2 * bot - top → P.position s x = P.position s y) ∧
      (∀ s x, 2 * top - bot ≤ x → ∀ y, 2 * top - bot ≤ y → P.position s x = P.position s y) ∧
      RibbonDiagramB.figure D = (P.figure (2 * bot - top) bot top (2 * top - bot)).map
        (heightMap fun x => (x - (2 * bot - top)) / (3 * (top - bot))) := by
  obtain ⟨Z₁, Z₂, D, hD⟩ := exists_figure_eq_drawn L
  set a := 2 * bot - top with ha
  set lam : ℝ → ℝ := fun x => (x - a) / (3 * (top - bot)) with hlam
  have hL : 0 < 3 * (top - bot) := by linarith
  have hlamd : ContDiff ℝ ∞ lam := (contDiff_id.sub contDiff_const).div_const _
  have hlamm : StrictMono lam := fun x y hxy => div_lt_div_of_pos_right (by linarith) hL
  have hval : ∀ (x v : ℝ), x - a = 3 * (top - bot) * v → lam x = v := fun x v hx => by
    rw [hlam]
    dsimp only
    rw [div_eq_iff hL.ne', hx, mul_comm]
  have v0 : lam a = 0 := hval a 0 (by ring)
  have v1 : lam bot = 1 / 3 := hval bot _ (by rw [ha]; ring)
  have v2 : lam top = 2 / 3 := hval top _ (by rw [ha]; ring)
  have v3 : lam (2 * top - bot) = 1 := hval _ _ (by rw [ha]; ring)
  let P : RowPicture L :=
    { left := (drawn L).left
      right := (drawn L).right
      through := fun k i x => (drawn L).through k i (lam x)
      below := fun k i x => (drawn L).below k i (lam x)
      above := fun k i x => (drawn L).above k i (lam x) }
  have hP : ∀ s x, P.position s x = (drawn L).position s (lam x) := fun s x => by
    cases s <;> rfl
  have hinc : ∀ l x, P.IsIncreasing l x ↔ (drawn L).IsIncreasing l (lam x) := fun l x => by
    simp only [IsIncreasing, hP]
  obtain ⟨hi₁, hi₂, hi₃⟩ := isIncreasing_drawn L
  refine ⟨Z₁, Z₂, D, P, fun lo hi hlo hhi => ⟨hlo, h, hhi, fun s => ?_,
    fun x _ => (hinc _ x).2 (hi₁ _).1, fun x _ => (hinc _ x).2 (hi₁ _).2.1,
    fun x _ => (hinc _ x).2 (hi₁ _).2.2, (hinc _ _).2 (v1 ▸ hi₂), (hinc _ _).2 (v2 ▸ hi₃)⟩,
    fun s x hx y hy => ?_, fun s x hx y hy => ?_, ?_⟩
  · rw [funext (hP s)]
    exact (contDiff_drawn_position L s).comp hlamd
  · rw [hP, hP]
    exact drawn_position_const L s
      (Or.inl ⟨v0 ▸ hlamm.monotone hx, v0 ▸ hlamm.monotone hy⟩)
  · rw [hP, hP]
    exact drawn_position_const L s
      (Or.inr ⟨v3 ▸ hlamm.monotone hx, v3 ▸ hlamm.monotone hy⟩)
  · rw [hD]
    have hmap : heightMap lam = planarMap (fun _ y => y) lam := rfl
    have hfig : ∀ {g : ℝ → ℝ} (_ : ContDiff ℝ ∞ g) (p q : ℝ) (b : C × Bool),
        (planarFigure (Icc p q) (fun x => g (lam x)) b).map (heightMap lam) =
          planarFigure (Icc (lam p) (lam q)) g b := by
      intro g hg p q b
      rw [hmap, map_planarFigure (f := fun x => g (lam x)) (f' := g) (by fun_prop)
        (hlamd.differentiable (by simp))
        (fun x => ?_) ((hg.comp hlamd).differentiable (by simp)) (hg.differentiable (by simp))
        fun x => rfl]
      · congr 1
        ext u
        simp only [mem_image, mem_Icc]
        constructor
        · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
          exact ⟨hlamm.monotone h1, hlamm.monotone h2⟩
        · intro hu
          have hx : lam (a + 3 * (top - bot) * u) = u := hval _ _ (by ring)
          exact ⟨_, ⟨hlamm.le_iff_le.1 (hu.1.trans_eq hx.symm),
            hlamm.le_iff_le.1 (hx.le.trans hu.2)⟩, hx⟩
      · rw [show deriv lam x = 1 / (3 * (top - bot)) from
          (((hasDerivAt_id x).sub_const a).div_const _).deriv]
        positivity
    have hs := contDiff_drawn_position L
    refine Prod.ext ?_ ?_
    · have e1 : ∀ k i, _ = _ := fun k i =>
        congrArg Prod.fst (hfig (hs (.through k i)) a (2 * top - bot) ((L k).through.get i))
      have e2 : ∀ k i, _ = _ := fun k i =>
        congrArg Prod.fst (hfig (hs (.below k i)) a bot ((L k).below.get i))
      have e3 : ∀ k i, _ = _ := fun k i =>
        congrArg Prod.fst (hfig (hs (.above k i)) top (2 * top - bot) ((L k).above.get i))
      simp only [Figure.map, v0, v1, v2, v3] at e1 e2 e3
      have eset : ∀ (p q r t : ℝ) (Q : RowPicture L), (Q.figure p q r t).1 =
          (⋃ k, ⋃ i, (planarFigure (Icc p t) (Q.through k i) ((L k).through.get i)).1) ∪
          ((⋃ k, ⋃ i, (planarFigure (Icc p q) (Q.below k i) ((L k).below.get i)).1) ∪
            ⋃ k, ⋃ i, (planarFigure (Icc r t) (Q.above k i) ((L k).above.get i)).1) := by
        intro p q r t Q
        ext z
        simp only [RowPicture.figure, mem_ofPred_eq, mem_union, mem_iUnion]
      rw [eset, Figure.map, eset]
      simp only [image_union, image_iUnion]
      exact (congrArg₂ (· ∪ ·) (iUnion_congr fun k => iUnion_congr fun i => e1 k i)
        (congrArg₂ (· ∪ ·) (iUnion_congr fun k => iUnion_congr fun i => e2 k i)
          (iUnion_congr fun k => iUnion_congr fun i => e3 k i))).symm
    · simp only [Figure.map, RowPicture.figure, ← range_comp]
      refine congrArg range (funext fun k => Prod.ext (funext fun q => ?_) rfl)
      simp only [Function.comp_apply, domRestrict_apply, square, heightMap]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show 1 / 3 + (2 / 3 - 1 / 3) * _ = lam _
      rw [hval (v := 1 / 3 + (2 / 3 - 1 / 3) * q.1.2)]
      rw [ha]
      ring

end RowPicture

end RibbonGraphB

end
