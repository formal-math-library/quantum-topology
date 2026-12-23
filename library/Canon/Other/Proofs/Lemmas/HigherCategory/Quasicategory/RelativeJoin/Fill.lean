import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeJoin.MapsFrom

/-!
# Filling joins with a simplicial set relative to a part

Values on the boundary of the join of a simplicial set with `⦋n⦌`, and on the whole join over a
subcomplex, extend over the join as soon as they extend over the cylinder that collapses onto it.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.RelativeJoin

variable {n : ℕ}

/-- A map into a join which misses a vertex on the right. -/
def MissesRight {a b : SimplexCategory} (y : b ⟶ joinObj n a) : Prop :=
  ∃ i, ∀ t, y.toOrderHom t ≠ right i

theorem MissesRight.comp {a b b' : SimplexCategory} {y : b ⟶ joinObj n a} (h : MissesRight y)
    (g : b' ⟶ b) : MissesRight (g ≫ y) :=
  h.imp fun _ hi t ↦ hi (g.toOrderHom t)

theorem MissesRight.comp_joinMap {a a' b : SimplexCategory} {y : b ⟶ joinObj n a}
    (h : MissesRight y) (f : a ⟶ a') : MissesRight (y ≫ joinMap n f) :=
  h.imp fun i hi t ↦ by
    show joinFun f (y.toOrderHom t) ≠ right i
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a.len) (n := n) (y.toOrderHom t)
    · rw [hj, joinFun_left]
      exact left_ne_right _ _
    · rw [hj, joinFun_right]
      exact fun e ↦ hi t (hj.trans (congrArg right (right_injective e)))

theorem missesRight_leftIncl (a : SimplexCategory) : MissesRight (leftIncl n a) :=
  ⟨0, fun _ ↦ left_ne_right _ _⟩

/-- Values on the boundary of the joins of the simplices of `K` with `⦋n⦌`. -/
structure Boundary (K Y : SSet.{u}) (n : ℕ) where
  /-- The value at a simplex of the boundary. -/
  val {a b : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj n a) (h : MissesRight y) :
    Y.obj (op b)
  val_comp {a b b' : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj n a) (h : MissesRight y)
    (g : b' ⟶ b) : val κ (g ≫ y) (h.comp g) = Y.map g.op (val κ y h)
  val_map {a a' b : SimplexCategory} (f : a ⟶ a') (κ : K.obj (op a')) (y : b ⟶ joinObj n a)
    (h : MissesRight y) : val (K.map f.op κ) y h = val κ (y ≫ joinMap n f) (h.comp_joinMap f)

variable {K Y : SSet.{u}}

theorem Boundary.val_congr (bd : Boundary K Y n) {a b : SimplexCategory} (κ : K.obj (op a))
    {y y' : b ⟶ joinObj n a} (e : y = y') (h : MissesRight y) (h' : MissesRight y') :
    bd.val κ y h = bd.val κ y' h' := by
  subst e
  rfl

/-- The diagram on the left of boundary values. -/
def Boundary.diagram (bd : Boundary K Y n) : K ⟶ Y where
  app a := ↾fun κ ↦ bd.val (a := a.unop) κ (leftIncl n a.unop) (missesRight_leftIncl _)
  naturality a a' g := ConcreteCategory.hom_ext _ _ fun κ ↦ by
    show bd.val (K.map g.unop.op κ) _ _ = Y.map g.unop.op (bd.val (a := a.unop) κ _ _)
    rw [bd.val_map, ← bd.val_comp]
    exact bd.val_congr _ (leftIncl_comp g.unop) _ _

variable (n) in
/-- The simplicial set of simplices of the joins with `⦋n⦌`. -/
abbrev joinShift (Y : SSet.{u}) : SSet.{u} := (joinFunctor n).op ⋙ Y

/-- A chain with values as a map of simplices. -/
def chainHom {m N : ℕ} (φ : Pos m n → Fin (N + 1)) (hφ : ∀ {z z'}, z ≤ z' → φ z ≤ φ z')
    {k : SimplexCategoryᵒᵖ} (x : Chain m n k) : k.unop ⟶ ⦋N⦌ :=
  SimplexCategory.Hom.mk ⟨fun t ↦ φ (vert x t), fun _ _ h ↦ hφ (vert_mono x h)⟩

/-- A chain folded onto the join with level `0` on the left. -/
abbrev foldFirstHom {a : SimplexCategory} {k : SimplexCategoryᵒᵖ} (x : Chain a.len n k) :
    k.unop ⟶ joinObj n a :=
  chainHom Pos.foldFirst Pos.foldFirst_mono x

/-- A chain folded onto the join with both upper levels on the left. -/
abbrev foldBothHom {a : SimplexCategory} {k : SimplexCategoryᵒᵖ} (x : Chain a.len n k) :
    k.unop ⟶ joinObj n a :=
  chainHom Pos.foldBoth Pos.foldBoth_mono x

/-- The left coordinates of a chain. -/
abbrev coordHom {a : SimplexCategory} {k : SimplexCategoryᵒᵖ} (x : Chain a.len n k) :
    k.unop ⟶ a :=
  chainHom Pos.coord Pos.coord_mono x

/-- The values of a chain. -/
abbrev valueHom {m : ℕ} {k : SimplexCategoryᵒᵖ} (x : Chain m n k) : k.unop ⟶ ⦋n⦌ :=
  chainHom Pos.value Pos.value_mono x

/-- The levels of a chain. -/
abbrev levelHom {m : ℕ} {k : SimplexCategoryᵒᵖ} (x : Chain m n k) : k.unop ⟶ ⦋1⦌ :=
  chainHom Pos.level Pos.level_mono x

theorem foldFirst_mapPos {a b : SimplexCategory} (f : a ⟶ b) (z : Pos a.len n) :
    Pos.foldFirst (Pos.mapPos f z) = joinFun f (Pos.foldFirst z) := by
  cases z with
  | up j i e =>
    simp only [Pos.mapPos, Pos.foldFirst]
    split_ifs
    exacts [(joinFun_left f j).symm, (joinFun_right f i).symm]
  | bot i => exact (joinFun_right f i).symm

theorem foldBoth_mapPos {a b : SimplexCategory} (f : a ⟶ b) (z : Pos a.len n) :
    Pos.foldBoth (Pos.mapPos f z) = joinFun f (Pos.foldBoth z) := by
  cases z with
  | up j i e => exact (joinFun_left f j).symm
  | bot i => exact (joinFun_right f i).symm

theorem foldFirstHom_move {a b : SimplexCategory} (f : a ⟶ b) {k : SimplexCategoryᵒᵖ}
    (x : Chain a.len n k) :
    foldFirstHom (moveChain f x) = foldFirstHom x ≫ joinMap n f :=
  hom_ext fun t ↦ foldFirst_mapPos f (vert x t)

theorem foldBothHom_move {a b : SimplexCategory} (f : a ⟶ b) {k : SimplexCategoryᵒᵖ}
    (x : Chain a.len n k) :
    foldBothHom (moveChain f x) = foldBothHom x ≫ joinMap n f :=
  hom_ext fun t ↦ foldBoth_mapPos f (vert x t)

theorem valueHom_move {a b : SimplexCategory} (f : a ⟶ b) {k : SimplexCategoryᵒᵖ}
    (x : Chain a.len n k) : valueHom (moveChain f x) = valueHom x :=
  hom_ext fun t ↦ by
    show (Pos.mapPos f (vert x t)).value = (vert x t).value
    cases vert x t <;> rfl

theorem levelHom_move {a b : SimplexCategory} (f : a ⟶ b) {k : SimplexCategoryᵒᵖ}
    (x : Chain a.len n k) : levelHom (moveChain f x) = levelHom x :=
  hom_ext fun t ↦ by
    show (Pos.mapPos f (vert x t)).level = (vert x t).level
    cases vert x t <;> rfl

theorem coordHom_move {a b : SimplexCategory} (f : a ⟶ b) {k : SimplexCategoryᵒᵖ}
    (x : Chain a.len n k) (h : x ∈ (topChains a.len n).obj k) :
    coordHom (moveChain f x) = coordHom x ≫ f :=
  hom_ext fun t ↦ by
    show (Pos.mapPos f (vert x t)).coord = f.toOrderHom (vert x t).coord
    have := h t
    revert this
    cases vert x t
    exacts [fun _ ↦ rfl, fun h ↦ absurd trivial h]

theorem foldFirstHom_top {a : SimplexCategory} {k : SimplexCategoryᵒᵖ} (x : Chain a.len n k)
    (h : x ∈ (topChains a.len n).obj k) :
    foldFirstHom x = collapse (valueHom x) (levelHom x) ≫ joinMap n (coordHom x) :=
  hom_ext fun t ↦ by
    show Pos.foldFirst (vert x t) = joinFun (coordHom x)
      (if (vert x t).level = 0 then left t else right (vert x t).value)
    split_ifs with hl
    · rw [joinFun_left]
      show _ = left (vert x t).coord
      have := h t
      revert this hl
      cases vert x t
      exacts [fun hl _ ↦ if_pos hl, fun _ h ↦ absurd trivial h]
    · rw [joinFun_right]
      revert hl
      cases vert x t
      exacts [fun hl ↦ if_neg hl, fun _ ↦ rfl]

theorem missesRight_foldFirst {a : SimplexCategory} {k : SimplexCategoryᵒᵖ}
    {x : Chain a.len n k} (h : x ∈ (missChains a.len n).obj k) : MissesRight (foldFirstHom x) :=
  h.imp fun i hi t ↦ by
    show Pos.foldFirst (vert x t) ≠ right i
    have := hi t
    revert this
    cases vert x t with
    | up j v e =>
      intro hv
      simp only [Pos.foldFirst]
      split_ifs
      exacts [left_ne_right _ _, fun e ↦ hv (right_injective e)]
    | bot v => exact fun hv e ↦ hv (right_injective e)

theorem missesRight_foldBoth {a : SimplexCategory} {k : SimplexCategoryᵒᵖ}
    {x : Chain a.len n k} (h : x ∈ (missLowChains a.len n).obj k) :
    MissesRight (foldBothHom x) :=
  h.imp fun i hi t ↦ by
    show Pos.foldBoth (vert x t) ≠ right i
    have := hi t
    revert this
    cases vert x t with
    | up j v e => exact fun _ ↦ left_ne_right _ _
    | bot v => exact fun hv e ↦ hv id (right_injective e)

theorem missesRight_foldBoth_top {a : SimplexCategory} {k : SimplexCategoryᵒᵖ}
    {x : Chain a.len n k} (h : x ∈ (topChains a.len n).obj k) : MissesRight (foldBothHom x) :=
  ⟨0, fun t ↦ by
    show Pos.foldBoth (vert x t) ≠ right 0
    have := h t
    revert this
    cases vert x t with
    | up j v e => exact fun _ ↦ left_ne_right _ _
    | bot v => exact fun hv ↦ absurd trivial hv⟩

/-- A chain with level `1` moved to level `0`. -/
abbrev lowerChain {m : ℕ} {k : SimplexCategoryᵒᵖ} (x : Chain m n k) : Chain m n k :=
  (nerveMap (show Monotone (Pos.lowerLevel : Pos m n → Pos m n) from
    fun _ _ h ↦ Pos.lowerLevel_mono h).functor).app k x

theorem moveChain_lowerChain {a b : SimplexCategory} (f : a ⟶ b) {k : SimplexCategoryᵒᵖ}
    (x : Chain a.len n k) : moveChain f (lowerChain x) = lowerChain (moveChain f x) :=
  chain_ext fun t ↦ by
    show Pos.mapPos f (Pos.lowerLevel (vert x t)) = Pos.lowerLevel (Pos.mapPos f (vert x t))
    cases vert x t <;> rfl

/-- The chain of the join in the cylinder. -/
def joinChain (a : SimplexCategory) : Chain a.len n (op (joinObj n a)) :=
  (show Monotone (Pos.ofJoin : Fin (a.len + n + 1 + 1) → Pos a.len n) from
    fun _ _ h ↦ Pos.ofJoin_mono h).functor

theorem moveChain_joinChain {a b : SimplexCategory} (f : a ⟶ b) :
    moveChain f (joinChain (n := n) a) = (nerve _).map (joinMap n f).op (joinChain b) :=
  chain_ext fun t ↦ by
    show Pos.mapPos f (Pos.ofJoin t) = Pos.ofJoin (joinFun f t)
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := n) t
    · rw [Pos.ofJoin_left, joinFun_left, Pos.ofJoin_left]; rfl
    · rw [Pos.ofJoin_right, joinFun_right, Pos.ofJoin_right]; rfl

/-- The data from which a join is filled. -/
structure Datum (K Y : SSet.{u}) (n : ℕ) (A : K.Subcomplex) where
  /-- The values on the boundary. -/
  boundary : Boundary K Y n
  /-- The values over the subcomplex. -/
  onPart : (A : SSet.{u}) ⟶ joinShift n Y
  onPart_boundary {a b : SimplexCategory} (κ : (A : SSet.{u}).obj (op a)) (y : b ⟶ joinObj n a)
    (h : MissesRight y) : boundary.val κ.1 y h = Y.map y.op (onPart.app (op a) κ)
  /-- The cone point. -/
  apex : Δ[n] ⟶ Y
  /-- The map of the cylinder. -/
  cylinder : (K ⊗ Δ[n]) ⊗ Δ[1] ⟶ Y
  ι₀_cylinder : SSet.ι₀ ≫ cylinder = fst _ _ ≫ boundary.diagram
  ι₁_cylinder : SSet.ι₁ ≫ cylinder = snd _ _ ≫ apex
  cylinder_boundary {a : SimplexCategory} (κ : K.obj (op a)) (s : a ⟶ ⦋n⦌) (t : a ⟶ ⦋1⦌)
    (h : MissesRight (collapse s t)) : (∃ i, ∀ p, s.toOrderHom p ≠ i) →
      cylinder.app (op a) ((κ, SSet.stdSimplex.objEquiv.symm s), SSet.stdSimplex.objEquiv.symm t) =
        boundary.val κ (collapse s t) h
  cylinder_part {a : SimplexCategory} (κ : (A : SSet.{u}).obj (op a)) (s : a ⟶ ⦋n⦌)
    (t : a ⟶ ⦋1⦌) :
      cylinder.app (op a) ((κ.1, SSet.stdSimplex.objEquiv.symm s),
          SSet.stdSimplex.objEquiv.symm t) =
        Y.map (collapse s t).op (onPart.app (op a) κ)

namespace Datum

variable {A : K.Subcomplex} (d : Datum K Y n A)

/-- The cylinder at a simplex, a value and a level. -/
def cyl {a : SimplexCategory} (κ : K.obj (op a)) (s : a ⟶ ⦋n⦌) (t : a ⟶ ⦋1⦌) : Y.obj (op a) :=
  d.cylinder.app (op a) ((κ, SSet.stdSimplex.objEquiv.symm s), SSet.stdSimplex.objEquiv.symm t)

/-- The apex at a value. -/
def point {a : SimplexCategory} (s : a ⟶ ⦋n⦌) : Y.obj (op a) :=
  d.apex.app (op a) (SSet.stdSimplex.objEquiv.symm s)

theorem cyl_map {a b : SimplexCategory} (g : a ⟶ b) (κ : K.obj (op b)) (s : b ⟶ ⦋n⦌)
    (t : b ⟶ ⦋1⦌) : d.cyl (K.map g.op κ) (g ≫ s) (g ≫ t) = Y.map g.op (d.cyl κ s t) :=
  NatTrans.naturality_apply d.cylinder g.op
    ((((κ, SSet.stdSimplex.objEquiv.symm s) : (K ⊗ Δ[n]).obj (op b)),
      SSet.stdSimplex.objEquiv.symm t) : ((K ⊗ Δ[n]) ⊗ Δ[1]).obj (op b))

theorem point_map {a b : SimplexCategory} (g : a ⟶ b) (s : b ⟶ ⦋n⦌) :
    d.point (g ≫ s) = Y.map g.op (d.point s) :=
  NatTrans.naturality_apply d.apex g.op (SSet.stdSimplex.objEquiv.symm s)

theorem cyl_one {a : SimplexCategory} (κ : K.obj (op a)) (s : a ⟶ ⦋n⦌) :
    d.cyl κ s (SimplexCategory.const a ⦋1⦌ 1) = d.point s :=
  ConcreteCategory.congr_hom (NatTrans.congr_app d.ι₁_cylinder (op a))
    ((κ, SSet.stdSimplex.objEquiv.symm s) : (K ⊗ Δ[n]).obj (op a))

theorem cyl_zero {a : SimplexCategory} (κ : K.obj (op a)) (s : a ⟶ ⦋n⦌) :
    d.cyl κ s (SimplexCategory.const a ⦋1⦌ 0) =
      d.boundary.val κ (leftIncl n a) (missesRight_leftIncl a) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app d.ι₀_cylinder (op a))
    ((κ, SSet.stdSimplex.objEquiv.symm s) : (K ⊗ Δ[n]).obj (op a))

theorem val_rightIncl {a b : SimplexCategory} (κ : K.obj (op a)) (s : b ⟶ ⦋n⦌)
    (hs : ∃ i, ∀ p, s.toOrderHom p ≠ i) (h : MissesRight (s ≫ rightIncl n a)) :
    d.boundary.val κ (s ≫ rightIncl n a) h = d.point s := by
  let f := SimplexCategory.const b a 0
  have h₁ : MissesRight (collapse s (SimplexCategory.const b ⦋1⦌ 1)) := by
    rw [collapse_one]
    exact hs.imp fun i hi t e ↦ hi t (right_injective e)
  refine Eq.trans ?_ ((d.cylinder_boundary (K.map f.op κ) s _ h₁ hs).symm.trans (d.cyl_one _ s))
  rw [d.boundary.val_map]
  refine d.boundary.val_congr κ ?_ _ _
  rw [collapse_one, Category.assoc, rightIncl_comp]

/-- A natural family of maps on the cylinders with the values prescribed in the first stage. -/
structure IsFirstStage (g : K ⟶ mapsFrom (cylinders n) Y) : Prop where
  top {a : SimplexCategory} (κ : K.obj (op a)) {k} (x : Chain a.len n k)
    (h : x ∈ (topChains a.len n).obj k) :
      (g.app (op a) κ).app k ⟨x⟩ = d.cyl (K.map (coordHom x).op κ) (valueHom x) (levelHom x)
  low {a : SimplexCategory} (κ : K.obj (op a)) {k} (x : Chain a.len n k)
    (h : x ∈ (lowChains a.len n).obj k) : (g.app (op a) κ).app k ⟨x⟩ = d.point (valueHom x)
  miss {a : SimplexCategory} (κ : K.obj (op a)) {k} (x : Chain a.len n k)
    (h : x ∈ (missChains a.len n).obj k) : (g.app (op a) κ).app k ⟨x⟩ =
      d.boundary.val κ (foldFirstHom x) (missesRight_foldFirst h)
  part {a : SimplexCategory} (κ : (A : SSet.{u}).obj (op a)) {k} (x : Chain a.len n k) :
    (g.app (op a) κ.1).app k ⟨x⟩ = Y.map (foldFirstHom x).op (d.onPart.app (op a) κ)

/-- The values given in the first stage. -/
def firstValue {a : SimplexCategory} (κ : K.obj (op a)) :
    ∀ (i : Fin 3) (k : SimplexCategoryᵒᵖ) (x : Chain a.len n k),
      x ∈ (firstParts a.len n i).obj k → Y.obj k
  | 0, _, x, _ => d.cyl (K.map (coordHom x).op κ) (valueHom x) (levelHom x)
  | 1, _, x, _ => d.point (valueHom x)
  | 2, _, x, h => d.boundary.val κ (foldFirstHom x) (missesRight_foldFirst h)

theorem firstValue_map {a : SimplexCategory} (κ : K.obj (op a)) (i : Fin 3)
    {k k' : SimplexCategoryᵒᵖ} (g : k ⟶ k') (x : Chain a.len n k) (hx) :
    d.firstValue κ i k' ((nerve _).map g x) ((firstParts a.len n i).map g hx) =
      Y.map g (d.firstValue κ i k x hx) := by
  match i with
  | 0 =>
    refine Eq.trans ?_ (d.cyl_map g.unop (K.map (coordHom x).op κ) (valueHom x) (levelHom x))
    show d.cyl (K.map (g.unop ≫ coordHom x).op κ) _ _ = _
    rw [op_comp, K.map_comp_apply]
    rfl
  | 1 => exact d.point_map g.unop (valueHom x)
  | 2 => exact d.boundary.val_comp κ (foldFirstHom x) (missesRight_foldFirst hx) g.unop

theorem valueHom_notSurjective {m : ℕ} {k : SimplexCategoryᵒᵖ} {x : Chain m n k}
    (h : x ∈ (missChains m n).obj k) : ∃ i, ∀ p, (valueHom x).toOrderHom p ≠ i :=
  h

theorem firstValue_agree {a : SimplexCategory} (κ : K.obj (op a)) (i j : Fin 3)
    (k : SimplexCategoryᵒᵖ) (x : Chain a.len n k) (hi hj) :
    d.firstValue κ i k x hi = d.firstValue κ j k x hj := by
  have h01 : ∀ hi hj, d.firstValue κ 0 k x hi = d.firstValue κ 1 k x hj := fun hi hj ↦ by
    have e : levelHom x = SimplexCategory.const _ _ 1 := hom_ext fun t ↦ by
      show (vert x t).level = 1
      have := hj t
      revert this
      cases vert x t with
      | up j v e =>
        intro he
        exact ((Fin.exists_fin_two.1 ⟨e, rfl⟩).resolve_left he)
      | bot v => exact fun _ ↦ rfl
    show d.cyl _ _ _ = d.point _
    rw [e]
    exact d.cyl_one _ _
  have h02 : ∀ hi hj, d.firstValue κ 0 k x hi = d.firstValue κ 2 k x hj := fun hi hj ↦ by
    have hm : MissesRight (collapse (valueHom x) (levelHom x)) :=
      (valueHom_notSurjective hj).imp fun i hne t ↦ by
        show (if (levelHom x).toOrderHom t = 0 then left t
          else right ((valueHom x).toOrderHom t)) ≠ right i
        split_ifs
        exacts [left_ne_right _ _, fun e ↦ hne t (right_injective e)]
    refine (d.cylinder_boundary _ _ _ hm (valueHom_notSurjective hj)).trans ?_
    rw [d.boundary.val_map]
    exact d.boundary.val_congr κ (foldFirstHom_top x hi).symm _ _
  have h12 : ∀ hi hj, d.firstValue κ 1 k x hi = d.firstValue κ 2 k x hj := fun hi hj ↦ by
    have e : foldFirstHom x = valueHom x ≫ rightIncl n a := hom_ext fun t ↦ by
      show Pos.foldFirst (vert x t) = right (vert x t).value
      have := hi t
      revert this
      cases vert x t with
      | up j v e => exact fun he ↦ if_neg he
      | bot v => exact fun _ ↦ rfl
    exact ((d.boundary.val_congr κ e (missesRight_foldFirst hj)
        (e ▸ missesRight_foldFirst hj)).trans
      (d.val_rightIncl κ _ (valueHom_notSurjective hj) _)).symm
  match i, j with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 0, 1 => exact h01 hi hj
  | 1, 0 => exact (h01 hj hi).symm
  | 0, 2 => exact h02 hi hj
  | 2, 0 => exact (h02 hj hi).symm
  | 1, 2 => exact h12 hi hj
  | 2, 1 => exact (h12 hj hi).symm

/-- Families given on parts, natural in the simplex and agreeing with the values over the
subcomplex, lift to the cylinders. -/
theorem exists_stage {P : Fin 3 → ∀ m, (nerve (Pos m n)).Subcomplex}
    (hP : ∀ i {a b : SimplexCategory} (f : a ⟶ b),
      P i a.len ≤ (P i b.len).preimage ((cylinders n).map f))
    (hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (restrictMaps (cylinders n) (stageParts P) (stageParts_le P hP) Y))
    (v : ∀ {a : SimplexCategory} (_ : K.obj (op a)) (i : Fin 3) (k : SimplexCategoryᵒᵖ)
      (x : Chain a.len n k), x ∈ (P i a.len).obj k → Y.obj k)
    (hv : ∀ {a : SimplexCategory} (κ : K.obj (op a)) i {k k'} (g : k ⟶ k') x hx,
      v κ i k' ((nerve _).map g x) ((P i a.len).map g hx) = Y.map g (v κ i k x hx))
    (hag : ∀ {a : SimplexCategory} (κ : K.obj (op a)) i j k x hi hj,
      v κ i k x hi = v κ j k x hj)
    (hnat : ∀ {a b : SimplexCategory} (f : a ⟶ b) (κ : K.obj (op b)) i k x hx,
      v (K.map f.op κ) i k x hx = v κ i k (moveChain f x) (hP i f k hx))
    (φ : ∀ {a : SimplexCategory}, Pos a.len n → Fin (a.len + n + 1 + 1))
    (hφ : ∀ {a : SimplexCategory} {z z' : Pos a.len n}, z ≤ z' → φ z ≤ φ z')
    (hφf : ∀ {a b : SimplexCategory} (f : a ⟶ b) (z : Pos a.len n),
      φ (Pos.mapPos f z) = joinFun f (φ z))
    (hpart : ∀ {a : SimplexCategory} (κ : (A : SSet.{u}).obj (op a)) i k x hx,
      v κ.1 i k x hx = Y.map (chainHom φ hφ x).op (d.onPart.app (op a) κ)) :
    ∃ g : K ⟶ mapsFrom (cylinders n) Y,
      (∀ {a : SimplexCategory} (κ : K.obj (op a)) i k x (hx : x ∈ (P i a.len).obj k),
        (g.app (op a) κ).app k ⟨x⟩ = v κ i k x hx) ∧
      ∀ {a : SimplexCategory} (κ : (A : SSet.{u}).obj (op a)) k (x : Chain a.len n k),
        (g.app (op a) κ.1).app k ⟨x⟩ = Y.map (chainHom φ hφ x).op (d.onPart.app (op a) κ) := by
  choose F hF using fun (a : SimplexCategory) (κ : K.obj (op a)) ↦
    NerveExtension.exists_glue (fun i ↦ P i a.len) (v κ) (hv κ) (hag κ)
  have hmem : ∀ {a : SimplexCategory} {k} (x : Chain a.len n k),
      x ∈ (stageParts P a).obj k → ∃ i, x ∈ (P i a.len).obj k := fun {a k} x hx ↦ by
    by_contra hne
    exact notMem_iSup (P := fun i ↦ P i a.len).2 (fun i hi ↦ hne ⟨i, hi⟩) hx
  let q : K ⟶ mapsFrom (subFunctor (cylinders n) (stageParts P) (stageParts_le P hP)) Y :=
    { app := fun a ↦ ↾fun κ ↦ F a.unop κ
      naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun κ ↦
        NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩⟩ ↦ by
          obtain ⟨i, hi⟩ := hmem x hx
          exact (hF b.unop (K.map g κ) i k x hi).trans ((hnat g.unop κ i k x hi).trans
            (hF a.unop κ i k (moveChain g.unop x) (hP i g.unop k hi)).symm)) }
  let p : (A : SSet.{u}) ⟶ mapsFrom (cylinders n) Y :=
    { app := fun a ↦ ↾fun κ ↦
        { app := fun k ↦ ↾fun x ↦ Y.map (chainHom φ hφ x.down).op (d.onPart.app a κ)
          naturality := fun k k' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
            exact Y.map_comp_apply (chainHom φ hφ x.down).op g _ }
      naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun κ ↦
        NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
          show Y.map (chainHom φ hφ x.down).op (d.onPart.app b ((A : SSet.{u}).map g κ)) =
            Y.map (chainHom φ hφ (moveChain g.unop x.down)).op (d.onPart.app a κ)
          rw [NatTrans.naturality_apply d.onPart g κ]
          refine (Y.map_comp_apply (joinMap n g.unop).op (chainHom φ hφ x.down).op _).symm.trans ?_
          refine congrArg (fun h ↦ Y.map h (d.onPart.app a κ)) (congrArg Quiver.Hom.op ?_)
          exact hom_ext fun t ↦ (hφf g.unop (vert x.down t)).symm) }
  have sq : CommSq p A.ι (restrictMaps (cylinders n) (stageParts P) (stageParts_le P hP) Y) q :=
    ⟨NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦
      NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩⟩ ↦ by
        obtain ⟨i, hi⟩ := hmem x hx
        exact ((hF a.unop κ.1 i k x hi).trans (hpart κ i k x hi)).symm))⟩
  have := hrlp _ (MorphismProperty.monomorphisms.infer_property A.ι)
  refine ⟨sq.lift, fun {a} κ i k x hx ↦ ?_, fun {a} κ k x ↦ ?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op a)) κ
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h k)
      ⟨⟨x, le_iSup (fun i ↦ P i a.len) i k hx⟩⟩).trans (hF a κ i k x hx)
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op a)) κ
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h k) ⟨x⟩

variable [SSet.Quasicategory Y]

/-- The first stage exists. -/
theorem exists_isFirstStage : ∃ g, d.IsFirstStage g := by
  have hnat : ∀ {a b : SimplexCategory} (f : a ⟶ b) (κ : K.obj (op b)) i k x hx,
      d.firstValue (K.map f.op κ) i k x hx =
        d.firstValue κ i k (moveChain f x) (firstParts_le i f k hx) := fun {a b} f κ i k x hx ↦ by
    match i with
    | 0 =>
      show d.cyl _ _ _ = d.cyl _ _ _
      rw [valueHom_move, levelHom_move, coordHom_move f x hx, op_comp, K.map_comp_apply]
    | 1 =>
      show d.point _ = d.point _
      rw [valueHom_move]
    | 2 =>
      show d.boundary.val _ _ _ = d.boundary.val _ _ _
      rw [d.boundary.val_map]
      exact d.boundary.val_congr κ (foldFirstHom_move f x).symm _ _
  have hpart : ∀ {a : SimplexCategory} (κ : (A : SSet.{u}).obj (op a)) i k x hx,
      d.firstValue κ.1 i k x hx = Y.map (foldFirstHom x).op (d.onPart.app (op a) κ) :=
    fun {a} κ i k x hx ↦ by
    match i with
    | 0 =>
      refine (d.cylinder_part ((A : SSet.{u}).map (coordHom x).op κ) (valueHom x)
        (levelHom x)).trans ?_
      rw [NatTrans.naturality_apply d.onPart (coordHom x).op κ]
      refine (Y.map_comp_apply (joinMap n (coordHom x)).op _ _).symm.trans ?_
      rw [← op_comp, ← foldFirstHom_top x hx]
    | 1 =>
      let f := SimplexCategory.const k.unop a 0
      refine (d.cyl_one (K.map f.op κ.1) (valueHom x)).symm.trans ?_
      refine (d.cylinder_part ((A : SSet.{u}).map f.op κ) _ _).trans ?_
      rw [NatTrans.naturality_apply d.onPart f.op κ]
      refine (Y.map_comp_apply (joinMap n f).op _ _).symm.trans ?_
      rw [← op_comp]
      refine congrArg (fun h ↦ Y.map h (d.onPart.app (op a) κ)) (congrArg Quiver.Hom.op ?_)
      rw [collapse_one, Category.assoc, rightIncl_comp]
      refine hom_ext fun t ↦ ?_
      show right (vert x t).value = Pos.foldFirst (vert x t)
      have := hx t
      revert this
      cases vert x t with
      | up j v e => exact fun he ↦ (if_neg he).symm
      | bot v => exact fun _ ↦ rfl
    | 2 => exact d.onPart_boundary κ _ _
  obtain ⟨g, hg, hgA⟩ := d.exists_stage firstParts_le (rlp_restrictMaps_firstParts Y)
    d.firstValue (fun κ i ↦ d.firstValue_map κ i) d.firstValue_agree hnat
    Pos.foldFirst Pos.foldFirst_mono foldFirst_mapPos hpart
  exact ⟨g, fun κ _ x h ↦ hg κ 0 _ x h, fun κ _ x h ↦ hg κ 1 _ x h,
      fun κ _ x h ↦ hg κ 2 _ x h, fun κ _ x ↦ hgA κ _ x⟩

/-- Boundary values, values over a subcomplex and a compatible cylinder fill the joins. -/
theorem exists_join : ∃ (g₁ g₂ : K ⟶ mapsFrom (cylinders n) Y) (h : K ⟶ joinShift n Y),
    d.IsFirstStage g₁ ∧
    (∀ {a : SimplexCategory} (κ : K.obj (op a)) {k} (x : Chain a.len n k)
      (hx : x ∈ (topChains a.len n).obj k), (g₂.app (op a) κ).app k ⟨x⟩ =
        d.boundary.val κ (foldBothHom x) (missesRight_foldBoth_top hx)) ∧
    (∀ {a : SimplexCategory} (κ : K.obj (op a)) {k} (x : Chain a.len n k)
      (_ : x ∈ (lowChains a.len n).obj k),
        (g₂.app (op a) κ).app k ⟨x⟩ = (g₁.app (op a) κ).app k ⟨lowerChain x⟩) ∧
    (∀ {a : SimplexCategory} (κ : K.obj (op a)),
      h.app (op a) κ = (g₂.app (op a) κ).app (op (joinObj n a)) ⟨joinChain a⟩) ∧
    A.ι ≫ h = d.onPart ∧
    (∀ {a b : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj n a) (hy : MissesRight y),
      Y.map y.op (h.app (op a) κ) = d.boundary.val κ y hy) ∧
    ∀ {a : SimplexCategory} (κ : K.obj (op a)),
      Y.map (rightIncl n a).op (h.app (op a) κ) = d.point (𝟙 ⦋n⦌) := by
  obtain ⟨g₁, h₁⟩ := d.exists_isFirstStage
  let v : ∀ {a : SimplexCategory} (_ : K.obj (op a)) (i : Fin 3) (k : SimplexCategoryᵒᵖ)
      (x : Chain a.len n k), x ∈ (secondParts a.len n i).obj k → Y.obj k := fun {a} κ i k x hx ↦
    match i, hx with
    | 0, hx => d.boundary.val κ (foldBothHom x) (missesRight_foldBoth_top hx)
    | 1, _ => (g₁.app (op a) κ).app k ⟨lowerChain x⟩
    | 2, hx => d.boundary.val κ (foldBothHom x) (missesRight_foldBoth hx)
  have hfold : ∀ {a : SimplexCategory} {k} (x : Chain a.len n k),
      foldFirstHom (lowerChain x) = foldBothHom x := fun x ↦
    hom_ext fun t ↦ Pos.foldFirst_lowerLevel (vert x t)
  have hv : ∀ {a : SimplexCategory} (κ : K.obj (op a)) i {k k'} (g : k ⟶ k') x hx,
      v κ i k' ((nerve _).map g x) ((secondParts a.len n i).map g hx) =
        Y.map g (v κ i k x hx) := fun {a} κ i {k k'} g x hx ↦ by
    match i with
    | 0 => exact d.boundary.val_comp κ (foldBothHom x) (missesRight_foldBoth_top hx) g.unop
    | 1 => exact NatTrans.naturality_apply (g₁.app (op a) κ) g ⟨lowerChain x⟩
    | 2 => exact d.boundary.val_comp κ (foldBothHom x) (missesRight_foldBoth hx) g.unop
  have hag : ∀ {a : SimplexCategory} (κ : K.obj (op a)) i j k x hi hj,
      v κ i k x hi = v κ j k x hj := fun {a} κ i j k x hi hj ↦ by
    have h01 : ∀ hi hj, v κ 0 k x hi = v κ 1 k x hj := fun hi hj ↦ by
      have ht : lowerChain x ∈ (topChains a.len n).obj k := fun t ↦ by
        show ¬ Pos.IsBottom (Pos.lowerLevel (vert x t))
        have := hi t
        revert this
        cases vert x t <;> exact id
      have e : levelHom (lowerChain x) = SimplexCategory.const _ _ 0 := hom_ext fun t ↦ by
        show (Pos.lowerLevel (vert x t)).level = 0
        have := hi t
        revert this
        cases vert x t
        exacts [fun _ ↦ rfl, fun h ↦ absurd trivial h]
      refine Eq.trans ?_ (h₁.top κ _ ht).symm
      rw [e, d.cyl_zero, d.boundary.val_map]
      refine d.boundary.val_congr κ (hom_ext fun t ↦ ?_) _ _
      show Pos.foldBoth (vert x t) = joinFun _ (left t)
      rw [joinFun_left]
      show _ = left (Pos.lowerLevel (vert x t)).coord
      have := hi t
      revert this
      cases vert x t
      exacts [fun _ ↦ rfl, fun h ↦ absurd trivial h]
    have h12 : ∀ hi hj, v κ 1 k x hi = v κ 2 k x hj := fun hi hj ↦ by
      have hm : lowerChain x ∈ (missChains a.len n).obj k := hj.imp fun i hne t ↦ by
        show (Pos.lowerLevel (vert x t)).value ≠ i
        have := hne t (hi t)
        revert this
        cases vert x t <;> exact id
      exact (h₁.miss κ _ hm).trans (d.boundary.val_congr κ (hfold x) _ _)
    match i, j with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 0, 1 => exact h01 hi hj
    | 1, 0 => exact (h01 hj hi).symm
    | 0, 2 => rfl
    | 2, 0 => rfl
    | 1, 2 => exact h12 hi hj
    | 2, 1 => exact (h12 hj hi).symm
  have hnat : ∀ {a b : SimplexCategory} (f : a ⟶ b) (κ : K.obj (op b)) i k x hx,
      v (K.map f.op κ) i k x hx = v κ i k (moveChain f x) (secondParts_le i f k hx) :=
    fun {a b} f κ i k x hx ↦ by
    match i with
    | 0 | 2 =>
      show d.boundary.val _ _ _ = d.boundary.val _ _ _
      rw [d.boundary.val_map]
      exact d.boundary.val_congr κ (foldBothHom_move f x).symm _ _
    | 1 =>
      show (g₁.app (op a) (K.map f.op κ)).app k ⟨lowerChain x⟩ =
        (g₁.app (op b) κ).app k ⟨lowerChain (moveChain f x)⟩
      rw [NatTrans.naturality_apply g₁ f.op κ, ← moveChain_lowerChain]
      rfl
  have hpart : ∀ {a : SimplexCategory} (κ : (A : SSet.{u}).obj (op a)) i k x hx,
      v κ.1 i k x hx = Y.map (foldBothHom x).op (d.onPart.app (op a) κ) :=
    fun {a} κ i k x hx ↦ by
    match i with
    | 0 | 2 => exact d.onPart_boundary κ _ _
    | 1 =>
      refine (h₁.part κ (lowerChain x)).trans ?_
      exact congrArg (fun h ↦ Y.map (Quiver.Hom.op h) _) (hfold x)
  obtain ⟨g₂, hg, hgA⟩ := d.exists_stage secondParts_le (rlp_restrictMaps_secondParts Y) v hv hag
    hnat Pos.foldBoth Pos.foldBoth_mono foldBoth_mapPos hpart
  let h : K ⟶ joinShift n Y :=
    { app := fun a ↦ ↾fun κ ↦ (g₂.app a κ).app (op (joinObj n a.unop)) ⟨joinChain a.unop⟩
      naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ by
        show (g₂.app b (K.map g κ)).app _ ⟨joinChain b.unop⟩ =
          Y.map (joinMap n g.unop).op ((g₂.app a κ).app _ ⟨joinChain a.unop⟩)
        rw [NatTrans.naturality_apply g₂ g κ]
        refine Eq.trans ?_ (NatTrans.naturality_apply (g₂.app a κ) (joinMap n g.unop).op _)
        exact congrArg (fun x ↦ (g₂.app a κ).app _ ⟨x⟩) (moveChain_joinChain g.unop) }
  have hbd : ∀ {a b : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj n a)
      (hy : MissesRight y), Y.map y.op (h.app (op a) κ) = d.boundary.val κ y hy :=
    fun {a b} κ y hy ↦ by
    have hm : (nerve _).map y.op (joinChain a) ∈ (missLowChains a.len n).obj (op b) :=
      hy.imp fun i hne t hz ↦ by
        show (Pos.ofJoin (y.toOrderHom t)).value ≠ i
        obtain ⟨j, hj⟩ | ⟨j, hj⟩ :=
          exists_left_or_right (m := a.len) (n := n) (y.toOrderHom t)
        · refine absurd ?_ hz
          show Pos.IsLevelZero (Pos.ofJoin (y.toOrderHom t))
          rw [hj, Pos.ofJoin_left]
          rfl
        · rw [hj, Pos.ofJoin_right]
          exact fun e ↦ hne t (hj.trans (congrArg right e))
    refine (NatTrans.naturality_apply (g₂.app (op a) κ) y.op _).symm.trans
      ((hg κ 2 _ _ hm).trans ?_)
    exact d.boundary.val_congr κ (show chainHom Pos.foldBoth Pos.foldBoth_mono
      ((nerve _).map y.op (joinChain a)) = y from
        hom_ext fun t ↦ Pos.foldBoth_ofJoin (y.toOrderHom t)) _ hy
  refine ⟨g₁, g₂, h, h₁, fun κ _ x hx ↦ hg κ 0 _ x hx, fun κ _ x hx ↦ hg κ 1 _ x hx,
    fun κ ↦ rfl, ?_, hbd, fun {a} κ ↦ ?_⟩
  · refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ ?_)
    refine (hgA κ _ (joinChain a.unop)).trans ?_
    refine (congrArg (fun h ↦ Y.map h (d.onPart.app a κ)) (congrArg Quiver.Hom.op
      (show chainHom Pos.foldBoth Pos.foldBoth_mono (joinChain a.unop) = 𝟙 _ from
        hom_ext fun t ↦ Pos.foldBoth_ofJoin t))).trans ?_
    exact Y.map_id_apply _ _
  · have hl : (nerve _).map (rightIncl n a).op (joinChain a) ∈
        (lowChains a.len n).obj (op ⦋n⦌) := fun t hz ↦ by
      change Pos.IsLevelZero (Pos.ofJoin (right t)) at hz
      rwa [Pos.ofJoin_right] at hz
    refine (NatTrans.naturality_apply (g₂.app (op a) κ) (rightIncl n a).op _).symm.trans
      ((hg κ 1 _ _ hl).trans ?_)
    have hl' : lowerChain ((nerve _).map (rightIncl n a).op (joinChain a)) ∈
        (lowChains a.len n).obj (op ⦋n⦌) := fun t hz ↦ by
      change Pos.IsLevelZero (Pos.lowerLevel (Pos.ofJoin (right t))) at hz
      rwa [Pos.ofJoin_right] at hz
    refine (h₁.low κ _ hl').trans (congrArg d.point (hom_ext fun t ↦ ?_))
    show (Pos.lowerLevel (Pos.ofJoin (right t))).value = t
    rw [Pos.ofJoin_right]
    rfl

end Datum

end Canon.RelativeJoin
