import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeJoin.Fill
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Join.Basic

/-!
# Boundary values on chains of a join

A chain of a category followed by `⦋n⦌` is a chain of their join, and every chain of the join
missing an object on the right is a face of such a chain or lies on the right. So values on the
boundary of the joins with `⦋n⦌`, with those on the right, are a map out of these chains.

## Main definitions

* `Canon.RelativeExtension.joinChain`
* `Canon.RelativeExtension.missingRight`

## Main results

* `Canon.RelativeExtension.exists_joinChain_or_right`
* `Canon.RelativeExtension.exists_hom_missingRight`
-/

open CategoryTheory Simplicial Opposite
open scoped CategoryTheory.Join

universe u

namespace Canon.RelativeExtension

open RelativeJoin (joinObj joinMap leftIncl rightIncl MissesRight Boundary collapse
  exists_left_or_right joinFun_left joinFun_right hom_ext left_le_left leftIncl_comp)

variable {n : ℕ} {C : Type} [SmallCategory C]

instance {p q : ℕ} (x y : Fin p ⋆ Fin q) : Subsingleton (x ⟶ y) := by
  rcases x with x | x <;> rcases y with y | y
  · exact inferInstanceAs (Subsingleton (ULift (x ⟶ y)))
  · exact inferInstanceAs (Subsingleton PUnit)
  · exact inferInstanceAs (Subsingleton PEmpty)
  · exact inferInstanceAs (Subsingleton (ULift (x ⟶ y)))

/-- Functors into a join of two orders are equal if they agree on objects. -/
theorem functor_ext_of_obj {J : Type*} [Category J] {p q : ℕ} {F G : J ⥤ Fin p ⋆ Fin q}
    (h : ∀ j, F.obj j = G.obj j) : F = G :=
  Functor.hext h fun _ _ _ ↦ Subsingleton.helim (by rw [h, h]) _ _

/-- The side and place of a vertex of a join. -/
def joinPos (a : SimplexCategory) (k : Fin (a.len + n + 1 + 1)) :
    Fin (a.len + 1) ⋆ Fin (n + 1) :=
  if h : (k : ℕ) < a.len + 1 then .left ⟨k, h⟩ else .right ⟨k - (a.len + 1), by omega⟩

theorem joinPos_left {a : SimplexCategory} (i : Fin (a.len + 1)) :
    joinPos (n := n) a (RelativeJoin.left i) = .left i :=
  dif_pos i.isLt

theorem joinPos_right {a : SimplexCategory} (j : Fin (n + 1)) :
    joinPos a (RelativeJoin.right j) = .right j := by
  rw [joinPos, dif_neg (by simp only [RelativeJoin.right]; omega)]
  exact congrArg Join.right (Fin.ext (by simp [RelativeJoin.right]))

theorem nonempty_joinPos_hom {a : SimplexCategory} {k l : Fin (a.len + n + 1 + 1)} (h : k ≤ l) :
    Nonempty (joinPos a k ⟶ joinPos a l) := by
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := n) k <;>
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := a.len) (n := n) l
  · rw [joinPos_left, joinPos_left]
    exact ⟨(Join.inclLeft _ _).map (homOfLE h)⟩
  · rw [joinPos_left, joinPos_right]
    exact ⟨Join.edge i j⟩
  · exact absurd (le_antisymm h (RelativeJoin.left_le_right _ _))
      (RelativeJoin.left_ne_right _ _).symm
  · rw [joinPos_right, joinPos_right]
    refine ⟨(Join.inclRight _ _).map (homOfLE ?_)⟩
    rw [Fin.le_def] at h ⊢
    simp only [RelativeJoin.right] at h
    omega

/-- The vertices of a join as a category. -/
noncomputable def joinPosFunctor (a : SimplexCategory) :
    Fin (a.len + n + 1 + 1) ⥤ Fin (a.len + 1) ⋆ Fin (n + 1) where
  obj := joinPos a
  map f := (nonempty_joinPos_hom (leOfHom f)).some
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- A simplex of a nerve as a chain. -/
abbrev chainOf {a : SimplexCategory}
    (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a)) : ComposableArrows C a.len :=
  κ.down

variable (n C) in
/-- A chain followed by `⦋n⦌`, as a chain of the join. -/
noncomputable def joinChain : SSet.uliftFunctor.{u, 0}.obj (nerve C) ⟶
    RelativeJoin.joinShift n (SSet.uliftFunctor.{u, 0}.obj (nerve (C ⋆ Fin (n + 1)))) where
  app a := ↾fun κ ↦ ULift.up.{u} (joinPosFunctor a.unop ⋙
    Join.mapPair (chainOf (a := a.unop) κ) (𝟭 _))
  naturality a b g := by
    refine ConcreteCategory.hom_ext _ _ fun κ ↦ ?_
    refine ULift.ext _ _ ?_
    show joinPosFunctor b.unop ⋙
      Join.mapPair (g.unop.toOrderHom.monotone.functor ⋙ chainOf (a := a.unop) κ) (𝟭 _) =
      (joinMap n g.unop).toOrderHom.monotone.functor ⋙
        joinPosFunctor a.unop ⋙ Join.mapPair (chainOf (a := a.unop) κ) (𝟭 _)
    have h₁ : Join.mapPair g.unop.toOrderHom.monotone.functor (𝟭 (Fin (n + 1))) ⋙
        Join.mapPair (chainOf (a := a.unop) κ) (𝟭 _) =
          Join.mapPair (g.unop.toOrderHom.monotone.functor ⋙ chainOf (a := a.unop) κ) (𝟭 _) :=
      Functor.hext (fun x ↦ by cases x <;> rfl) fun x y f ↦ by cases f <;> rfl
    have h₂ : (joinMap n g.unop).toOrderHom.monotone.functor ⋙ joinPosFunctor a.unop =
        joinPosFunctor b.unop ⋙ Join.mapPair g.unop.toOrderHom.monotone.functor (𝟭 _) :=
      functor_ext_of_obj fun k ↦ by
        obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := b.unop.len) (n := n) k
        · show joinPos _ (RelativeJoin.joinFun g.unop _) = (Join.mapPair _ _).obj (joinPos _ _)
          rw [joinFun_left, joinPos_left, joinPos_left]
          rfl
        · show joinPos _ (RelativeJoin.joinFun g.unop _) = (Join.mapPair _ _).obj (joinPos _ _)
          rw [joinFun_right, joinPos_right, joinPos_right]
          rfl
    rw [← h₁, ← Functor.assoc, ← h₂]
    rfl

/-- The face of a chain followed by `⦋n⦌` along a map into the join. -/
noncomputable def joinFace {a b : SimplexCategory}
    (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a)) (y : b ⟶ joinObj n a) :
    (nerve (C ⋆ Fin (n + 1))).obj (op b) :=
  (nerve (C ⋆ Fin (n + 1))).map y.op ((joinChain n C).app (op a) κ).down

theorem joinFace_obj_left {a b : SimplexCategory}
    (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a)) (y : b ⟶ joinObj n a)
    {l : Fin (b.len + 1)} {i : Fin (a.len + 1)} (h : y.toOrderHom l = RelativeJoin.left i) :
    (joinFace κ y : ComposableArrows _ _).obj l = .left ((chainOf κ).obj i) := by
  show (Join.mapPair _ _).obj (joinPos a (y.toOrderHom l)) = _
  rw [h, joinPos_left]
  rfl

theorem joinFace_obj_right {a b : SimplexCategory}
    (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a)) (y : b ⟶ joinObj n a)
    {l : Fin (b.len + 1)} {j : Fin (n + 1)} (h : y.toOrderHom l = RelativeJoin.right j) :
    (joinFace κ y : ComposableArrows _ _).obj l = .right j := by
  show (Join.mapPair _ _).obj (joinPos a (y.toOrderHom l)) = _
  rw [h, joinPos_right]
  rfl

theorem joinFace_comp_joinMap {a a' b : SimplexCategory}
    (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a')) (y : b ⟶ joinObj n a)
    (f : a ⟶ a') :
    joinFace κ (y ≫ joinMap n f) =
      joinFace ((SSet.uliftFunctor.{u, 0}.obj (nerve C)).map f.op κ) y :=
  (congrArg (fun z ↦ (nerve (C ⋆ Fin (n + 1))).map y.op z.down)
    (NatTrans.naturality_apply (joinChain n C) f.op κ)).symm

theorem joinFace_leftIncl {a : SimplexCategory}
    (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a)) :
    joinFace κ (leftIncl n a) = chainOf κ ⋙ Join.inclLeft C (Fin (n + 1)) := by
  show ((leftIncl n a).toOrderHom.monotone.functor ⋙ joinPosFunctor a) ⋙
    Join.mapPair (chainOf κ) _ = _
  rw [show (leftIncl n a).toOrderHom.monotone.functor ⋙ joinPosFunctor a =
    Join.inclLeft _ (Fin (n + 1)) from functor_ext_of_obj fun i ↦ joinPos_left i]
  rfl

theorem joinFace_rightIncl {a : SimplexCategory}
    (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a)) :
    joinFace κ (rightIncl n a) = Join.inclRight C (Fin (n + 1)) := by
  show ((rightIncl n a).toOrderHom.monotone.functor ⋙ joinPosFunctor a) ⋙
    Join.mapPair (chainOf κ) _ = _
  rw [show (rightIncl n a).toOrderHom.monotone.functor ⋙ joinPosFunctor a =
    Join.inclRight _ (Fin (n + 1)) from functor_ext_of_obj fun i ↦ joinPos_right i]
  rfl

/-! ### The parts of a chain of the join -/

/-- The side of an object of the join. -/
def sideVal : C ⋆ Fin (n + 1) → Fin 2
  | .left _ => 0
  | .right _ => 1

/-- The place on the right of an object of the join. -/
def rightVal : C ⋆ Fin (n + 1) → Fin (n + 1)
  | .left _ => 0
  | .right j => j

variable {b : SimplexCategory} (c : ComposableArrows (C ⋆ Fin (n + 1)) b.len)

/-- The sides of a chain. -/
def sideHom : b ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun l ↦ sideVal (c.obj l), fun l l' h ↦ by
    have key : ∀ {x y : C ⋆ Fin (n + 1)}, (x ⟶ y) → sideVal x ≤ sideVal y := fun f ↦ by
      cases f with
      | left => exact le_rfl
      | right => exact le_rfl
      | edge => exact Fin.zero_le _
    exact key (c.map (homOfLE h))⟩

/-- The places on the right of a chain. -/
def placeHom : b ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun l ↦ rightVal (c.obj l), fun l l' h ↦ by
    have key : ∀ {x y : C ⋆ Fin (n + 1)}, (x ⟶ y) → rightVal x ≤ rightVal y := fun f ↦ by
      cases f with
      | left => exact le_rfl
      | right _ _ f => exact leOfHom f
      | edge => exact Fin.zero_le _
    exact key (c.map (homOfLE h))⟩

theorem sideHom_eq_zero_iff {l : Fin (b.len + 1)} :
    (sideHom c).toOrderHom l = 0 ↔ ∃ x, c.obj l = .left x := by
  show sideVal (c.obj l) = 0 ↔ _
  generalize c.obj l = o
  cases o with
  | left x => exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ rfl⟩
  | right j => exact ⟨fun h ↦ absurd h Fin.zero_ne_one.symm, fun ⟨_, h⟩ ↦ (nomatch h)⟩

theorem obj_eq_right {l : Fin (b.len + 1)} (h : (sideHom c).toOrderHom l ≠ 0) :
    c.obj l = .right ((placeHom c).toOrderHom l) := by
  show c.obj l = .right (rightVal (c.obj l))
  have h : sideVal (c.obj l) ≠ 0 := h
  revert h
  generalize c.obj l = o
  cases o with
  | left x => exact fun h ↦ absurd rfl h
  | right j => exact fun _ ↦ rfl

variable (hc : ∃ l, (sideHom c).toOrderHom l = 0)

/-- The last vertex on the left. -/
noncomputable def lastLeft : Fin (b.len + 1) :=
  (Finset.univ.filter fun l ↦ (sideHom c).toOrderHom l = 0).max' (hc.imp fun l h ↦ by simp [h])

theorem le_lastLeft_iff {l : Fin (b.len + 1)} :
    l ≤ lastLeft c hc ↔ (sideHom c).toOrderHom l = 0 := by
  refine ⟨fun h ↦ le_antisymm ?_ (Fin.zero_le _), fun h ↦ Finset.le_max' _ _ (by simp [h])⟩
  have h₀ : (sideHom c).toOrderHom (lastLeft c hc) = 0 := (Finset.mem_filter.1
    (Finset.max'_mem (Finset.univ.filter fun l ↦ (sideHom c).toOrderHom l = 0) _)).2
  exact h₀ ▸ (sideHom c).toOrderHom.monotone h

/-- The retraction onto the vertices on the left. -/
noncomputable def toLeft : b ⟶ b :=
  SimplexCategory.Hom.mk ⟨fun l ↦ min l (lastLeft c hc), fun _ _ h ↦ min_le_min_right _ h⟩

theorem sideHom_toLeft (l : Fin (b.len + 1)) :
    (sideHom c).toOrderHom ((toLeft c hc).toOrderHom l) = 0 :=
  (le_lastLeft_iff c hc).1 (min_le_right _ _)

theorem toLeft_of_eq_zero {l : Fin (b.len + 1)} (h : (sideHom c).toOrderHom l = 0) :
    (toLeft c hc).toOrderHom l = l :=
  min_eq_left ((le_lastLeft_iff c hc).2 h)

/-- A chain of the join is known by its sides, its places on the right and its left part. -/
theorem chain_ext {c' : ComposableArrows (C ⋆ Fin (n + 1)) b.len}
    (h₁ : sideHom c' = sideHom c) (h₂ : placeHom c' = placeHom c)
    (h : (toLeft c hc).toOrderHom.monotone.functor ⋙ c' =
      (toLeft c hc).toOrderHom.monotone.functor ⋙ c) : c' = c := by
  have map_heq : ∀ (d : ComposableArrows (C ⋆ Fin (n + 1)) b.len) {i i' j j' : Fin (b.len + 1)}
      (v : i ⟶ j) (v' : i' ⟶ j'), i = i' → j = j' → d.map v ≍ d.map v' := by
    rintro d i _ j _ v v' rfl rfl
    rw [Subsingleton.elim v v']
  have hright : ∀ {x x' y y' : C ⋆ Fin (n + 1)}, x = x' → y = y' → (∃ j, y = .right j) →
      ∀ (f : x ⟶ y) (f' : x' ⟶ y'), f ≍ f' := by
    rintro x _ y _ rfl rfl ⟨j, rfl⟩ f f'
    rcases x with x | x
    · exact heq_of_eq (Subsingleton.elim (α := PUnit) f f')
    · exact heq_of_eq (Subsingleton.elim (α := ULift (x ⟶ j)) f f')
  have hobj : ∀ l, c'.obj l = c.obj l := fun l ↦ by
    by_cases hl : (sideHom c).toOrderHom l = 0
    · have e := Functor.congr_obj h l
      simp only [Functor.comp_obj, Monotone.functor_obj] at e
      rwa [toLeft_of_eq_zero c hc hl] at e
    · rw [obj_eq_right c hl, obj_eq_right c' (h₁ ▸ hl), h₂]
  refine Functor.hext hobj fun l l' v ↦ ?_
  by_cases hl' : (sideHom c).toOrderHom l' = 0
  · have hl : (sideHom c).toOrderHom l = 0 :=
      le_antisymm (hl' ▸ (sideHom c).toOrderHom.monotone (leOfHom v)) (Fin.zero_le _)
    refine ((map_heq c' v _ (toLeft_of_eq_zero c hc hl).symm
      (toLeft_of_eq_zero c hc hl').symm).trans (Functor.hcongr_hom h v)).trans
      (map_heq c _ v (toLeft_of_eq_zero c hc hl) (toLeft_of_eq_zero c hc hl'))
  · exact hright (hobj l) (hobj l') ⟨_, (hobj l').trans (obj_eq_right c hl')⟩ _ _

omit c hc in
/-- A chain lying on the left comes from the category. -/
theorem exists_eq_comp_inclLeft (d : ComposableArrows (C ⋆ Fin (n + 1)) b.len)
    (hd : ∀ l, (sideHom d).toOrderHom l = 0) :
    ∃ κ : ComposableArrows C b.len, κ ⋙ Join.inclLeft C _ = d := by
  choose x hx' using fun l ↦ (sideHom_eq_zero_iff d).1 (hd l)
  have hx : ∀ l, d.obj l = (Join.inclLeft C (Fin (n + 1))).obj (x l) := hx'
  let κ : ComposableArrows C b.len :=
    { obj := x
      map := fun {l l'} v ↦ (Join.inclLeftFullyFaithful C (Fin (n + 1))).preimage
        (eqToHom (hx l).symm ≫ d.map v ≫ eqToHom (hx l'))
      map_id := fun l ↦ (Join.inclLeftFullyFaithful C (Fin (n + 1))).map_injective (by
        rw [Functor.FullyFaithful.map_preimage, d.map_id, CategoryTheory.Functor.map_id]
        simp)
      map_comp := fun {l l' l''} v v' ↦
        (Join.inclLeftFullyFaithful C (Fin (n + 1))).map_injective (by
          rw [d.map_comp, CategoryTheory.Functor.map_comp, Functor.FullyFaithful.map_preimage,
            Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage]
          simp) }
  refine ⟨κ, CategoryTheory.Functor.ext (fun l ↦ (hx l).symm) fun l l' v ↦ ?_⟩
  show (Join.inclLeft C (Fin (n + 1))).map (κ.map v) = _
  exact (Join.inclLeftFullyFaithful C (Fin (n + 1))).map_preimage _

omit c hc in
theorem comp_inclLeft_injective {κ κ' : ComposableArrows C b.len}
    (h : κ ⋙ Join.inclLeft C (Fin (n + 1)) = κ' ⋙ Join.inclLeft C (Fin (n + 1))) : κ = κ' := by
  have key : ∀ {x x' y y' : C}, x = x' → y = y' → ∀ (f : x ⟶ y) (f' : x' ⟶ y'),
      (Join.inclLeft C (Fin (n + 1))).map f ≍ (Join.inclLeft C (Fin (n + 1))).map f' → f ≍ f' := by
    rintro x _ y _ rfl rfl f f' e
    exact heq_of_eq ((Join.inclLeft C _).map_injective (eq_of_heq e))
  have hobj : ∀ l, κ.obj l = κ'.obj l := fun l ↦ Join.left.inj (Functor.congr_obj h l)
  exact Functor.hext hobj fun l l' v ↦ key (hobj l) (hobj l') _ _ (Functor.hcongr_hom h v)

include hc in
/-- A chain with a vertex on the left is the collapse of its left part followed by `⦋n⦌`. -/
theorem exists_joinFace_collapse :
    ∃ κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op b),
      chainOf κ ⋙ Join.inclLeft C (Fin (n + 1)) = (toLeft c hc).toOrderHom.monotone.functor ⋙ c ∧
        joinFace κ (collapse (placeHom c) (sideHom c)) = c := by
  obtain ⟨κ, hκ⟩ := exists_eq_comp_inclLeft
    ((toLeft c hc).toOrderHom.monotone.functor ⋙ c) (sideHom_toLeft c hc)
  let κ₀ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op b) := ULift.up.{u} κ
  refine ⟨κ₀, hκ, chain_ext c hc (hom_ext fun l ↦ ?_) (hom_ext fun l ↦ ?_) ?_⟩
  · show sideVal ((joinFace κ₀ _ :
      ComposableArrows _ _).obj l) = _
    by_cases hl : (sideHom c).toOrderHom l = 0
    · rw [joinFace_obj_left _ _ (if_pos hl)]
      exact hl.symm
    · rw [joinFace_obj_right _ _ (if_neg hl)]
      exact ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left hl).symm
  · show rightVal ((joinFace κ₀ _ :
      ComposableArrows _ _).obj l) = _
    by_cases hl : (sideHom c).toOrderHom l = 0
    · rw [joinFace_obj_left _ _ (if_pos hl)]
      obtain ⟨x, hx⟩ := (sideHom_eq_zero_iff c).1 hl
      exact (congrArg rightVal hx).symm
    · rw [joinFace_obj_right _ _ (if_neg hl)]
      rfl
  · have e : toLeft c hc ≫ collapse (placeHom c) (sideHom c) = toLeft c hc ≫ leftIncl n b :=
      hom_ext fun l ↦ if_pos (sideHom_toLeft c hc l)
    refine (congrArg (joinFace _) e).trans ?_
    show (toLeft c hc).toOrderHom.monotone.functor ⋙
      (joinFace κ₀ (leftIncl n b) :
        ComposableArrows _ _) = _
    rw [joinFace_leftIncl, hκ, ← Functor.assoc]
    congr 1
    exact CategoryTheory.Functor.ext (fun l ↦ toLeft_of_eq_zero c hc (sideHom_toLeft c hc l))
      fun _ _ _ ↦ Subsingleton.elim _ _

omit c hc in
/-- A value at a face with a vertex on the left depends on the left part of the face alone. -/
theorem exists_val_eq_collapse {Y : SSet.{u}}
    (bd : Boundary (SSet.uliftFunctor.{u, 0}.obj (nerve C)) Y n) {a₀ : SimplexCategory}
    (κ₀ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a₀)) (y₀ : b ⟶ joinObj n a₀)
    (h₀ : MissesRight y₀) {d : ComposableArrows (C ⋆ Fin (n + 1)) b.len} (e₀ : joinFace κ₀ y₀ = d)
    (hl : ∃ l, (sideHom d).toOrderHom l = 0) :
    ∃ (κ₁ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op b))
      (h₁ : MissesRight (collapse (placeHom d) (sideHom d))),
      chainOf κ₁ ⋙ Join.inclLeft C (Fin (n + 1)) =
        (toLeft d hl).toOrderHom.monotone.functor ⋙ d ∧
          bd.val κ₀ y₀ h₀ = bd.val κ₁ _ h₁ := by
  subst e₀
  have hlt : ∀ l, (y₀.toOrderHom ((toLeft (joinFace κ₀ y₀) hl).toOrderHom l) : ℕ) <
      a₀.len + 1 := fun l ↦ by
    obtain ⟨i, hi⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a₀.len) (n := n)
      (y₀.toOrderHom ((toLeft (joinFace κ₀ y₀) hl).toOrderHom l))
    · rw [hi]; exact i.isLt
    · have hz := sideHom_toLeft (joinFace κ₀ y₀) hl l
      change sideVal ((joinFace κ₀ y₀ : ComposableArrows _ _).obj _) = 0 at hz
      rw [joinFace_obj_right _ _ hj] at hz
      exact absurd hz Fin.zero_ne_one.symm
  let f : b ⟶ a₀ := SimplexCategory.Hom.mk
    ⟨fun l ↦ ⟨y₀.toOrderHom ((toLeft (joinFace κ₀ y₀) hl).toOrderHom l), hlt l⟩, fun l l' h ↦
      y₀.toOrderHom.monotone ((toLeft (joinFace κ₀ y₀) hl).toOrderHom.monotone h)⟩
  have hf : toLeft (joinFace κ₀ y₀) hl ≫ y₀ = f ≫ leftIncl n a₀ := hom_ext fun l ↦ Fin.ext rfl
  have hcol : collapse (placeHom (joinFace κ₀ y₀)) (sideHom (joinFace κ₀ y₀)) ≫
      joinMap n f = y₀ := hom_ext fun l ↦ by
    show RelativeJoin.joinFun f
      (if (sideHom (joinFace κ₀ y₀)).toOrderHom l = 0 then RelativeJoin.left l
        else RelativeJoin.right _) = _
    by_cases hz : (sideHom (joinFace κ₀ y₀)).toOrderHom l = 0
    · rw [if_pos hz, joinFun_left]
      exact Fin.ext (congrArg (fun m ↦ (y₀.toOrderHom m : ℕ)) 
        (toLeft_of_eq_zero (joinFace κ₀ y₀) hl hz))
    · rw [if_neg hz, joinFun_right]
      obtain ⟨i, hi⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a₀.len) (n := n) (y₀.toOrderHom l)
      · refine absurd ((sideHom_eq_zero_iff _).2 ⟨(chainOf κ₀).obj i, ?_⟩) hz
        exact joinFace_obj_left κ₀ y₀ hi
      · rw [hj]
        refine congrArg RelativeJoin.right ?_
        show rightVal ((joinFace κ₀ y₀ : ComposableArrows _ _).obj l) = j
        rw [joinFace_obj_right κ₀ y₀ hj]
        rfl
  have h₁ : MissesRight (collapse (placeHom (joinFace κ₀ y₀)) (sideHom (joinFace κ₀ y₀))) :=
    h₀.imp fun j hj l e₁ ↦ hj l (by
    rw [← hcol]
    show RelativeJoin.joinFun f _ = _
    rw [e₁, joinFun_right])
  refine ⟨(SSet.uliftFunctor.{u, 0}.obj (nerve C)).map f.op κ₀, h₁, ?_, ?_⟩
  · refine (joinFace_leftIncl _).symm.trans ?_
    rw [← joinFace_comp_joinMap, leftIncl_comp, ← hf]
    rfl
  · exact (bd.val_congr κ₀ hcol.symm h₀ (h₁.comp_joinMap f)).trans (bd.val_map f κ₀ _ h₁).symm

omit c hc in
/-- The values at two faces which are the same chain agree. -/
theorem val_eq_of_joinFace_eq {Y : SSet.{u}}
    (bd : Boundary (SSet.uliftFunctor.{u, 0}.obj (nerve C)) Y n) {a a' : SimplexCategory}
    {κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a)}
    {κ' : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a')} {y : b ⟶ joinObj n a}
    {y' : b ⟶ joinObj n a'} (hy : MissesRight y) (hy' : MissesRight y')
    (e : joinFace κ y = joinFace κ' y')
    (hl : ∃ l, (sideHom (joinFace κ y)).toOrderHom l = 0) :
    bd.val κ y hy = bd.val κ' y' hy' := by
  obtain ⟨κ₁, h₁, e₁, v₁⟩ := exists_val_eq_collapse bd κ y hy rfl hl
  obtain ⟨κ₁', h₁', e₁', v₁'⟩ := exists_val_eq_collapse bd κ' y' hy' e.symm hl
  obtain rfl : κ₁ = κ₁' := ULift.ext _ _ (comp_inclLeft_injective (e₁.trans e₁'.symm))
  exact v₁.trans v₁'.symm

variable (n C) in
/-- The chains of the join missing an object on the right. -/
def missingRight : (nerve (C ⋆ Fin (n + 1))).Subcomplex where
  obj _ := {c | ∃ i, ∀ j, (c : ComposableArrows _ _).obj j ≠ .right i}
  map g := fun _ h ↦ h.imp fun _ hi j ↦ hi (g.unop.toOrderHom j)

theorem joinFace_mem_missingRight {a : SimplexCategory}
    (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a)) (y : b ⟶ joinObj n a)
    (hy : MissesRight y) : joinFace κ y ∈ (missingRight n C).obj (op b) :=
  hy.imp fun i hi l e ↦ by
    obtain ⟨k, hk⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a.len) (n := n) (y.toOrderHom l)
    · rw [joinFace_obj_left κ y hk] at e
      exact nomatch e
    · rw [joinFace_obj_right κ y hj] at e
      exact hi l (by rw [hj, Join.right.inj e])

omit c hc in
/-- A chain lying on the right is known by its places. -/
theorem eq_comp_inclRight (d : ComposableArrows (C ⋆ Fin (n + 1)) b.len)
    (hd : ∀ l, (sideHom d).toOrderHom l ≠ 0) :
    d = (placeHom d).toOrderHom.monotone.functor ⋙ Join.inclRight C (Fin (n + 1)) := by
  have key : ∀ {x x' y y' : C ⋆ Fin (n + 1)} {i j : Fin (n + 1)}, x = .right i → y = .right j →
      x = x' → y = y' → ∀ (f : x ⟶ y) (f' : x' ⟶ y'), f ≍ f' := by
    rintro x _ y _ i j rfl rfl rfl rfl f f'
    exact heq_of_eq (Subsingleton.elim (α := ULift (i ⟶ j)) f f')
  exact Functor.hext (fun l ↦ obj_eq_right d (hd l)) fun l l' v ↦ key (obj_eq_right d (hd l))
    (obj_eq_right d (hd l')) (obj_eq_right d (hd l)) (obj_eq_right d (hd l')) _ _

omit c hc in
/-- Every chain missing an object on the right is a face of a chain followed by `⦋n⦌` which
misses one, or lies on the right. -/
theorem exists_joinChain_or_right (d : (nerve (C ⋆ Fin (n + 1))).obj (op b))
    (hd : d ∈ (missingRight n C).obj (op b)) :
    (∃ (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op b)) (y : b ⟶ joinObj n b),
      MissesRight y ∧ joinFace κ y = d) ∨
    ∃ s : b ⟶ ⦋n⦌, (∃ i, ∀ l, s.toOrderHom l ≠ i) ∧
      d = s.toOrderHom.monotone.functor ⋙ Join.inclRight C (Fin (n + 1)) := by
  by_cases hl : ∃ l, (sideHom (b := b) d).toOrderHom l = 0
  · obtain ⟨κ, -, hκ⟩ := exists_joinFace_collapse d hl
    refine Or.inl ⟨κ, _, hd.imp fun i hi l e ↦ hi l ?_, hκ⟩
    rw [← hκ]
    exact joinFace_obj_right κ _ e
  · simp only [not_exists] at hl
    refine Or.inr ⟨placeHom d, hd.imp fun i hi l e ↦ hi l ?_, eq_comp_inclRight d hl⟩
    rw [obj_eq_right d (hl l), e]

omit c hc in
/-- Values on the boundary of the joins, with those on the right, are a map out of the chains
missing an object on the right. -/
theorem exists_hom_missingRight {Y : SSet.{u}}
    (bd : Boundary (SSet.uliftFunctor.{u, 0}.obj (nerve C)) Y n)
    (top : ∀ {b : SimplexCategory} (s : b ⟶ ⦋n⦌), (∃ i, ∀ l, s.toOrderHom l ≠ i) → Y.obj (op b))
    (top_comp : ∀ {b b' : SimplexCategory} (g : b' ⟶ b) (s : b ⟶ ⦋n⦌) (h : _) (h' : _),
      top (g ≫ s) h' = Y.map g.op (top s h))
    (htop : ∀ {a b : SimplexCategory} (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a))
      (s : b ⟶ ⦋n⦌) (hs : _) (hm : _), bd.val κ (s ≫ rightIncl n a) hm = top s hs) :
    ∃ M : SSet.uliftFunctor.{u, 0}.obj (missingRight n C : SSet.{0}) ⟶ Y,
      (∀ {a b : SimplexCategory} (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a))
        (y : b ⟶ joinObj n a) (hy : MissesRight y) (hm : _),
          M.app (op b) ⟨⟨joinFace κ y, hm⟩⟩ = bd.val κ y hy) ∧
      ∀ {b : SimplexCategory} (s : b ⟶ ⦋n⦌) (hs : _) (hm : _),
        M.app (op b) ⟨⟨s.toOrderHom.monotone.functor ⋙ Join.inclRight C (Fin (n + 1)), hm⟩⟩ =
          top s hs := by
  classical
  have hR : ∀ {b : SimplexCategory} (d : ComposableArrows (C ⋆ Fin (n + 1)) b.len),
      d ∈ (missingRight n C).obj (op b) → (∀ l, (sideHom d).toOrderHom l ≠ 0) →
        ∃ i, ∀ l, (placeHom d).toOrderHom l ≠ i := fun d hd hl ↦
    hd.imp fun i hi l e ↦ hi l (by rw [obj_eq_right d (hl l), e])
  let w : ∀ (k : SimplexCategoryᵒᵖ),
      (SSet.uliftFunctor.{u, 0}.obj (missingRight n C : SSet.{0})).obj k → Y.obj k := fun k d ↦
    if hl : ∃ l, (sideHom (b := k.unop) d.down.1).toOrderHom l = 0 then
      bd.val (exists_joinFace_collapse.{u} (b := k.unop) d.down.1 hl).choose
        (collapse (placeHom (b := k.unop) d.down.1) (sideHom (b := k.unop) d.down.1))
        (d.down.2.imp fun i hi l e ↦ hi l (by
          rw [← (exists_joinFace_collapse.{u} (b := k.unop) d.down.1 hl).choose_spec.2]
          exact joinFace_obj_right _ _ e))
    else top (placeHom (b := k.unop) d.down.1) (hR _ d.down.2 fun l e ↦ hl ⟨l, e⟩)
  have hw₁ : ∀ {a b : SimplexCategory}
      (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a)) (y : b ⟶ joinObj n a)
      (hy : MissesRight y) (hm : _), w (op b) ⟨⟨joinFace κ y, hm⟩⟩ = bd.val κ y hy := by
    intro a b κ y hy hm
    by_cases hl : ∃ l, (sideHom (joinFace κ y)).toOrderHom l = 0
    · refine (dif_pos hl).trans (val_eq_of_joinFace_eq bd hy _ ?_ hl).symm
      exact (exists_joinFace_collapse.{u} (joinFace κ y) hl).choose_spec.2.symm
    · refine (dif_neg hl).trans ?_
      have hy' : y = placeHom (joinFace κ y) ≫ rightIncl n a := hom_ext fun l ↦ by
        obtain ⟨i, hi⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a.len) (n := n) (y.toOrderHom l)
        · exact absurd ⟨l, (sideHom_eq_zero_iff _).2 ⟨_, joinFace_obj_left κ y hi⟩⟩ hl
        · show y.toOrderHom l = RelativeJoin.right (rightVal _)
          rw [joinFace_obj_right κ y hj, hj]
          rfl
      exact ((bd.val_congr κ hy' hy (hy' ▸ hy)).trans (htop κ _ _ _)).symm
  have hw₂ : ∀ {b : SimplexCategory} (s : b ⟶ ⦋n⦌) (hs : _) (hm : _),
      w (op b) ⟨⟨s.toOrderHom.monotone.functor ⋙ Join.inclRight C (Fin (n + 1)), hm⟩⟩ =
        top s hs := fun {b} s hs hm ↦ by
    have key : ∀ {s' : b ⟶ ⦋n⦌} (_ : s' = s) (h' : ∃ i, ∀ l, s'.toOrderHom l ≠ i),
        top s' h' = top s hs := by
      rintro _ rfl _
      rfl
    refine (dif_neg ?_).trans (key ?_ _)
    · rintro ⟨l, hl⟩
      exact Fin.zero_ne_one.symm hl
    · exact hom_ext fun l ↦ rfl
  refine ⟨{ app := fun k ↦ ↾w k
            naturality := fun k k' g ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨d, hd⟩⟩ ↦ ?_ }, hw₁, hw₂⟩
  show w k' _ = Y.map g (w k ⟨⟨d, hd⟩⟩)
  obtain ⟨κ, y, hy, rfl⟩ | ⟨s, hs, rfl⟩ :=
    exists_joinChain_or_right.{u} (b := k.unop) d hd
  · refine (hw₁ κ (g.unop ≫ y) (hy.comp _) _).trans ?_
    rw [bd.val_comp κ y hy g.unop]
    exact congrArg (Y.map g) (hw₁ κ y hy hd).symm
  · refine (hw₂ (g.unop ≫ s) (hs.imp fun i hi l ↦ hi _) _).trans ?_
    rw [top_comp g.unop s hs]
    exact congrArg (Y.map g) (hw₂ s hs hd).symm

end Canon.RelativeExtension
