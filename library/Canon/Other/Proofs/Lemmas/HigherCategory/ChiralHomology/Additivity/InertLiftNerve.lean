import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertFibres
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.LiftForget
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase

/-!
# The inert arrows over a partial grid model the inert lifts

A chain of inert pointed maps and a chain of arrows to `Y` over one chain of partial grids are a
chain of inert lifts. So the inert arrows, pulled back to the partial grids over `Y`, are a base
change of the trivial fibration over the inert pointed maps, and model the nerve of inert lifts.

## Main definitions

* `Canon.PartialGrid.toLiftNerve`

## Main results

* `Canon.PartialGrid.isWeakEquivalence_toLiftNerve`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

namespace Canon.PartialGrid

variable {n : ℕ} (m : SegalGamma) (Y : PartialGrid n)

/-- The inert arrows, pulled back to the partial grids over `Y`. -/
noncomputable abbrev inertUnder : SSet.{0} :=
  (SSet.baseChange.complex (nerveMap (Under.forget (op Y)))
    ((inertSlice n m).ι ≫ gridSliceBase n m) : SSet.{0})

variable {m Y} {J : Type} [Category J]

section zip

variable (c : J ⥤ Under (op Y)) (p : J ⥤ PointedMaps n m)
  (hp : ∀ j, SegalGamma.IsInert (p.obj j).unop.hom)
  (h : p ⋙ pointedMapsBase n m = c ⋙ Under.forget (op Y))

/-- An arrow to `Y` and an inert pointed map over one chain of partial grids, as an inert lift. -/
noncomputable def zipObj (j : J) : InertLift m Y where
  obj := StructuredArrow.mk (Y := Over.mk (c.obj j).hom.unop)
    ((p.obj j).unop.hom ≫ eqToHom (congrArg (fun X : (PartialGrid n)ᵒᵖ ↦ X.unop.size)
      (Functor.congr_obj h j)))
  property := by
    have key : ∀ {X Z : SegalGamma} (f : m ⟶ X) (e : X = Z),
        SegalGamma.IsInert f → SegalGamma.IsInert (f ≫ eqToHom e) := by
      rintro X _ f rfl hf
      rwa [eqToHom_refl, Category.comp_id]
    exact key _ _ (hp j)

theorem zip_hom {i j : J} (u : i ⟶ j) : (zipObj c p hp h j).obj.hom ≫
    (occupied n).map (c.map u).right.unop = (zipObj c p hp h i).obj.hom := by
  have e := Functor.congr_hom h u
  have key : ∀ {A A' B B' : PartialGrid n} (f : m ⟶ A.size) (g : m ⟶ B.size) (a : op A' ⟶ op B')
      (b : op A ⟶ op B) (hA : op A = op A') (hB : op B = op B'),
      b = eqToHom hA ≫ a ≫ eqToHom hB.symm → g ≫ (occupied n).map b.unop = f →
        (g ≫ eqToHom (congrArg (fun X : (PartialGrid n)ᵒᵖ ↦ X.unop.size) hB)) ≫
          (occupied n).map a.unop =
            f ≫ eqToHom (congrArg (fun X : (PartialGrid n)ᵒᵖ ↦ X.unop.size) hA) := by
    intro A A' B B' f g a b hA hB hb hg
    obtain rfl : A = A' := op_injective hA
    obtain rfl : B = B' := op_injective hB
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hb
    erw [Category.comp_id, Category.comp_id]
    rw [← hb, hg]
  exact key _ _ (c.map u).right _ (Functor.congr_obj h i) (Functor.congr_obj h j) e
    (StructuredArrow.w (p.map u).unop)

/-- A chain of arrows to `Y` and one of inert pointed maps over one chain of partial grids, as a
chain of inert lifts. -/
noncomputable def zipLifts : J ⥤ (InertLift m Y)ᵒᵖ where
  obj j := op (zipObj c p hp h j)
  map {i j} u := (ObjectProperty.homMk (StructuredArrow.homMk
    (Over.homMk (c.map u).right.unop (congrArg Quiver.Hom.unop (Under.w (c.map u))))
    (zip_hom c p hp h u))).op
  map_id j := by
    refine Quiver.Hom.unop_inj (InducedCategory.hom_ext (StructuredArrow.hom_ext _ _
      (Over.OverMorphism.ext ?_)))
    exact congrArg Quiver.Hom.unop ((Under.forget (op Y)).congr_map (c.map_id j))
  map_comp u v := by
    refine Quiver.Hom.unop_inj (InducedCategory.hom_ext (StructuredArrow.hom_ext _ _
      (Over.OverMorphism.ext ?_)))
    exact congrArg Quiver.Hom.unop ((Under.forget (op Y)).congr_map (c.map_comp u v))

theorem zipLifts_under : zipLifts c p hp h ⋙ liftUnder m Y = c :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem zipLifts_pointed : zipLifts c p hp h ⋙ liftPointed m Y = p := by
  have key : ∀ (t : PointedMaps n m) (X : PartialGrid n) (e : op t.unop.right = op X),
      op (StructuredArrow.mk (T := occupied n) (t.unop.hom ≫
        eqToHom (congrArg (fun X : (PartialGrid n)ᵒᵖ ↦ X.unop.size) e))) = t := by
    intro t X e
    obtain rfl : t.unop.right = X := op_injective e
    exact congrArg (fun q ↦ op (StructuredArrow.mk (T := occupied n) q)) (Category.comp_id _)
  refine pointedMaps_ext (fun j ↦ key _ _ (Functor.congr_obj h j)) fun {i j} u ↦ ?_
  exact (isRightFibration_toPointedMaps.heq_of_unop (Functor.congr_obj h i) (Functor.congr_obj h j)
    (Functor.hcongr_hom h u)).symm

end zip

variable (m Y) in
/-- Chains of lifts are known by their chains of arrows to `Y` and of pointed maps. -/
theorem liftNerve_ext {k : SimplexCategoryᵒᵖ} {c c' : (nerve (InertLift m Y)ᵒᵖ).obj k}
    (h₁ : c ⋙ liftUnder m Y = c' ⋙ liftUnder m Y)
    (h₂ : c ⋙ liftPointed m Y = c' ⋙ liftPointed m Y) : c = c' := by
  have hobj : ∀ (w w' : (InertLift m Y)ᵒᵖ), (liftUnder m Y).obj w = (liftUnder m Y).obj w' →
      (liftPointed m Y).obj w = (liftPointed m Y).obj w' → w = w' := by
    rintro ⟨⟨⟨⟨⟨⟩⟩, ⟨L, ⟨⟨⟩⟩, a⟩, f⟩, _⟩⟩ ⟨⟨⟨⟨⟨⟩⟩, ⟨L', ⟨⟨⟩⟩, a'⟩, f'⟩, _⟩⟩ e e'
    obtain rfl : L = L' := congrArg (fun z : Under (op Y) ↦ z.right.unop) e
    obtain rfl : a = a' := Quiver.Hom.op_inj (eq_of_heq (congr_arg_heq Comma.hom e))
    obtain rfl : f = f' := eq_of_heq (congr_arg_heq (fun z : PointedMaps n m ↦ z.unop.hom) e')
    rfl
  have : (liftUnder m Y).Faithful := ⟨fun {w w'} a b e ↦ Quiver.Hom.unop_inj
    (InducedCategory.hom_ext (StructuredArrow.hom_ext _ _ (Over.OverMorphism.ext
      (Quiver.Hom.op_inj (congrArg CommaMorphism.right e)))))⟩
  refine Functor.hext (fun i ↦ hobj _ _ (Functor.congr_obj h₁ i) (Functor.congr_obj h₂ i))
    fun i j u ↦ ?_
  have key : ∀ {w w' z z' : (InertLift m Y)ᵒᵖ} (a : w ⟶ z) (b : w' ⟶ z'), w = w' → z = z' →
      (liftUnder m Y).map a ≍ (liftUnder m Y).map b → a ≍ b := by
    intro w w' z z' a b hw hz e
    subst hw hz
    exact heq_of_eq ((liftUnder m Y).map_injective (eq_of_heq e))
  exact key _ _ (hobj _ _ (Functor.congr_obj h₁ i) (Functor.congr_obj h₂ i))
    (hobj _ _ (Functor.congr_obj h₁ j) (Functor.congr_obj h₂ j)) (Functor.hcongr_hom h₁ u)

theorem pointedChain_proj {k : SimplexCategoryᵒᵖ} (x : (gridSlice n m : SSet.{0}).obj k) :
    pointedChain x ⋙ pointedMapsBase n m = x.1.2 :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The pointed maps and the arrows to `Y` of a simplex lie over one chain of partial grids. -/
theorem pointedChain_comp_base {k : SimplexCategoryᵒᵖ} (z : (inertUnder m Y).obj k) :
    pointedChain z.1.1.1 ⋙ pointedMapsBase n m = z.1.2 ⋙ Under.forget (op Y) := by
  have h : z.1.1.1.1.2 = z.1.2 ⋙ Under.forget (op Y) := z.2
  exact (pointedChain_proj z.1.1.1).trans h

/-- The inert lifts of a simplex. -/
noncomputable def liftChain {k : SimplexCategoryᵒᵖ} (z : (inertUnder m Y).obj k) :
    ComposableArrows (InertLift m Y)ᵒᵖ k.unop.len :=
  zipLifts z.1.2 (pointedChain z.1.1.1) ((mem_inertSlice_iff _).1 z.1.1.2)
    (pointedChain_comp_base z)

theorem liftChain_under {k : SimplexCategoryᵒᵖ} (z : (inertUnder m Y).obj k) :
    liftChain z ⋙ liftUnder m Y = z.1.2 :=
  zipLifts_under _ _ _ _

theorem liftChain_pointed {k : SimplexCategoryᵒᵖ} (z : (inertUnder m Y).obj k) :
    liftChain z ⋙ liftPointed m Y = pointedChain z.1.1.1 :=
  zipLifts_pointed _ _ _ _

theorem pointedChain_map {k k' : SimplexCategoryᵒᵖ} (g : k ⟶ k')
    (x : (gridSlice n m : SSet.{0}).obj k) :
    pointedChain ((gridSlice n m : SSet.{0}).map g x) =
      g.unop.toOrderHom.monotone.functor ⋙ pointedChain x :=
  pointedMaps_ext (fun i ↦ congrArg (fun q ↦ op (StructuredArrow.mk (T := occupied n) q))
    (eq_of_heq (pointedMap_map g x i))) fun _ ↦ HEq.rfl

theorem liftChain_map {k k' : SimplexCategoryᵒᵖ} (g : k ⟶ k') (z : (inertUnder m Y).obj k) :
    liftChain ((inertUnder m Y).map g z) =
      g.unop.toOrderHom.monotone.functor ⋙ liftChain z := by
  refine liftNerve_ext m Y (k := k') ((liftChain_under _).trans ?_) ((liftChain_pointed _).trans ?_)
  · exact congrArg (g.unop.toOrderHom.monotone.functor ⋙ ·) (liftChain_under z).symm
  · show _ = g.unop.toOrderHom.monotone.functor ⋙ (liftChain z ⋙ liftPointed m Y)
    rw [liftChain_pointed]
    exact pointedChain_map g _

variable (m Y) in
/-- The chain of inert lifts of an inert arrow and a chain of arrows to `Y`. -/
noncomputable def toLiftNerve : inertUnder m Y ⟶ nerve (InertLift m Y)ᵒᵖ where
  app _ := ↾liftChain
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun z ↦ liftChain_map g z

theorem toLiftNerve_under : toLiftNerve m Y ≫ nerveMap (liftUnder m Y) =
    (SSet.baseChange.complex (nerveMap (Under.forget (op Y)))
      ((inertSlice n m).ι ≫ gridSliceBase n m)).ι ≫ snd _ _ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ liftChain_under z

theorem toLiftNerve_pointed : toLiftNerve m Y ≫ nerveMap (liftPointed m Y) =
    (SSet.baseChange.complex (nerveMap (Under.forget (op Y)))
      ((inertSlice n m).ι ≫ gridSliceBase n m)).ι ≫ fst _ _ ≫ (inertSlice n m).ι ≫
        toPointedMaps n m :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ liftChain_pointed z

variable (m Y) in
/-- The chains of lifts as chains of inert pointed maps. -/
noncomputable def liftInert : nerve (InertLift m Y)ᵒᵖ ⟶ (inertMaps n m : SSet.{0}) :=
  SSet.Subcomplex.lift (nerveMap (liftPointed m Y)) (by
    rintro k - ⟨c, rfl⟩ i
    exact (c.obj i).unop.property)

theorem toLiftNerve_liftInert : toLiftNerve m Y ≫ liftInert m Y =
    ((SSet.baseChange.complex (nerveMap (Under.forget (op Y)))
      ((inertSlice n m).ι ≫ gridSliceBase n m)).ι ≫ fst _ _) ≫
        (inertMaps n m).fromPreimage (toPointedMaps n m) :=
  (cancel_mono (inertMaps n m).ι).1 (toLiftNerve_pointed.trans (Category.assoc _ _ _).symm)

/-- A chain of lifts and an inert arrow with one chain of pointed maps lie over one chain of
partial grids. -/
theorem mem_inertUnder {W : SSet.{0}} (a : W ⟶ nerve (InertLift m Y)ᵒᵖ)
    (b : W ⟶ (inertSlice n m : SSet.{0}))
    (w : a ≫ nerveMap (liftPointed m Y) = b ≫ (inertSlice n m).ι ≫ toPointedMaps n m) :
    b ≫ (inertSlice n m).ι ≫ gridSliceBase n m =
      (a ≫ nerveMap (liftUnder m Y)) ≫ nerveMap (Under.forget (op Y)) := by
  rw [← toPointedMaps_proj, ← Category.assoc (inertSlice n m).ι, ← Category.assoc b, ← w,
    Category.assoc, Category.assoc]
  rfl

/-- Maps to the nerve of lifts are known by their composites to the arrows to `Y` and to the
pointed maps. -/
theorem toLiftNerve_hom_ext {W : SSet.{0}} {a b : W ⟶ nerve (InertLift m Y)ᵒᵖ}
    (h₁ : a ≫ nerveMap (liftUnder m Y) = b ≫ nerveMap (liftUnder m Y))
    (h₂ : a ≫ nerveMap (liftPointed m Y) = b ≫ nerveMap (liftPointed m Y)) : a = b :=
  SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ liftNerve_ext m Y
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ k) z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ k) z)

/-- The inert arrows over `Y` are the base change of those over the inert pointed maps. -/
theorem isPullback_toLiftNerve : IsPullback (toLiftNerve m Y)
    ((SSet.baseChange.complex (nerveMap (Under.forget (op Y)))
      ((inertSlice n m).ι ≫ gridSliceBase n m)).ι ≫ fst _ _) (liftInert m Y)
    ((inertMaps n m).fromPreimage (toPointedMaps n m)) := by
  have cond : ∀ {W : SSet.{0}} (a : W ⟶ nerve (InertLift m Y)ᵒᵖ)
      (b : W ⟶ (inertSlice n m : SSet.{0})),
      a ≫ liftInert m Y = b ≫ (inertMaps n m).fromPreimage (toPointedMaps n m) →
        a ≫ nerveMap (liftPointed m Y) = b ≫ (inertSlice n m).ι ≫ toPointedMaps n m :=
    fun a b e ↦ (Category.assoc a (liftInert m Y) (inertMaps n m).ι).symm.trans
      ((congrArg (· ≫ (inertMaps n m).ι) e).trans (Category.assoc _ _ _))
  refine ⟨⟨toLiftNerve_liftInert⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ SSet.Subcomplex.lift (lift s.snd (s.fst ≫ nerveMap (liftUnder m Y))) ?_)
    (fun s ↦ toLiftNerve_hom_ext ?_ ?_) (fun _ ↦ rfl) fun s f h₁ h₂ ↦ ?_⟩⟩
  · rintro k - ⟨z, rfl⟩
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (mem_inertUnder _ _ (cond s.fst s.snd s.condition)) k) z
  · rw [Category.assoc, toLiftNerve_under]
    rfl
  · rw [Category.assoc, toLiftNerve_pointed, cond s.fst s.snd s.condition]
    rfl
  · refine (cancel_mono (SSet.Subcomplex.ι _)).1
      (CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans h₂) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) toLiftNerve_under.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap (liftUnder m Y)) h₁)))

/-- **The inert arrows over `Y` model the inert lifts.** -/
theorem isWeakEquivalence_toLiftNerve : IsWeakEquivalence (toLiftNerve m Y) :=
  .of_rlp (MorphismProperty.of_isPullback isPullback_toLiftNerve.flip
    rlp_fromPreimage_toPointedMaps)

end Canon.PartialGrid
