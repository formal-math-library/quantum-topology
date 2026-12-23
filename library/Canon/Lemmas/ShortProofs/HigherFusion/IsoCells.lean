/-
Isomorphisms as cells of the category of compatible equivalences: the path adjunction.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PathObject
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Natural isomorphisms as homotopies

An equivalence into the paths of `B` is a pair of equivalences into `B` with a compatible monoidal
isomorphism.  These pairs compose horizontally and form a category with the same objects.  The
inclusion of the category of equivalences into it is left adjoint to taking paths, and both ends
are functors that split it.  Hence the inclusion is a homotopy equivalence of classifying spaces
and the two ends are homotopic: adding natural isomorphisms as cells does not change the space.

## Main results

* `HigherFusion.SVectNondegenerate.CellCat`: the category of isomorphism cells.
* `HigherFusion.SVectNondegenerate.CellCat.adjunction`: the inclusion is left adjoint to paths.
* `HigherFusion.SVectNondegenerate.CellCat.sourceEnd`, `CellCat.targetEnd`: the two ends.
-/

namespace HigherFusion.SVectNondegenerate

open CategoryTheory MonoidalCategory TensorCat

universe u

variable {v : Type u} [Field v] {A B C D : SVectNondegenerate v}

theorem IsoPair.heq_hom {X X' Y Y' : PathCat B} {h : X ⟶ Y} {h' : X' ⟶ Y'} (hX : X = X')
    (hY : Y = Y') (e : HEq h.hom h'.hom) : HEq h h' := by
  subst hX hY
  exact heq_of_eq (InducedCategory.hom_ext (eq_of_heq e))

/-- The functor of an equivalence into paths. -/
abbrev intoPaths (k : B ⟶ path C) : B.carrier ⥤ PathCat C := Hom.functor k

noncomputable instance (k : B ⟶ path C) : (intoPaths k).Braided := Hom.instBraided k

theorem cancel_conjugation {C : Type*} [Category C] [MonoidalCategory C]
    {X X' X'' Y Y' Y'' P Q R : C} (a : X ⟶ X') (b : X' ⟶ X'') (c : X'' ⟶ X') (a' : Y ⟶ Y')
    (b' : Y' ⟶ Y'') (c' : Y'' ⟶ Y') (μ : X'' ⊗ Y'' ⟶ P) (m : P ⟶ Q) (r : Q ⟶ R)
    (hb : b ≫ c = 𝟙 X') (hb' : b' ≫ c' = 𝟙 Y') {μ' : X' ⊗ Y' ⟶ Q}
    (n : (c ⊗ₘ c') ≫ μ' = μ ≫ m) :
    ((a ≫ b) ⊗ₘ (a' ≫ b')) ≫ μ ≫ m ≫ r = (a ⊗ₘ a') ≫ μ' ≫ r := by
  rw [← Category.assoc μ, ← n, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Category.assoc, hb, hb', Category.comp_id, Category.comp_id]

/-- The action of an equivalence into paths on paths. -/
noncomputable def pathMapFunctor (k : B ⟶ path C) : PathCat B ⥤ PathCat C where
  obj X := ⟨((intoPaths k).obj X.left).left, ((intoPaths k).obj X.right).right,
    ((intoPaths k).obj X.left).iso ≪≫ (pathTarget C).mapIso ((intoPaths k).mapIso X.iso)⟩
  map h := InducedCategory.homMk ((intoPaths k).map h.hom).hom
  map_id X := InducedCategory.hom_ext (congrArg InducedCategory.Hom.hom ((intoPaths k).map_id X.left) :)
  map_comp a b := InducedCategory.hom_ext
    (congrArg InducedCategory.Hom.hom ((intoPaths k).map_comp a.hom b.hom) :)

noncomputable instance (k : B ⟶ path C) : (pathMapFunctor k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk
        ((pathSource C).mapIso (Functor.Monoidal.εIso (intoPaths k)))
      μIso := fun X Y => InducedCategory.isoMk
        ((pathSource C).mapIso (Functor.Monoidal.μIso (intoPaths k) X.left Y.left))
      μIso_hom_natural_left := fun h X => InducedCategory.hom_ext
        (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.μ_natural_left (intoPaths k) h.hom X.left) :)
      μIso_hom_natural_right := fun X h => InducedCategory.hom_ext
        (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.μ_natural_right (intoPaths k) X.left h.hom) :)
      associativity := fun X Y Z => InducedCategory.hom_ext
        (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.associativity (intoPaths k) X.left Y.left Z.left) :)
      left_unitality := fun X => InducedCategory.hom_ext
        (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.left_unitality (intoPaths k) X.left) :)
      right_unitality := fun X => InducedCategory.hom_ext
        (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.right_unitality (intoPaths k) X.left) :) }

noncomputable instance (k : B ⟶ path C) : (pathMapFunctor k).Braided where
  braided X Y := InducedCategory.hom_ext
    (congrArg InducedCategory.Hom.hom
      (Functor.LaxBraided.braided (F := intoPaths k) X.left Y.left) :)

/-- An equivalence into paths, extended to paths. -/
noncomputable def pathMap (k : B ⟶ path C) : path B ⟶ path C where
  functor := pathMapFunctor k
  equivalence := by
    obtain ⟨h₁, h₂, h₃⟩ := Hom.equivalence k
    have : (intoPaths k).Additive := h₁
    have : (intoPaths k).Linear v := h₂
    have : (intoPaths k).IsEquivalence := h₃
    exact ⟨⟨fun {_ _ a b} => InducedCategory.hom_ext (congrArg InducedCategory.Hom.hom
        ((intoPaths k).map_add (f := a.hom) (g := b.hom)) :)⟩,
      ⟨fun a r => InducedCategory.hom_ext (congrArg InducedCategory.Hom.hom
        ((intoPaths k).map_smul r a.hom) :)⟩,
      { faithful := ⟨fun {_ _ a b} h => InducedCategory.hom_ext ((intoPaths k).map_injective
          (InducedCategory.hom_ext (congrArg InducedCategory.Hom.hom h :)))⟩
        full := ⟨fun {X Y} h => ⟨InducedCategory.homMk
          ((intoPaths k).preimage (InducedCategory.homMk h.hom)), InducedCategory.hom_ext
            (congrArg InducedCategory.Hom.hom ((intoPaths k).map_preimage _) :)⟩⟩
        essSurj := ⟨fun X => ⟨(diagonal B).obj ((intoPaths k).objPreimage X),
          ⟨InducedCategory.isoMk ((pathSource C).mapIso
            ((intoPaths k).objObjPreimageIso X))⟩⟩⟩ }⟩
  iso := NatIso.ofComponents
    (fun e => InducedCategory.isoMk ((pathSource C).mapIso ((Hom.iso k).app e)))
    (fun a => InducedCategory.hom_ext
      (congrArg InducedCategory.Hom.hom ((Hom.iso k).hom.naturality a) :))
  isMonoidal := by
    have hk := Hom.isMonoidal k
    refine ⟨InducedCategory.hom_ext ?_, fun X Y => InducedCategory.hom_ext ?_⟩
    · refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom hk.unit :)
      change ((Functor.LaxMonoidal.ε (intoPaths k)).hom ≫ ((intoPaths k).map
        (𝟙 (𝟙_ B.carrier) ≫ Functor.LaxMonoidal.ε B.embedding)).hom) ≫ _ = _
      rw [Category.id_comp]
      rfl
    · refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom (hk.tensor X Y) :)
      change ((Functor.LaxMonoidal.μ (intoPaths k) (B.embedding.obj X) (B.embedding.obj Y)).hom ≫
        ((intoPaths k).map (𝟙 (B.embedding.obj X ⊗ B.embedding.obj Y) ≫
          Functor.LaxMonoidal.μ B.embedding X Y)).hom) ≫ _ = _
      rw [Category.id_comp]
      rfl

theorem pathMapFunctor_obj_iso (k : B ⟶ path C) (X : PathCat B) :
    ((pathMapFunctor k).obj X).iso.hom =
      ((intoPaths k).map X.iso.hom).hom ≫ ((intoPaths k).obj X.right).iso.hom := by
  simp [pathMapFunctor, pathTarget]

theorem pathMapFunctor_obj_iso_inv (k : B ⟶ path C) (X : PathCat B) :
    ((pathMapFunctor k).obj X).iso.inv =
      ((intoPaths k).obj X.right).iso.inv ≫ ((intoPaths k).map X.iso.inv).hom := by
  simp [pathMapFunctor, pathTarget]

/-- The start of an extension to paths. -/
theorem pathMap_start (k : B ⟶ path C) :
    pathMap k ≫ pathStart C = pathStart B ≫ k ≫ pathStart C := by
  refine Hom.ext' rfl ?_ (fun X Y => ?_) (fun e => ?_) <;> refine heq_of_eq ?_
  · erw [Hom.comp_ε, Hom.comp_ε, Hom.comp_ε]
    exact ((congrArg (_ ≫ ·) ((Hom.functor (k ≫ pathStart C)).map_id _)).trans
      (Category.comp_id _)).symm
  · erw [Hom.comp_μ, Hom.comp_μ, Hom.comp_μ]
    exact ((congrArg (_ ≫ ·) ((Hom.functor (k ≫ pathStart C)).map_id _)).trans
      (Category.comp_id _)).symm
  · erw [Hom.comp_iso, Hom.comp_iso, Hom.comp_iso]
    exact ((congrArg (· ≫ _) ((Hom.functor (k ≫ pathStart C)).map_id _)).trans
      (Category.id_comp _)).symm

/-- The end of an extension to paths. -/
theorem pathMap_end (k : B ⟶ path C) :
    pathMap k ≫ pathEnd C = pathEnd B ≫ k ≫ pathEnd C := by
  have hF : pathMapFunctor k ⋙ pathTarget C = pathTarget B ⋙ intoPaths k ⋙ pathTarget C :=
    Functor.hext (fun _ => rfl) fun X Y h => heq_of_eq (by
      change ((pathMapFunctor k).obj X).iso.inv ≫ ((intoPaths k).map h.hom).hom ≫
          ((pathMapFunctor k).obj Y).iso.hom =
        ((intoPaths k).obj X.right).iso.inv ≫
          ((intoPaths k).map (X.iso.inv ≫ h.hom ≫ Y.iso.hom)).hom ≫
            ((intoPaths k).obj Y.right).iso.hom
      rw [pathMapFunctor_obj_iso, pathMapFunctor_obj_iso_inv]
      simp only [Functor.map_comp, InducedCategory.comp_hom, Category.assoc]
      exact Category.assoc _ _ _)
  refine Hom.ext' hF ?_ (fun X Y => ?_) (fun e => ?_) <;> refine heq_of_eq ?_
  · erw [Hom.comp_ε, Hom.comp_ε, Hom.comp_ε]
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) ((Hom.functor (k ≫ pathEnd C)).map_id _)).trans
      (Category.comp_id _)).symm
    refine congrArg (_ ≫ ·) ?_
    refine congrArg (𝟙 (𝟙_ C.carrier) ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact (pathMapFunctor_obj_iso k _).trans ((congrArg (· ≫ _)
      (congrArg InducedCategory.Hom.hom ((intoPaths k).map_id _))).trans (Category.id_comp _))
  · erw [Hom.comp_μ, Hom.comp_μ, Hom.comp_μ]
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) ((Hom.functor (k ≫ pathEnd C)).map_id _)).trans
      (Category.comp_id _)).symm
    refine congrArg (_ ≫ ·) ?_
    have n := congrArg InducedCategory.Hom.hom
      (Functor.LaxMonoidal.μ_natural (intoPaths k) X.iso.hom Y.iso.hom)
    change (((pathMapFunctor k).obj X).iso.inv ⊗ₘ ((pathMapFunctor k).obj Y).iso.inv) ≫
        (Functor.LaxMonoidal.μ (intoPaths k) X.left Y.left).hom ≫
          ((pathMapFunctor k).obj (X ⊗ Y)).iso.hom =
      (((intoPaths k).obj X.right).iso.inv ⊗ₘ ((intoPaths k).obj Y.right).iso.inv) ≫
        (Functor.LaxMonoidal.μ (intoPaths k) X.right Y.right).hom ≫
          ((intoPaths k).obj (X.right ⊗ Y.right)).iso.hom
    rw [pathMapFunctor_obj_iso k (X ⊗ Y), pathMapFunctor_obj_iso_inv, pathMapFunctor_obj_iso_inv]
    exact cancel_conjugation (C := C.carrier) _ _ _ _ _ _ _ _ _
      ((InducedCategory.comp_hom _ _).symm.trans ((congrArg InducedCategory.Hom.hom
        (((intoPaths k).mapIso X.iso).inv_hom_id)) :))
      ((InducedCategory.comp_hom _ _).symm.trans ((congrArg InducedCategory.Hom.hom
        (((intoPaths k).mapIso Y.iso).inv_hom_id)) :))
      n
  · erw [Hom.comp_iso, Hom.comp_iso, Hom.comp_iso]
    refine Eq.trans ?_ ((congrArg (· ≫ _) ((Hom.functor (k ≫ pathEnd C)).map_id _)).trans
      (Category.id_comp _)).symm
    refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
    exact (pathMapFunctor_obj_iso_inv k _).trans ((congrArg (_ ≫ ·)
      (congrArg InducedCategory.Hom.hom ((intoPaths k).map_id _))).trans (Category.comp_id _))

/-- Equivalences into paths agree when they do on objects and at the start. -/
theorem eq_of_start {f g : A ⟶ path C} (h₀ : ∀ X, (intoPaths f).obj X = (intoPaths g).obj X)
    (h : f ≫ pathStart C = g ≫ pathStart C) : f = g := by
  have hF : intoPaths f ⋙ pathSource C = intoPaths g ⋙ pathSource C := congrArg Hom.functor h
  refine Hom.ext' (Functor.hext h₀ fun X Y a => IsoPair.heq_hom (h₀ X) (h₀ Y) ?_) ?_
    (fun X Y => ?_) (fun e => ?_)
  · exact congr_arg_heq (fun F : A.carrier ⥤ C.carrier => F.map a) hF
  · refine IsoPair.heq_hom rfl (h₀ _) ?_
    refine HEq.trans (heq_of_eq ?_) ((congr_arg_heq
      (fun φ : A ⟶ C => Functor.LaxMonoidal.ε (Hom.functor φ)) h).trans (heq_of_eq ?_))
    · exact ((Hom.comp_ε f (pathStart C)).trans (Category.id_comp _)).symm
    · exact (Hom.comp_ε g (pathStart C)).trans (Category.id_comp _)
  · refine IsoPair.heq_hom (congrArg₂ (· ⊗ ·) (h₀ X) (h₀ Y)) (h₀ _) ?_
    refine HEq.trans (heq_of_eq ?_) ((congr_arg_heq
      (fun φ : A ⟶ C => Functor.LaxMonoidal.μ (Hom.functor φ) X Y) h).trans (heq_of_eq ?_))
    · exact ((Hom.comp_μ f (pathStart C) X Y).trans (Category.id_comp _)).symm
    · exact (Hom.comp_μ g (pathStart C) X Y).trans (Category.id_comp _)
  · refine IsoPair.heq_hom (h₀ _) rfl ?_
    refine HEq.trans (heq_of_eq ?_) ((congr_arg_heq
      (fun φ : A ⟶ C => (Hom.iso φ).hom.app e) h).trans (heq_of_eq ?_))
    · exact ((Hom.comp_iso f (pathStart C) e).trans (Category.comp_id _)).symm
    · exact (Hom.comp_iso g (pathStart C) e).trans (Category.comp_id _)

theorem pathMap_diagonal : pathMap (pathDiagonal B) = 𝟙 (path B) := by
  refine eq_of_start (fun X => ?_) ?_
  · exact congrArg (IsoPair.mk X.left X.right) (Iso.ext (by
      simp [pathTarget, pathDiagonal, diagonal]))
  · rw [pathMap_start, diagonal_start, Category.comp_id, Category.id_comp]

theorem diagonal_pathMap (k : B ⟶ path C) : pathDiagonal B ≫ pathMap k = k := by
  refine eq_of_start (fun X => ?_) ?_
  · exact congrArg (IsoPair.mk ((intoPaths k).obj X).left ((intoPaths k).obj X).right)
      (Iso.ext (by simp [pathTarget, pathDiagonal, diagonal]))
  · rw [Category.assoc, pathMap_start, ← Category.assoc, diagonal_start, Category.id_comp]

theorem pathMap_comp_pathMap (k : B ⟶ path C) (l : C ⟶ path D) :
    pathMap (k ≫ pathMap l) = pathMap k ≫ pathMap l := by
  refine eq_of_start (fun X => ?_) ?_
  · refine congrArg (IsoPair.mk _ _) (Iso.ext ?_)
    refine (pathMapFunctor_obj_iso (k ≫ pathMap l) X).trans (Eq.trans ?_
      (pathMapFunctor_obj_iso l ((pathMapFunctor k).obj X)).symm)
    change ((intoPaths l).map ((intoPaths k).map X.iso.hom).hom).hom ≫
      ((pathMapFunctor l).obj ((intoPaths k).obj X.right)).iso.hom =
      ((intoPaths l).map ((pathMapFunctor k).obj X).iso.hom).hom ≫ _
    rw [pathMapFunctor_obj_iso, pathMapFunctor_obj_iso]
    refine Eq.trans ?_ (congrArg (· ≫ _)
      (congrArg InducedCategory.Hom.hom ((intoPaths l).map_comp _ _)).symm)
    exact (Category.assoc _ _ _).symm
  · simp only [Category.assoc, pathMap_start, ← Category.assoc (pathMap k)]

/-- The objects of the category of isomorphism cells. -/
structure CellCat (v : Type u) [Field v] where
  /-- The category over super vector spaces. -/
  obj : SVectNondegenerate v

namespace CellCat

/-- A morphism is an equivalence into paths, that is, two equivalences and an isomorphism. -/
noncomputable instance : Category (CellCat v) where
  Hom X Y := X.obj ⟶ path Y.obj
  id X := pathDiagonal X.obj
  comp h k := h ≫ pathMap k
  id_comp h := diagonal_pathMap h
  comp_id h := by
    change h ≫ pathMap (pathDiagonal _) = h
    rw [pathMap_diagonal, Category.comp_id]
  assoc h k l := by
    change (h ≫ pathMap k) ≫ pathMap l = h ≫ pathMap (k ≫ pathMap l)
    rw [pathMap_comp_pathMap, Category.assoc]

variable (v) in
/-- The inclusion of equivalences as identity cells. -/
noncomputable def inclusion : SVectNondegenerate v ⥤ CellCat v where
  obj A := ⟨A⟩
  map {A B} (f : A ⟶ B) := (f ≫ pathDiagonal B : A ⟶ path B)
  map_id A := by
    change 𝟙 A ≫ pathDiagonal A = pathDiagonal A
    exact Category.id_comp _
  map_comp {A B C} f g := by
    change (f ≫ g) ≫ pathDiagonal C = (f ≫ pathDiagonal B) ≫ pathMap (g ≫ pathDiagonal C)
    simp only [Category.assoc, diagonal_pathMap]

/-- The equivalences into paths are the cells. -/
def homEquiv (A : SVectNondegenerate v) (Y : CellCat v) :
    ((inclusion v).obj A ⟶ Y) ≃ (A ⟶ path Y.obj) :=
  Equiv.refl (A ⟶ path Y.obj)

theorem homEquiv_naturality (A' A : SVectNondegenerate v) (Y : CellCat v) (f : A' ⟶ A)
    (g : (inclusion v).obj A ⟶ Y) :
    homEquiv A' Y ((inclusion v).map f ≫ g) = f ≫ homEquiv A Y g := by
  let g' : A ⟶ path Y.obj := g
  change (f ≫ pathDiagonal A) ≫ pathMap g' = f ≫ g'
  rw [Category.assoc, diagonal_pathMap]

/-- Taking paths, as a functor on cells. -/
noncomputable def paths : CellCat v ⥤ SVectNondegenerate v :=
  Adjunction.rightAdjointOfEquiv homEquiv homEquiv_naturality

/-- **The inclusion of the equivalences into the cells is left adjoint to paths.** -/
noncomputable def adjunction : inclusion v ⊣ paths :=
  Adjunction.adjunctionOfEquivRight homEquiv homEquiv_naturality

/-- The equivalence at which a cell starts. -/
noncomputable def sourceEnd : CellCat v ⥤ SVectNondegenerate v where
  obj X := X.obj
  map {X Y} h := (show X.obj ⟶ path Y.obj from h) ≫ pathStart Y.obj
  map_id X := diagonal_start X.obj
  map_comp {X Y Z} h k := by
    let h' : X.obj ⟶ path Y.obj := h
    let k' : Y.obj ⟶ path Z.obj := k
    change (h' ≫ pathMap k') ≫ pathStart Z.obj = (h' ≫ pathStart Y.obj) ≫ k' ≫ pathStart Z.obj
    simp only [Category.assoc, pathMap_start]

/-- The equivalence at which a cell ends. -/
noncomputable def targetEnd : CellCat v ⥤ SVectNondegenerate v where
  obj X := X.obj
  map {X Y} h := (show X.obj ⟶ path Y.obj from h) ≫ pathEnd Y.obj
  map_id X := diagonal_end X.obj
  map_comp {X Y Z} h k := by
    let h' : X.obj ⟶ path Y.obj := h
    let k' : Y.obj ⟶ path Z.obj := k
    change (h' ≫ pathMap k') ≫ pathEnd Z.obj = (h' ≫ pathEnd Y.obj) ≫ k' ≫ pathEnd Z.obj
    simp only [Category.assoc, pathMap_end]

/-- Both ends split the inclusion. -/
theorem inclusion_ends : inclusion v ⋙ sourceEnd = 𝟭 _ ∧ inclusion v ⋙ targetEnd = 𝟭 _ := by
  constructor <;> refine Functor.hext (fun _ => rfl) fun A B f => ?_
  · change HEq ((f ≫ pathDiagonal B) ≫ pathStart B) f
    rw [Category.assoc, diagonal_start, Category.comp_id]
  · change HEq ((f ≫ pathDiagonal B) ≫ pathEnd B) f
    rw [Category.assoc, diagonal_end, Category.comp_id]

/-- A compatible isomorphism of equivalences is a cell between them. -/
theorem exists_cell (f g : A ⟶ B) (θ : Hom.functor f ≅ Hom.functor g)
    [NatTrans.IsMonoidal θ.hom]
    (hθ : ∀ e, θ.hom.app (A.embedding.obj e) ≫ (Hom.iso g).hom.app e = (Hom.iso f).hom.app e) :
    ∃ c : (⟨A⟩ : CellCat v) ⟶ ⟨B⟩, sourceEnd.map c = f ∧ targetEnd.map c = g :=
  ⟨toPath f g θ, toPath_start f g θ, toPath_end f g θ hθ⟩

end CellCat

end HigherFusion.SVectNondegenerate
