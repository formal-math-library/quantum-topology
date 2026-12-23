import Canon.Lemmas.Supplements.Multifusion.PathMapLaws

/-!
# Path objects of identified multifusion 2-categories are functorial

A compatible monoidal equivalence carries the equivalences of its source to those of its target.  So
path objects form a functor, with the source, the target and the constant equivalences as natural
transformations.

## Main definitions

* `Supplements.pathObjectMap f`: a compatible monoidal equivalence on equivalences.
* `Supplements.pathFunctor π`: the functor of path objects.
* `Supplements.pathFunctorSource π`, `Supplements.pathFunctorTarget π`,
  `Supplements.pathFunctorConstant π`: the ends and the constant equivalences.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace Supplements

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

section Pull

variable {ι : Type} {D D₁ D' : LinearGrayCat.{w, u} k ι} {Φ : D' ⟶ D}
  {hΦ : ∀ i j (x y : D'.hom i j), ((LinearGrayCat.Functor.fn Φ i j).map x y).IsEquivalence}
  {K : ∀ i, D.EndUnit i ⥤ D'.EndUnit i}
  {hK : ∀ i, K i ⋙ LinearGrayCat.Functor.endMap Φ i = 𝟭 _}
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {J : D.CentralFunctor E} [∀ i, (K i).Braided]
  {hm : ∀ i, NatTrans.IsMonoidal (eqToHom (hK i))} {hl : ∀ i, (K i).Additive ∧ (K i).Linear k}
  {J₁ : D₁.CentralFunctor E} {W : D₁ ⟶ D'}

/-- Isomorphisms to a pulled back central functor that lie over a compatibility form one. -/
noncomputable def compatOfLift (c : LinearGrayCat.CentralFunctor.Compat (W ≫ Φ) J₁ J)
    (α : ∀ i, J₁.fn i ⋙ LinearGrayCat.Functor.endMap W i ≅ J.fn i ⋙ K i)
    (hα : ∀ i, NatTrans.IsMonoidal (α i).hom)
    (h : ∀ i e, mapCell (LinearGrayCat.Functor.fn Φ i i) (cell ((α i).hom.app e)) =
      cell ((c.iso i).hom.app e)) :
    LinearGrayCat.CentralFunctor.Compat W J₁ (pullCentral Φ hΦ K hK J hm hl) where
  iso := α
  isMonoidal := hα
  halfBraiding e i j x := by
    have := hΦ i j (LinearGrayCat.Functor.obj W i j x) (LinearGrayCat.Functor.obj W i j x)
    refine ((LinearGrayCat.Functor.fn Φ i j).map _ _).map_injective (eq_of_cell ?_)
    have h' := congrArg cell (c.halfBraiding e x)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    simp [eqToHom_map] at h' ⊢
    exact (congrArg (vcomp _ <| leftCell D _ ·) (h j e)).trans
      (h'.trans (congrArg₂ vcomp (congrArg (rightCell D _) (h i e).symm)
        (cell_pullBraiding Φ hΦ K hK J e _).symm))

end Pull

section Gray

variable {ι : Type} {D D' D'' : LinearGrayCat.{w, u} k ι}

/-- Equal strict functors agree on endomorphisms of units. -/
def endMapCongr {Φ Ψ : D ⟶ D'} (h : Φ = Ψ) (i : ι) :
    LinearGrayCat.Functor.endMap Φ i ≅ LinearGrayCat.Functor.endMap Ψ i :=
  eqToIso (congrArg (LinearGrayCat.Functor.endMap · i) h)

instance endMapCongr_isMonoidal {Φ Ψ : D ⟶ D'} (h : Φ = Ψ) (i : ι) :
    NatTrans.IsMonoidal (endMapCongr h i).hom := by
  subst h
  exact NatTrans.IsMonoidal.id

/-- A strict functor on constant equivalences at endomorphisms of a unit. -/
def constEndMapIso (Φ : D ⟶ D') (i : ι) :
    constEnd D i ⋙ LinearGrayCat.Functor.endMap (pathMap Φ : path D ⟶ path D') i ≅
      LinearGrayCat.Functor.endMap Φ i ⋙ constEnd D' i :=
  (LinearGrayCat.Functor.endMapCompIso (D₂ := path D) (D₃ := path D') (pathConstant D)
      (pathMap Φ) i).symm ≪≫ endMapCongr (pathConstant_pathMap Φ) i ≪≫
    LinearGrayCat.Functor.endMapCompIso (D₃ := path D') Φ (pathConstant D') i

instance constEndMapIso_isMonoidal (Φ : D ⟶ D') (i : ι) :
    NatTrans.IsMonoidal (constEndMapIso Φ i).hom := by
  dsimp [constEndMapIso]
  infer_instance

/-- A strict functor on constant equivalences at endomorphisms of a unit has constant values. -/
theorem constEnd_endMap_pathMap (Φ : D ⟶ D') (i : ι) :
    constEnd D i ⋙ LinearGrayCat.Functor.endMap (pathMap Φ : path D ⟶ path D') i =
      LinearGrayCat.Functor.endMap Φ i ⋙ constEnd D' i :=
  ((LinearGrayCat.Functor.endMap_comp_eq (E := path D) (F := path D') (pathConstant D)
    (pathMap Φ) i).symm.trans (congrArg (LinearGrayCat.Functor.endMap · i)
      (pathConstant_pathMap Φ))).trans
        (LinearGrayCat.Functor.endMap_comp_eq (F := path D') Φ (pathConstant D') i)

/-- The comparison of a strict functor on constant equivalences is an identity. -/
theorem cell_constEndMapIso (Φ : D ⟶ D') (i : ι) (z : D.EndUnit i) :
    cell ((constEndMapIso Φ i).hom.app z) =
      idCell (arr ((constEnd D' i).obj ((LinearGrayCat.Functor.endMap Φ i).obj z))) := by
  have h : (constEndMapIso Φ i).hom.app z =
      eqToHom (Functor.congr_obj (constEnd_endMap_pathMap Φ i) z) := by
    simp [constEndMapIso, endMapCongr, LinearGrayCat.Functor.endMapCompIso, eqToHom_app]
  rw [h, cell_eqToHom]
  exact congrArg (fun G => idCell (arr (G.obj z))) (constEnd_endMap_pathMap Φ i)

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {J : D.CentralFunctor E} {J' : D'.CentralFunctor E}

/-- The values of a functor at constant equivalences, along an isomorphism. -/
def pathMapIso {C : Type*} [Category* C] {i : ι} (Φ : D ⟶ D') {G : C ⥤ D.EndUnit i}
    {G' : C ⥤ D'.EndUnit i} (α : G ⋙ LinearGrayCat.Functor.endMap Φ i ≅ G') :
    (G ⋙ constEnd D i) ⋙ LinearGrayCat.Functor.endMap (pathMap Φ : path D ⟶ path D') i ≅
      G' ⋙ constEnd D' i :=
  CategoryTheory.Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft G (constEndMapIso Φ i) ≪≫
      (CategoryTheory.Functor.associator _ _ _).symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight α (constEnd D' i)

theorem pathMapIso_isMonoidal {C : Type*} [Category* C] [MonoidalCategory C] {i : ι} (Φ : D ⟶ D')
    {G : C ⥤ D.EndUnit i} [G.LaxMonoidal] {G' : C ⥤ D'.EndUnit i} [G'.LaxMonoidal]
    {α : G ⋙ LinearGrayCat.Functor.endMap Φ i ≅ G'} (hα : NatTrans.IsMonoidal α.hom) :
    NatTrans.IsMonoidal (pathMapIso Φ α).hom := by
  dsimp [pathMapIso]
  infer_instance

/-- An isomorphism of values at constant equivalences is the constant one. -/
theorem cell_pathMapIso {C : Type*} [Category* C] {i : ι} (Φ : D ⟶ D')
    {G : C ⥤ D.EndUnit i} {G' : C ⥤ D'.EndUnit i}
    (α : G ⋙ LinearGrayCat.Functor.endMap Φ i ≅ G') (c : C) :
    cell ((pathMapIso Φ α).hom.app c) = cell ((constEnd D' i).map (α.hom.app c)) := by
  have h : (pathMapIso Φ α).hom.app c =
      (constEndMapIso Φ i).hom.app (G.obj c) ≫ (constEnd D' i).map (α.hom.app c) := by
    simp [pathMapIso]
  rw [h]
  refine (cell_comp_eq _ _).trans ((congrArg (vcomp · _) (cell_constEndMapIso Φ i _)).trans ?_)
  exact id_vcomp rfl

end Gray

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {X Y Z : StrictIdentified.{w, u} (k := k) π}

/-- The source of an isomorphism of values at constant equivalences is the given one. -/
theorem mapCell_source_pathMapIso {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {C : Type*}
    [Category* C] {i : ι} (Φ : D ⟶ D') {G : C ⥤ D.EndUnit i} {G' : C ⥤ D'.EndUnit i}
    (α : G ⋙ LinearGrayCat.Functor.endMap Φ i ≅ G') (c : C) :
    mapCell (LinearGrayCat.Functor.fn (pathSource D') i i) (cell ((pathMapIso Φ α).hom.app c)) =
      cell (α.hom.app c) :=
  (congrArg (mapCell _) (cell_pathMapIso Φ α c)).trans
    (mapCell_section (pathSource D') (constEnd D') (constEnd_source D') _)

variable (X) in
/-- The source of the square of a path object is the given one. -/
theorem mapCell_source_square (e : E) :
    mapCell (source _) (cell ((pathObject X).identification.square.hom.app e)) =
      cell (X.identification.square.hom.app e) :=
  (congrArg (fun η => mapCell (source _) (cell η)) (pullObject_square X _ _ _ _ _ _ _ e)).trans
    (mapCell_section (pathSource _) (constEnd _) (constEnd_source _) _)

/-- A compatible monoidal equivalence on equivalences, as one between path objects. -/
noncomputable def pathObjectMap (f : X ⟶ Y) : pathObject X ⟶ pathObject Y where
  toHom := ⟨pathMap f.toHom.functor, compatOfLift (W := pathMap f.toHom.functor)
    (Φ := pathSource Y.toCentralCat.toGrayCat)
    (hm := isMonoidal_endMap_comp (pathConstant_pathSource _))
    (hl := fun _ => ⟨inferInstance, inferInstance⟩) (pathObjectSource X ≫ f).toHom.compat
    (fun i => pathMapIso f.toHom.functor (f.toHom.compat.iso i))
    (fun i => pathMapIso_isMonoidal _ (f.toHom.compat.isMonoidal i))
    fun i e => (mapCell_source_pathMapIso _ _ e).trans (cell_pullObjectHom_comp f i e).symm⟩
  isEquivalence := isEquivalence_of_comp_right
    (F := pathFun (LinearGrayCat.Functor.fn f.toHom.functor 0 0)) (isEquivalence_source _)
    (pathObjectSource X ≫ f).isEquivalence
  centreIso := pathMapIso f.toHom.functor f.centreIso
  isMonoidal := pathMapIso_isMonoidal _ f.isMonoidal
  square e := by
    refine ext_src ((cell_comp_eq _ _).trans (Eq.trans ?_ (cell_comp_eq _ _).symm))
    have h := (cell_comp_eq _ _).symm.trans ((congrArg cell (f.square e)).trans (cell_comp_eq _ _))
    refine (congrArg₂ vcomp ?_ (mapCell_source_pathMapIso _ _ _)).trans (h.trans
      (congrArg₂ vcomp (mapCell_source_pathMapIso _ _ _).symm (mapCell_source_square Y e).symm))
    refine (congrArg (mapCell (source _)) (FurtherNotions.PathGray.cell_endMap
      (pathMap f.toHom.functor) _)).trans (Eq.trans ?_ (FurtherNotions.PathGray.cell_endMap
        f.toHom.functor _).symm)
    exact congrArg (mapCell (LinearGrayCat.Functor.fn f.toHom.functor 0 0))
      (mapCell_source_square X e)

/-- Equivalences to a path object with the same functor and the same source are equal. -/
theorem pathObject_hom_ext {g g' : X ⟶ pathObject Y} (h : g.toHom.functor = g'.toHom.functor)
    (hs : g ≫ pathObjectSource Y = g' ≫ pathObjectSource Y) : g = g' := by
  obtain ⟨⟨W, c⟩, he, ci, hci, hc⟩ := g
  obtain ⟨⟨W', c'⟩, he', ci', hci', hc'⟩ := g'
  dsimp only at h
  subst h
  refine StrictIdentified.Hom.ext' (CentralCat.Hom.ext' rfl fun i e => heq_of_eq ?_)
    fun z => heq_of_eq ?_
  · refine ext_src ?_
    exact (cell_comp_pullObjectHom _ i e).symm.trans ((congrArg (fun t => cell
      ((t.toHom.compat.iso i).hom.app e)) hs).trans (cell_comp_pullObjectHom _ i e))
  · refine ext_src ?_
    exact (cell_comp_pullObjectHom_centreIso _ z).symm.trans ((congrArg (fun t => cell
      (t.centreIso.hom.app z)) hs).trans (cell_comp_pullObjectHom_centreIso _ z))

/-- Compatible monoidal equivalences on equivalences respect the source. -/
theorem pathObjectMap_source (f : X ⟶ Y) :
    pathObjectMap f ≫ pathObjectSource Y = pathObjectSource X ≫ f := by
  refine StrictIdentified.Hom.ext' (CentralCat.Hom.ext' rfl fun i e => heq_of_cell ?_)
    fun z => heq_of_cell ?_
  · exact (cell_comp_pullObjectHom _ i e).trans ((mapCell_source_pathMapIso _ _ e).trans
      (cell_pullObjectHom_comp _ i e).symm)
  · exact (cell_comp_pullObjectHom_centreIso _ z).trans ((mapCell_source_pathMapIso _ _ z).trans
      (cell_pullObjectHom_comp_centreIso _ z).symm)

/-- The target of an isomorphism of values at constant equivalences is the given one. -/
theorem mapCell_target_pathMapIso {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {C : Type*}
    [Category* C] {i : ι} (Φ : D ⟶ D') {G : C ⥤ D.EndUnit i} {G' : C ⥤ D'.EndUnit i}
    (α : G ⋙ LinearGrayCat.Functor.endMap Φ i ≅ G') (c : C) :
    mapCell (LinearGrayCat.Functor.fn (pathTarget D') i i) (cell ((pathMapIso Φ α).hom.app c)) =
      cell (α.hom.app c) :=
  (congrArg (mapCell _) (cell_pathMapIso Φ α c)).trans
    (mapCell_section (pathTarget D') (constEnd D')
      (fun i => endMap_comp_endMap (pathConstant_pathTarget D') i) _)

/-- Compatible monoidal equivalences on equivalences respect the target. -/
theorem pathObjectMap_target (f : X ⟶ Y) :
    pathObjectMap f ≫ pathObjectTarget Y = pathObjectTarget X ≫ f := by
  refine StrictIdentified.Hom.ext' (CentralCat.Hom.ext' rfl fun i e => heq_of_cell ?_)
    fun z => heq_of_cell ?_
  · exact (cell_comp_pullObjectHom _ i e).trans ((mapCell_target_pathMapIso _ _ e).trans
      (cell_pullObjectHom_comp _ i e).symm)
  · exact (cell_comp_pullObjectHom_centreIso _ z).trans ((mapCell_target_pathMapIso _ _ z).trans
      (cell_pullObjectHom_comp_centreIso _ z).symm)

/-- Constant equivalences start at their value. -/
theorem pathObjectConstant_source (X : StrictIdentified.{w, u} (k := k) π) :
    pathObjectConstant X ≫ pathObjectSource X = 𝟙 X :=
  pathObjectConstant_end X (pathConstant_pathSource _) _ _

/-- Constant equivalences end at their value. -/
theorem pathObjectConstant_target (X : StrictIdentified.{w, u} (k := k) π) :
    pathObjectConstant X ≫ pathObjectTarget X = 𝟙 X :=
  pathObjectConstant_end X (pathConstant_pathTarget _) _ _

/-- Compatible monoidal equivalences respect constant equivalences. -/
theorem pathObjectConstant_map (f : X ⟶ Y) :
    pathObjectConstant X ≫ pathObjectMap f = f ≫ pathObjectConstant Y := by
  refine pathObject_hom_ext (pathConstant_pathMap f.toHom.functor) ?_
  rw [Category.assoc, pathObjectMap_source, ← Category.assoc, pathObjectConstant_source,
    Category.id_comp, Category.assoc, pathObjectConstant_source, Category.comp_id]

variable (π) in
/-- Equivalences in identified multifusion 2-categories, as a functor. -/
noncomputable def pathFunctor :
    StrictIdentified.{w, u} (k := k) π ⥤ StrictIdentified.{w, u} (k := k) π where
  obj := pathObject
  map := pathObjectMap
  map_id X := pathObject_hom_ext (pathMap_id _) (by
    rw [pathObjectMap_source, Category.comp_id, Category.id_comp])
  map_comp f g := pathObject_hom_ext (pathMap_comp _ _) (by
    rw [pathObjectMap_source, Category.assoc, pathObjectMap_source, ← Category.assoc,
      ← Category.assoc, pathObjectMap_source])

variable (π) in
/-- The source of equivalences, as a natural transformation. -/
noncomputable def pathFunctorSource : pathFunctor.{w, u} (k := k) π ⟶ 𝟭 _ where
  app := pathObjectSource
  naturality _ _ := pathObjectMap_source

variable (π) in
/-- The target of equivalences, as a natural transformation. -/
noncomputable def pathFunctorTarget : pathFunctor.{w, u} (k := k) π ⟶ 𝟭 _ where
  app := pathObjectTarget
  naturality _ _ := pathObjectMap_target

variable (π) in
/-- The constant equivalences, as a natural transformation. -/
noncomputable def pathFunctorConstant : 𝟭 _ ⟶ pathFunctor.{w, u} (k := k) π where
  app := pathObjectConstant
  naturality _ _ f := (pathObjectConstant_map f).symm

end Supplements
