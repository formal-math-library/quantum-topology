import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.TensorResolutionMaps
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.EdgeFamilies
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Cylinder

/-!
# The strict cylinder as a resolved family of edges

For a chart and a map `p : A → B` of connective dg algebras the cylinder of tensor products of
resolutions at the points with sheets `z` is, up to invertible transformations, the resolved
family of the edges `z ⊗ A → z ⊗ B`.

## Main definitions and results

* `LanglandsSpectral.tensorEdges`: the edges.
* `LanglandsSpectral.injectiveAlong_strictCylinder_iff`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat CommDGAlgCat
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
  SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint
open LanglandsStatement.FormalLine (SheetsOf)
open SSet (ι₁ leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}

/-- The projections of two resolutions give a map of tensor products bijective on homology. -/
theorem isHomologyBijective_tensorMap_resolutionProj {X Y : CommDGAlgCat.{u} k}
    (hX : ∀ i < 0, X.obj.deg i = ⊥) (hY : ∀ i < 0, Y.obj.deg i = ⊥) :
    IsHomologyBijective (tensorMap (DerivedGeometry.resolutionProj X)
      (DerivedGeometry.resolutionProj Y)) := by
  have hs : ∀ {C : CommDGAlgCat.{u} k}, (∀ i < 0, C.obj.deg i = ⊥) →
      Function.Surjective (DerivedGeometry.resolutionProj C).hom.toAlgHom := fun {C} hC =>
    surjective_resolutionProj C fun i hi _ ha => (Submodule.mem_bot k).1 (hC i hi ▸ ha)
  have h₁ := fun n => bijective_homologyModuleMap_tensor (fun _ : Unit =>
    DerivedGeometry.resolutionProj X)
    (isSemifree_semifreeResolution Y) (fun m =>
      have h := bijective_homologyModuleMap_of_isHomologyBijective
        (isHomologyBijective_resolutionProj hX) m
      ⟨fun _ _ e => h.1 (congrFun e ()),
        fun z => (h.2 (z ())).imp fun _ he => funext fun _ => he⟩) n
  have h := (isHomologyBijective_of_bijective_homologyModuleMap
      (tensorMap (DerivedGeometry.resolutionProj X) (𝟙 (semifreeResolution Y))) fun n =>
        ⟨fun _ _ e => (h₁ n).1 (funext fun _ => e),
          fun z => ((h₁ n).2 fun _ => z).imp fun _ he => congrFun he ()⟩).trans
    (isHomologyBijective_of_surjective (tensorMap (𝟙 X) (DerivedGeometry.resolutionProj Y))
      (surjective_tensorMap _ Function.surjective_id (hs hY))
      (exists_primitive_tensorMap_id X (hs hY) (resolutionProj_exists_primitive Y)))
  rwa [← tensorMap_comp, Category.comp_id, Category.id_comp] at h

omit [Algebra ℚ k] in
/-- A tensor product of connective algebras is connective. -/
theorem deg_tensor_eq_bot {X Y : CommDGAlgCat.{u} k} (hX : ∀ i < 0, X.obj.deg i = ⊥)
    (hY : ∀ i < 0, Y.obj.deg i = ⊥) : ∀ n < 0, (CommDGAlgCat.tensor X Y).obj.deg n = ⊥ :=
    fun n hn => by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨i, j, a, b, hij, ha, hb, rfl⟩
  rcases (show i < 0 ∨ j < 0 by omega) with h | h
  · obtain rfl : a = 0 := (Submodule.mem_bot k).1 (hX i h ▸ ha)
    simp [tm]
  · obtain rfl : b = 0 := (Submodule.mem_bot k).1 (hY j h ▸ hb)
    simp [tm]

variable (p : A ⟶ B) {F : CommAlgCat.{u} k ⥤ Type u}
  {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R),
    c S (F.map f p) = f.hom (c R p))

/-- The levels and points of the models. -/
abbrev edgeIndex :
    Fin 2 × SheetsOf (coordinateSheets hmap) ⥤ ArrowIndex.{u} × RanContractible.Algebras k :=
  levelsUp.{u}.prod (AsSmall.down ⋙ sheetsAlgebras hmap)

/-- The edges `z ⊗ A → z ⊗ B` of the points with sheets `z`. -/
def tensorEdges :
    SheetsOf (coordinateSheets hmap) ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1 :=
  Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ edgeIndex hmap ⋙ discreteTensorModels
      (arrowModel p))

/-- The tensor products of the resolutions, as semifree algebras of levels and points. -/
def modelEdgesPair : Fin 2 × SheetsOf (coordinateSheets hmap) ⥤
    ObjectProperty.FullSubcategory fun A : CommDGAlgCat.{u} k => IsSemifree A :=
  edgeIndex hmap ⋙ ObjectProperty.lift (fun A : CommDGAlgCat.{u} k => IsSemifree A)
    (tensorModels (resolvedModels (arrowModel p)))
    (fun _ => isSemifree_tensorModels _ (isSemifree_resolvedModels _) _)

/-- The edges of the tensor products of the resolutions. -/
def modelEdges :
    SheetsOf (coordinateSheets hmap) ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1 :=
  Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ modelEdgesPair p hmap ⋙ ObjectProperty.ι _)

/-- The family of the tensor products of the resolutions. -/
def modelFamily : AsSmall.{u + 1} (Fin 2) ⥤ SheetsOf (coordinateSheets hmap) ⥤
    (semifreeAlgebras k).Obj :=
  Functor.curry.obj (AsSmall.down.prod (𝟭 _) ⋙ modelEdgesPair p hmap ⋙
    RanContractible.semifreeFamily (ObjectProperty.ι _) fun A => A.property)

/-- The edge of the levels, among small categories. -/
def smallEdge : (Δ[1] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} (Fin 2)) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁
    ((AsSmall.up : Fin 2 ⥤ _).map (homOfLE (Fin.zero_le (1 : Fin 2)))))

/-- It takes the values of the edge of the levels. -/
theorem levelsEdge_app_obj {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u + 1}).obj d)
    (i : Fin (d.unop.len + 1)) :
    ((levelsEdge.{u}.app d t : ComposableArrows _ _)).obj i =
      levelsUp.{u}.obj (AsSmall.down.obj ((smallEdge.{u}.app d t : ComposableArrows _ _).obj
          i)) := by
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
  change (ComposableArrows.mk₁ (levelsUp.{u}.map (homOfLE (Fin.zero_le (1 : Fin 2))))).obj
      (t.toOrderHom i) = levelsUp.obj (AsSmall.down.obj ((ComposableArrows.mk₁
        ((AsSmall.up : Fin 2 ⥤ AsSmall.{u + 1} (Fin 2)).map
          (homOfLE (Fin.zero_le (1 : Fin 2))))).obj (t.toOrderHom i)))
  generalize t.toOrderHom i = x
  fin_cases x <;> rfl

/-- The cylinder of the tensor products is the family of the tensor products of resolutions. -/
theorem lift_smallEdge_familyPoints :
    lift (snd (sheetsNerve hmap) _ ≫ smallEdge.{u}) (fst _ _) ≫ familyPoints (modelFamily p hmap) =
      strictCylinder p hmap ≫ strictBase := by
  suffices h : lift (snd (sheetsNerve hmap) _ ≫ smallEdge.{u}) (fst _ _) ≫
      CoherentNerve.nerveFamily (modelFamily p hmap) =
        strictCylinder p hmap ≫ CoherentNerve.nerveToCoherent (semifreeIndexFamily k) from
    ((Category.assoc _ _ (toAnimated k)).symm.trans (congrArg (· ≫ toAnimated k) h)).trans
      (Category.assoc _ _ _)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_
  let X : Fin (d.unop.len + 1) ⥤ (semifreeAlgebras k).Obj :=
    Functor.prod' ((smallEdge.{u}.app d σ.2 : ComposableArrows _ _))
      ((σ.1 : ComposableArrows _ d.unop.len)) ⋙ Functor.uncurry.obj (modelFamily p hmap)
  let Y : Fin (d.unop.len + 1) ⥤ (semifreeAlgebras k).Obj :=
    Functor.prod' ((levelsEdge.{u}.app d σ.2 : ComposableArrows _ _))
      ((σ.1 : ComposableArrows _ d.unop.len) ⋙ AsSmall.down) ⋙ AsSmall.up ⋙
        tensorIndex p hmap ⋙ semifreeIndexFamily k
  suffices h : X = Y by
    change CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙ X) =
      CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙ Y)
    rw [h]
  let S : ArrowIndex.{u} × RanContractible.Algebras k ⥤ (semifreeAlgebras k).Obj :=
    ObjectProperty.lift (fun A : CommDGAlgCat.{u} k => IsSemifree A)
        (tensorModels (resolvedModels (arrowModel p)))
        (fun _ => isSemifree_tensorModels _ (isSemifree_resolvedModels _) _) ⋙
      RanContractible.semifreeFamily (ObjectProperty.ι _) fun A => A.property
  let tX : Fin (d.unop.len + 1) ⥤ ArrowIndex.{u} :=
    (smallEdge.{u}.app d σ.2 : ComposableArrows _ _) ⋙ AsSmall.down ⋙ levelsUp.{u}
  let Q : Fin (d.unop.len + 1) ⥤ RanContractible.Algebras k :=
    (σ.1 : ComposableArrows _ d.unop.len) ⋙ AsSmall.down ⋙ sheetsAlgebras hmap
  have ht : tX = (levelsEdge.{u}.app d σ.2 : ComposableArrows _ _) :=
    CategoryTheory.Functor.ext (fun i => (levelsEdge_app_obj (d := d) σ.2 i).symm)
      fun i j f => ULift.ext _ _ (InducedCategory.hom_ext (Subsingleton.elim _ _))
  have hc : ∀ {P₁ P₂ C : Type (u + 1)} [Category.{u + 1} P₁] [Category.{u + 1} P₂]
      [Category.{u} C] (P : P₁ × P₂ ⥤ C), Functor.uncurry.obj (Functor.curry.obj P) = P :=
    fun P => CategoryTheory.Functor.ext (fun _ => rfl) fun a b g => by simp [← P.map_comp]
  have hX : X = Functor.prod' tX Q ⋙ S :=
    (congrArg (Functor.prod' (smallEdge.{u}.app d σ.2 : ComposableArrows _ _)
      (σ.1 : ComposableArrows _ d.unop.len) ⋙ ·) (hc (AsSmall.down.prod (𝟭 _) ⋙
        modelEdgesPair p hmap ⋙ RanContractible.semifreeFamily (ObjectProperty.ι _)
          fun A => A.property))).trans rfl
  have hY : Y = Functor.prod' (levelsEdge.{u}.app d σ.2 : ComposableArrows _ _) Q ⋙ S := rfl
  rw [hX, hY, ht]

/-- **Injectivity at the end of the strict cylinder is that of the edges `z ⊗ A → z ⊗ B`.** -/
theorem injectiveAlong_strictCylinder_iff {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : leftFibrations W.hom) (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥) :
    InjectiveAlong W ι₁ (strictCylinder p hmap ≫ strictBase) ↔
      EdgeInjective W (tensorEdges p hmap) := by
  have := animatedAlgebras.quasicategory k
  let L := SheetsOf (coordinateSheets hmap)
  let i := shapeVertex.{u} (1 : Fin 2) ▷ nerve L
  let M := modelEdges p hmap
  have hz : ∀ (a : RanContractible.Algebras k) (n : ℤ), n < 0 →
      (RanContractible.discreteDG a).obj.deg n = ⊥ := fun a n hn =>
    (Submodule.eq_bot_iff _).2 fun _ hx => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn.ne hx
  have hlev : ∀ j : Fin 2, ∀ n < 0, ((ComposableArrows.mk₁ p).obj j).obj.deg n = ⊥ :=
    Fin.forall_fin_two.2 ⟨hA, hB⟩
  have hM : ∀ l j, ∀ n < 0, ((M.obj l).obj j).obj.deg n = ⊥ := fun l j =>
    isSemifree_tensorModels _ (isSemifree_resolvedModels _) _ |>.deg_eq_bot
  let η : resolvedValues M ⟶ modelFamily p hmap :=
    { app a :=
        { app l := homOfMap (X := resolvedAlgebra _) (Y := (⟨_, (isSemifree_tensorModels _
            (isSemifree_resolvedModels _) _)⟩ : {A : CommDGAlgCat.{u} k // IsSemifree A}))
            (DerivedGeometry.resolutionProj ((M.obj l).obj (AsSmall.down.obj a)))
          naturality _ _ g := (homOfMap_comp _ _).symm.trans
            ((congrArg homOfMap (resolutionMap_proj _)).trans (homOfMap_comp _ _)) }
      naturality _ _ f := NatTrans.ext (funext fun l => (homOfMap_comp _ _).symm.trans
        ((congrArg homOfMap (resolutionMap_proj _)).trans (homOfMap_comp _ _))) }
  obtain ⟨H, hH, h₀, h₁⟩ := exists_transformation_familyPoints η fun a l =>
    InfinityCat.IsInvertibleEdge.map (IsHomologyBijective.isInvertibleEdge_algebraEdge
      (R := resolvedAlgebra _) (S := ⟨_, (isSemifree_tensorModels _
        (isSemifree_resolvedModels _) _)⟩)
      (isHomologyBijective_resolutionProj (hM l (AsSmall.down.obj a)))) (toAnimated k)
  let η' : M ⟶ tensorEdges p hmap :=
    Functor.curry.map (Functor.whiskerLeft (CategoryTheory.Prod.swap _ _ ⋙ edgeIndex hmap)
      (tensorResolutionProj (arrowModel p)))
  have hN : ∀ l j, ∀ n < 0, (((tensorEdges p hmap).obj l).obj j).obj.deg n = ⊥ := fun l j =>
    deg_tensor_eq_bot (hz _) (hlev j)
  have hη' : ∀ l j, IsHomologyBijective ((η'.app l).app j) := fun l j =>
    isHomologyBijective_tensorMap_resolutionProj (hz _) (hlev j)
  have key : InjectiveAlong W i (familyPoints (modelFamily p hmap)) ↔
      EdgeInjective W (tensorEdges p hmap) :=
    (injectiveAlong_iff_of_transformation hW i H hH h₀ h₁).symm.trans
      (injectiveAlong_iff_of_isHomologyBijective hW i η' hM hN hη')
  refine Iff.trans (Iff.symm ?_) key
  let g : sheetsNerve hmap ⊗ Δ[1] ⟶ nerve (AsSmall.{u + 1} (Fin 2)) ⊗ nerve L :=
    lift (snd _ _ ≫ smallEdge) (fst _ _)
  let g' : sheetsNerve hmap ≅ (Δ[0] : SSet.{u + 1}) ⊗ nerve L :=
    { hom := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
      inv := snd _ _
      hom_inv_id := lift_snd _ _
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [L]) }
  have hs : ∀ v, smallEdge.{u}.app _ (SSet.stdSimplex.obj₀Equiv.symm v) =
      ComposableArrows.mk₀ (AsSmall.up.obj v) := fun v => by
    fin_cases v <;> exact ComposableArrows.ext₀ rfl
  refine injectiveAlong_iff_of_commSq (g := g) (g' := g'.hom) ?_
      (lift_smallEdge_familyPoints p hmap)
    ?_ (mapOver.isWeakEquivalence_precomp_iso g' rfl _)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [g, i, g', shapeVertex, ← hs]
    · simp [g, i, g', L]
  · let b : sheetsNerve hmap ⊗ Δ[1] ≅ Δ[1] ⊗ sheetsNerve hmap := β_ _ _
    have hg : g = b.hom ≫ (smallEdge ▷ nerve L) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [g, b, L]) (by simp [g, b, L])
    have := (isWeakEquivalence_precomp_whiskerRight_of_vertex (L := nerve L) hW smallEdge.{u}
      (familyPoints (modelFamily p hmap)) rfl (hs 0)
      (leftAnodyne_const_mk₀ fun j => ⟨homOfLE (Fin.zero_le j)⟩) (leftAnodyne_vertexZero 1)).comp
      (mapOver.isWeakEquivalence_precomp_iso b (show b.hom ≫ (smallEdge ▷ nerve L) ≫
        familyPoints (modelFamily p hmap) = strictCylinder p hmap ≫ strictBase by
          rw [← lift_smallEdge_familyPoints, ← Category.assoc, ← hg]) W.hom)
    rw [SSet.ArrowRetraction.precomp_comp] at this
    simp only [← hg] at this
    exact this

end SatakeTheory.RankOne.LanglandsSpectral

end
