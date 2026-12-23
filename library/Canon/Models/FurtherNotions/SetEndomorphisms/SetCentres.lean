/-
Centres of algebras over the little `0`-cubes in sets.
-/
import Canon.Lemmas.FurtherNotions.SetEndomorphisms.SelfActions
import Canon.Models.FurtherTheory.SetCentres.CentresExist
import Canon.Models.FurtherNotions.SetEndomorphisms.Criterion
import Canon.Models.FurtherNotions.SetEndomorphisms.SinglePoints

/-!
# Centres of algebras over the little `0`-cubes in sets are centralizers

The centre of an algebra over the little `0`-cubes in sets, a set with a point, is the monoid of all
maps of the set to itself, and this is the centralizer of the identity of the algebra in the modules
over it.

## Main results

* `FurtherNotions.SetEndomorphisms.isModuleCentralizer_of_isCentre`
-/

open SSet hiding pairing
open CategoryTheory CategoryTheory.Prod Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat ChainFactorization FactorizationHomology FieldTheoryResults.DefectTriple
  FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

/-- The small families among all families of colours. -/
abbrev smallFamilies : SmallFamily.{1} ⥤ ModuleFamily.{1} :=
  isSmall.ι ⋙ splitInclusion

/-- The projection of the pair to the algebra colour. -/
theorem smallFamilies_toAlgebra :
    smallFamilies.map SmallFamily.toAlgebra = ModuleFamily.toAlgebra :=
  congrArg (fun f => f.hom) (SplitFamily.hom_ext' (f := SmallFamily.toAlgebra.hom)
    (g := ObjectProperty.homMk ModuleFamily.toAlgebra) rfl)

/-- The projection of the pair to the module colour. -/
theorem smallFamilies_projection :
    smallFamilies.map SmallFamily.projection = FurtherTheory.SetCentres.toModule :=
  congrArg (fun f => f.hom) (SplitFamily.hom_ext' (f := SmallFamily.projection.hom)
    (g := ObjectProperty.homMk FurtherTheory.SetCentres.toModule) rfl)

/-- The action of the algebra colour on the module colour. -/
theorem smallFamilies_action : smallFamilies.map SmallFamily.action = actPair :=
  congrArg (fun f => f.hom) (SplitFamily.hom_ext' (f := SmallFamily.action.hom)
    (g := ObjectProperty.homMk actPair) rfl)

section Values

variable {K : Type 1} [Category.{0} K] (Φ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd)
  (k : K)

/-- The values at an object of `K`, as a functor of small families. -/
def valuesAt : SmallFamily.{1} ⥤ TypeProd where
  obj s := (slice Φ (nerveEquiv.symm s)).obj k
  map g := (sliceMap Φ (nerve.edgeMk g)).app k
  map_id s := (congrArg (fun e => (sliceMap Φ e).app k) (nerve.edgeMk_id s)).trans
    (congrArg (fun φ => φ.app k) (sliceMap_id Φ (nerveEquiv.symm s)))
  map_comp {r s t} f g := by
    obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact congrArg (fun φ => φ.app k) (sliceMap_comp Φ h).symm

/-- The values at an object of `K` are the restriction to it. -/
theorem nerveMap_valuesAt :
    nerveMap (valuesAt Φ k) = lift (𝟙 _) (SSet.const (nerveEquiv.symm k)) ≫ Φ := by
  refine hom_ext_of_app_one fun e => ?_
  obtain ⟨s, t, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : (SSet.const (nerveEquiv.symm k) : nerve SmallFamily.{1} ⟶ nerve K).app
      (op ⦋1⦌) (ComposableArrows.mk₁ f) = (nerve.edgeMk (𝟙 k)).edge :=
    (InfinityCat.const_app_one _ _).trans (congrArg Edge.edge (nerve.edgeMk_id k)).symm
  exact (nerveMap_app_mk₁ (F := valuesAt Φ k) f).trans
    (((nerve.mk₁_homEquiv_apply ((pairEdge (nerve.edgeMk f) (𝟙 k)).map Φ)).trans
      (ComposableArrows.mk₁_hom _)).trans (congrArg (Φ.app (op ⦋1⦌)) (Prod.ext rfl h.symm)))

end Values

variable {B : (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) _⦋0⦌}
  (F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌)
  (x : SingleFamily)
  (z : (selfActions (singleCubesProj 0) TypeProd.proj
    ((singleCubes 0).ι ≫ (homVertexEquiv _ (nerve TypeProd)).symm B.1)
      (singleNerve.app _ (nerveEquiv.symm x)) : SSet.{1}) _⦋0⦌)

/-- At the identity a restricted action is the action. -/
theorem valuesAt_reading (hz : lift (𝟙 _) (SSet.const (identityArrow _)) ≫
    (homVertexEquiv _ (nerve TypeProd)).symm z.1 = pointedModules.ι ≫ lift moduleOperad.ι
      (SSet.const ((singleCubes 0).ι.app _ (singleNerve.app _ (nerveEquiv.symm x)))) ≫
        (homVertexEquiv _ (nerve TypeProd)).symm F.1) :
    valuesAt (reading (sliceIso x) z) (Under.mk (𝟙 x)) =
      smallFamilies ⋙ colours (pairing F) x.obj := by
  refine NerveCone.nerveMap_injective ((nerveMap_valuesAt _ _).trans ?_)
  have e : lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 x)))) ≫
      (domainIso (sliceIso x)).hom =
        smallToPointed ≫ lift (𝟙 _) (SSet.const (identityArrow _)) :=
    lift_id_const_tensorHom smallToPointed (sliceIso x).hom (sliceIso_identity x)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (smallToPointed ≫ ·) hz).trans ?_)
  have e' : lift (𝟙 _) (SSet.const (nerveEquiv.symm x.obj)) ≫
      nerve ModuleFamily.{1} ◁ rectNerve 0 =
        lift (𝟙 _) (SSet.const ((rectNerve 0).app _ (nerveEquiv.symm x.obj))) :=
    (lift_whiskerLeft _ _ _).trans (congrArg (lift (𝟙 _)) (const_comp _ _))
  refine Eq.trans ?_ (congrArg (nerveMap smallFamilies ≫ ·)
    ((nerveMap_colours (pairing F) x.obj).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (homVertexEquiv _ (nerve TypeProd)).symm F.1) e')))).symm
  rw [singleNerve_vertex]
  rfl

/-- If the algebra part acts by all maps, so does its restriction to the small families. -/
theorem existsUnique_of_actsByAll {L : ModuleFamily.{1} ⥤ Type} (h : ActsByAll L)
    {G : SmallFamily.{1} ⥤ Type} (hG : G = smallFamilies ⋙ L)
    (β : G.obj smallModule → G.obj smallModule) :
    ∃! u : G.obj SmallFamily.algebra, ∀ y, G.map SmallFamily.toAlgebra y = u →
      G.map SmallFamily.action y = β (G.map SmallFamily.projection y) := by
  subst hG
  have h' := h β
  rwa [← smallFamilies_toAlgebra, ← smallFamilies_action, ← smallFamilies_projection] at h'

/-- **A centre of an algebra over the little `0`-cubes in sets is the centralizer of the identity of
the algebra.** -/
theorem isModuleCentralizer_of_isCentre {F}
    (hF : IsCentre (cubeFamilies.proj.{1} 0) TypeProd.proj B F)
    (X : (underlying (singleCubesProj.{1} 0) : SSet.{1}) _⦋0⦌) :
    IsModuleCentralizer (singleCubesProj.{1} 0) TypeProd.proj
      ((singleCubes.{1} 0).ι ≫ (homVertexEquiv _ (nerve TypeProd)).symm B.1) X.1
      (pointedModules.ι ≫ lift moduleOperad.ι (SSet.const ((singleCubes.{1} 0).ι.app _ X.1)) ≫
        (homVertexEquiv _ (nerve TypeProd)).symm F.1) := by
  have := TypeProd.isSymmetricMonoidal_proj
  obtain ⟨X, hX⟩ := X
  have hs (X : (singleCubes.{1} 0 : SSet.{1}) _⦋0⦌) :
      ∃ x : SingleFamily, singleNerve.app (op ⦋0⦌) (nerveEquiv.symm x) = X := by
    have := isIso_singleNerve
    obtain ⟨v, hv⟩ := ((isIso_iff_bijective (singleNerve.app (op ⦋0⦌))).1 inferInstance).2 X
    exact ⟨nerveEquiv v, (congrArg _ (nerveEquiv.symm_apply_apply v)).trans hv⟩
  obtain ⟨x, rfl⟩ := hs X
  have hx : ((RectFam.index 0).obj x.obj).card = 1 := by
    have h := (vertex_mem_fibre_iff _ _ _).1 hX
    have h' := congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm x.obj)) (rectNerve_comp_proj 0)
    have e := congrArg ((cubeFamilies.proj.{1} 0).app (op ⦋0⦌)) (singleNerve_vertex x)
    exact congrArg (fun v => (nerveEquiv v).card) ((e.trans h').symm.trans h)
  obtain ⟨N, rfl⟩ := exists_eq_singlePoints x
  obtain rfl : N = 1 := hx
  obtain ⟨z, hz⟩ := exists_selfAction F (singleNerve.app (op ⦋0⦌) (nerveEquiv.symm _))
  refine ⟨this, FieldTheoryResults.DefectTriple.isOperadMap_singleCubes B, z, hz,
    isHomTerminal_selfActions (sliceIso_identity _) (sliceIso_comp_proj _)
    (isPointed_single _ rfl) Under.mkIdInitial (fun y i => ?_) fun z' w α _ => ?_⟩
  · obtain ⟨y, rfl⟩ := hs y
    have h := FurtherTheory.SetCentres.nonempty_mem (isPairing_pairing F).over
      (nerveEquiv.symm ModuleFamily.module) y.obj
    have h' := congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm y.obj))
      (moduleInclusion_pairing F)
    have e := congrArg (((homVertexEquiv _ (nerve TypeProd)).symm B.1).app (op ⦋0⦌))
      (singleNerve_vertex y)
    have key : ∀ v w : (nerve TypeProd) _⦋0⦌, v = w → (∀ j, Nonempty ((nerveEquiv w).mem j)) →
        ∀ j, Nonempty ((nerveEquiv v).mem j) := by
      rintro v _ rfl
      exact id
    exact key _ _ (e.trans h'.symm) h i
  let e := Equiv.ofBijective _ (bijective_ofModule
    (reading_module (sliceIso _) z (sliceIso_identity _)))
  have key := existsUnique_of_actsByAll (actsByAll_of_isCentre hF)
    (congrArg (· ⋙ total) (valuesAt_reading F _ z hz)) fun m => e.symm (α (e m))
  refine (existsUnique_congr fun u => forall₂_congr fun y hy => ?_).1 key
  exact e.eq_symm_apply

end FurtherNotions.SetEndomorphisms

end
