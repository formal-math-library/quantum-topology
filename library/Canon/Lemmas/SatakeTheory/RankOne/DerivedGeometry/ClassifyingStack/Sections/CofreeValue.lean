import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Cofree
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.DiscreteValuedFunctors

/-!
# Morphisms into the sections of a cofree complex, by values

The fibre of the family of modules at the trivial torsor over the field is the infinity-category
of modules over the resolution of the field.  So morphisms of sections into that of a complex
cofree by `ε : M → W` are the morphisms from the value into that of `W`.

## Main results

* `DerivedGeometry.ComoduleComplex.exists_counitValueEdge`;
* `DerivedGeometry.ComoduleComplex.bijective_map_sectionsValueUnderlying_comp_counit`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat SatakeTheory.RankOne.InfinityCat
  MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

noncomputable section

namespace SatakeTheory.RankOne

/-- Following a map by an isomorphism keeps bijectivity of a map followed by an edge. -/
theorem InfinityCat.bijective_map_comp_of_isIso {A B C : SSet.{u}} [Quasicategory A] (F : A ⟶ B)
    (g : B ⟶ C) [IsIso g] (a b : A _⦋0⦌) {c : B _⦋0⦌} (κ : Edge (F.app _ b) c)
    (h : Function.Bijective fun f : HomotopyCategory.mk (V := (truncation 2).obj A) a ⟶
        HomotopyCategory.mk b =>
      (mapHomotopyCategory ((truncation 2).map F)).map f ≫ HomotopyCategory.homMk κ.toTruncated) :
    Function.Bijective fun f : HomotopyCategory.mk (V := (truncation 2).obj A) a ⟶
        HomotopyCategory.mk b =>
      (mapHomotopyCategory ((truncation 2).map (F ≫ g))).map f ≫
        HomotopyCategory.homMk (κ.map g).toTruncated := by
  let G := mapHomotopyCategory ((truncation 2).map g)
  have hG : G.FullyFaithful :=
    (Cat.equivOfIso (SSet.hoFunctor.mapIso (asIso g))).fullyFaithfulFunctor
  refine (congrArg Function.Bijective (funext fun f => ?_)).mpr ((hG.map_bijective _ _).comp h)
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  have e₁ : (mapHomotopyCategory ((truncation 2).map (F ≫ g))).map
      (HomotopyCategory.homMk e.toTruncated) =
        HomotopyCategory.homMk ((e.map F).map g).toTruncated :=
    mapHomotopyCategory_homMk _ e.toTruncated
  have e₂ : (mapHomotopyCategory ((truncation 2).map F)).map
      (HomotopyCategory.homMk e.toTruncated) = HomotopyCategory.homMk (e.map F).toTruncated :=
    mapHomotopyCategory_homMk _ e.toTruncated
  have e₃ : G.map (HomotopyCategory.homMk (e.map F).toTruncated ≫
      HomotopyCategory.homMk κ.toTruncated) =
        HomotopyCategory.homMk ((e.map F).map g).toTruncated ≫
          HomotopyCategory.homMk (κ.map g).toTruncated :=
    (G.map_comp _ _).trans (congrArg₂ (· ≫ ·) (mapHomotopyCategory_homMk _ (e.map F).toTruncated)
      (mapHomotopyCategory_homMk _ κ.toTruncated))
  exact (congrArg (fun m => m ≫ HomotopyCategory.homMk (κ.map g).toTruncated) e₁).trans
    (e₃.symm.trans (congrArg (fun m => G.map (m ≫ HomotopyCategory.homMk κ.toTruncated)) e₂.symm))

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry.ComoduleComplex

open _root_.DerivedGeometry _root_.DerivedGeometry.ComoduleComplex
open ComoduleTuple TrivialTorsors Translation

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The base at the origin. -/
theorem base_originPoint :
    (sectionsAt.base (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1)).app _ (originPoint k H) =
      (algebraVertex (resolvedGround k), NFin.pt 1) := by
  rw [base_eq]
  refine Prod.ext ?_ (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => NFin.{u + 1}.map φ.op (NFin.pt 1))
    (Subsingleton.elim _ (𝟙 _)) |>.trans (NFin.map_id_apply _ _))
  refine (congrArg ((resolutionsMap k H).app (op ⦋0⦌)) ?_).trans (resolutionsMap_origin k H)
  exact originPoint_eq

variable (k H) in
/-- The fibre at the origin, in the modules over the resolution. -/
def originToModules :
    (originFibre k H : SSet.{u + 1}) ⟶
      (underlying (modProj (algebraVertex (resolvedGround k))) : SSet.{u + 1}) :=
  Subcomplex.lift (Subcomplex.lift (originFibre k H).ι (range_le_fibre _ _ _ (by
      refine (congrArg ((originFibre k H).ι ≫ ·) (lift_fst (moduleFamilyToAlgebra k)
        (moduleFamilyToNFin k)).symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ fst _ _) (fibre_ι_comp (moduleFamilyProj k) _)).trans ?_))
      exact (SSet.const_comp _ _).trans
        (congrArg SSet.const (congrArg Prod.fst (base_originPoint k H))))))
    (range_le_fibre _ _ _ (by
      refine Eq.trans (b := (originFibre k H).ι ≫ moduleFamilyToNFin k) rfl ?_
      refine (congrArg ((originFibre k H).ι ≫ ·) (lift_snd (moduleFamilyToAlgebra k)
        (moduleFamilyToNFin k)).symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ snd _ _) (fibre_ι_comp (moduleFamilyProj k) _)).trans ?_))
      exact (SSet.const_comp _ _).trans
        (congrArg SSet.const (congrArg Prod.snd (base_originPoint k H)))))

/-- The modules over the resolution lie in the fibre at the origin. -/
theorem range_modules_le_originFibre :
    Subcomplex.range ((underlying (modProj (algebraVertex (resolvedGround k)))).ι ≫
      (DerivedGeometry.Mod (algebraVertex (resolvedGround k))).ι) ≤ originFibre k H := by
  refine range_le_fibre _ _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_fst]
    refine Eq.trans ?_ ((SSet.const_comp _ _).trans
      (congrArg SSet.const (congrArg Prod.fst (base_originPoint k H)))).symm
    exact (congrArg (_ ≫ ·) (fibre_ι_comp (moduleFamilyToAlgebra k) _)).trans (comp_const _ _)
  · rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_snd]
    refine Eq.trans ?_ ((SSet.const_comp _ _).trans
      (congrArg SSet.const (congrArg Prod.snd (base_originPoint k H)))).symm
    exact fibre_ι_comp (modProj (algebraVertex (resolvedGround k))) _

instance : IsIso (originToModules k H) :=
  ⟨Subcomplex.lift _ range_modules_le_originFibre, by ext n x; rfl, by ext n x; rfl⟩

/-- The value of sections at the origin, through the fibre there. -/
theorem sectionsValueUnderlying_eq :
    sectionsValueUnderlying k H = originEval k H ≫ originToModules k H := by
  rw [← cancel_mono (underlying (modProj (algebraVertex (resolvedGround k)))).ι,
    ← cancel_mono (DerivedGeometry.Mod (algebraVertex (resolvedGround k))).ι]
  refine Eq.trans (b := (underlying (sectionsProj k H)).ι ≫ coCartesianSectionsEval
    (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1}) (originVertex k H)) rfl ?_
  refine Eq.trans ?_ (show originEval k H ≫ (originFibre k H).ι = _ from rfl)
  rw [sectionsAt.evalAt_ι, sectionsAt.family, lift_whiskerLeft_assoc, coCartesianSectionsEval,
    comp_lift_const_assoc, show originPoint k H = originVertex k H from originPoint_eq]
  simp

variable {M W : ComoduleComplex k H}
  (hW : ∀ w, W.toComod.coact w = TensorProduct.tmul k w (1 : H))
  (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
  (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
  (hd : ∀ x, ε (M.diff x) = W.diff (ε x))

include hW hε hd in
/-- The edge of `ε` between the values. -/
theorem exists_counitValueEdge :
    ∃ γ : Edge ((sectionsValueUnderlying k H).app _ (sectionVertex k H M))
      ((sectionsValueUnderlying k H).app _ (sectionVertex k H W)),
      γ.edge.1.1 = SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
        ((cofreeTransformation hW ε hε hd).app Translation.origin)) := by
  obtain ⟨κ, hκ⟩ := exists_cofreeCounitEdge hW ε hε hd
  rw [sectionsValueUnderlying_eq]
  exact ⟨κ.map (originToModules k H), hκ⟩

include hε hd in
/-- The bijection, for any presentation of the value of sections. -/
theorem bijective_map_comp_counit_of_eq
    (hbij : Function.Bijective (ε.rTensor H ∘ₗ M.toComod.coact))
    (v : (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶
      (underlying (modProj (algebraVertex (resolvedGround k))) : SSet.{u + 1}))
    (hv : v = originEval k H ≫ originToModules k H)
    (X : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌)
    (γ : Edge (v.app _ (sectionVertex k H M)) (v.app _ (sectionVertex k H W)))
    (hγ : γ.edge.1.1 = SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
        ((cofreeTransformation hW ε hε hd).app Translation.origin))) :
    Function.Bijective fun f : HomotopyCategory.mk (V := (truncation 2).obj
        (underlying (sectionsProj k H) : SSet.{u + 1})) X ⟶
          HomotopyCategory.mk (sectionVertex k H M) =>
      (mapHomotopyCategory ((truncation 2).map v)).map f ≫
        HomotopyCategory.homMk γ.toTruncated := by
  subst hv
  obtain ⟨κ, hκ⟩ := exists_cofreeCounitEdge hW ε hε hd
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  have : Quasicategory (underlying (sectionsProj k H) : SSet.{u + 1}) :=
    have := (hq.isCoCartesianFibration_familiesProj (g := resolutionsMap k H ▷ NFin.{u + 1})).1
    quasicategory_fibre _ _
  have hγκ : γ = κ.map (originToModules k H) :=
    Edge.ext (Subtype.ext (Subtype.ext (hγ.trans hκ.symm)))
  subst hγκ
  exact bijective_map_comp_of_isIso (originEval k H) (originToModules k H) X _ κ
    (bijective_map_originEval_comp_cofreeCounit hW ε hε hd hbij X κ hκ)

include hε hd in
/-- **Morphisms into the sections of a cofree complex**: taking values at the origin and
composing with the edge of `ε` is bijective. -/
theorem bijective_map_sectionsValueUnderlying_comp_counit
    (hbij : Function.Bijective (ε.rTensor H ∘ₗ M.toComod.coact))
    (X : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌)
    (γ : Edge ((sectionsValueUnderlying k H).app _ (sectionVertex k H M))
      ((sectionsValueUnderlying k H).app _ (sectionVertex k H W)))
    (hγ : γ.edge.1.1 = SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
        ((cofreeTransformation hW ε hε hd).app Translation.origin))) :
    Function.Bijective fun f : HomotopyCategory.mk (V := (truncation 2).obj
        (underlying (sectionsProj k H) : SSet.{u + 1})) X ⟶
          HomotopyCategory.mk (sectionVertex k H M) =>
      (mapHomotopyCategory ((truncation 2).map (sectionsValueUnderlying k H))).map f ≫
        HomotopyCategory.homMk γ.toTruncated :=
  bijective_map_comp_counit_of_eq hW ε hε hd hbij _ sectionsValueUnderlying_eq X γ hγ

end SatakeTheory.RankOne.DerivedGeometry.ComoduleComplex
