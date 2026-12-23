/-
Monoidal products of the cells of the 3-category of finite tensor categories, with fixed ends.
-/
import Canon.Lemmas.TensorCat.TC.Proofs.OfIsTC
import Canon.Lemmas.TensorCat.TC.StrictComposites

/-!
# Products and composites of labelled cells with fixed ends

`TensorCat.IsDeligneMonoidal` reads the products of 2-morphisms and of 3-morphisms in spaces of
cells with free ends, which determine them only up to units. Here they are read between fixed ends,
with one family of cells for all dimensions, and every model of the 3-category of finite tensor
categories has a presentation with such products.

The same is true of composites along objects. So the main results about this 3-category do not
depend on the difference: one that says that a presentation exists holds with these products and
composites, and one about every presentation holds for those that have them.

## Main definitions and results

* `TensorCat.TCPresentation.StrictProducts`: Deligne tensor products as monoidal products, between
  fixed ends.
* `TensorCat.TCPresentation.exists_strictProducts`: every model of the 3-category has them.
* `TensorCat.TCPresentation.exists_presentation_strictProducts`: the 3-category exists with them.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace TensorCat.TCPresentation

open FusionFieldTheory.Transport (oneMap twoMap threeMap)

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

set_option genInjectivity false in
/-- The labels of the presentation `P` have their Deligne tensor products as monoidal products *with
fixed ends*, on the nose: one family of cells of `A⟨2⟩` presents the products in every dimension. An
object of `A⟨2⟩` stands for the pair of its images under the two Segal morphisms, and its image
under `⟨2⟩ ⟶ ⟨1⟩` is their product. For a Deligne tensor product of finite tensor categories the
family has an object of `A⟨2⟩`, for one of bimodule categories a 1-morphism between these objects,
for one of bimodule functors a 2-morphism between these 1-morphisms and for one of transformations a
3-morphism between these 2-morphisms. The three images of each are the labels of the factors and of
the product, in the space of the cells between the labels of the ends: no cell is changed by a unit.
The symmetry exchanges the two factors: it joins the objects of two products that differ by the
exchange, by a 1-morphism with identities as images. -/
structure StrictProducts (P : TCPresentation k A) where
  /-- The pair of two finite tensor categories, for a Deligne tensor product of these. -/
  obj {C₁ C₂ C : FinTensorCat.{w, w, w + 1} k} :
    FinTensorCat.Product C₁ C₂ C → (A.obj (2 : ℕ)).Obj
  /-- Its two factors and its product. -/
  obj_eq {C₁ C₂ C : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C₁ C₂ C) :
    objMap (A.map (SegalGamma.segalMorphism 2 0)) (obj T) = P.obj C₁ ∧
      objMap (A.map (SegalGamma.segalMorphism 2 1)) (obj T) = P.obj C₂ ∧
        objMap (A.map foldMorphism) (obj T) = P.obj C
  /-- The exchange of the two factors is the symmetry. -/
  exists_exchange {C₁ C₂ C : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product C₁ C₂ C}
    {T' : FinTensorCat.Product C₂ C₁ C} (h : T.IsFlip T') :
    ∃ x : (oneHom (A.obj (2 : ℕ)) (objMap (A.map swapMorphism) (obj T)) (obj T')).Obj,
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj C₂) (P.obj C₂))
          (objMap (oneMap (A.map (SegalGamma.segalMorphism 2 0))
            ((objMap_swapMorphism_segalMorphism_zero A _).trans (obj_eq T).2.1) (obj_eq T').1) x)
          ((A.obj (1 : ℕ)).idHom (P.obj C₂)) ∧
        IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj C₁) (P.obj C₁))
            (objMap (oneMap (A.map (SegalGamma.segalMorphism 2 1))
              ((objMap_swapMorphism_segalMorphism_one A _).trans (obj_eq T).1) (obj_eq T').2.1) x)
            ((A.obj (1 : ℕ)).idHom (P.obj C₁)) ∧
          IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj C))
            (objMap (oneMap (A.map foldMorphism)
              ((objMap_swapMorphism_foldMorphism A _).trans (obj_eq T).2.2) (obj_eq T').2.2) x)
            ((A.obj (1 : ℕ)).idHom (P.obj C))
  /-- The 1-morphism of a Deligne tensor product of bimodule categories. -/
  one {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k} {TC : FinTensorCat.Product C₁ C₂ C}
    {TD : FinTensorCat.Product D₁ D₂ D} {M : FinBimodCat k C₁ D₁} {N : FinBimodCat k C₂ D₂}
    {Q : FinBimodCat k C D} :
    FinBimodCat.ExternalProduct M N TC TD Q → (oneHom (A.obj (2 : ℕ)) (obj TC) (obj TD)).Obj
  /-- Its two factors and its product. -/
  one_eq {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k} {TC : FinTensorCat.Product C₁ C₂ C}
    {TD : FinTensorCat.Product D₁ D₂ D} {M : FinBimodCat k C₁ D₁} {N : FinBimodCat k C₂ D₂}
    {Q : FinBimodCat k C D} (E : FinBimodCat.ExternalProduct M N TC TD Q) :
    objMap (oneMap (A.map (SegalGamma.segalMorphism 2 0)) (obj_eq TC).1 (obj_eq TD).1) (one E) =
        P.one M ∧
      objMap (oneMap (A.map (SegalGamma.segalMorphism 2 1)) (obj_eq TC).2.1 (obj_eq TD).2.1)
          (one E) = P.one N ∧
        objMap (oneMap (A.map foldMorphism) (obj_eq TC).2.2 (obj_eq TD).2.2) (one E) = P.one Q
  /-- The 2-morphism of a Deligne tensor product of bimodule functors. -/
  two {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k} {TC : FinTensorCat.Product C₁ C₂ C}
    {TD : FinTensorCat.Product D₁ D₂ D} {M M' : FinBimodCat k C₁ D₁} {N N' : FinBimodCat k C₂ D₂}
    {Q Q' : FinBimodCat k C D} {E : FinBimodCat.ExternalProduct M N TC TD Q}
    {E' : FinBimodCat.ExternalProduct M' N' TC TD Q'} {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
    {e : SubThreeCat.ProductComparison E E' f g h} :
    SubThreeCat.IsProductVia E E' f g h e → (twoHom (A.obj (2 : ℕ)) (one E) (one E')).Obj
  /-- Its two factors and its product. -/
  two_eq {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k} {TC : FinTensorCat.Product C₁ C₂ C}
    {TD : FinTensorCat.Product D₁ D₂ D} {M M' : FinBimodCat k C₁ D₁} {N N' : FinBimodCat k C₂ D₂}
    {Q Q' : FinBimodCat k C D} {E : FinBimodCat.ExternalProduct M N TC TD Q}
    {E' : FinBimodCat.ExternalProduct M' N' TC TD Q'} {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
    {e : SubThreeCat.ProductComparison E E' f g h} (he : SubThreeCat.IsProductVia E E' f g h e) :
    objMap (twoMap (A.map (SegalGamma.segalMorphism 2 0)) (obj_eq TC).1 (obj_eq TD).1
        (one_eq E).1 (one_eq E').1) (two he) = P.two f ∧
      objMap (twoMap (A.map (SegalGamma.segalMorphism 2 1)) (obj_eq TC).2.1 (obj_eq TD).2.1
          (one_eq E).2.1 (one_eq E').2.1) (two he) = P.two g ∧
        objMap (twoMap (A.map foldMorphism) (obj_eq TC).2.2 (obj_eq TD).2.2
          (one_eq E).2.2 (one_eq E').2.2) (two he) = P.two h
  /-- A Deligne tensor product of transformations has a 3-morphism with these factors and this
  product. -/
  exists_three {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k} {TC : FinTensorCat.Product C₁ C₂ C}
    {TD : FinTensorCat.Product D₁ D₂ D} {M M' : FinBimodCat k C₁ D₁} {N N' : FinBimodCat k C₂ D₂}
    {Q Q' : FinBimodCat k C D} {E : FinBimodCat.ExternalProduct M N TC TD Q}
    {E' : FinBimodCat.ExternalProduct M' N' TC TD Q'} {f f' : M ⟶ M'} {g g' : N ⟶ N'}
    {h h' : Q ⟶ Q'} {e : SubThreeCat.ProductComparison E E' f g h}
    {e' : SubThreeCat.ProductComparison E E' f' g' h'} {α : f ⟶ f'} {β : g ⟶ g'} {γ : h ⟶ h'}
    (t : SubThreeCat.IsProductTransformation E E' e e' α β γ) :
    ∃ x : ((twoHom (A.obj (2 : ℕ)) (one E) (one E')).homSpace (two t.1) (two t.2.1)).Obj,
      objMap (threeMap (A.map (SegalGamma.segalMorphism 2 0)) (obj_eq TC).1 (obj_eq TD).1
          (one_eq E).1 (one_eq E').1 (two_eq t.1).1 (two_eq t.2.1).1) x = P.three α ∧
        objMap (threeMap (A.map (SegalGamma.segalMorphism 2 1)) (obj_eq TC).2.1 (obj_eq TD).2.1
          (one_eq E).2.1 (one_eq E').2.1 (two_eq t.1).2.1 (two_eq t.2.1).2.1) x = P.three β ∧
          objMap (threeMap (A.map foldMorphism) (obj_eq TC).2.2 (obj_eq TD).2.2
            (one_eq E).2.2 (one_eq E').2.2 (two_eq t.1).2.2 (two_eq t.2.1).2.2) x = P.three γ

end TensorCat.TCPresentation

namespace Canon.TensorMoritaCells

open MultiSimplicialSpace

variable {k : Type w} [Field k] {X Z : GammaSpace.{w} 3} {A : TensorMoritaCells k X}

/-- The products of the images of cells. -/
def ProductCells.map (c : ProductCells A) (ψ : X ⟶ Z) : ProductCells (A.map ψ) :=
  let L := Functor.curry.map ψ
  let L₁ := L.app (SegalGamma.mk 1)
  let L₂ := L.app (SegalGamma.mk 2)
  have nat : ∀ {m l : ℕ} (f : SegalGamma.mk m ⟶ SegalGamma.mk l),
      L.app (SegalGamma.mk m) ≫ Z.levelMap f = X.levelMap f ≫ L.app (SegalGamma.mk l) :=
    fun f ↦ (L.naturality f).symm
  { objProd e := Object.map L₂ (c.objProd e)
    faces_objProd e :=
      have ⟨e₁, e₂, e₃⟩ := c.faces_objProd e
      ⟨(congrArg (fun G ↦ Object.map G (c.objProd e)) (nat _)).trans (congrArg _ e₁),
        (congrArg (fun G ↦ Object.map G (c.objProd e)) (nat _)).trans (congrArg _ e₂),
        (congrArg (fun G ↦ Object.map G (c.objProd e)) (nat _)).trans (congrArg _ e₃)⟩
    bimoduleProd e := Object.map (mapHom L₂ _ _) (c.bimoduleProd e)
    faces_bimoduleProd e :=
      have ⟨e₁, e₂, e₃⟩ := c.faces_bimoduleProd e
      ⟨(congrArg (fun G ↦ mapCell₁ G (c.bimoduleProd e).1) (nat _)).trans
          (congrArg (mapCell₁ L₁) e₁),
        (congrArg (fun G ↦ mapCell₁ G (c.bimoduleProd e).1) (nat _)).trans
          (congrArg (mapCell₁ L₁) e₂),
        (congrArg (fun G ↦ mapCell₁ G (c.bimoduleProd e).1) (nat _)).trans
          (congrArg (mapCell₁ L₁) e₃)⟩
    functorProd h := Object.map (mapHom (mapHom L₂ _ _) _ _) (c.functorProd h)
    faces_functorProd h :=
      have ⟨e₁, e₂, e₃⟩ := c.faces_functorProd h
      ⟨(congrArg (fun G ↦ mapCell₂ G (cell (c.functorProd h))) (nat _)).trans
          (congrArg (mapCell₂ L₁) e₁),
        (congrArg (fun G ↦ mapCell₂ G (cell (c.functorProd h))) (nat _)).trans
          (congrArg (mapCell₂ L₁) e₂),
        (congrArg (fun G ↦ mapCell₂ G (cell (c.functorProd h))) (nat _)).trans
          (congrArg (mapCell₂ L₁) e₃)⟩
    exists_externalTransformation h h' η η' ζ hζ :=
      have ⟨ω, e₁, e₂, e₃⟩ := c.exists_externalTransformation h h' η η' ζ hζ
      ⟨Object.map (mapHom (mapHom (mapHom L₂ _ _) _ _) _ _) ω,
        (congrArg (fun G ↦ mapCell₃ G (cell₃ ω)) (nat _)).trans (congrArg (mapCell₃ L₁) e₁),
        (congrArg (fun G ↦ mapCell₃ G (cell₃ ω)) (nat _)).trans (congrArg (mapCell₃ L₁) e₂),
        (congrArg (fun G ↦ mapCell₃ G (cell₃ ω)) (nat _)).trans (congrArg (mapCell₃ L₁) e₃)⟩ }

end Canon.TensorMoritaCells

namespace Canon.TensorMoritaModel

open TensorMoritaCells MultiSimplicialSpace
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)

variable {k : Type w} [Field k] [PerfectField k]

set_option maxHeartbeats 1000000 in
/-- In the presentation labelled by the cells of a model the labels have their products with fixed
ends, if the strict cells of the model have. -/
noncomputable def strictProducts (T : TensorMoritaModel k) (p : T.Pairs)
    (hT : ComparisonTheorems.TCPresentation.IsTC k (ofGammaSpace T.category.space))
    (c : ProductCells T.cells)
    (hc : ∀ {C C' Q : FiniteTensorCat.{w, w, w + 1} k} (e : FiniteTensorCat.ExternalProduct C C' Q),
      Object.map (T.category.space.levelMap exchangePoints) (c.objProd e) = c.objProd e.flip) :
    (T.presentation p hT).StrictProducts :=
  have f₁ := ofGammaSpace_map_segalMorphism_zero (A := T.category.space)
  have f₂ := ofGammaSpace_map_segalMorphism_one (A := T.category.space)
  have f₃ := ofGammaSpace_map_foldMorphism (A := T.category.space)
  { obj P := c.objProd P.toOther
    obj_eq P := by
      rw [f₁, f₂, f₃]
      exact c.faces_objProd P.toOther
    exists_exchange {C₁ C₂ C P P'} h := by
      obtain ⟨e⟩ := h.exists_regularProduct
      have hs : objMap ((ofGammaSpace T.category.space).map TensorCat.swapMorphism)
          (c.objProd P.toOther) = c.objProd P.toOther.flip := by
        rw [ofGammaSpace_map_swapMorphism]
        exact hc P.toOther
      obtain ⟨v, hv⟩ := exists_hom_of_eq hs (c.bimoduleProd e)
      obtain ⟨h₁, h₂, h₃⟩ := c.faces_bimoduleProd e
      refine ⟨objMap (homTo _ _ _) v, ?_, ?_, ?_⟩
      · exact (congrArg (IsEquivalentObj _ · _) (objMap_oneMap_homTo _ _ _
          (by rw [f₁, hv]; exact h₁))).mpr (T.isEquivalentObj_regular C₂)
      · exact (congrArg (IsEquivalentObj _ · _) (objMap_oneMap_homTo _ _ _
          (by rw [f₂, hv]; exact h₂))).mpr (T.isEquivalentObj_regular C₁)
      · exact (congrArg (IsEquivalentObj _ · _) (objMap_oneMap_homTo _ _ _
          (by rw [f₃, hv]; exact h₃))).mpr (T.isEquivalentObj_regular C)
    one E := objMap (homTo _ _ _) (c.bimoduleProd E.toOther)
    one_eq E :=
      ⟨objMap_oneMap_homTo _ _ _ (by rw [f₁]; exact (c.faces_bimoduleProd E.toOther).1),
        objMap_oneMap_homTo _ _ _ (by rw [f₂]; exact (c.faces_bimoduleProd E.toOther).2.1),
        objMap_oneMap_homTo _ _ _ (by rw [f₃]; exact (c.faces_bimoduleProd E.toOther).2.2)⟩
    two he := objMap (homTo₂ _ _ _) (c.functorProd he.toOther)
    two_eq {_ _ _ _ _ _ _ _ _ _ _ _ _ _ E E' _ _ _ _} he :=
      ⟨objMap_twoMap_homTo₂ _ _ _ _ _ (by rw [f₁]; exact (c.faces_bimoduleProd E.toOther).1)
          (by rw [f₁]; exact (c.faces_bimoduleProd E'.toOther).1)
          (by rw [f₁]; exact (c.faces_functorProd he.toOther).1),
        objMap_twoMap_homTo₂ _ _ _ _ _ (by rw [f₂]; exact (c.faces_bimoduleProd E.toOther).2.1)
          (by rw [f₂]; exact (c.faces_bimoduleProd E'.toOther).2.1)
          (by rw [f₂]; exact (c.faces_functorProd he.toOther).2.1),
        objMap_twoMap_homTo₂ _ _ _ _ _ (by rw [f₃]; exact (c.faces_bimoduleProd E.toOther).2.2)
          (by rw [f₃]; exact (c.faces_bimoduleProd E'.toOther).2.2)
          (by rw [f₃]; exact (c.faces_functorProd he.toOther).2.2)⟩
    exists_three {_ _ _ _ _ _ _ _ _ _ _ _ _ _ E E' _ _ _ _ _ _ _ _ _ _ _} t := by
      obtain ⟨ω, h₁, h₂, h₃⟩ := c.exists_externalTransformation t.1.toOther t.2.1.toOther _ _ _
        t.toOther
      refine ⟨objMap (homTo₃ _ _ _) ω, ?_, ?_, ?_⟩
      · exact objMap_threeMap_homTo₃ _ _ _ _ _
          (by rw [f₁]; exact (c.faces_bimoduleProd E.toOther).1)
          (by rw [f₁]; exact (c.faces_bimoduleProd E'.toOther).1)
          (by rw [f₁]; exact (c.faces_functorProd t.1.toOther).1)
          (by rw [f₁]; exact (c.faces_functorProd t.2.1.toOther).1) _ _ (by rw [f₁]; exact h₁)
      · exact objMap_threeMap_homTo₃ _ _ _ _ _
          (by rw [f₂]; exact (c.faces_bimoduleProd E.toOther).2.1)
          (by rw [f₂]; exact (c.faces_bimoduleProd E'.toOther).2.1)
          (by rw [f₂]; exact (c.faces_functorProd t.1.toOther).2.1)
          (by rw [f₂]; exact (c.faces_functorProd t.2.1.toOther).2.1) _ _ (by rw [f₂]; exact h₂)
      · exact objMap_threeMap_homTo₃ _ _ _ _ _
          (by rw [f₃]; exact (c.faces_bimoduleProd E.toOther).2.2)
          (by rw [f₃]; exact (c.faces_bimoduleProd E'.toOther).2.2)
          (by rw [f₃]; exact (c.faces_functorProd t.1.toOther).2.2)
          (by rw [f₃]; exact (c.faces_functorProd t.2.1.toOther).2.2) _ _ (by rw [f₃]; exact h₃) }

end Canon.TensorMoritaModel

namespace TensorCat.TCPresentation

open ComparisonTheorems.TCPresentation Supplements
open Canon (FiniteTensorCat)
open FusionFieldTheory.Transport (IsImage)

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- Cells that exhaust a model give it a presentation whose products and composites have fixed
ends. -/
theorem exists_strictProducts_ofGammaSpace {P : Canon.TensorMoritaDiagram.{w}}
    {d : Canon.TensorMoritaCellData k P} {Z₀ : Canon.GammaSpace.{w} 3}
    {F : P.stringSpace.anchored ⟶ Z₀} (h : P.IsStringDiagram) (hZ₀ : Canon.IsInjectivelyFibrant Z₀)
    (hsym₀ : Z₀.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hF : Canon.TensorMoritaCellData.JoinsEnds F) (hE : (d.cellsMap F).IsExhaustive)
    (hd : ∀ {C C' Q : FiniteTensorCat.{w, w, w + 1} k} (e : FiniteTensorCat.ExternalProduct C C' Q),
      (P.restrGamma Canon.exchangePoints 0 0).obj (d.objProd e) = d.objProd e.flip)
    (hT : IsTC k (ofGammaSpace Z₀)) :
    ∃ P₀ : TCPresentation k (ofGammaSpace Z₀),
      Nonempty P₀.StrictProducts ∧ Nonempty P₀.StrictComposites :=
  let M := d.modelOfMap h hZ₀ hsym₀ hF hE
  ⟨M.presentation (pairsOfExchange hd M F rfl) hT, ⟨M.strictProducts _ hT
    (d.productCells.anchor.map F) fun e ↦ d.map_objProd_exchange F (hd e)⟩,
      M.nonempty_strictComposites _ hT⟩

/-- **Products and composites of labelled cells with fixed ends.** Every model `A` of the 3-category
of finite tensor categories has a presentation `P` whose labels have their Deligne tensor products
as monoidal products, and their relative Deligne tensor products as composites along objects, with
fixed ends in all dimensions, up to an equivalence that keeps every label: there are levelwise weak
equivalences `p` from some `B` to `A` and `q` from `B` to a model `A₀`, and presentations of `A`,
`B` and `A₀` whose labels correspond under `p` and `q`, such that those of `A₀` have
`TensorCat.TCPresentation.StrictProducts` and `TensorCat.TCPresentation.StrictComposites`. -/
theorem exists_strictProducts (hA : IsTC k A) :
    ∃ (A₀ B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (q : B ⟶ A₀) (p : B ⟶ A)
      (P₀ : TCPresentation k A₀) (Q : TCPresentation k B) (P : TCPresentation k A),
      (Nonempty P₀.StrictProducts ∧ Nonempty P₀.StrictComposites) ∧
        (∀ m K, IsWeakEquivalence ((q.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((p.app m).app K)) ∧
          IsImage q Q.obj @Q.one @Q.two @Q.three P₀.obj @P₀.one @P₀.two @P₀.three ∧
            IsImage p Q.obj @Q.one @Q.two @Q.three P.obj @P.one @P.two @P.three := by
  obtain ⟨kA, Y, B, C, ι, i, j, f, a, hι', hj, hf, ha⟩ := id hA
  have hι := hι'.1
  obtain ⟨U, hU⟩ := exists_writesStrings hι
  have hC : IsSymmetricMonoidalComplete C :=
    isSymmetricMonoidalComplete_tensorPart hι (hU.isLabelling hι)
      (fun C D M y hy ↦ mem_range_of_bimoduleAlgebra hι hU.writesLevels hy)
      (fun C y hy ↦ mem_range_of_tensorAlgebra hι hU.writesLevels hy) j hj
  have key : ∀ (n : ℕ) (_ : n = 3) (T C : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} n)
      (j : T ⋙ underlyingSegal n ⟶ C) (_ : ∀ m, IsCompletion (j.app m))
      (T' C' : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} 3) (j' : T' ⋙ underlyingSegal 3 ⟶ C'),
      HEq T' T → HEq C' C → HEq j' j → ∀ m, IsCompletion (j'.app m) := by
    rintro _ rfl T C j hj _ _ _ ⟨⟩ ⟨⟩ ⟨⟩
    exact hj
  obtain ⟨Z, V, r, hZ, hsym, hV, hr, -⟩ :=
    (hU.isLabelling hι).exists_keepsLabels (C := C) (kanComplex_tensorPart hι) j
      (key (1 + 1 + 1) rfl (tensorPart ι) C j hj (tensorPart ι) C j HEq.rfl HEq.rfl HEq.rfl) hC
  obtain ⟨Z₀, F, hZ₀, hsym₀, hE, hF, s, hs, -⟩ := hV.exists_smallCellLabelling.{w, w + 2} hZ hsym
  obtain ⟨φ, hφ⟩ := ((SSet.Ulift.fullyFaithful.{w + 2}.whiskeringRight
    (Fin 3 → SimplexCategory)ᵒᵖ).whiskeringRight HigherCat.SegalGamma).map_surjective
      ((a ≫ r) ≫ s)
  have hφ' m K : SSet.uliftFunctor.{w + 2}.map ((φ.app m).app K) =
      ((a ≫ r).app m).app K ≫ (s.app m).app K := congrArg (fun t ↦ (t.app m).app K) hφ
  have hφw : ∀ m K, HigherCat.IsWeakEquivalence ((φ.app m).app K) := fun m K ↦ by
    rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat,
      ← SSet.Ulift.isWeakEquivalence_map_iff.{w + 2},
      SSet.Ulift.isWeakEquivalence_iff_higherCat, hφ']
    exact ((ha m K).comp (hr m K)).comp (hs m K)
  obtain ⟨P₀, hP₀⟩ := exists_strictProducts_ofGammaSpace normalMorita.isStringDiagram hZ₀ hsym₀
    hF hE normalMorita.restrGamma_exchange_objProd (hA.target φ hφw fun m K ↦ hZ₀.kanComplex_obj _)
  obtain ⟨E, i, p, q, hip, hiq, kE, hp, hq⟩ :=
    FusionFieldTheory.exists_trivialFibration_factorisation φ hφw hA.1 fun m K ↦
      hZ₀.kanComplex_obj _
  obtain ⟨Q₀, hQ₀⟩ := FusionFieldTheory.exists_isImage_of_fibration hq
    (BraidedDualizability.Transport.isSymmetricMonoidalComplete_of_levelwise q kE
      (fun m ↦ (hq m).isWeakEquivalence_app) P₀.monoidal) P₀
  obtain ⟨Q, hQ⟩ := FusionFieldTheory.exists_isImage (φ := p)
    (fun K ↦ (hp _).isWeakEquivalence_app K)
    (BraidedDualizability.Transport.isSymmetricMonoidalComplete_of_levelwise φ hA.1 hφw P₀.monoidal)
    Q₀
  exact ⟨_, E, q, p, P₀, Q₀, Q, hP₀, fun m ↦ (hq m).isWeakEquivalence_app,
    fun m ↦ (hp m).isWeakEquivalence_app, hQ₀, hQ⟩

variable (k) in
/-- **The 3-category of finite tensor categories exists with the Deligne tensor product as monoidal
product and the relative one as composition, on all cells and with fixed ends.** This is
`TensorCat.exists_tcPresentation` without the loss that `TensorCat.IsDeligneMonoidal` and the field
`composition` of `TensorCat.TCPresentation` allow for higher morphisms. -/
theorem exists_presentation_strictProducts :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3,
      IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
        ∃ P : TCPresentation k A, Nonempty P.StrictProducts ∧ Nonempty P.StrictComposites :=
  have ⟨_, hA⟩ := Supplements.exists_isTC k
  have ⟨A₀, _, _, _, P₀, _, _, h, _⟩ := exists_strictProducts hA
  ⟨A₀, P₀.monoidal.1, P₀.monoidal.2, P₀, h⟩

end TensorCat.TCPresentation
