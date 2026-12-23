/-
The image of a trifunctor under a monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.StatementNotions.HomomorphismStrings.ImageAxioms
import Canon.Lemmas.StatementNotions.SegalTricategory.Algebraic
import Canon.Lemmas.StatementNotions.Trifunctor.ImageFigures
import Canon.Lemmas.StatementNotions.Trifunctor.ImageTransformations

/-!
# The image of a trifunctor under a monoidal homomorphism

Let `T` be a trifunctor to a monoidal bicategory, as a tricategory. A monoidal homomorphism `H` out
of it makes the composites of `H` with the values of `T` a trifunctor as well. The strings of arrows
of its target are the images of strings, so the axioms of `H` and those of `T` give those of the
image.

* `StatementNotions.Trifunctor.imageString`: the strings of `T` with their images.
* `StatementNotions.Trifunctor.image`: the trifunctor.
-/

universe w v u uO w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u₀

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.Trifunctor

open SegalTricategory (comp_assoc strongTrans_heq equivalenceOf isEquivalence_hom_app)

section Restriction

variable {A : Type u₃} [Bicategory.{w₃, v₃} A] {A' : Type u₄} [Bicategory.{w₄, v₄} A']
  {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']

/-- Equal transformations have equal components. -/
theorem strongTrans_app_heq {P Q P' Q' : A ⥤ᵖ B} (hP : P = P') (hQ : Q = Q') {σ : P ⟶ Q}
    {σ' : P' ⟶ Q'} (h : σ ≍ σ') (a : A) : σ.app a ≍ σ'.app a := by
  subst hP hQ
  rw [eq_of_heq h]

/-- Equal transformations have equal naturality squares. -/
theorem strongTrans_naturality_heq {P Q P' Q' : A ⥤ᵖ B} (hP : P = P') (hQ : Q = Q') {σ : P ⟶ Q}
    {σ' : P' ⟶ Q'} (h : σ ≍ σ') {a b : A} (f : a ⟶ b) : σ.naturality f ≍ σ'.naturality f := by
  subst hP hQ
  rw [eq_of_heq h]

variable {S : MonoidalBicategory B} {S' : MonoidalBicategory B'} {F : B ⥤ᵖ B'}
  (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F) {F₁ F₂ F₃ : A ⥤ᵖ B} {G₁ G₂ G₃ : A' ⥤ᵖ B}
  {R : A' ⥤ᵖ A}

/-- The restriction of a tensor product of pseudofunctors. -/
theorem comp_tensorOf (R : A' ⥤ᵖ A) (F₁ F₂ : A ⥤ᵖ B) :
    R.comp (tensorOf S.toTensorAssociator F₁ F₂) =
      tensorOf S.toTensorAssociator (R.comp F₁) (R.comp F₂) :=
  comp_tensor (𝒯 := indiscreteTricategory PUnit.{1} S) (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) R F₁ F₂

/-- Pastings with images of equal squares are equal. -/
theorem pasteNat_mapSquare_heq {X Y X' Y' : B} {P P' : B'} {u : P ⟶ P'} {k : P ⟶ F.obj X}
    {k' : P' ⟶ F.obj X'} {g : X ⟶ X'} {v : Y ⟶ Y'} (n₁ : u ≫ k' ≅ k ≫ F.map g) {x y : X ⟶ Y}
    {x' y' : X' ⟶ Y'} (hx : x = y) (hx' : x' = y') {n : g ≫ x' ≅ x ≫ v} {m : g ≫ y' ≅ y ≫ v}
    (h : n ≍ m) : pasteNat n₁ (F.mapSquare n) ≍ pasteNat n₁ (F.mapSquare m) := by
  subst hx hx'
  rw [eq_of_heq h]

/-- The image of a comparison of composites, restricted. -/
theorem imageComposite_preWhisker (h₁ : R.comp F₁ = G₁) (h₂ : R.comp F₂ = G₂)
    (h₃ : R.comp F₃ = G₃) {c : tensorOf S.toTensorAssociator F₁ F₂ ⟶ F₃}
    {c' : tensorOf S.toTensorAssociator G₁ G₂ ⟶ G₃}
    (h : c.preWhisker R ≍ c') : (imageComposite χ c).preWhisker R ≍ imageComposite χ c' := by
  subst h₁ h₂ h₃
  have hR := comp_tensorOf (S := S) R F₁ F₂
  have ha := strongTrans_app_heq hR rfl h
  refine strongTrans_heq ?_ (comp_assoc _ _ _) (fun a => ?_) fun f => ?_
  · rw [comp_tensorOf, comp_assoc, comp_assoc]
  · exact heq_of_eq (congrArg (χApp χ _ _ ≫ F.map ·) (eq_of_heq (ha a)))
  · exact pasteNat_mapSquare_heq _ (eq_of_heq (ha _)) (eq_of_heq (ha _))
      (strongTrans_naturality_heq hR rfl h f)

/-- The restriction of the constant pseudofunctor at the unit. -/
theorem comp_constantOf (R : A' ⥤ᵖ A) :
    R.comp (constantOf A S.tensorUnit.unit) = constantOf A' S.tensorUnit.unit :=
  comp_identity (𝒯 := indiscreteTricategory PUnit.{1} S) R ⟨⟩

/-- The image of a comparison of units, restricted. -/
theorem imageUnit_preWhisker (i : S'.tensorUnit.unit ⟶ F.obj S.tensorUnit.unit)
    (h₁ : R.comp F₁ = G₁) {c : constantOf A S.tensorUnit.unit ⟶ F₁}
    {c' : constantOf A' S.tensorUnit.unit ⟶ G₁} (h : c.preWhisker R ≍ c') :
    (imageUnit i c).preWhisker R ≍ imageUnit i c' := by
  subst h₁
  have hR := comp_constantOf (S := S) R
  have ha := strongTrans_app_heq hR rfl h
  refine strongTrans_heq (comp_constantOf R) (comp_assoc _ _ _) (fun a => ?_) fun f => ?_
  · exact heq_of_eq (congrArg (i ≫ F.map ·) (eq_of_heq (ha a)))
  · exact pasteNat_mapSquare_heq _ (eq_of_heq (ha _)) (eq_of_heq (ha _))
      (strongTrans_naturality_heq hR rfl h f)

end Restriction

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} {B : Type u₁}
  [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {S : MonoidalBicategory B}
  {S' : MonoidalBicategory B'} {ι : Type u₀} (T : Trifunctor D (indiscreteTricategory ι S))
  (H : MonoidalHomomorphism S S') (s : LabelledSimplex O)

/-- The value of an edge, as a pseudofunctor to the monoidal bicategory. -/
abbrev edge {i j : Fin (s.len + 1)} (ij : i ≤ j) : D.obj (op s) ⥤ᵖ B :=
  T.hom s ij

/-- The comparison of composites, as a transformation of pseudofunctors to the monoidal
bicategory. -/
abbrev edgeComp {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    tensorOf S.toTensorAssociator (T.edge s ij) (T.edge s jk) ⟶ T.edge s (ij.trans jk) :=
  (T.χ s ij jk).hom

/-- The comparison of units, as a transformation of pseudofunctors to the monoidal bicategory. -/
abbrev edgeUnit (i : Fin (s.len + 1)) : constantOf _ S.tensorUnit.unit ⟶ T.edge s (le_refl i) :=
  (T.ι s i).hom

/-- The comparison of composites of the image. -/
def imageComp {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) : Bicategory.Equivalence
    (tensorOf S'.toTensorAssociator ((T.edge s ij).comp H.toPseudofunctor)
      ((T.edge s jk).comp H.toPseudofunctor))
    ((T.edge s (ij.trans jk)).comp H.toPseudofunctor) :=
  equivalenceOf (imageComposite H.χ.hom (T.edgeComp s ij jk))
    (Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun τ =>
      (isEquivalence_hom_app H.χ ((T.edge s ij).obj τ, (T.edge s jk).obj τ)).comp
        (isEquivalence_map H.toPseudofunctor (isEquivalence_hom_app (T.χ s ij jk) τ)))

/-- The comparison of units of the image. -/
def imageUnits (i : Fin (s.len + 1)) : Bicategory.Equivalence
    (constantOf (D.obj (op s)) S'.tensorUnit.unit)
    ((T.edge s (le_refl i)).comp H.toPseudofunctor) :=
  equivalenceOf (imageUnit H.ι.hom (T.edgeUnit s i))
    (Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun τ =>
      IsEquivalence.comp ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩
        (isEquivalence_map H.toPseudofunctor (isEquivalence_hom_app (T.ι s i) τ)))

theorem image_restrict {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j : Fin (m + 1)}
    (ij : i ≤ j) : (restrict D s θ).comp ((T.edge ⟨m, s.vert ∘ θ⟩ ij).comp H.toPseudofunctor) =
      (T.edge s (θ.monotone ij)).comp H.toPseudofunctor :=
  (comp_assoc _ _ _).trans (congrArg (Pseudofunctor.comp · H.toPseudofunctor)
    (T.hom_restrict s θ ij))

section Restrict

variable {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) (τ : D.obj (op s)) {i j k : Fin (m + 1)}
  (ij : i ≤ j) (jk : j ≤ k)

theorem edge_obj_restrict : (T.edge ⟨m, s.vert ∘ θ⟩ ij).obj ((restrict D s θ).obj τ) =
    (T.edge s (θ.monotone ij)).obj τ :=
  congrArg (fun F : D.obj (op s) ⥤ᵖ B => F.obj τ) (T.hom_restrict s θ ij)

theorem edgeComp_app_restrict :
    (T.edgeComp ⟨m, s.vert ∘ θ⟩ ij jk).app ((restrict D s θ).obj τ) ≍
      (T.edgeComp s (θ.monotone ij) (θ.monotone jk)).app τ :=
  strongTrans_app_heq (tensor_restrict T.hom_restrict s θ ij jk) (T.hom_restrict s θ _)
    (T.χ_hom_restrict s θ ij jk) τ

theorem edgeUnit_app_restrict : (T.edgeUnit ⟨m, s.vert ∘ θ⟩ i).app ((restrict D s θ).obj τ) ≍
    (T.edgeUnit s (θ i)).app τ :=
  strongTrans_app_heq (comp_identity _ _) (T.hom_restrict s θ _) (T.ι_hom_restrict s θ i) τ

end Restrict

section Strings

variable (τ : D.obj (op s))

open HomomorphismStrings

/-- The string of objects that the trifunctor assigns to a string of its source, and its image. -/
def imageString :
    ImageString H.χ.hom S.tensorUnit S'.tensorUnit H.ι.hom s.len where
  obj _ _ ij := (T.edge s ij).obj τ
  s ij jk := (T.edgeComp s ij jk).app τ
  isEquivalence_s ij jk := isEquivalence_hom_app (T.χ s ij jk) τ
  e i := (T.edgeUnit s i).app τ
  isEquivalence_e i := isEquivalence_hom_app (T.ι s i) τ
  m ij jk := χApp H.χ.hom _ _ ≫ H.map ((T.edgeComp s ij jk).app τ)
  u i := H.ι.hom ≫ H.map ((T.edgeUnit s i).app τ)
  χ _ _ := Iso.refl _
  ι _ := Iso.refl _
  ωS ij jk kl := T.ω s ij jk kl τ
  γS ij := T.γ s ij τ
  δS ij := T.δ s ij τ
  ωM ij jk kl := ImageCells.assoc H.χ.hom H.ω (T.ω s ij jk kl τ)
  γM ij := ImageCells.left H.χ.hom H.γ (T.γ s ij τ)
  δM ij := ImageCells.right H.χ.hom H.δ (T.δ s ij τ)

theorem imageString_assocOver : (T.imageString H s τ).AssocOver H.ω :=
  fun ij jk kl _ _ _ x y z => (T.imageString H s τ).assoc_of_ends H.ω_naturality
    ((T.edge s ij).compMapId x) ((T.edge s jk).compMapId y) ((T.edge s kl).compMapId z)
    (ImageCells.ωFig_triangleComm H.χ.hom H.ω_naturality (T.ω_naturality s ij jk kl (𝟙 τ)))

theorem imageString_leftOver : (T.imageString H s τ).LeftOver H.γ :=
  fun ij _ x => (T.imageString H s τ).left_of_ends H.γ_naturality ((T.edge s ij).compMapId x)
    (ImageCells.γFig_triangleComm H.χ.hom H.γ_naturality (T.γ_naturality s ij (𝟙 τ)))

theorem imageString_rightOver : (T.imageString H s τ).RightOver H.δ :=
  fun ij _ x => (T.imageString H s τ).right_of_ends H.δ_naturality ((T.edge s ij).compMapId x)
    (ImageCells.rightFig_triangleComm H.χ.hom H.δ_naturality (T.δ_naturality s ij (𝟙 τ)))

/-- The image of a string, as a string of arrows. -/
def imageArrows : SegalTricategory.ArrowString (indiscreteTricategory ι S').associator
    (indiscreteTricategory ι S').leftUnitor (indiscreteTricategory ι S').rightUnitor
    (T.obj ∘ s.vert) where
  arr _ _ ij := H.obj ((T.edge s ij).obj τ)
  χ ij jk := (T.imageString H s τ).m ij jk
  isEquivalence_χ ij jk := isEquivalence_hom_app (T.imageComp H s ij jk) τ
  ι i := (T.imageString H s τ).u i
  isEquivalence_ι i := isEquivalence_hom_app (T.imageUnits H s i) τ
  ω ij jk kl := (T.imageString H s τ).ωM ij jk kl
  γ ij := (T.imageString H s τ).γM ij
  δ ij := (T.imageString H s τ).δM ij

theorem imageArrows_pentagonatorOver :
    (T.imageArrows H s τ).PentagonatorOver (indiscreteTricategory ι S').pentagonator :=
  (T.imageString H s τ).imagePentagonOver (T.imageString_assocOver H s τ)
    (T.pentagonatorOver s τ) H.hta1

theorem imageArrows_middleUnitOver :
    (T.imageArrows H s τ).MiddleUnitOver (indiscreteTricategory ι S').middleUnit :=
  (T.imageString H s τ).imageMiddleOver (T.imageString_assocOver H s τ)
    (T.imageString_leftOver H s τ) (T.imageString_rightOver H s τ) (T.middleUnitOver s τ) H.hta2

end Strings

variable (S') in
/-- The values of the objects, as objects of the target of the image. -/
def imageObj : O → (indiscreteTricategory ι S').Obj :=
  T.obj

/-- The image of a trifunctor to a monoidal bicategory under a monoidal homomorphism. -/
def image : Trifunctor D (indiscreteTricategory ι S') where
  segal := T.segal
  obj := T.imageObj S'
  hom s _ _ ij := (T.edge s ij).comp H.toPseudofunctor
  hom_restrict := T.image_restrict H
  χ := composites (𝒯 := indiscreteTricategory ι S') (obj := T.imageObj S')
    (hom := fun s _ _ ij => (T.edge s ij).comp H.toPseudofunctor) (T.image_restrict H)
    (T.imageComp H) fun s _ θ _ _ _ ij jk => imageComposite_preWhisker H.χ.hom
      (T.hom_restrict s θ ij) (T.hom_restrict s θ jk) (T.hom_restrict s θ (ij.trans jk))
      (T.χ_hom_restrict s θ ij jk)
  χ_restrict := composites_restrict (𝒯 := indiscreteTricategory ι S') (obj := T.imageObj S')
    (hom := fun s _ _ ij => (T.edge s ij).comp H.toPseudofunctor) _ _ _
  ι := units (𝒯 := indiscreteTricategory ι S') (obj := T.imageObj S')
    (hom := fun s _ _ ij => (T.edge s ij).comp H.toPseudofunctor) (T.image_restrict H)
    (T.imageUnits H) fun s _ θ i => imageUnit_preWhisker H.ι.hom
      (T.hom_restrict s θ (le_refl i)) (T.ι_hom_restrict s θ i)
  ι_restrict := units_restrict (𝒯 := indiscreteTricategory ι S') (obj := T.imageObj S')
    (hom := fun s _ _ ij => (T.edge s ij).comp H.toPseudofunctor) _ _ _
  ω s _ _ _ _ ij jk kl τ := (T.imageString H s τ).ωM ij jk kl
  ω_naturality s _ _ _ _ ij jk kl _ _ g :=
    ImageCells.assoc_natural H.χ.hom H.ω_naturality (T.ω_naturality s ij jk kl g)
  ω_restrict s _ θ _ _ _ _ ij jk kl τ := ImageCells.assoc_heq H.χ.hom H.ω
    (T.edge_obj_restrict s θ τ ij) (T.edge_obj_restrict s θ τ jk) (T.edge_obj_restrict s θ τ kl)
    (T.edge_obj_restrict s θ τ _) (T.edge_obj_restrict s θ τ _) (T.edge_obj_restrict s θ τ _)
    (T.edgeComp_app_restrict s θ τ ij jk) (T.edgeComp_app_restrict s θ τ _ kl)
    (T.edgeComp_app_restrict s θ τ jk kl) (T.edgeComp_app_restrict s θ τ ij _)
    (T.ω_restrict s θ ij jk kl τ)
  γ s _ _ ij τ := (T.imageString H s τ).γM ij
  γ_naturality s _ _ ij _ _ g :=
    ImageCells.left_natural H.χ.hom H.γ_naturality (T.γ_naturality s ij g)
  γ_restrict s _ θ _ _ ij τ := ImageCells.left_heq H.χ.hom H.γ (T.edge_obj_restrict s θ τ ij)
    (T.edge_obj_restrict s θ τ _) (T.edgeUnit_app_restrict s θ τ)
    (T.edgeComp_app_restrict s θ τ _ ij) (T.γ_restrict s θ ij τ)
  δ s _ _ ij τ := (T.imageString H s τ).δM ij
  δ_naturality s _ _ ij _ _ g :=
    ImageCells.right_natural H.χ.hom H.δ_naturality (T.δ_naturality s ij g)
  δ_restrict s _ θ _ _ ij τ := ImageCells.right_heq H.χ.hom H.δ (T.edge_obj_restrict s θ τ ij)
    (T.edge_obj_restrict s θ τ _) (T.edgeUnit_app_restrict s θ τ)
    (T.edgeComp_app_restrict s θ τ ij _) (T.δ_restrict s θ ij τ)
  hta1 := hta1_iff_forall.2 fun s _ _ _ _ _ ij jk kl lm τ =>
    (T.imageArrows H s τ).hta1 ij jk kl lm (T.imageArrows_pentagonatorOver H s τ)
  hta2 := hta2_iff_forall.2 fun s _ _ _ ij jk τ =>
    (T.imageArrows H s τ).hta2 ij jk (T.imageArrows_middleUnitOver H s τ)

end StatementNotions.Trifunctor
