/-
Half-braidings pulled back along a monoidal homomorphism: the transformation.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverFamily
import Canon.Lemmas.Bicategory.LiftComparison

/-!
# The braiding over a braiding

Let `H` be homomorphism data that are an equivalence on every category of 1-cells, `h` a
half-braiding of `P` and `e : P ⟶ H X` an equivalence.  The braidings of `h` at the objects `H x`
have 1-cells over them, pseudonatural in `x` (`pullBraid`), and they lie under squares at all
1-cells `z ⟶ H x` (`pullSquare`) under which the naturality cells correspond.

This is the library's module `CentreTransfer.PullBraiding` in the namespace
`FarTopology.Fusion.Transfer`,
kept here as that one cannot be imported together with the reduction of fusion 2-categories.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FarTopology.Fusion.Transfer

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A cell over a cell between composites gives commuting pastings of squares. -/
theorem legsComm_sqVPaste_of_overCell {F : B ⥤ᵖ D} {z w x w' : D} {X Y Z Y' : B}
    {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z} {d : w' ⟶ F.obj Y'}
    {u : z ⟶ w} {v : w ⟶ x} {u' : z ⟶ w'} {v' : w' ⟶ x} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'}
    {g' : Y' ⟶ Z} {n : u ≫ e' ≅ e ≫ F.map f} {m : v ≫ e'' ≅ e' ≫ F.map g}
    {n' : u' ≫ d ≅ e ≫ F.map f'} {m' : v' ≫ e'' ≅ d ≫ F.map g'} {t : u ≫ v ⟶ u' ≫ v'}
    {s : f ≫ g ⟶ f' ≫ g'} (h : F.OverCell (F.compOver n m) (F.compOver n' m') t s) :
    LegsComm (Bicategory.sqVPaste n m) (Bicategory.sqVPaste n' m') t
      ((F.mapComp f g).inv ≫ F.map₂ s ≫ (F.mapComp f' g').hom) := by
  have h₁ := (Pseudofunctor.OverCell.compOver_legsComm n m).comp (LegsComm.comp h
    (LegsComm.inv (Iso.refl _) (F.mapComp f' g').symm
      (Pseudofunctor.OverCell.compOver_legsComm n' m')))
  refine LegsComm.of_eq h₁ ?_ ?_ <;> simp

/-- Naturality at a 1-cell with a 2-cell to an identity. -/
theorem core_natId {F G : B ⥤ᵖ D} (θ : F ⟶ G) {a : B} {f : a ⟶ a} (η : f ⟶ 𝟙 a) :
    (θ.naturality f).hom ≫ θ.app a ◁ (G.map₂ η ≫ (G.mapId a).hom) =
      (F.map₂ η ≫ (F.mapId a).hom) ▷ θ.app a ≫ (λ_ (θ.app a)).hom ≫ (ρ_ (θ.app a)).inv := by
  rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc, ← θ.naturality_id,
    ← reassoc_of% (θ.naturality_naturality η)]

/-- Naturality at a 1-cell with a 2-cell to a composite. -/
theorem core_natComp {F G : B ⥤ᵖ D} (θ : F ⟶ G) {a b c : B} {f : a ⟶ c} {g : a ⟶ b} {g' : b ⟶ c}
    (η : f ⟶ g ≫ g') :
    (θ.naturality f).hom ≫ θ.app a ◁ (G.map₂ η ≫ (G.mapComp g g').hom) =
      (F.map₂ η ≫ (F.mapComp g g').hom) ▷ θ.app c ≫ (α_ _ _ _).hom ≫
        F.map g ◁ (θ.naturality g').hom ≫ (α_ _ _ _).inv ≫ (θ.naturality g).hom ▷ G.map g' ≫
        (α_ _ _ _).hom := by
  rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc, ← θ.naturality_comp,
    ← reassoc_of% (θ.naturality_naturality η)]

end FarTopology.Fusion.Transfer

namespace FarTopology.Fusion.Transfer

open HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {MB' : MonoidalBicategory M'} {U : TensorUnit S}
  {H : MonoidalHomomorphismData U MB'.tensorUnit}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  {P : M'} {X : M} {e : P ⟶ H.obj X}

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The end of `e` and an identity is an equivalence. -/
theorem isEquivalence_endRight (he : Bicategory.IsEquivalence e) (x : M) :
    Bicategory.IsEquivalence (H.tensorEnd e (𝟙 (H.obj x))) :=
  isEquivalence_tensorEnd he ⟨𝟙 _, ⟨(λ_ (𝟙 _)).symm⟩, ⟨λ_ (𝟙 _)⟩⟩

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The end of an identity and `e` is an equivalence. -/
theorem isEquivalence_endLeft (he : Bicategory.IsEquivalence e) (x : M) :
    Bicategory.IsEquivalence (H.tensorEnd (𝟙 (H.obj x)) e) :=
  isEquivalence_tensorEnd ⟨𝟙 _, ⟨(λ_ (𝟙 _)).symm⟩, ⟨λ_ (𝟙 _)⟩⟩ he

variable (he : Bicategory.IsEquivalence e) (h : TwoHalfBraiding MB' P)

/-- The 1-cell over the braiding at an image. -/
def pullApp : BraidFamily S X := fun x =>
  (H.toPseudofunctor.exists_over (isEquivalence_endRight he x) (h.app (H.obj x))
    (H.tensorEnd (𝟙 (H.obj x)) e)).choose

/-- The square of the 1-cell over the braiding at an image. -/
def pullBase (x : M) :
    h.app (H.obj x) ≫ H.tensorEnd (𝟙 (H.obj x)) e ≅
      H.tensorEnd e (𝟙 (H.obj x)) ≫ H.map (pullApp he h x) :=
  (H.toPseudofunctor.exists_over (isEquivalence_endRight he x) (h.app (H.obj x))
    (H.tensorEnd (𝟙 (H.obj x)) e)).choose_spec.some

/-- The squares of the braidings over a half-braiding. -/
def pullSquare : BraidSquares H e (pullApp he h) h.app := fun _ x i =>
  conjSquare (pasteNat (h.squares i).symm (pullBase he h x)) (endMerge (λ_ e) (ρ_ i))
    (endMerge (ρ_ i) (λ_ e))

/-- The naturality cell over that of the half-braiding. -/
def pullNat : FamilySquares S (pullApp he h) := fun {x x'} g =>
  H.toPseudofunctor.reflect₂Iso (isEquivalence_endRight he x)
    (H.toPseudofunctor.compOver
      (H.tensorSquare (H.toPseudofunctor.idOver e) (idNat (H.map g))) (pullBase he h x'))
    (H.toPseudofunctor.compOver (pullBase he h x)
      (H.tensorSquare (idNat (H.map g)) (H.toPseudofunctor.idOver e)))
    (h.squares (H.map g))

/-- The naturality cell lies over that of the half-braiding. -/
theorem overCell_pullNat {x x' : M} (g : x ⟶ x') :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e) (idNat (H.map g))) (pullBase he h x'))
      (H.toPseudofunctor.compOver (pullBase he h x)
        (H.tensorSquare (idNat (H.map g)) (H.toPseudofunctor.idOver e)))
      (h.squares (H.map g)).hom (pullNat he h g).hom :=
  H.toPseudofunctor.overCell_reflect₂ (isEquivalence_endRight he x) _ _ _

/-- The naturality cells correspond under the squares at all 1-cells. -/
theorem squaresNatural_pull :
    SquaresNatural (pullSquare he h) (pullNat he h) h.squares := by
  intro z z' x x' i i' _ u g n
  have hc : SquareComm (pasteNat (idNat (𝟙 P)) (rhoFace (λ_ e)))
      (pasteNat (rhoFace (λ_ e)) ((SymBicatGeneral.idMTD H).naturality (𝟙 X)).symm)
      (H.toPseudofunctor.idOver e).hom (H.toPseudofunctor.idOver e).hom :=
    core_idCube_left e (H.mapId X) _
      (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])
  have h₁ := (SymBicatGeneral.idMTD H).tensorSquareCube hc (overSquare_cube n)
  have h₂ := (SymBicatGeneral.idMTD H).tensorSquareCube (overSquare_cube n) hc
  rw [endFace_rhoFace, endFace_rhoFace] at h₁ h₂
  refine Pseudofunctor.OverCell.of_legsComm ?_ rfl
  refine LegsComm.of_cubes (λ_ (𝟙 _))
    (SquareComm.stack h₁ (core_conjCube (h.squares i') (pullBase he h x') _ _
      ((SymBicatGeneral.idMTD H).naturality (pullApp he h x')).symm
      (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])))
    (SquareComm.stack (core_conjCube (h.squares i) (pullBase he h x) _ _
      ((SymBicatGeneral.idMTD H).naturality (pullApp he h x)).symm
      (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])) h₂)
    (s' := (h.squares (H.map g)).hom)
    (t' := (H.mapComp _ _).inv ≫ H.map₂ (pullNat he h g).hom ≫ (H.mapComp _ _).hom) ?_ ?_ ?_
  · have hA := h.braid.naturality_squareComm n.symm
    rw [core_sectR_mapSquare, core_sectL_mapSquare] at hA
    exact hA
  · exact (SquareComm.inv _ _ ((SymBicatGeneral.idMTD H).naturality_symm_mapComp _ _)).comp <|
      ((SymBicatGeneral.idMTD H).naturality_symm_map₂ _).comp
        ((SymBicatGeneral.idMTD H).naturality_symm_mapComp _ _)
  · exact legsComm_sqVPaste_of_overCell (overCell_pullNat he h g)

/-- The braidings over a half-braiding, pseudonatural in the object. -/
def pullBraid : tensorLeftBy S X ⟶ tensorRightBy S X where
  app := pullApp he h
  naturality g := pullNat he h g
  naturality_naturality {x x' f g} η :=
    Pseudofunctor.OverCell.unique (isEquivalence_endRight he x)
      (((overCell_leftMap₂ (H.toPseudofunctor.overCell_map₂ η) e).whiskerRight _).comp
        (overCell_pullNat he h g))
      ((overCell_pullNat he h f).comp
        ((overCell_rightMap₂ (H.toPseudofunctor.overCell_map₂ η) e).whiskerLeft _))
      (h.braid.naturality_naturality (H.map₂ η))
  naturality_id x := by
    have hs := Pseudofunctor.OverCell.unique (isEquivalence_endRight he x)
      ((overCell_pullNat he h (𝟙 x)).comp
        (((overCell_tensor (H.toPseudofunctor.overCell_mapId x)
          (Pseudofunctor.OverCell.refl _)).comp ((overCell_tensor (Pseudofunctor.OverCell.refl _)
            (Pseudofunctor.OverCell.refl _)).comp overCell_tensorIdIso)).whiskerLeft _))
      ((((overCell_tensor (Pseudofunctor.OverCell.refl _)
          (H.toPseudofunctor.overCell_mapId x)).comp ((overCell_tensor
            (Pseudofunctor.OverCell.refl _) (Pseudofunctor.OverCell.refl _)).comp
              overCell_tensorIdIso)).whiskerRight _).comp <|
        (Pseudofunctor.OverCell.leftUnitor_hom _).comp (Pseudofunctor.OverCell.rightUnitor_inv _))
      (core_natId h.braid (H.mapId x).hom)
    have e₁ : S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 X)) = 𝟙 (S.tensorHom (𝟙 x) (𝟙 X)) :=
      S.tensor.map₂_id _
    have e₂ : S.tensor.map₂ (𝟙 (𝟙 X) ×ₘ 𝟙 (𝟙 x)) = 𝟙 (S.tensorHom (𝟙 X) (𝟙 x)) :=
      S.tensor.map₂_id _
    rw [e₁, e₂] at hs
    simp only [Category.id_comp] at hs
    have e₃ : ((tensorRightBy S X).mapId x).hom = (S.tensorIdIso x X).hom :=
      (congrArg (· ≫ (S.tensorIdIso x X).hom) e₁).trans (Category.id_comp _)
    have e₄ : ((tensorLeftBy S X).mapId x).hom = (S.tensorIdIso X x).hom :=
      (congrArg (· ≫ (S.tensorIdIso X x).hom) e₂).trans (Category.id_comp _)
    rw [e₃, e₄]
    exact hs
  naturality_comp {x x' x''} f g := by
    have hs := Pseudofunctor.OverCell.unique (isEquivalence_endRight he x)
      ((overCell_pullNat he h (f ≫ g)).comp
        (((overCell_rightMap₂ (H.toPseudofunctor.overCell_mapComp f g) e).comp
          (overCell_rightComp _ _ e)).whiskerLeft _))
      ((((overCell_leftMap₂ (H.toPseudofunctor.overCell_mapComp f g) e).comp
          (overCell_leftComp _ _ e)).whiskerRight _).comp <|
        (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
        ((overCell_pullNat he h g).whiskerLeft _).comp <|
        (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
        ((overCell_pullNat he h f).whiskerRight _).comp
          (Pseudofunctor.OverCell.associator_hom _ _ _))
      (core_natComp h.braid (H.mapComp f g).hom)
    have e₁ : rightMap₂ (S := S) (𝟙 (f ≫ g)) X = 𝟙 _ := (tensorRightBy S X).map₂_id _
    have e₂ : leftMap₂ (S := S) X (𝟙 (f ≫ g)) = 𝟙 _ := (tensorLeftBy S X).map₂_id _
    rw [e₁, e₂, Category.id_comp, Category.id_comp] at hs
    exact hs

/-- The braidings of a half-braiding are equivalences. -/
theorem isEquivalence_braiding {C : MonoidalBicategory M'} (k : TwoHalfBraiding C P) (x : M') :
    Bicategory.IsEquivalence (k.app x) := by
  obtain ⟨E, hE⟩ := k.isEquivalence x
  change Bicategory.IsEquivalence (k.braid.app x)
  rw [← hE]
  exact ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩

/-- The braidings over a half-braiding are equivalences. -/
theorem isEquivalence_pullApp (x : M) : Bicategory.IsEquivalence (pullApp (H := H) he h x) :=
  H.toPseudofunctor.isEquivalence_of_over (isEquivalence_endRight he x)
    (isEquivalence_endLeft he x) (isEquivalence_braiding h _) (pullBase he h x)

end FarTopology.Fusion.Transfer

end
