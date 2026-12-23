/-
The cells of a monoidal homomorphism and the constraint cells that it carries along.
-/
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Axioms
import Canon.Lemmas.StatementNotions.SegalTricategory.TrifunctorStrings
import Canon.Lemmas.StatementNotions.Trifunctor.ImageCells

/-!
# The cells of a homomorphism over the constraint cells that it carries along

Constraint cells of composites that are natural in 1-morphisms `f` lie over their targets, with the
ends `f`. By this, the cells of a monoidal homomorphism lie over the constraint cells of composites
and their images.

* `StatementNotions.ImageCells.assoc_triangleComm`, `StatementNotions.ImageCells.left_triangleComm`,
  `StatementNotions.ImageCells.right_triangleComm`: natural constraint cells.
* `StatementNotions.ImageCells.ωFig_triangleComm`, `StatementNotions.ImageCells.γFig_triangleComm`,
  `StatementNotions.ImageCells.rightFig_triangleComm`: the cells of a monoidal homomorphism.
-/

universe w₁ v₁ u₁ w v u

noncomputable section

open CategoryTheory Bicategory TensorComparison SymBicatComp Supplements.CompositeCells
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.ImageCells

open HomomorphismStrings (over χTri χNat_triangleComm)
open HomomorphismStrings.ImageString (rightFig)

variable {B : Type u} [Bicategory.{w, v} B] {M : TensorAssociator B}

section Squares

variable {X Y Z X' Y' Z' : B} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}

/-- The triangle of a composite of identities. -/
abbrev idsTri (c : M.tensorObj X Y ⟶ Z) : c ≫ 𝟙 Z ≅ M.tensorHom (𝟙 X) (𝟙 Y) ≫ c :=
  SegalTricategory.compositeTri (Hom := fun _ _ : Unit => B) (comp := fun _ _ _ => M.tensor)
    (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) c

/-- A square of a composite lies over its target. -/
theorem square_triangleComm {c : M.tensorObj X Y ⟶ Z} {c' : M.tensorObj X' Y' ⟶ Z'}
    (n : M.tensorHom f g ≫ c' ≅ c ≫ h) :
    TriangleComm (compTri (M.tri c' (ρ_ f) (ρ_ g)) (idsTri c')) (compTri n.symm (ρ_ h)) n.hom := by
  rw [show compTri (M.tri c' (ρ_ f) (ρ_ g)) (idsTri c') = ρ_ (M.tensorHom f g ≫ c') from
    SegalTricategory.compTri_compositeTri (Hom := fun _ _ : Unit => B)
      (comp := fun _ _ _ => M.tensor) (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) c' f g]
  simp [TriangleComm, compTri]

end Squares

section Assoc

variable {X Y Z XY YZ XYZ X' Y' Z' XY' YZ' XYZ' : B} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
  {f₀₂ : XY ⟶ XY'} {f₁₃ : YZ ⟶ YZ'} {f₀₃ : XYZ ⟶ XYZ'} {c₀₁₂ : M.tensorObj X Y ⟶ XY}
  {c₀₂₃ : M.tensorObj XY Z ⟶ XYZ} {c₁₂₃ : M.tensorObj Y Z ⟶ YZ} {c₀₁₃ : M.tensorObj X YZ ⟶ XYZ}
  {c₀₁₂' : M.tensorObj X' Y' ⟶ XY'} {c₀₂₃' : M.tensorObj XY' Z' ⟶ XYZ'}
  {c₁₂₃' : M.tensorObj Y' Z' ⟶ YZ'} {c₀₁₃' : M.tensorObj X' YZ' ⟶ XYZ'}
  {n₀₁₂ : M.tensorHom f g ≫ c₀₁₂' ≅ c₀₁₂ ≫ f₀₂} {n₀₂₃ : M.tensorHom f₀₂ h ≫ c₀₂₃' ≅ c₀₂₃ ≫ f₀₃}
  {n₁₂₃ : M.tensorHom g h ≫ c₁₂₃' ≅ c₁₂₃ ≫ f₁₃} {n₀₁₃ : M.tensorHom f f₁₃ ≫ c₀₁₃' ≅ c₀₁₃ ≫ f₀₃}
  {e : M.assocApp X Y Z ≫ M.tensorHom (𝟙 X) c₁₂₃ ≫ c₀₁₃ ≅ M.tensorHom c₀₁₂ (𝟙 Z) ≫ c₀₂₃}
  {e' : M.assocApp X' Y' Z' ≫ M.tensorHom (𝟙 X') c₁₂₃' ≫ c₀₁₃' ≅
    M.tensorHom c₀₁₂' (𝟙 Z') ≫ c₀₂₃'}

/-- A natural cell of associativity lies over its target. -/
theorem assoc_triangleComm
    (he : aux2_IsoNat (pasteNat (M.assocNat f g h) (pasteNat (M.tensorNat (idNat f) n₁₂₃) n₀₁₃))
      (pasteNat (M.tensorNat n₀₁₂ (idNat h)) n₀₂₃) e.hom e'.hom) :
    TriangleComm
      (compTri (M.assocTri e' f g h) (compTri (M.tri c₀₁₃' (λ_ f) n₁₂₃.symm) n₀₁₃.symm))
      (compTri (M.tri c₀₂₃' n₀₁₂.symm (λ_ h)) n₀₂₃.symm) e.hom := by
  have h₀ : TriangleComm
      (compTri (M.assocTri e' (𝟙 _) (𝟙 _) (𝟙 _))
        (compTri (M.tri c₀₁₃' (λ_ (𝟙 _)) (idsTri c₁₂₃')) (idsTri c₀₁₃')))
      (compTri (M.tri c₀₂₃' (idsTri c₀₁₂') (λ_ (𝟙 _))) (idsTri c₀₂₃')) e'.hom :=
    SegalTricategory.assoc_triangleComm (Hom := fun _ _ : Unit => B)
      (comp := fun _ _ _ => M.tensor) (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) (d := ⟨⟩)
      (fun _ _ _ _ => M.associator) e'
  have h₀₁₂ := square_triangleComm n₀₁₂
  have h₀₂₃ := square_triangleComm n₀₂₃
  have h₁₂₃ := square_triangleComm n₁₂₃
  have h₀₁₃ := square_triangleComm n₀₁₃
  have h₁ := (congrArg (TriangleComm
      (compTri (M.tri c₀₂₃' (M.tri c₀₁₂' (ρ_ f) (ρ_ g)) (ρ_ h)) _) (compTri _ (ρ_ f₀₃))) he).mp
    (over _ (compTri (compTri (M.tri c₀₂₃' n₀₁₂.symm (λ_ h)) n₀₂₃.symm) _) _)
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (over _ _ _))

end Assoc

section Units

variable {V : TensorUnit M} {X X' I I' : B} {f : X ⟶ X'} {k : I ⟶ I'} {i : V.unit ⟶ I}
  {i' : V.unit ⟶ I'} {nᵢ : 𝟙 V.unit ≫ i' ≅ i ≫ k}

/-- A square of a unit lies over its target. -/
theorem unit_triangleComm (nᵢ : 𝟙 V.unit ≫ i' ≅ i ≫ k) : TriangleComm (compTri (λ_ i') (ρ_ i'))
    (compTri (nᵢ.symm ≪≫ λ_ i') (ρ_ k)) nᵢ.hom := by
  simp [TriangleComm, compTri]

/-- A natural cell of a left unit lies over its target. -/
theorem left_triangleComm {c : M.tensorObj I X ⟶ X} {c' : M.tensorObj I' X' ⟶ X'}
    {n : M.tensorHom k f ≫ c' ≅ c ≫ f} {e : M.tensorHom i (𝟙 X) ≫ c ≅ V.lApp X}
    {e' : M.tensorHom i' (𝟙 X') ≫ c' ≅ V.lApp X'}
    (he : aux2_IsoNat (pasteNat (M.tensorNat nᵢ (idNat f)) n) (V.lNat f) e.hom e'.hom) :
    TriangleComm (compTri (M.tri c' (nᵢ.symm ≪≫ λ_ i') (λ_ f)) n.symm) (V.lTri e' f) e.hom := by
  have h₀ : TriangleComm (compTri (M.tri c' (ρ_ i') (λ_ (𝟙 X'))) (idsTri c')) (V.lTri e' (𝟙 X'))
      e'.hom :=
    SegalTricategory.left_triangleComm (Hom := fun _ _ : Unit => B)
      (comp := fun _ _ _ => M.tensor) (id := fun _ => Pseudofunctor.constPt V.unit) (a := ⟨⟩)
      (b := ⟨⟩) (fun _ _ => constantLeft V.leftUnitor) e'
  have hᵢ := unit_triangleComm nᵢ
  have hₙ := square_triangleComm n
  have h₁ := (congrArg (TriangleComm (compTri (M.tri c' (λ_ i') (ρ_ f)) _)
    (compTri _ (ρ_ f))) he).mp (over _ _ _)
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (over _ _ _))

/-- A natural cell of a right unit lies over its target. -/
theorem right_triangleComm {c : M.tensorObj X I ⟶ X} {c' : M.tensorObj X' I' ⟶ X'}
    {n : M.tensorHom f k ≫ c' ≅ c ≫ f} {e : M.tensorHom (𝟙 X) i ≫ c ≅ V.rApp X}
    {e' : M.tensorHom (𝟙 X') i' ≫ c' ≅ V.rApp X'}
    (he : aux2_IsoNat (pasteNat (M.tensorNat (idNat f) nᵢ) n) (V.rNat f) e.hom e'.hom) :
    TriangleComm (compTri (M.tri c' (λ_ f) (nᵢ.symm ≪≫ λ_ i')) n.symm) (V.rTri e' f) e.hom := by
  have h₀ : TriangleComm (compTri (M.tri c' (λ_ (𝟙 X')) (ρ_ i')) (idsTri c')) (V.rTri e' (𝟙 X'))
      e'.hom :=
    SegalTricategory.right_triangleComm (Hom := fun _ _ : Unit => B)
      (comp := fun _ _ _ => M.tensor) (id := fun _ => Pseudofunctor.constPt V.unit) (a := ⟨⟩)
      (b := ⟨⟩) (fun _ _ => constantRight V.rightUnitor) e'
  have hᵢ := unit_triangleComm nᵢ
  have hₙ := square_triangleComm n
  have h₁ := (congrArg (TriangleComm (compTri (M.tri c' (ρ_ f) (λ_ i')) _)
    (compTri _ (ρ_ f))) he).mp (over _ _ _)
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (over _ _ _))

end Units

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {S : TensorAssociator A} {F : A ⥤ᵖ B}
  (χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F)

/-- The triangle of the image of a square of a composite. -/
theorem square_symm {X Y Z X' Y' Z' : A} {c : S.tensorObj X Y ⟶ Z} {c' : S.tensorObj X' Y' ⟶ Z'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'} (n : S.tensorHom f g ≫ c' ≅ c ≫ h) :
    (pasteNat (tensorComparisonNat χ f g) (F.mapSquare n)).symm =
      compTri (χTri χ (Iso.refl _) f g) (F.tri n.symm) := by
  ext
  change ((((α_ _ _ _).hom ≫ χApp χ X Y ◁ (((F.mapComp _ _).inv ≫ F.map₂ n.inv) ≫
      (F.mapComp _ _).hom)) ≫ (α_ _ _ _).inv) ≫ (χNat χ f g).inv ▷ F.map c') ≫ (α_ _ _ _).hom =
    (α_ _ _ _).hom ≫ χApp χ X Y ◁ ((F.mapComp c h).inv ≫ F.map₂ n.inv) ≫
      χApp χ X Y ◁ (F.mapComp _ _).hom ≫ (α_ _ _ _).inv ≫ (χNat χ f g).inv ▷ F.map c' ≫
        (α_ _ _ _).hom ≫ M.tensorHom (F.map f) (F.map g) ◁ 𝟙 _
  simp

section Assoc

variable {X Y Z XY YZ XYZ X' Y' Z' XY' YZ' XYZ' : A} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
  {f₀₂ : XY ⟶ XY'} {f₁₃ : YZ ⟶ YZ'} {f₀₃ : XYZ ⟶ XYZ'} {c₀₁₂ : S.tensorObj X Y ⟶ XY}
  {c₀₂₃ : S.tensorObj XY Z ⟶ XYZ} {c₁₂₃ : S.tensorObj Y Z ⟶ YZ} {c₀₁₃ : S.tensorObj X YZ ⟶ XYZ}
  {c₀₁₂' : S.tensorObj X' Y' ⟶ XY'} {c₀₂₃' : S.tensorObj XY' Z' ⟶ XYZ'}
  {c₁₂₃' : S.tensorObj Y' Z' ⟶ YZ'} {c₀₁₃' : S.tensorObj X' YZ' ⟶ XYZ'}
  {n₀₁₂ : S.tensorHom f g ≫ c₀₁₂' ≅ c₀₁₂ ≫ f₀₂} {n₀₂₃ : S.tensorHom f₀₂ h ≫ c₀₂₃' ≅ c₀₂₃ ≫ f₀₃}
  {n₁₂₃ : S.tensorHom g h ≫ c₁₂₃' ≅ c₁₂₃ ≫ f₁₃} {n₀₁₃ : S.tensorHom f f₁₃ ≫ c₀₁₃' ≅ c₀₁₃ ≫ f₀₃}
  {e : S.assocApp X Y Z ≫ S.tensorHom (𝟙 X) c₁₂₃ ≫ c₀₁₃ ≅ S.tensorHom c₀₁₂ (𝟙 Z) ≫ c₀₂₃}
  {e' : S.assocApp X' Y' Z' ≫ S.tensorHom (𝟙 X') c₁₂₃' ≫ c₀₁₃' ≅
    S.tensorHom c₀₁₂' (𝟙 Z') ≫ c₀₂₃'} {ω : ∀ X Y Z, AssocCell χ X Y Z}

/-- The associativity cells of a homomorphism lie over a natural cell and its image. -/
theorem ωFig_triangleComm (hω : AssocCellNatural χ ω)
    (he : aux2_IsoNat (pasteNat (S.assocNat f g h) (pasteNat (S.tensorNat (idNat f) n₁₂₃) n₀₁₃))
      (pasteNat (S.tensorNat n₀₁₂ (idNat h)) n₀₂₃) e.hom e'.hom) :
    TriangleComm
      (compTri (M.assocTri (assoc χ ω e') (F.map f) (F.map g) (F.map h))
        (compTri (M.tri _ (λ_ (F.map f)) (χTri χ (Iso.refl _) g h))
          (χTri χ (Iso.refl _) f (S.tensorHom g h ≫ c₁₂₃'))))
      (compTri (M.tri _ (χTri χ (Iso.refl _) f g) (λ_ (F.map h)))
        (compTri (χTri χ (Iso.refl _) (S.tensorHom f g ≫ c₀₁₂') h) (F.tri (S.assocTri e' f g h))))
      (ωFig χ ω X Y Z).hom := by
  have h₁ := assoc_triangleComm he
  have h₂ : TriangleComm
      (compTri (M.assocTri (assoc χ ω e') (F.map f) (F.map g) (F.map h))
        (compTri (M.tri (χApp χ X' YZ' ≫ F.map c₀₁₃') (λ_ (F.map f))
            (compTri (χTri χ (Iso.refl _) g h) (F.tri n₁₂₃.symm)))
          (compTri (χTri χ (Iso.refl _) f f₁₃) (F.tri n₀₁₃.symm))))
      (compTri (M.tri (χApp χ XY' Z' ≫ F.map c₀₂₃')
          (compTri (χTri χ (Iso.refl _) f g) (F.tri n₀₁₂.symm)) (λ_ (F.map h)))
        (compTri (χTri χ (Iso.refl _) f₀₂ h) (F.tri n₀₂₃.symm))) (assoc χ ω e).hom := by
    rw [← square_symm, ← square_symm, ← square_symm, ← square_symm]
    exact assoc_triangleComm (assoc_natural χ hω he)
  generalize assoc χ ω e' = E at *
  unfold assoc moveRight moveLeft idTensorComp natIdTensor compTensorId natTensorId at h₂
  have h₃ := TriangleComm.of_comp_left (n' := compTri (compTri
      (M.assocTri E (F.map f) (F.map g) (F.map h)) (compTri
        (M.tri _ (λ_ (F.map f)) (χTri χ (Iso.refl _) g h))
        (χTri χ (Iso.refl _) f (S.tensorHom g h ≫ c₁₂₃'))))
    (compTri (F.tri (S.tri c₀₁₃' (λ_ f) n₁₂₃.symm)) (F.tri n₀₁₃.symm))) h₂ (over _ _ _)
  exact TriangleComm.of_comp (TriangleComm.of_whiskerRight (TriangleComm.of_comp (n' := compTri
      (compTri (compTri (M.tri _ (χTri χ (Iso.refl _) f g) (λ_ (F.map h)))
        (χTri χ (Iso.refl _) (S.tensorHom f g ≫ c₀₁₂') h)) (F.tri (S.assocTri e' f g h))) _)
    h₃ (over _ _ _))) (TriangleComm.associator_inv _ _ _)

end Assoc

section Units

variable {U : TensorUnit S} {V : TensorUnit M} {ι : V.unit ⟶ F.obj U.unit} {X X' I I' : A}
  {f : X ⟶ X'} {k : I ⟶ I'} {i : U.unit ⟶ I} {i' : U.unit ⟶ I'} {nᵢ : 𝟙 U.unit ≫ i' ≅ i ≫ k}

/-- The triangle of the image of a square of a unit. -/
theorem unit_symm (ι : V.unit ⟶ F.obj U.unit) (nᵢ : 𝟙 U.unit ≫ i' ≅ i ≫ k) :
    (pasteNat (unitNat ι) (F.mapSquare nᵢ)).symm ≪≫ λ_ (ι ≫ F.map i') =
      compTri (Iso.refl _) (F.tri (nᵢ.symm ≪≫ λ_ i')) := by
  ext
  simp only [pasteNat, compTri, Pseudofunctor.mapSquare, Pseudofunctor.tri, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, F.map₂_left_unitor]
  simp

/-- The left unit cells of a homomorphism lie over a natural cell and its image. -/
theorem γFig_triangleComm {c : S.tensorObj I X ⟶ X} {c' : S.tensorObj I' X' ⟶ X'}
    {n : S.tensorHom k f ≫ c' ≅ c ≫ f} {γ : ∀ X, LeftUnitCell χ ι X}
    (hγ : LeftUnitCellNatural χ ι γ) {e : S.tensorHom i (𝟙 X) ≫ c ≅ U.lApp X}
    {e' : S.tensorHom i' (𝟙 X') ≫ c' ≅ U.lApp X'}
    (he : aux2_IsoNat (pasteNat (S.tensorNat nᵢ (idNat f)) n) (U.lNat f) e.hom e'.hom) :
    TriangleComm (compTri (M.tri _ (Iso.refl (ι ≫ F.map i')) (λ_ (F.map f)))
        (compTri (χTri χ (Iso.refl _) i' f) (F.tri (U.lTri e' f))))
      (V.lTri (left χ γ e') (F.map f)) (γFig χ ι γ X).hom := by
  have h₁ := left_triangleComm he
  have h₂ : TriangleComm (compTri (M.tri (χApp χ I' X' ≫ F.map c')
        (compTri (Iso.refl (ι ≫ F.map i')) (F.tri (nᵢ.symm ≪≫ λ_ i'))) (λ_ (F.map f)))
        (compTri (χTri χ (Iso.refl _) k f) (F.tri n.symm)))
      (V.lTri (left χ γ e') (F.map f)) (left χ γ e).hom := by
    rw [← square_symm, ← unit_symm]
    exact left_triangleComm (left_natural χ hγ he)
  generalize left χ γ e' = E at *
  unfold left moveLeft compTensorId natTensorId at h₂
  exact TriangleComm.of_comp_left h₂ (over _ _ _)

/-- The right unit cells of a homomorphism lie over a natural cell and its image. -/
theorem rightFig_triangleComm {c : S.tensorObj X I ⟶ X} {c' : S.tensorObj X' I' ⟶ X'}
    {n : S.tensorHom f k ≫ c' ≅ c ≫ f} {δ : ∀ X, RightUnitCell χ ι X}
    (hδ : RightUnitCellNatural χ ι δ) {e : S.tensorHom (𝟙 X) i ≫ c ≅ U.rApp X}
    {e' : S.tensorHom (𝟙 X') i' ≫ c' ≅ U.rApp X'}
    (he : aux2_IsoNat (pasteNat (S.tensorNat (idNat f) nᵢ) n) (U.rNat f) e.hom e'.hom) :
    TriangleComm (compTri (M.tri _ (λ_ (F.map f)) (Iso.refl (ι ≫ F.map i')))
        (compTri (χTri χ (Iso.refl _) f i') (F.tri (U.rTri e' f))))
      (V.rTri (right χ δ e') (F.map f)) (rightFig δ X).hom := by
  have h₁ := right_triangleComm he
  have h₂ : TriangleComm (compTri (M.tri (χApp χ X' I' ≫ F.map c') (λ_ (F.map f))
        (compTri (Iso.refl (ι ≫ F.map i')) (F.tri (nᵢ.symm ≪≫ λ_ i'))))
        (compTri (χTri χ (Iso.refl _) f k) (F.tri n.symm)))
      (V.rTri (right χ δ e') (F.map f)) (right χ δ e).hom := by
    rw [← square_symm, ← unit_symm]
    exact right_triangleComm (right_natural χ hδ he)
  generalize right χ δ e' = E at *
  unfold right moveRight idTensorComp natIdTensor at h₂
  exact TriangleComm.of_comp_left h₂ (over _ _ _)

end Units

end StatementNotions.ImageCells
