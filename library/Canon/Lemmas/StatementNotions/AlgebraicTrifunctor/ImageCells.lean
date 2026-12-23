/-
The constraint cells of composites, carried along a trifunctor.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Comparison
import Canon.Lemmas.StatementNotions.SegalNerve.MiddleUnits

/-!
# The constraint cells of composites, carried along a trifunctor

A trifunctor `F` sends a 2-morphism `f ⊗ g ⟶ h` to the 2-morphism `F f ⊗ F g ⟶ F (f ⊗ g) ⟶ F h`. The
cells that compare such 2-morphisms with the associator and with the unitors have images under `F`:
the cells over which those of `F` lie.

* `StatementNotions.AlgebraicTrifunctor.exists_assocCell`,
  `StatementNotions.AlgebraicTrifunctor.exists_leftCell`,
  `StatementNotions.AlgebraicTrifunctor.exists_rightCell`: the images of the cells.
-/

universe w v u x w' v' u' x'

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

namespace SegalTricategory

variable {𝒯 : AlgebraicTricategory.{w, v, u, x}} {v₀ v₁ : 𝒯.Obj} {f : 𝒯.Hom v₀ v₁}
  {e : 𝒯.Hom v₀ v₀} {ι : idObj 𝒯.id v₀ ⟶ e} {χ : compObj 𝒯.comp e f ⟶ f}

/-- Every triangle of the left unitor at an equivalence comes from a cell `γ`. -/
theorem exists_leftTri {A : 𝒯.Hom v₀ v₁} {x : A ⟶ f} (hx : Bicategory.IsEquivalence x)
    (N : lApp 𝒯.leftUnitor A ≫ x ≅ compHom 𝒯.comp ι x ≫ χ) :
    ∃ γ : Trifunctor.LeftCell ι χ, leftTri 𝒯.leftUnitor γ x = N := by
  obtain ⟨γ, hγ⟩ := exists_appTri (𝒯.leftUnitor v₀ v₁).hom (o := f) (z := f) hx
    (p := compHom 𝒯.comp ι (𝟙 f) ≫ χ) (q := 𝟙 f)
    (conjTri N (tensorTri χ (unitTri ι) (ρ_ x)).symm (ρ_ x).symm)
  have h : ρ_ (lApp 𝒯.leftUnitor f) ≪≫ ((ρ_ _).symm ≪≫ γ).symm.symm = γ := by
    ext
    exact (ρ_ _).hom_inv_id_assoc _
  exact ⟨((ρ_ _).symm ≪≫ γ).symm, (congrArg (fun d => conjTri ((𝒯.leftUnitor v₀ v₁).hom.appTri
    (o := f) (z := f) d x) _ _) h).trans ((congrArg (fun n => conjTri n _ _) hγ).trans
      (conjTri_symm _ _ _))⟩

end SegalTricategory

namespace AlgebraicTrifunctor

open SegalTricategory

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)} (χ : CompComparison F)
  (ι : UnitComparison F) {a b c d : S.Obj}

/-- The image of a comparison of composites. -/
abbrev imageComp {f : S.Hom a b} {g : S.Hom b c} {h : S.Hom a c} (m : compObj S.comp f g ⟶ h) :
    compObj T.comp ((F a b).obj f) ((F b c).obj g) ⟶ (F a c).obj h :=
  χApp χ f g ≫ (F a c).map m

/-- The image of a comparison of composites lies over itself. -/
def imageCompTri {f : S.Hom a b} {g : S.Hom b c} {h : S.Hom a c} (m : compObj S.comp f g ⟶ h) :
    χApp χ f g ≫ (F a c).map m ≫ 𝟙 _ ≅ compHom T.comp (𝟙 _) (𝟙 _) ≫ imageComp χ m :=
  (α_ _ _ _).symm ≪≫ compositeTri (imageComp χ m)

/-- The image of a comparison of identities. -/
abbrev imageUnit {e : S.Hom a a} (m : idObj S.id a ⟶ e) : idObj T.id (obj a) ⟶ (F a a).obj e :=
  ιApp ι a ≫ (F a a).map m

/-- The image of a comparison of identities lies over itself. -/
def imageUnitTri {e : S.Hom a a} (m : idObj S.id a ⟶ e) :
    ιApp ι a ≫ (F a a).map m ≫ 𝟙 _ ≅ imageUnit ι m :=
  (α_ _ _ _).symm ≪≫ ρ_ _

/-- The end of the image of an identity is an equivalence. -/
theorem isEquivalence_map_id (f : S.Hom a b) :
    Bicategory.IsEquivalence ((F a b).map (𝟙 f) ≫ 𝟙 ((F a b).obj f)) :=
  (SymBicatGeneral.isEquivalence_pseudofunctor_map (F a b) (.id f)).comp (.id _)

section Assoc

variable {f₀₁ : S.Hom a b} {f₁₂ : S.Hom b c} {f₂₃ : S.Hom c d} {f₀₂ : S.Hom a c} {f₁₃ : S.Hom b d}
  {f₀₃ : S.Hom a d} {m₀₁₂ : compObj S.comp f₀₁ f₁₂ ⟶ f₀₂} {m₀₂₃ : compObj S.comp f₀₂ f₂₃ ⟶ f₀₃}
  {m₁₂₃ : compObj S.comp f₁₂ f₂₃ ⟶ f₁₃} {m₀₁₃ : compObj S.comp f₀₁ f₁₃ ⟶ f₀₃}

/-- The image of a comparison with the associator. -/
theorem exists_assocCell (ω : AssocCell χ f₀₁ f₁₂ f₂₃)
    (ω₀ : Trifunctor.AssocCell m₀₁₂ m₀₂₃ m₁₂₃ m₀₁₃) :
    ∃ ω' : Trifunctor.AssocCell (imageComp χ m₀₁₂) (imageComp χ m₀₂₃) (imageComp χ m₁₂₃)
        (imageComp χ m₀₁₃),
      TriangleComm
        (compTri (tensorTri (imageComp χ m₀₂₃) (χTri χ (imageCompTri χ m₀₁₂) (𝟙 _) (𝟙 _))
            (λ_ ((F c d).map (𝟙 f₂₃) ≫ 𝟙 _)))
          (compTri (χTri χ (imageCompTri χ m₀₂₃) (compHom S.comp (𝟙 _) (𝟙 _) ≫ m₀₁₂) (𝟙 _))
            ((F a d).mapTri (assocTri S.associator ω₀ (𝟙 _) (𝟙 _) (𝟙 _)) (𝟙 _))))
        (compTri (assocTri T.associator ω' ((F a b).map (𝟙 f₀₁) ≫ 𝟙 _) ((F b c).map (𝟙 f₁₂) ≫ 𝟙 _)
            ((F c d).map (𝟙 f₂₃) ≫ 𝟙 _))
          (compTri (tensorTri (imageComp χ m₀₁₃) (λ_ ((F a b).map (𝟙 f₀₁) ≫ 𝟙 _))
              (χTri χ (imageCompTri χ m₁₂₃) (𝟙 _) (𝟙 _)))
            (χTri χ (imageCompTri χ m₀₁₃) (𝟙 _) (compHom S.comp (𝟙 _) (𝟙 _) ≫ m₁₂₃)))) ω.hom := by
  obtain ⟨N, hN⟩ := exists_compTri ω
    (compTri (tensorTri (imageComp χ m₀₂₃) (χTri χ (imageCompTri χ m₀₁₂) (𝟙 _) (𝟙 _))
        (λ_ ((F c d).map (𝟙 f₂₃) ≫ 𝟙 _)))
      (compTri (χTri χ (imageCompTri χ m₀₂₃) (compHom S.comp (𝟙 _) (𝟙 _) ≫ m₀₁₂) (𝟙 _))
        ((F a d).mapTri (assocTri S.associator ω₀ (𝟙 _) (𝟙 _) (𝟙 _)) (𝟙 _))))
    (compTri (tensorTri (imageComp χ m₀₁₃) (λ_ ((F a b).map (𝟙 f₀₁) ≫ 𝟙 _))
        (χTri χ (imageCompTri χ m₁₂₃) (𝟙 _) (𝟙 _)))
      (χTri χ (imageCompTri χ m₀₁₃) (𝟙 _) (compHom S.comp (𝟙 _) (𝟙 _) ≫ m₁₂₃)))
  obtain ⟨ω', rfl⟩ := exists_assocTri (isEquivalence_map_id f₀₁) (isEquivalence_map_id f₁₂)
    (isEquivalence_map_id f₂₃) N
  exact ⟨ω', hN⟩

end Assoc

section Units

variable {f : S.Hom a b}

/-- The image of a comparison with the left unitor. -/
theorem exists_leftCell {e : S.Hom a a} {i : idObj S.id a ⟶ e} {m : compObj S.comp e f ⟶ f}
    (γ : LeftCell χ ι f) (γ₀ : Trifunctor.LeftCell i m) :
    ∃ γ' : Trifunctor.LeftCell (imageUnit ι i) (imageComp χ m),
      TriangleComm (leftTri T.leftUnitor γ' ((F a b).map (𝟙 f) ≫ 𝟙 _))
        (compTri (tensorTri (imageComp χ m) (imageUnitTri ι i) (λ_ ((F a b).map (𝟙 f) ≫ 𝟙 _)))
          (compTri (χTri χ (imageCompTri χ m) i (𝟙 _))
            ((F a b).mapTri (leftTri S.leftUnitor γ₀ (𝟙 _)) (𝟙 _)))) γ.hom := by
  obtain ⟨N, hN⟩ := exists_triangleComm
    (compTri (tensorTri (imageComp χ m) (imageUnitTri ι i) (λ_ ((F a b).map (𝟙 f) ≫ 𝟙 _)))
      (compTri (χTri χ (imageCompTri χ m) i (𝟙 _))
        ((F a b).mapTri (leftTri S.leftUnitor γ₀ (𝟙 _)) (𝟙 _)))) γ.symm
  obtain ⟨γ', rfl⟩ := exists_leftTri (isEquivalence_map_id f) N
  exact ⟨γ', hN.inv⟩

/-- The image of a comparison with the right unitor. -/
theorem exists_rightCell {e : S.Hom b b} {i : idObj S.id b ⟶ e} {m : compObj S.comp f e ⟶ f}
    (δ : RightCell χ ι f) (δ₀ : Trifunctor.RightCell i m) :
    ∃ δ' : Trifunctor.RightCell (imageUnit ι i) (imageComp χ m),
      TriangleComm
        (compTri (tensorTri (imageComp χ m) (λ_ ((F a b).map (𝟙 f) ≫ 𝟙 _)) (imageUnitTri ι i))
          (compTri (χTri χ (imageCompTri χ m) (𝟙 _) i)
            ((F a b).mapTri (rightTri S.rightUnitor δ₀ (𝟙 _)) (𝟙 _))))
        (rightTri T.rightUnitor δ' ((F a b).map (𝟙 f) ≫ 𝟙 _)) δ.hom := by
  obtain ⟨N, hN⟩ := exists_triangleComm
    (compTri (tensorTri (imageComp χ m) (λ_ ((F a b).map (𝟙 f) ≫ 𝟙 _)) (imageUnitTri ι i))
      (compTri (χTri χ (imageCompTri χ m) (𝟙 _) i)
        ((F a b).mapTri (rightTri S.rightUnitor δ₀ (𝟙 _)) (𝟙 _)))) δ
  obtain ⟨δ', rfl⟩ := exists_rightTri (isEquivalence_map_id f) N
  exact ⟨δ', hN⟩

end Units

end AlgebraicTrifunctor

end StatementNotions
