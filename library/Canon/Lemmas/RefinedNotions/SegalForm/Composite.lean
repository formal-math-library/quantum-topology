/-
The trifunctor of a monoidal homomorphism on a Segal form of its source.
-/
import Canon.Lemmas.RefinedNotions.SegalForm.Restriction
import Canon.Lemmas.StatementNotions.Trifunctor.MonoidAction

/-!
# Monoidal homomorphisms are trifunctors on Segal forms

A monoidal homomorphism `K` from `C` to `C'` can be composed with every trifunctor `E` from a Segal
diagram to `C`.  The values, comparisons and cells of the composite are those of `E` and `K`, pasted
together.

* `RefinedNotions.SegalForm.isoNat_imageAssoc`, `isoNat_imageLeftUnit`, `isoNat_imageRightUnit`: the
  cells are natural in the arrows.
* `RefinedNotions.SegalForm.restrictTrifunctor`: the trifunctor.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w v u u₀ uO

open CategoryTheory Bicategory Opposite CobordismLurie StatementNotions
open MonoidalHomomorphismData SymBicatGeneral SymBicatComp
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {C : MonoidalBicategory M} {C' : MonoidalBicategory M'}
  (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit)

section Cells

variable {x₁ x₂ x₃ x₁₂ x₂₃ x₁₂₃ : M} {m : C.tensorObj x₁ x₂ ⟶ x₁₂} {n : C.tensorObj x₂ x₃ ⟶ x₂₃}
  {l : C.tensorObj x₁₂ x₃ ⟶ x₁₂₃} {r : C.tensorObj x₁ x₂₃ ⟶ x₁₂₃}
  {y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ : M} {m' : C.tensorObj y₁ y₂ ⟶ y₁₂} {n' : C.tensorObj y₂ y₃ ⟶ y₂₃}
  {l' : C.tensorObj y₁₂ y₃ ⟶ y₁₂₃} {r' : C.tensorObj y₁ y₂₃ ⟶ y₁₂₃}

/-! ### Naturality -/

section Naturality

variable {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂} {f₃ : x₃ ⟶ y₃} {f₁₂ : x₁₂ ⟶ y₁₂} {f₂₃ : x₂₃ ⟶ y₂₃}
  {f₁₂₃ : x₁₂₃ ⟶ y₁₂₃}

/-- The square of `mul K m`: that of `χ`, pasted with the image of that of `m`. -/
abbrev imageNat (σ : C.tensorHom f₁ f₂ ≫ m' ≅ m ≫ f₁₂) :
    C'.tensorHom (K.map f₁) (K.map f₂) ≫ mul K m' ≅ mul K m ≫ K.map f₁₂ :=
  pasteNat (tensorComparisonNat K.χ.hom f₁ f₂) (K.mapSquare σ)

theorem mulLeft_eq {X : M} {Y : M'} (g : Y ⟶ K.obj X) (f : X ⟶ x₁₂) :
    mulLeft K l g f = whiskerRightIso (C'.tensorCompRight g (K.map f) (K.obj x₃)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (TensorComparison.χNatRight K.χ.hom f x₃) (K.map l) ≪≫ α_ _ _ _) := by
  ext
  simp [mulLeft, bicategoricalIsoComp]

/-- The cell that moves the image of a 1-cell past `χ` is natural. -/
theorem isoNat_mulLeft {X X' : M} {Y Y' : M'} {g : Y ⟶ K.obj X} {g' : Y' ⟶ K.obj X'}
    {f : X ⟶ x₁₂} {f' : X' ⟶ y₁₂} {u : Y ⟶ Y'} {v : X ⟶ X'} (σ : u ≫ g' ≅ g ≫ K.map v)
    (τ : v ≫ f' ≅ f ≫ f₁₂) (ρ : C.tensorHom f₁₂ f₃ ≫ l' ≅ l ≫ f₁₂₃) :
    aux2_IsoNat
      (pasteNat (C'.tensorNat (pasteNat σ (K.mapSquare τ)) (idNat (K.map f₃))) (imageNat K ρ))
      (pasteNat (C'.tensorNat σ (idNat (K.map f₃))) (pasteNat (tensorComparisonNat K.χ.hom v f₃)
        (pasteNat (K.mapSquare (C.tensorNat τ (idNat f₃))) (K.mapSquare ρ))))
      (mulLeft K l g f).hom (mulLeft K l' g' f').hom := by
  rw [mulLeft_eq, mulLeft_eq]
  refine aux2_comp (aux2_whiskerRight _ (aux2_comp (aux2_tensorHom C'.toTensorAssociator
    (aux2_id _) (aux2_unitor _)) (aux2_tensorator C'.toTensorAssociator _ _ _ _))) ?_
  refine aux2_comp (aux2_assoc _ _ _) ?_
  exact aux2_whiskerLeft _ (aux2_comp (aux2_inv (aux2_assoc _ _ _)) (aux2_comp
    (aux2_whiskerRight _ (aux2_comp (aux2_whiskerRight _ (aux2_tensorHom C'.toTensorAssociator
      (aux2_id _) (aux2_mapId K.toPseudofunctor _))) (aux2_chiMove K _ _))) (aux2_assoc _ _ _)))

theorem mulRight_eq {X : M} {Y : M'} (g : Y ⟶ K.obj X) (f : X ⟶ x₂₃) :
    mulRight K r g f = whiskerRightIso (C'.tensorCompLeft (K.obj x₁) g (K.map f)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (TensorComparison.χNatLeft K.χ.hom x₁ f) (K.map r) ≪≫ α_ _ _ _) := by
  ext
  simp [mulRight, bicategoricalIsoComp]

/-- The cell that moves the image of a 1-cell past `χ` is natural. -/
theorem isoNat_mulRight {X X' : M} {Y Y' : M'} {g : Y ⟶ K.obj X} {g' : Y' ⟶ K.obj X'}
    {f : X ⟶ x₂₃} {f' : X' ⟶ y₂₃} {u : Y ⟶ Y'} {v : X ⟶ X'} (σ : u ≫ g' ≅ g ≫ K.map v)
    (τ : v ≫ f' ≅ f ≫ f₂₃) (ρ : C.tensorHom f₁ f₂₃ ≫ r' ≅ r ≫ f₁₂₃) :
    aux2_IsoNat
      (pasteNat (C'.tensorNat (idNat (K.map f₁)) (pasteNat σ (K.mapSquare τ))) (imageNat K ρ))
      (pasteNat (C'.tensorNat (idNat (K.map f₁)) σ) (pasteNat (tensorComparisonNat K.χ.hom f₁ v)
        (pasteNat (K.mapSquare (C.tensorNat (idNat f₁) τ)) (K.mapSquare ρ))))
      (mulRight K r g f).hom (mulRight K r' g' f').hom := by
  rw [mulRight_eq, mulRight_eq]
  refine aux2_comp (aux2_whiskerRight _ (aux2_comp (aux2_tensorHom C'.toTensorAssociator
    (aux2_unitor _) (aux2_id _)) (aux2_tensorator C'.toTensorAssociator _ _ _ _))) ?_
  refine aux2_comp (aux2_assoc _ _ _) ?_
  exact aux2_whiskerLeft _ (aux2_comp (aux2_inv (aux2_assoc _ _ _)) (aux2_comp
    (aux2_whiskerRight _ (aux2_comp (aux2_whiskerRight _ (aux2_tensorHom C'.toTensorAssociator
      (aux2_mapId K.toPseudofunctor _) (aux2_id _))) (aux2_chiMove K _ _))) (aux2_assoc _ _ _)))

theorem imageAssoc_eq
    (ω : C.assocApp x₁ x₂ x₃ ≫ C.tensorHom (𝟙 x₁) n ≫ r ≅ C.tensorHom m (𝟙 x₃) ≫ l) :
    imageAssoc K ω = (mulLeft K l (K.χApp x₁ x₂) m ≪≫
      whiskerLeftIso _ (whiskerLeftIso _
        ((K.mapComp _ _).symm ≪≫ K.map₂Iso ω.symm ≪≫ K.mapComp₃ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (K.ωFig x₁ x₂ x₃).symm (K.map (C.tensorHom (𝟙 x₁) n) ≫ K.map r) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (C'.assocApp (K.obj x₁) (K.obj x₂) (K.obj x₃))
        (α_ _ _ _ ≪≫ (mulRight K r (K.χApp x₂ x₃) n).symm)).symm := by
  ext
  simp [imageAssoc, bicategoricalIsoComp]

/-- The images of natural associativity cells are natural. -/
theorem isoNat_imageAssoc
    {ω : C.assocApp x₁ x₂ x₃ ≫ C.tensorHom (𝟙 x₁) n ≫ r ≅ C.tensorHom m (𝟙 x₃) ≫ l}
    {ω' : C.assocApp y₁ y₂ y₃ ≫ C.tensorHom (𝟙 y₁) n' ≫ r' ≅ C.tensorHom m' (𝟙 y₃) ≫ l'}
    {σ₀₁₂ : C.tensorHom f₁ f₂ ≫ m' ≅ m ≫ f₁₂} {σ₀₂₃ : C.tensorHom f₁₂ f₃ ≫ l' ≅ l ≫ f₁₂₃}
    {σ₁₂₃ : C.tensorHom f₂ f₃ ≫ n' ≅ n ≫ f₂₃} {σ₀₁₃ : C.tensorHom f₁ f₂₃ ≫ r' ≅ r ≫ f₁₂₃}
    (h : aux2_IsoNat (pasteNat (C.assocNat f₁ f₂ f₃) (pasteNat (C.tensorNat (idNat f₁) σ₁₂₃) σ₀₁₃))
      (pasteNat (C.tensorNat σ₀₁₂ (idNat f₃)) σ₀₂₃) ω.hom ω'.hom) :
    aux2_IsoNat
      (pasteNat (C'.assocNat (K.map f₁) (K.map f₂) (K.map f₃))
        (pasteNat (C'.tensorNat (idNat (K.map f₁)) (imageNat K σ₁₂₃)) (imageNat K σ₀₁₃)))
      (pasteNat (C'.tensorNat (imageNat K σ₀₁₂) (idNat (K.map f₃))) (imageNat K σ₀₂₃))
      (imageAssoc K ω).hom (imageAssoc K ω').hom := by
  rw [imageAssoc_eq, imageAssoc_eq]
  refine aux2_inv ?_
  refine aux2_comp (isoNat_mulLeft K _ _ _) ?_
  refine aux2_comp (aux2_whiskerLeft _ (aux2_comp (aux2_whiskerLeft _
    (aux2_comp (aux2_inv (aux2_mapComp K.toPseudofunctor _ _))
      (aux2_comp (aux2_map₂ K.toPseudofunctor (aux2_inv h))
        (aux2_comp (aux2_mapComp K.toPseudofunctor _ _)
          (aux2_whiskerLeft _ (aux2_mapComp K.toPseudofunctor _ _))))))
    (aux2_inv (aux2_assoc _ _ _)))) ?_
  refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
  refine aux2_comp (aux2_whiskerRight _ (K.ω_naturality f₁ f₂ f₃ : aux2_IsoNat _ _ _ _)) ?_
  refine aux2_comp (aux2_assoc _ _ _) ?_
  exact aux2_whiskerLeft _ (aux2_comp (aux2_assoc _ _ _) (aux2_inv (isoNat_mulRight K _ _ _)))

variable {i i' : M} {j : C.tensorUnit.unit ⟶ i} {j' : C.tensorUnit.unit ⟶ i'} {e : i ⟶ i'}
  {τ : 𝟙 C.tensorUnit.unit ≫ j' ≅ j ≫ e}

/-- The images of natural left unit cells are natural. -/
theorem isoNat_imageLeftUnit {p : C.tensorObj i x₁ ⟶ x₁} {p' : C.tensorObj i' y₁ ⟶ y₁}
    {γ : C.tensorHom j (𝟙 x₁) ≫ p ≅ C.tensorUnit.lApp x₁}
    {γ' : C.tensorHom j' (𝟙 y₁) ≫ p' ≅ C.tensorUnit.lApp y₁}
    {σ : C.tensorHom e f₁ ≫ p' ≅ p ≫ f₁}
    (h : aux2_IsoNat (pasteNat (C.tensorNat τ (idNat f₁)) σ) (C.tensorUnit.lNat f₁) γ.hom γ'.hom) :
    aux2_IsoNat
      (pasteNat (C'.tensorNat (pasteNat (constantNat K K.ι.hom) (K.mapSquare τ))
        (idNat (K.map f₁))) (imageNat K σ))
      (C'.tensorUnit.lNat (K.map f₁)) (imageLeftUnit K γ).hom (imageLeftUnit K γ').hom := by
  refine aux2_comp (isoNat_mulLeft K _ _ _) ?_
  refine aux2_comp (aux2_whiskerLeft _ (aux2_whiskerLeft _
    (aux2_comp (aux2_inv (aux2_mapComp K.toPseudofunctor _ _)) (aux2_map₂ K.toPseudofunctor h)))) ?_
  exact aux2_inv (K.γ_naturality f₁)

/-- The images of natural right unit cells are natural. -/
theorem isoNat_imageRightUnit {p : C.tensorObj x₁ i ⟶ x₁} {p' : C.tensorObj y₁ i' ⟶ y₁}
    {δ : C.tensorHom (𝟙 x₁) j ≫ p ≅ C.tensorUnit.rApp x₁}
    {δ' : C.tensorHom (𝟙 y₁) j' ≫ p' ≅ C.tensorUnit.rApp y₁}
    {σ : C.tensorHom f₁ e ≫ p' ≅ p ≫ f₁}
    (h : aux2_IsoNat (pasteNat (C.tensorNat (idNat f₁) τ) σ) (C.tensorUnit.rNat f₁) δ.hom δ'.hom) :
    aux2_IsoNat
      (pasteNat (C'.tensorNat (idNat (K.map f₁))
        (pasteNat (constantNat K K.ι.hom) (K.mapSquare τ))) (imageNat K σ))
      (C'.tensorUnit.rNat (K.map f₁)) (imageRightUnit K δ).hom (imageRightUnit K δ').hom := by
  refine aux2_comp (isoNat_mulRight K _ _ _) ?_
  refine aux2_comp (aux2_whiskerLeft _ (aux2_whiskerLeft _
    (aux2_comp (aux2_inv (aux2_mapComp K.toPseudofunctor _ _)) (aux2_map₂ K.toPseudofunctor h)))) ?_
  exact K.δ_naturality f₁

end Naturality

/-! ### Equal cells -/

section Congruence

variable (h₁ : x₁ = y₁) (h₂ : x₂ = y₂) (h₃ : x₃ = y₃) (h₁₂ : x₁₂ = y₁₂) (h₂₃ : x₂₃ = y₂₃)
  (h₁₂₃ : x₁₂₃ = y₁₂₃)

include h₁ h₂ h₃ h₁₂ h₂₃ h₁₂₃ in
/-- Equal associativity cells have equal images. -/
theorem imageAssoc_heq (hm : m ≍ m') (hn : n ≍ n') (hl : l ≍ l') (hr : r ≍ r')
    {ω : C.assocApp x₁ x₂ x₃ ≫ C.tensorHom (𝟙 x₁) n ≫ r ≅ C.tensorHom m (𝟙 x₃) ≫ l}
    {ω' : C.assocApp y₁ y₂ y₃ ≫ C.tensorHom (𝟙 y₁) n' ≫ r' ≅ C.tensorHom m' (𝟙 y₃) ≫ l'}
    (hω : ω ≍ ω') : imageAssoc K ω ≍ imageAssoc K ω' := by
  subst h₁ h₂ h₃ h₁₂ h₂₃ h₁₂₃
  cases hm
  cases hn
  cases hl
  cases hr
  cases hω
  rfl

variable {i i' : M} {j : C.tensorUnit.unit ⟶ i} {j' : C.tensorUnit.unit ⟶ i'} (hi : i = i')
  (hj : j ≍ j')

include h₁ hi hj in
/-- Equal left unit cells have equal images. -/
theorem imageLeftUnit_heq {p : C.tensorObj i x₁ ⟶ x₁} {p' : C.tensorObj i' y₁ ⟶ y₁} (hp : p ≍ p')
    {γ : C.tensorHom j (𝟙 x₁) ≫ p ≅ C.tensorUnit.lApp x₁}
    {γ' : C.tensorHom j' (𝟙 y₁) ≫ p' ≅ C.tensorUnit.lApp y₁} (hγ : γ ≍ γ') :
    imageLeftUnit K γ ≍ imageLeftUnit K γ' := by
  subst h₁ hi
  cases hj
  cases hp
  cases hγ
  rfl

include h₁ hi hj in
/-- Equal right unit cells have equal images. -/
theorem imageRightUnit_heq {p : C.tensorObj x₁ i ⟶ x₁} {p' : C.tensorObj y₁ i' ⟶ y₁} (hp : p ≍ p')
    {δ : C.tensorHom (𝟙 x₁) j ≫ p ≅ C.tensorUnit.rApp x₁}
    {δ' : C.tensorHom (𝟙 y₁) j' ≫ p' ≅ C.tensorUnit.rApp y₁} (hδ : δ ≍ δ') :
    imageRightUnit K δ ≍ imageRightUnit K δ' := by
  subst h₁ hi
  cases hj
  cases hp
  cases hδ
  rfl

end Congruence

end Cells

open Trifunctor SegalTricategory

/-! ### Restriction of the comparisons -/

section Restrict

variable {A : Type u₃} [Bicategory.{w₃, v₃} A] {B : Type u₄} [Bicategory.{w₄, v₄} B] (R : A ⥤ᵖ B)

/-- The tensor product of two pseudofunctors, restricted. -/
theorem comp_tensorProduct (C : MonoidalBicategory M) (F G : B ⥤ᵖ M) :
    R.comp ((diag B).toPseudofunctor.comp ((F.prod G).comp C.tensor)) =
      (diag A).toPseudofunctor.comp (((R.comp F).prod (R.comp G)).comp C.tensor) :=
  Trifunctor.comp_tensor (𝒯 := indiscreteTricategory PUnit.{1} C) (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩)
    R F G

/-- The restriction of the image of a comparison of composites is the image of its restriction. -/
theorem imageComposite_restrict {F G H : B ⥤ᵖ M} {F' G' H' : A ⥤ᵖ M}
    (hF : R.comp F = F') (hG : R.comp G = G') (hH : R.comp H = H')
    {σ : (diag B).toPseudofunctor.comp ((F.prod G).comp C.tensor) ⟶ H}
    {σ' : (diag A).toPseudofunctor.comp ((F'.prod G').comp C.tensor) ⟶ H'}
    (h : σ.preWhisker R ≍ σ') : (imageComposite K σ).preWhisker R ≍ imageComposite K σ' := by
  subst hF hG hH
  have hT := (comp_tensorProduct R C F G).symm
  obtain rfl : .ofEq hT (σ.preWhisker R) (fun X => σ.app (R.obj X))
      (fun f => σ.naturality (R.map f)) .rfl .rfl = σ' :=
    eq_of_heq ((SegalTricategory.strongTrans_heq hT rfl (fun _ => .rfl) fun _ => .rfl).trans h)
  exact SegalTricategory.strongTrans_heq
    ((comp_tensorProduct R C' _ _).trans (congrArg₂
      (fun P Q : A ⥤ᵖ M' => (diag A).toPseudofunctor.comp ((P.prod Q).comp C'.tensor))
      (comp_assoc R F K.toPseudofunctor) (comp_assoc R G K.toPseudofunctor)))
    (comp_assoc _ _ _) (fun _ => .rfl) fun _ => .rfl

/-- The restriction of the image of a comparison of identities is the image of its restriction. -/
theorem imageIdentity_restrict {J : B ⥤ᵖ LocallyDiscrete (Discrete PUnit.{1})}
    {J' : A ⥤ᵖ LocallyDiscrete (Discrete PUnit.{1})} {H : B ⥤ᵖ M} {H' : A ⥤ᵖ M}
    (hJ : R.comp J = J') (hH : R.comp H = H')
    {σ : J.comp (Pseudofunctor.constPt C.tensorUnit.unit) ⟶ H}
    {σ' : J'.comp (Pseudofunctor.constPt C.tensorUnit.unit) ⟶ H'}
    (h : σ.preWhisker R ≍ σ') : (imageIdentity K J σ).preWhisker R ≍ imageIdentity K J' σ' := by
  subst hJ hH
  have hT := (comp_assoc R J (Pseudofunctor.constPt C.tensorUnit.unit)).symm
  obtain rfl : .ofEq hT (σ.preWhisker R) (fun X => σ.app (R.obj X))
      (fun f => σ.naturality (R.map f)) .rfl .rfl = σ' :=
    eq_of_heq ((SegalTricategory.strongTrans_heq hT rfl (fun _ => .rfl) fun _ => .rfl).trans h)
  exact SegalTricategory.strongTrans_heq (comp_assoc _ _ _) (comp_assoc _ _ _) (fun _ => .rfl)
    fun _ => .rfl

end Restrict

/-! ### The trifunctor -/

section Trifunctor

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} {ι : Type u₀}
  (E : Trifunctor D (indiscreteTricategory ι C)) (s : LabelledSimplex O) {m : ℕ}
  (θ : Fin (m + 1) →o Fin (s.len + 1))

theorem restrictHom_restrict {i j : Fin (m + 1)} (ij : i ≤ j) :
    (restrict D s θ).comp (restrictHom K E ⟨m, s.vert ∘ θ⟩ ij) =
      restrictHom K E s (θ.monotone ij) :=
  (comp_assoc _ _ _).trans
    (congrArg (fun P : D.obj (op s) ⥤ᵖ M => P.comp K.toPseudofunctor) (E.hom_restrict s θ ij))

theorem restrictComp_restrict {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (restrictComp K E ⟨m, s.vert ∘ θ⟩ ij jk).hom.preWhisker (restrict D s θ) ≍
      (restrictComp K E s (θ.monotone ij) (θ.monotone jk)).hom :=
  imageComposite_restrict K (restrict D s θ) (E.hom_restrict s θ ij) (E.hom_restrict s θ jk)
    (E.hom_restrict s θ _) (χ_hom_restrict E s θ ij jk)

theorem restrictId_restrict (i : Fin (m + 1)) :
    (restrictId K E ⟨m, s.vert ∘ θ⟩ i).hom.preWhisker (restrict D s θ) ≍
      (restrictId K E s (θ i)).hom :=
  imageIdentity_restrict K (restrict D s θ) rfl (E.hom_restrict s θ _) (ι_hom_restrict E s θ i)

theorem obj_restrict {i j : Fin (m + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    (E.hom ⟨m, s.vert ∘ θ⟩ ij).obj ((restrict D s θ).obj τ) = (E.hom s (θ.monotone ij)).obj τ :=
  congrArg (fun P : D.obj (op s) ⥤ᵖ _ => P.obj τ) (E.hom_restrict s θ ij)

theorem χ_app_restrict {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) (τ : D.obj (op s)) :
    (E.χ ⟨m, s.vert ∘ θ⟩ ij jk).hom.app ((restrict D s θ).obj τ) ≍
      (E.χ s (θ.monotone ij) (θ.monotone jk)).hom.app τ :=
  app_heq (tensor_restrict E.hom_restrict s θ ij jk) (E.hom_restrict s θ _)
    (χ_hom_restrict E s θ ij jk) τ

theorem ι_app_restrict (i : Fin (m + 1)) (τ : D.obj (op s)) :
    (E.ι ⟨m, s.vert ∘ θ⟩ i).hom.app ((restrict D s θ).obj τ) ≍ (E.ι s (θ i)).hom.app τ :=
  app_heq (Trifunctor.comp_identity _ _) (E.hom_restrict s θ _) (ι_hom_restrict E s θ i) τ

variable {K}

/-- **A monoidal homomorphism is a trifunctor on Segal forms of its source**: the composite of a
monoidal homomorphism `K` from `C` to `C'` with a trifunctor `E` from a Segal diagram to `C`. -/
noncomputable def restrictTrifunctor (h₁ : K.HTA1 C C') (h₂ : K.HTA2 C C') :
    Trifunctor D (indiscreteTricategory ι C') where
  segal := E.segal
  obj := restrictObj C' E
  hom s _ _ := restrictHom K E s
  hom_restrict s _ θ _ _ := restrictHom_restrict K E s θ
  χ := composites (restrictHom_restrict K E) (fun s _ _ _ => restrictComp K E s)
    fun s _ θ _ _ _ => restrictComp_restrict K E s θ
  χ_restrict := composites_restrict _ _ _
  ι := units (restrictHom_restrict K E) (restrictId K E) fun s _ θ => restrictId_restrict K E s θ
  ι_restrict := units_restrict _ _ _
  ω s _ _ _ _ := restrictAssoc K E s
  ω_naturality s _ _ _ _ ij jk kl _ _ g :=
    isoNat_imageAssoc K (σ₀₁₂ := (E.χ s ij jk).hom.naturality g)
      (σ₀₂₃ := (E.χ s (ij.trans jk) kl).hom.naturality g)
      (σ₁₂₃ := (E.χ s jk kl).hom.naturality g)
      (σ₀₁₃ := (E.χ s ij (jk.trans kl)).hom.naturality g) (E.ω_naturality s ij jk kl g)
  ω_restrict s _ θ _ _ _ _ ij jk kl τ := imageAssoc_heq K (obj_restrict E s θ _ τ)
    (obj_restrict E s θ _ τ) (obj_restrict E s θ _ τ) (obj_restrict E s θ _ τ)
    (obj_restrict E s θ _ τ) (obj_restrict E s θ _ τ) (χ_app_restrict E s θ _ _ τ)
    (χ_app_restrict E s θ _ _ τ) (χ_app_restrict E s θ _ _ τ) (χ_app_restrict E s θ _ _ τ)
    (E.ω_restrict s θ ij jk kl τ)
  γ s _ _ := restrictLeft K E s
  γ_naturality s i _ ij _ _ g :=
    isoNat_imageLeftUnit K (τ := (E.ι s i).hom.naturality g)
      (σ := (E.χ s (le_refl i) ij).hom.naturality g) (E.γ_naturality s ij g)
  γ_restrict s _ θ _ _ ij τ := imageLeftUnit_heq K (obj_restrict E s θ _ τ)
    (obj_restrict E s θ _ τ) (ι_app_restrict E s θ _ τ) (χ_app_restrict E s θ _ _ τ)
    (E.γ_restrict s θ ij τ)
  δ s _ _ := restrictRight K E s
  δ_naturality s _ j ij _ _ g :=
    isoNat_imageRightUnit K (τ := (E.ι s j).hom.naturality g)
      (σ := (E.χ s ij (le_refl j)).hom.naturality g) (E.δ_naturality s ij g)
  δ_restrict s _ θ _ _ ij τ := imageRightUnit_heq K (obj_restrict E s θ _ τ)
    (obj_restrict E s θ _ τ) (ι_app_restrict E s θ _ τ) (χ_app_restrict E s θ _ _ τ)
    (E.δ_restrict s θ ij τ)
  hta1 := hta1_iff_forall.2 fun s _ _ _ _ _ ij jk kl lm τ =>
    (hta1_restrict_iff K E s ij jk kl lm τ).2 (h₁ _ _ _ _)
  hta2 := hta2_iff_forall.2 fun s _ _ _ ij jk τ => (hta2_restrict_iff K E s ij jk τ).2 (h₂ _ _)

end Trifunctor

end RefinedNotions.SegalForm
