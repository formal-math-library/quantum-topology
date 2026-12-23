import Canon.HigherFusion.FusionTwo.EndAssociator
import Canon.HigherFusion.FusionTwo.EndTensor

/-!
# Composition of module endofunctors in the order `G` then `F`

The monoidally opposite tensor product on the linear module endofunctors of a module 2-category,
`(F, G) ↦ G.comp F`, with its associator, whose components are identities.

* `FarTopology.Fusion.OppEnd.tensor`: the tensor pseudofunctor.
* `FarTopology.Fusion.OppEnd.tensorAssociator`: the tensor with its associator.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

section Conjugate

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The square between identities that is opposite to `n`. -/
def oppSquare {x y : Q} {P R : x ⟶ y} (n : P ≫ 𝟙 y ≅ 𝟙 x ≫ R) : R ≫ 𝟙 y ≅ 𝟙 x ≫ P :=
  ρ_ R ≪≫ (λ_ R).symm ≪≫ n.symm ≪≫ ρ_ P ≪≫ (λ_ P).symm

/-- Opposite squares are natural when the squares are. -/
theorem oppSquare_natural {x y : Q} {P P' R R' : x ⟶ y} (n : P ≫ 𝟙 y ≅ 𝟙 x ≫ R)
    (n' : P' ≫ 𝟙 y ≅ 𝟙 x ≫ R') {p : P ⟶ P'} {r : R ⟶ R'}
    (h : p ▷ 𝟙 y ≫ n'.hom = n.hom ≫ 𝟙 x ◁ r) :
    r ▷ 𝟙 y ≫ (oppSquare n').hom = (oppSquare n).hom ≫ 𝟙 x ◁ p := by
  have h' : n.inv ≫ p ▷ 𝟙 y = 𝟙 x ◁ r ≫ n'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc
    r ▷ 𝟙 y ≫ (oppSquare n').hom
      = 𝟙 _ ⊗≫ (𝟙 x ◁ r ≫ n'.inv) ⊗≫ 𝟙 _ := by
        simp only [oppSquare, Iso.trans_hom, Iso.symm_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (n.inv ≫ p ▷ 𝟙 y) ⊗≫ 𝟙 _ := by rw [h']
    _ = (oppSquare n).hom ≫ 𝟙 x ◁ p := by
        simp only [oppSquare, Iso.trans_hom, Iso.symm_hom]
        bicategory

/-- The opposite of a square at an identity. -/
theorem oppSquare_id {x : Q} {P R : x ⟶ x} (n : P ≫ 𝟙 x ≅ 𝟙 x ≫ R) {cP : P ⟶ 𝟙 x}
    {cR : R ⟶ 𝟙 x}
    (h : n.hom ≫ 𝟙 x ◁ cR = cP ▷ 𝟙 x ≫ (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv) :
    (oppSquare n).hom ≫ 𝟙 x ◁ cP = cR ▷ 𝟙 x ≫ (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv := by
  have h' : n.inv ≫ cP ▷ 𝟙 x ≫ (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv = 𝟙 x ◁ cR := by
    rw [← h, Iso.inv_hom_id_assoc]
  calc
    (oppSquare n).hom ≫ 𝟙 x ◁ cP
      = 𝟙 _ ⊗≫ (n.inv ≫ cP ▷ 𝟙 x ≫ (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv) ⊗≫ 𝟙 _ := by
        simp only [oppSquare, Iso.trans_hom, Iso.symm_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 x ◁ cR ⊗≫ 𝟙 _ := by rw [h']
    _ = cR ▷ 𝟙 x ≫ (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv := by bicategory

/-- The opposite of a composite of squares. -/
theorem oppSquare_comp {x y z : Q} {Pf Rf : x ⟶ y} {Pg Rg : y ⟶ z} {P R : x ⟶ z}
    (nf : Pf ≫ 𝟙 y ≅ 𝟙 x ≫ Rf) (ng : Pg ≫ 𝟙 z ≅ 𝟙 y ≫ Rg) (n : P ≫ 𝟙 z ≅ 𝟙 x ≫ R)
    (cP : P ⟶ Pf ≫ Pg) (cR : R ⟶ Rf ≫ Rg)
    (h : n.hom ≫ 𝟙 x ◁ cR = cP ▷ 𝟙 z ≫ (α_ _ _ _).hom ≫ Pf ◁ ng.hom ≫ (α_ _ _ _).inv ≫
      nf.hom ▷ Rg ≫ (α_ _ _ _).hom) :
    (oppSquare n).hom ≫ 𝟙 x ◁ cP = cR ▷ 𝟙 z ≫ (α_ _ _ _).hom ≫
      Rf ◁ (oppSquare ng).hom ≫ (α_ _ _ _).inv ≫ (oppSquare nf).hom ▷ Pg ≫ (α_ _ _ _).hom := by
  let N := cP ▷ 𝟙 z ≫ (α_ _ _ _).hom ≫ Pf ◁ ng.hom ≫ (α_ _ _ _).inv ≫ nf.hom ▷ Rg ≫
    (α_ _ _ _).hom
  let L := (α_ _ _ _).inv ≫ nf.inv ▷ Rg ≫ (α_ _ _ _).hom ≫ Pf ◁ ng.inv ≫ (α_ _ _ _).inv
  have hN : N ≫ L = cP ▷ 𝟙 z := by simp [N, L]
  have h' : n.inv ≫ cP ▷ 𝟙 z = 𝟙 x ◁ cR ≫ L := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h]
    exact hN.symm
  calc
    (oppSquare n).hom ≫ 𝟙 x ◁ cP
      = 𝟙 _ ⊗≫ (n.inv ≫ cP ▷ 𝟙 z) ⊗≫ 𝟙 _ := by
        simp only [oppSquare, Iso.trans_hom, Iso.symm_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ cR ⊗≫ (nf.inv ▷ (Rg) ⊗≫ Pf ◁ ng.inv) ⊗≫ 𝟙 _ := by
        rw [h']
        dsimp only [L]
        bicategory
    _ = 𝟙 _ ⊗≫ cR ⊗≫
          (((ρ_ Rf).inv ≫ (ρ_ Rf).hom ≫ (λ_ Rf).inv ≫ nf.inv ≫ (ρ_ Pf).hom) ▷ Rg ≫
            Pf ◁ ((λ_ Rg).inv ≫ ng.inv ≫ (ρ_ Pg).hom)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ cR ⊗≫
          (Rf ◁ ((λ_ Rg).inv ≫ ng.inv ≫ (ρ_ Pg).hom) ≫
            ((ρ_ Rf).inv ≫ (ρ_ Rf).hom ≫ (λ_ Rf).inv ≫ nf.inv ≫ (ρ_ Pf).hom) ▷ Pg) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [oppSquare, Iso.trans_hom, Iso.symm_hom]
        bicategory

/-- The opposite square, assembled from a unit and a counit of identities. -/
theorem oppSquare_assemble {x y : Q} {P R : x ⟶ y} (n : P ≫ 𝟙 y ≅ 𝟙 x ≫ R) :
    (λ_ (R ≫ 𝟙 y)).inv ≫ (λ_ (𝟙 x)).inv ▷ (R ≫ 𝟙 y) ≫ (α_ _ _ _).hom ≫
        𝟙 x ◁ ((α_ _ _ _).inv ≫ n.inv ▷ 𝟙 y ≫ (α_ _ _ _).hom ≫
          P ◁ (λ_ (𝟙 y)).hom ≫ (ρ_ P).hom) =
      (oppSquare n).hom := by
  simp only [oppSquare, Iso.trans_hom, Iso.symm_hom]
  bicategory

end Conjugate

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

open ModuleTwoFunctor

/-- The opposite tensor product: `(F, G)` goes to `G` followed by `F`. -/
def tensor : LinearModuleEnd k A × LinearModuleEnd k A ⥤ᵖ LinearModuleEnd k A where
  obj X := ⟨X.2.1.comp X.1.1, HigherFusion.isLinear_comp k X.2.2 X.1.2⟩
  map f := InducedBicategory.mkHom (hcompTransformation f.2.hom f.1.hom)
  map₂ η := InducedBicategory.mkHom₂ (hcompModification η.2.hom η.1.hom)
  map₂_id f := InducedBicategory.hom₂_ext
    (Subtype.ext (hcompHom₂_id f.2.hom.trans f.1.hom.trans))
  map₂_comp η θ := InducedBicategory.hom₂_ext
    (Subtype.ext (hcompHom₂_comp η.2.hom.1 θ.2.hom.1 η.1.hom.1 θ.1.hom.1))
  mapId X := InducedBicategory.isoMk (hcompIdIso X.2.1 X.1.1)
  mapComp f g := InducedBicategory.isoMk (hcompCompIso f.2.hom g.2.hom f.1.hom g.1.hom)
  map₂_whisker_left f _ _ η := by
    refine InducedBicategory.hom₂_ext (Subtype.ext ?_)
    have h := hcompHom₂_whisker_left f.2.hom.trans f.1.hom.trans η.2.hom.1 η.1.hom.1
    rw [← Iso.eq_comp_inv, Category.assoc] at h
    exact h
  map₂_whisker_right η h := by
    refine InducedBicategory.hom₂_ext (Subtype.ext ?_)
    have h' := hcompHom₂_whisker_right η.2.hom.1 η.1.hom.1 h.2.hom.trans h.1.hom.trans
    rw [← Iso.eq_comp_inv, Category.assoc] at h'
    exact h'
  map₂_associator f g h := by
    refine InducedBicategory.hom₂_ext (Subtype.ext ?_)
    exact (compBifunctor M M M).map₂_associator (f.2.hom.trans ×ₘ f.1.hom.trans)
      (g.2.hom.trans ×ₘ g.1.hom.trans) (h.2.hom.trans ×ₘ h.1.hom.trans)
  map₂_left_unitor f := InducedBicategory.hom₂_ext
    (Subtype.ext (hcompHom₂_leftUnitor f.2.hom.trans f.1.hom.trans))
  map₂_right_unitor f := InducedBicategory.hom₂_ext
    (Subtype.ext (hcompHom₂_rightUnitor f.2.hom.trans f.1.hom.trans))

section

variable {A}
variable {E E' F F' G G' : ModuleTwoFunctor A A}

/-- The naturality of the transformations `E(FG) → (EF)G`, assembled from that of the
transformations `(EF)G → E(FG)` and the comparisons of the two. -/
def assocInvNatComposite (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') :
    hcompTransformation σ (hcompTransformation τ υ) ≫
        (assocTransformationInv E' F' G' : E'.comp (F'.comp G') ⟶ (E'.comp F').comp G') ≅
      (assocTransformationInv E F G : E.comp (F.comp G) ⟶ (E.comp F).comp G) ≫
        hcompTransformation (hcompTransformation σ τ) υ :=
  (λ_ _).symm ≪≫ whiskerRightIso (ModuleTwoFunctor.assocCounitIso E F G).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (assocNatIso σ τ υ).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (ModuleTwoFunctor.assocUnitIso E' F' G').symm ≪≫ ρ_ _)

omit [∀ a b : M, Preadditive (a ⟶ b)] in
/-- The component of the assembled naturality is the opposite square. -/
theorem assocInvNatComposite_app (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') (m : M) :
    (assocInvNatComposite σ τ υ).hom.1.as.app m =
      (oppSquare (assocTransNatApp σ.trans τ.trans υ.trans m)).hom := by
  exact oppSquare_assemble (P := (hcompTransformation (hcompTransformation σ τ) υ).trans.app m)
    (R := (hcompTransformation σ (hcompTransformation τ υ)).trans.app m)
    (assocTransNatApp σ.trans τ.trans υ.trans m)

end

/-- The associativity transformation between the two triple composites. -/
def assocHom : tensorLeftAssoc (tensor k A) ⟶ tensorRightAssoc (tensor k A) where
  app X := InducedBicategory.mkHom (assocTransformationInv X.2.1 X.1.2.1 X.1.1.1)
  naturality f := InducedBicategory.isoMk (assocInvNatComposite f.2.hom f.1.2.hom f.1.1.hom)
  naturality_naturality {X Y f g} η := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => ?_))
    have h := congrArg (fun Γ => Γ.as.app m)
      (assocTransNat_natural η.2.hom.1 η.1.2.hom.1 η.1.1.hom.1)
    have h' := oppSquare_natural (assocTransNatApp f.2.hom.trans f.1.2.hom.trans f.1.1.hom.trans m)
      (assocTransNatApp g.2.hom.trans g.1.2.hom.trans g.1.1.hom.trans m) h
    rw [← assocInvNatComposite_app, ← assocInvNatComposite_app] at h'
    exact h'
  naturality_id X := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => ?_))
    have h := congrArg (fun Γ => Γ.as.app m) (assocTransNat_id X.2.1.toPseudofunctor
      X.1.2.1.toPseudofunctor X.1.1.1.toPseudofunctor)
    have h' := oppSquare_id _ h
    rw [tensorRightAssoc_mapId_hom]
    refine Eq.trans ?_ (h'.trans ?_)
    · exact congrArg (fun z => z ≫ _) (assocInvNatComposite_app (𝟙 X.2.1) (𝟙 X.1.2.1) (𝟙 X.1.1.1) m)
    · rfl
  naturality_comp {X Y Z} f g := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => ?_))
    have h := congrArg (fun Γ => Γ.as.app m) (assocTransNat_comp f.2.hom.trans g.2.hom.trans
      f.1.2.hom.trans g.1.2.hom.trans f.1.1.hom.trans g.1.1.hom.trans)
    rw [tensorRightAssoc_mapComp_hom]
    have h' := oppSquare_comp
      (assocTransNatApp f.2.hom.trans f.1.2.hom.trans f.1.1.hom.trans m)
      (assocTransNatApp g.2.hom.trans g.1.2.hom.trans g.1.1.hom.trans m)
      (assocTransNatApp (f.2.hom.trans ≫ g.2.hom.trans) (f.1.2.hom.trans ≫ g.1.2.hom.trans)
        (f.1.1.hom.trans ≫ g.1.1.hom.trans) m)
      _ _ h
    refine Eq.trans ?_ (h'.trans ?_)
    · exact congrArg (fun z => z ≫ _)
        (assocInvNatComposite_app (f.2.hom ≫ g.2.hom) (f.1.2.hom ≫ g.1.2.hom)
          (f.1.1.hom ≫ g.1.1.hom) m)
    · refine Eq.symm (Eq.trans ?_ (congrArg₂ (fun u v => _ ≫ (α_ _ _ _).hom ≫ _ ◁ u ≫
          (α_ _ _ _).inv ≫ v ▷ _ ≫ (α_ _ _ _).hom)
        (assocInvNatComposite_app g.2.hom g.1.2.hom g.1.1.hom m)
        (assocInvNatComposite_app f.2.hom f.1.2.hom f.1.1.hom m)))
      rfl

/-- The associativity transformation is an equivalence. -/
theorem assocHom_isEquivalence : Bicategory.IsEquivalence (assocHom k A) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X =>
    ⟨InducedBicategory.mkHom (assocTransformation X.2.1 X.1.2.1 X.1.1.1),
      ⟨InducedBicategory.isoMk (ModuleTwoFunctor.assocCounitIso X.2.1 X.1.2.1 X.1.1.1).symm⟩,
      ⟨InducedBicategory.isoMk (ModuleTwoFunctor.assocUnitIso X.2.1 X.1.2.1 X.1.1.1).symm⟩⟩

/-- The opposite tensor product with its associator. -/
def tensorAssociator : TensorAssociator (LinearModuleEnd k A) where
  tensor := tensor k A
  associator := Bicategory.Equivalence.mkOfAdjointifyCounit
    (assocHom_isEquivalence k A).choose_spec.1.some
    (assocHom_isEquivalence k A).choose_spec.2.some

end FarTopology.Fusion.OppEnd

end
