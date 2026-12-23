import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Universal
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.NormalForm

/-!
# Cocones on a surface through one disc

Where families of discs form path connected spaces, every value of a cocone is that of one disc at
the tensor product of the labels, so transformations of cocones are fixed at one disc.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main definitions

* `Canon.DiscCocone.standardIso`: a standard family is one disc with the product of the labels.

## Main results

* `Canon.DiscCocone.standardIso_naturality`
* `Canon.DiscCocone.Transformation.ext_oneDisc`, `Canon.DiscCocone.modelApp_ext_oneDisc`
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}

open ModuleCocone (standard pathToStandard)

variable (σ : DiscCocone k A E o) (e₁ : DiscEmbeddings o 1)

/-- The value at one disc, as a functor of tuples of one entry. -/
def standardIsoOne : (σ.value 1).obj ⟨e₁⟩ ≅ DiscTuple.tensor A 1 ⋙ σ.oneDisc e₁ :=
  Functor.isoWhiskerRight (ModuleCocone.entryEvalIso A).symm ((σ.value 1).obj ⟨e₁⟩) ≪≫
    Functor.isoWhiskerRight (ModuleCocone.tensorOneIso A).symm (σ.oneDisc e₁)

/-- The value at a standard family is that at one disc of the tensor product of the labels. -/
def standardIso : ∀ r, (σ.value r).obj (standard e₁ r) ≅ DiscTuple.tensor A r ⋙ σ.oneDisc e₁
  | 0 => (σ.unit 0).app ⟨e₁⟩ ≪≫
      Functor.isoWhiskerLeft (DiscTuple.addUnit A 0) (σ.standardIsoOne e₁) ≪≫
        Functor.isoWhiskerRight (DiscTuple.tensorAddUnitIso 0) (σ.oneDisc e₁)
  | 1 => σ.standardIsoOne e₁
  | r + 2 => (σ.fuse r).app (standard e₁ (r + 1)) ≪≫
      Functor.isoWhiskerLeft (DiscTuple.merge A r) (standardIso (r + 1)) ≪≫
        Functor.isoWhiskerRight (DiscTuple.tensorMergeIso r) (σ.oneDisc e₁)

variable {σ} {σ' : DiscCocone k A E o}

/-- A transformation at one disc, in the object in it. -/
def Transformation.atOneDisc (t : σ.Transformation σ') : σ.oneDisc e₁ ⟶ σ'.oneDisc e₁ :=
  Functor.whiskerLeft _ ((t.app 1).app ⟨e₁⟩)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- A square of transformations carried along a change of variables. -/
theorem changeOfVariables_square {B B' : Type*} [Category* B] [Category* B'] {Q : B' ⥤ B}
    {T : B ⥤ A} {T' : B' ⥤ A} (g : Q ⋙ T ≅ T') {H H' : A ⥤ E} (τ : H ⟶ H') {G G' : B ⥤ E}
    {ι : G ≅ T ⋙ H} {ι' : G' ≅ T ⋙ H'} {φ : G ⟶ G'}
    (sq : φ ≫ ι'.hom = ι.hom ≫ Functor.whiskerLeft T τ) {F F' : B' ⥤ E} {f : F ≅ Q ⋙ G}
    {f' : F' ≅ Q ⋙ G'} {ψ : F ⟶ F'} (w : ψ ≫ f'.hom = f.hom ≫ Functor.whiskerLeft Q φ) :
    ψ ≫ (f' ≪≫ Functor.isoWhiskerLeft Q ι' ≪≫ Functor.isoWhiskerRight g H').hom =
      (f ≪≫ Functor.isoWhiskerLeft Q ι ≪≫ Functor.isoWhiskerRight g H).hom ≫
        Functor.whiskerLeft T' τ := by
  ext X
  have h₁ := congr_app sq (Q.obj X)
  have h₂ := congr_app w X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h₁ h₂
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% h₁]
  exact congrArg _ (congrArg _ (τ.naturality (g.hom.app X)).symm)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- A transformation commutes with two changes of variables. -/
theorem changeOfVariables_naturality {B : Type*} [Category* B] {Q : A ⥤ B} {T T' : B ⥤ A}
    (a : 𝟭 B ≅ T ⋙ Q) (b : T ≅ T') {G G' : B ⥤ E} (ψ : G ⟶ G') :
    ψ ≫ (Functor.isoWhiskerRight a G' ≪≫ Functor.isoWhiskerRight b (Q ⋙ G')).hom =
      (Functor.isoWhiskerRight a G ≪≫ Functor.isoWhiskerRight b (Q ⋙ G)).hom ≫
        Functor.whiskerLeft T' (Functor.whiskerLeft Q ψ) := by
  ext X
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc, Functor.comp_map]
  erw [← ψ.naturality_assoc, ← ψ.naturality]

/-- Transformations commute with the comparisons with one disc. -/
theorem standardIso_naturality (t : σ.Transformation σ') : ∀ r,
    (t.app r).app (standard e₁ r) ≫ (σ'.standardIso e₁ r).hom =
      (σ.standardIso e₁ r).hom ≫ Functor.whiskerLeft (DiscTuple.tensor A r) (t.atOneDisc e₁)
  | 0 => changeOfVariables_square _ _
      (changeOfVariables_naturality _ _ ((t.app 1).app ⟨e₁⟩))
      (congr_app (t.unit_comm 0) ⟨e₁⟩).symm
  | 1 => changeOfVariables_naturality _ _ ((t.app 1).app ⟨e₁⟩)
  | r + 2 => changeOfVariables_square _ _ (standardIso_naturality t (r + 1))
      (congr_app (t.fuse_comm r) (standard e₁ (r + 1))).symm

/-- Transformations which agree at one disc agree. -/
theorem Transformation.ext_oneDisc [∀ r, PathConnectedSpace (DiscEmbeddings o r)]
    {t t' : σ.Transformation σ'} (h : t.atOneDisc e₁ = t'.atOneDisc e₁) : t = t' := by
  have hs (r : ℕ) : (t.app r).app (standard e₁ r) = (t'.app r).app (standard e₁ r) := by
    rw [← cancel_mono (σ'.standardIso e₁ r).hom, standardIso_naturality, standardIso_naturality, h]
  refine Transformation.ext (funext fun r => NatTrans.ext (funext fun x => ?_))
  rw [← cancel_mono ((σ'.value r).map (pathToStandard e₁ x)), ← (t.app r).naturality,
    ← (t'.app r).naturality, hs]

attribute [local instance] ModuleActions.linearOpposite

/-- Maps between cocones of maps out of values agree if they agree at one disc. -/
theorem modelApp_ext_oneDisc [∀ r, PathConnectedSpace (DiscEmbeddings o r)]
    {Y Y' : (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ} {t t' : Y ⟶ Y'}
    (h : ∀ z, modelApp t e₁ ((DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj z) =
      modelApp t' e₁ ((DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj z)) : t = t' :=
  Quiver.Hom.unop_inj (Transformation.ext_oneDisc e₁ (NatTrans.ext (funext fun z =>
    Quiver.Hom.unop_inj (ModuleCat.hom_ext (h z)))))

end Canon.DiscCocone

end
