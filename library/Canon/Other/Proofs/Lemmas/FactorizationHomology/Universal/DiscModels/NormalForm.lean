import Canon.Other.Proofs.Lemmas.FactorizationHomology.EmptySurface
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Representable
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Transformations

/-!
# Cocones of modules in normal form

A cocone with values in opposite modules on a surface whose spaces of discs are path connected is
determined at every family of discs by one object, the one representing its value at a disc: the
value at `r` discs carrying `X` is the module of maps from `X₁ ⊗ ⋯ ⊗ Xᵣ` into it, naturally in the
cocone.

## Main definitions

* `Canon.ModuleCocone.object`: the representing object;
* `Canon.ModuleCocone.normalForm`: the values as maps into it.

## Main results

* `Canon.ModuleCocone.unit_normalForm`: forgetting the only disc is the identity in normal form.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.ModuleCocone

universe w v u uM

attribute [local instance] ModuleActions.linearOpposite

variable (k : Type w) [CommRing k] (A : Type u) [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {M : Type uM}
  [TopologicalSpace M] (o : SurfaceOrientation M)

/-- The values at `r` discs, functorially in the cocone. -/
def values (r : ℕ) : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o ⥤
    FundamentalGroupoid (DiscEmbeddings o r) ⥤ (Fin r → A) ⥤ (ModuleCat.{v} k)ᵒᵖ where
  obj σ := σ.cocone.value r
  map f := f.app r

variable {o} in
/-- The value at one family of discs, functorially in the cocone. -/
abbrev valueAt {r : ℕ} (x : FundamentalGroupoid (DiscEmbeddings o r)) :
    DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o ⥤ (Fin r → A) ⥤ (ModuleCat.{v} k)ᵒᵖ :=
  values k A o r ⋙ (evaluation _ _).obj x

variable {o}

/-- Transport, naturally in the cocone. -/
def transportNatIso {r : ℕ} {x y : FundamentalGroupoid (DiscEmbeddings o r)} (p : x ⟶ y) :
    valueAt k A x ≅ valueAt k A y :=
  Functor.isoWhiskerLeft (values k A o r) ((evaluation _ _).mapIso (asIso p))

theorem transportNatIso_id {r : ℕ} (x : FundamentalGroupoid (DiscEmbeddings o r)) :
    transportNatIso k A (𝟙 x) = Iso.refl _ :=
  Iso.ext (NatTrans.ext (funext fun σ => (σ.cocone.value r).map_id x))

theorem transportNatIso_comp {r : ℕ} {x y z : FundamentalGroupoid (DiscEmbeddings o r)}
    (p : x ⟶ y) (q : y ⟶ z) :
    transportNatIso k A (p ≫ q) = transportNatIso k A p ≪≫ transportNatIso k A q :=
  Iso.ext (NatTrans.ext (funext fun σ => (σ.cocone.value r).map_comp p q))

/-- Renumbering, naturally in the cocone. -/
def relabelNatIso {r : ℕ} (τ : Equiv.Perm (Fin r))
    (x : FundamentalGroupoid (DiscEmbeddings o r)) :
    valueAt k A ((FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).obj x) ⋙
        (Functor.whiskeringLeft _ _ _).obj (DiscTuple.relabel A τ) ≅ valueAt k A x :=
  NatIso.ofComponents (fun σ => (σ.cocone.relabel τ).app x)
    fun f => (congr_app (f.relabel_comm τ) x).symm

/-- Splitting, naturally in the cocone. -/
def fuseNatIso (r : ℕ) (x : FundamentalGroupoid (DiscEmbeddings o (r + 1))) :
    valueAt k A ((FundamentalGroupoid.map (DiscConfiguration.pair r).precomp).obj x) ≅
      valueAt k A x ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.merge A r) :=
  NatIso.ofComponents (fun σ => (σ.cocone.fuse r).app x)
    fun f => (congr_app (f.fuse_comm r) x).symm

/-- Forgetting, naturally in the cocone. -/
def unitNatIso (r : ℕ) (x : FundamentalGroupoid (DiscEmbeddings o (r + 1))) :
    valueAt k A ((FundamentalGroupoid.map (DiscConfiguration.drop r).precomp).obj x) ≅
      valueAt k A x ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.addUnit A r) :=
  NatIso.ofComponents (fun σ => (σ.cocone.unit r).app x)
    fun f => (congr_app (f.unit_comm r) x).symm

/-- Transport of forgetting. -/
theorem unitNatIso_naturality {r : ℕ} {x y : FundamentalGroupoid (DiscEmbeddings o (r + 1))}
    (p : x ⟶ y) :
    transportNatIso k A ((FundamentalGroupoid.map (DiscConfiguration.drop r).precomp).map p) ≪≫
        unitNatIso k A r y =
      unitNatIso k A r x ≪≫ Functor.isoWhiskerRight (transportNatIso k A p) _ :=
  Iso.ext (NatTrans.ext (funext fun σ => (σ.cocone.unit r).hom.naturality p))

/-- An only entry. -/
def entry : A ⥤ (Fin 1 → A) :=
  DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem entry_obj_zero (a : A) : (entry A).obj a (0 : Fin 1) = a := by
  simp [entry, DiscTuple.update]

/-- A tuple of one entry is that entry. -/
def entryEvalIso : Pi.eval (fun _ : Fin 1 => A) 0 ⋙ entry A ≅ 𝟭 (Fin 1 → A) :=
  NatIso.ofComponents
    (fun X => Pi.isoMk fun i => eqToIso (by rw [Fin.fin_one_eq_zero i]; exact entry_obj_zero A _))
    fun f => funext fun i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      change (DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).map (f 0) 0 ≫ _ = _ ≫ f 0
      simp [DiscTuple.update]
      erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The tensor product of one entry. -/
def tensorOneIso : DiscTuple.tensor A 1 ≅ Pi.eval (fun _ : Fin 1 => A) 0 :=
  NatIso.ofComponents (fun _ => ρ_ _) fun f =>
    show (f 0 ⊗ₘ 𝟙 (𝟙_ A)) ≫ _ = _ by rw [tensorHom_id]; exact rightUnitor_naturality _

variable [IsLocallyPresentable.{v} A] (e₁ : DiscEmbeddings o 1)

/-- The value at the disc, as a functor of the object in it. -/
abbrev valueOne : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o ⥤ A ⥤ (ModuleCat.{v} k)ᵒᵖ :=
  valueAt k A ⟨e₁⟩ ⋙ (Functor.whiskeringLeft _ _ _).obj (entry A)

theorem valueOne_mem_essImage (σ : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o) :
    (linearYonedaOp k A).essImage ((valueOne k A e₁).obj σ) :=
  have := σ.cocone.preservesColimits e₁ (fun _ => 𝟙_ A) 0
  have := σ.cocone.additive e₁ (fun _ => 𝟙_ A) 0
  have := σ.cocone.linear e₁ (fun _ => 𝟙_ A) 0
  DiscTuple.mem_essImage_linearYonedaOp
    (DiscTuple.update (fun _ => 𝟙_ A) 0 ⋙ (σ.cocone.value 1).obj ⟨e₁⟩)

/-- The object which represents the value at the disc, contravariantly in the cocone. -/
def object : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o ⥤ Aᵒᵖ :=
  Functor.essImage.liftFunctor (valueOne k A e₁) (linearYonedaOp k A)
    (valueOne_mem_essImage k A e₁)

/-- The value at the disc is the module of maps into the representing object. -/
def objectIso : object k A e₁ ⋙ linearYonedaOp k A ≅ valueOne k A e₁ :=
  Functor.essImage.liftFunctorCompIso _ _ _

/-- Standard families of discs, split off from one disc. -/
def standard : ∀ r, FundamentalGroupoid (DiscEmbeddings o r)
  | 0 => (FundamentalGroupoid.map (DiscConfiguration.drop 0).precomp).obj ⟨e₁⟩
  | 1 => ⟨e₁⟩
  | r + 2 => (FundamentalGroupoid.map (DiscConfiguration.pair r).precomp).obj (standard (r + 1))

/-- The normal form at the one disc. -/
def normalFormOne : valueAt k A ⟨e₁⟩ ≅ object k A e₁ ⋙ DiscTuple.tensorYoneda k A 1 :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (valueAt k A ⟨e₁⟩)
      (Functor.whiskeringLeftObjIdIso.symm ≪≫
        (Functor.whiskeringLeft _ _ _).mapIso (entryEvalIso A).symm) ≪≫
    Functor.isoWhiskerRight (objectIso k A e₁).symm
      ((Functor.whiskeringLeft _ _ _).obj (Pi.eval (fun _ : Fin 1 => A) 0)) ≪≫
    Functor.isoWhiskerLeft (object k A e₁ ⋙ linearYonedaOp k A)
      ((Functor.whiskeringLeft _ _ _).mapIso (tensorOneIso A).symm)

/-- The normal form at the standard families. -/
def normalFormStandard :
    ∀ r, valueAt k A (standard e₁ r) ≅ object k A e₁ ⋙ DiscTuple.tensorYoneda k A r
  | 0 => unitNatIso k A 0 ⟨e₁⟩ ≪≫ Functor.isoWhiskerRight (normalFormOne k A e₁) _ ≪≫
      Functor.isoWhiskerLeft (object k A e₁)
        (DiscTuple.tensorYonedaCompIso _ (DiscTuple.tensorAddUnitIso 0))
  | 1 => normalFormOne k A e₁
  | r + 2 => fuseNatIso k A r _ ≪≫ Functor.isoWhiskerRight (normalFormStandard (r + 1)) _ ≪≫
      Functor.isoWhiskerLeft (object k A e₁)
        (DiscTuple.tensorYonedaCompIso _ (DiscTuple.tensorMergeIso r))

variable [∀ r, PathConnectedSpace (DiscEmbeddings o r)]

open scoped Classical in
/-- A chosen isotopy to the standard family, the constant one at the standard family itself. -/
def pathToStandard {r : ℕ} (x : FundamentalGroupoid (DiscEmbeddings o r)) : x ⟶ standard e₁ r :=
  if h : x = standard e₁ r then eqToHom h
  else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x.as (standard e₁ r).as)

theorem pathToStandard_standard (r : ℕ) : pathToStandard e₁ (standard e₁ r) = 𝟙 _ := by
  simp [pathToStandard]

/-- The values in normal form. -/
def normalForm {r : ℕ} (x : FundamentalGroupoid (DiscEmbeddings o r)) :
    valueAt k A x ≅ object k A e₁ ⋙ DiscTuple.tensorYoneda k A r :=
  transportNatIso k A (pathToStandard e₁ x) ≪≫ normalFormStandard k A e₁ r

omit [∀ r, PathConnectedSpace (DiscEmbeddings o r)] in
/-- There is one isotopy class between families of no discs. -/
theorem hom_eq_of_empty {x y : FundamentalGroupoid (DiscEmbeddings o 0)} (p q : x ⟶ y) : p = q := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => Subsingleton.elim _ _))

/-- Forgetting the only disc is the identity in normal form. -/
theorem unit_normalForm (x : FundamentalGroupoid (DiscEmbeddings o 1)) :
    unitNatIso k A 0 x ≪≫ Functor.isoWhiskerRight (normalForm k A e₁ x) _ ≪≫
        Functor.isoWhiskerLeft (object k A e₁)
          (DiscTuple.tensorYonedaCompIso _ (DiscTuple.tensorAddUnitIso 0)) =
      normalForm k A e₁ ((FundamentalGroupoid.map (DiscConfiguration.drop 0).precomp).obj x) := by
  have h := unitNatIso_naturality k A (pathToStandard e₁ x)
  rw [hom_eq_of_empty ((FundamentalGroupoid.map (DiscConfiguration.drop 0).precomp).map
    (pathToStandard e₁ x)) (pathToStandard e₁ _)] at h
  refine Iso.ext ?_
  have h' := congrArg Iso.hom h
  simp only [normalForm, normalFormStandard, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom] at h' ⊢
  erw [Iso.trans_hom, Iso.trans_hom, Functor.whiskerRight_comp, Category.assoc, ← reassoc_of% h']
  rfl

end Canon.ModuleCocone

end
