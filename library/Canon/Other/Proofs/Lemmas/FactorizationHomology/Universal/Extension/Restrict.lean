import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.Lift
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Transformations

/-!
# Restriction of cocones to an open subsurface

A cocone on a surface restricts to every open subsurface. When every family of discs, and every
isotopy between families, can be moved into the subsurface, restriction is fully faithful and its
image consists of the cocones which identify the isotopies identified in the surface.

## Main definitions

* `Canon.DiscCocone.restrictOpen`: the restricted cocone.
* `Canon.DiscCocone.restrictOpenFunctor`: restriction on transformations.
* `Canon.DiscCocone.extendRestrictIso`: an extended cocone restricts to the given one.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE uM

variable {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {U : Set M} (hU : IsOpen U)

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]

namespace DiscCocone

/-- The values on an open subsurface of values on the surface. -/
abbrev restrictValue (V : DiscValue A E o) : DiscValue A E (o.restrict hU) :=
  fun r => DiscEmbeddings.openFunctor hU r ⋙ V r

/-- A comparison of values along a configuration of smaller discs, on an open subsurface. -/
def restrictComparison (V : DiscValue A E o) {s r n : ℕ} (c : DiscConfiguration s r)
    (F : ((Fin s → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E)) (F' : ((Fin r → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E))
    (α : FundamentalGroupoid.map c.precomp ⋙ V s ⋙ F ≅ V r ⋙ F') :
    FundamentalGroupoid.map c.precomp ⋙ restrictValue hU V s ⋙ F ≅ restrictValue hU V r ⋙ F' :=
  NatIso.ofComponents (fun x => α.app ((DiscEmbeddings.openFunctor hU r).obj x)) fun f =>
    (congrArg (fun g => F.map ((V s).map g) ≫ _)
      (DiscEmbeddings.openFunctor_map_precomp hU c f)).trans
      (α.hom.naturality ((DiscEmbeddings.openFunctor hU r).map f))

omit [Preadditive A] [Linear k A] [Preadditive E] [Linear k E] [BalancedBraided A]
  [BraidedCategory A] [MonoidalCategory A] in
theorem restrictValue_cast (V : DiscValue A E o) {r : ℕ} {e e' : DiscEmbeddings (o.restrict hU) r}
    {X X' : Fin r → A} (he : e = e') (hX : X = X') :
    (restrictValue hU V).cast he hX = V.cast (congrArg (DiscEmbeddings.includeOpen hU) he) hX := by
  subst he hX
  rfl

omit [Preadditive A] [Linear k A] [Preadditive E] [Linear k E] [BalancedBraided A]
  [BraidedCategory A] [MonoidalCategory A] in
theorem restrictValue_transportMotion (V : DiscValue A E o) {s r : ℕ} (m : DiscMotion s r)
    (e : DiscEmbeddings (o.restrict hU) r) {x y : DiscEmbeddings (o.restrict hU) s}
    (hx : (m.config 0).precomp e = x) (hy : (m.config 1).precomp e = y) (X : Fin s → A) :
    (restrictValue hU V).transportMotion m e hx hy X =
      V.transportMotion m (DiscEmbeddings.includeOpen hU e)
        (congrArg (DiscEmbeddings.includeOpen hU) hx)
        (congrArg (DiscEmbeddings.includeOpen hU) hy) X :=
  Iso.ext (congr_app (congrArg (fun p => (V s).map
    (X := ⟨DiscEmbeddings.includeOpen hU x⟩) (Y := ⟨DiscEmbeddings.includeOpen hU y⟩)
    (Path.Homotopic.Quotient.mk p)) (Path.ext rfl)) X)

/-- A cocone on a surface restricted to an open subsurface. -/
def restrictOpen (σ : DiscCocone k A E o) : DiscCocone k A E (o.restrict hU) where
  value := restrictValue hU σ.value
  relabel g := restrictComparison hU σ.value (DiscConfiguration.relabel g) _ (𝟭 _) (σ.relabel g)
  fuse r := restrictComparison hU σ.value (DiscConfiguration.pair r) (𝟭 _) _ (σ.fuse r)
  unit r := restrictComparison hU σ.value (DiscConfiguration.drop r) (𝟭 _) _ (σ.unit r)
  preservesColimits e := σ.preservesColimits (DiscEmbeddings.includeOpen hU e)
  additive e := σ.additive (DiscEmbeddings.includeOpen hU e)
  linear e := σ.linear (DiscEmbeddings.includeOpen hU e)
  relabel_one e X := by
    refine Eq.trans ?_ ((σ.relabel_one (DiscEmbeddings.includeOpen hU e) X).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  relabel_mul g g' e X := by
    refine Eq.trans ?_ ((σ.relabel_mul g g' (DiscEmbeddings.includeOpen hU e) X).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  fuse_relabel g e X := by
    refine Eq.trans ?_ ((σ.fuse_relabel g (DiscEmbeddings.includeOpen hU e) X).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  unit_relabel g e X := by
    refine Eq.trans ?_ ((σ.unit_relabel g (DiscEmbeddings.includeOpen hU e) X).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  fuse_fuse e a b c d T := by
    refine Eq.trans ?_
      ((σ.fuse_fuse (DiscEmbeddings.includeOpen hU e) a b c d T).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  unit_unit e T := by
    refine Eq.trans ?_ ((σ.unit_unit (DiscEmbeddings.includeOpen hU e) T).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  fuse_unit e a b T := by
    refine Eq.trans ?_ ((σ.fuse_unit (DiscEmbeddings.includeOpen hU e) a b T).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  fuse_assoc e a b c T := by
    refine Eq.trans ?_ ((σ.fuse_assoc (DiscEmbeddings.includeOpen hU e) a b c T).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  fuse_unit_left e a T := by
    refine Eq.trans ?_ ((σ.fuse_unit_left (DiscEmbeddings.includeOpen hU e) a T).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  fuse_unit_right e a T := by
    refine Eq.trans ?_
      ((σ.fuse_unit_right (DiscEmbeddings.includeOpen hU e) a T).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  fuse_braiding e a b T := by
    refine Eq.trans ?_
      ((σ.fuse_braiding (DiscEmbeddings.includeOpen hU e) a b T).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl
  turn_twist e a T := by
    refine Eq.trans ?_ ((σ.turn_twist (DiscEmbeddings.includeOpen hU e) a T).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine congrArg₂ (fun f g => f ≪≫ g) ?_ ?_
      | exact restrictValue_cast hU _ _ _
      | exact restrictValue_transportMotion hU _ _ _ _ _ _
      | exact rfl

/-- Restricted values identify the isotopies identified in the surface. -/
theorem respectsInclusion_restrictOpen (σ : DiscCocone k A E o) :
    (σ.restrictOpen hU).RespectsInclusion hU := fun r _ _ _ _ h => congrArg (σ.value r).map h

/-- Restriction of transformations of cocones. -/
def restrictOpenFunctor : DiscCoconeCat k A E o ⥤ DiscCoconeCat k A E (o.restrict hU) where
  obj σ := ⟨σ.cocone.restrictOpen hU⟩
  map {σ σ'} f :=
    { app := fun r => Functor.whiskerLeft (DiscEmbeddings.openFunctor hU r) (f.app r)
      relabel_comm := fun g => by
        ext x X
        exact congr_app (congr_app (f.relabel_comm g)
          ((DiscEmbeddings.openFunctor hU _).obj x)) X
      fuse_comm := fun r => by
        ext x X
        exact congr_app (congr_app (f.fuse_comm r)
          ((DiscEmbeddings.openFunctor hU _).obj x)) X
      unit_comm := fun r => by
        ext x X
        exact congr_app (congr_app (f.unit_comm r)
          ((DiscEmbeddings.openFunctor hU _).obj x)) X }
  map_id _ := DiscCocone.Transformation.ext (funext fun _ => rfl)
  map_comp _ _ := DiscCocone.Transformation.ext (funext fun _ => rfl)

variable [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).EssSurj]

instance restrictOpenFunctor_faithful :
    (restrictOpenFunctor (k := k) (A := A) (E := E) (o := o) hU).Faithful where
  map_injective {_ _} _ _ h := DiscCocone.Transformation.ext (funext fun r =>
    (DiscEmbeddings.openFunctor hU r).natTrans_ext_of_essSurj fun x =>
      congr_app (congr_fun (congrArg DiscCocone.Transformation.app h) r) x)

variable [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).Full]

instance restrictOpenFunctor_full :
    (restrictOpenFunctor (k := k) (A := A) (E := E) (o := o) hU).Full where
  map_surjective {σ σ'} f := by
    refine ⟨{ app := fun r => (DiscEmbeddings.openFunctor hU r).descendTrans (f.app r)
              relabel_comm := fun g => ?_
              fuse_comm := fun r => ?_
              unit_comm := fun r => ?_ },
      DiscCocone.Transformation.ext (funext fun r => ?_)⟩
    · refine (DiscEmbeddings.openFunctor hU _).natTrans_ext_of_essSurj fun x => ?_
      refine ((congrArg ((σ.cocone.relabel g).hom.app _ ≫ ·)
        (Functor.descendTrans_app_obj _ _ x)).trans (congr_app (f.relabel_comm g) x)).trans ?_
      exact congrArg
        (fun t => (((Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A g)).map t) ≫ _)
        (Functor.descendTrans_app_obj _ _ ((FundamentalGroupoid.map _).obj x)).symm
    · refine (DiscEmbeddings.openFunctor hU _).natTrans_ext_of_essSurj fun x => ?_
      refine ((congrArg (fun t => (σ.cocone.fuse r).hom.app _ ≫
          ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r)).map t)
        (Functor.descendTrans_app_obj _ _ x)).trans (congr_app (f.fuse_comm r) x)).trans ?_
      exact congrArg (· ≫ _)
        (Functor.descendTrans_app_obj _ _ ((FundamentalGroupoid.map _).obj x)).symm
    · refine (DiscEmbeddings.openFunctor hU _).natTrans_ext_of_essSurj fun x => ?_
      refine ((congrArg (fun t => (σ.cocone.unit r).hom.app _ ≫
          ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r)).map t)
        (Functor.descendTrans_app_obj _ _ x)).trans (congr_app (f.unit_comm r) x)).trans ?_
      exact congrArg (· ≫ _)
        (Functor.descendTrans_app_obj _ _ ((FundamentalGroupoid.map _).obj x)).symm
    · ext x : 2
      exact Functor.descendTrans_app_obj _ _ x

/-- A cancellation at the end of a composite. -/
private theorem comp_comp_cancel {C : Type*} [Category C] {P Q R S : C} {f : P ⟶ S} {a : P ⟶ Q}
    {b : Q ⟶ R} {c : R ⟶ S} {d : S ⟶ R} (hf : f = a ≫ b ≫ c) (hd : c ≫ d = 𝟙 R) :
    f ≫ d = a ≫ b := by
  simp [hf, hd]

/-- A cancellation at the start of a composite. -/
private theorem cancel_comp_comp {C : Type*} [Category C] {P Q R S : C} {f : P ⟶ S} {a : P ⟶ Q}
    {b : Q ⟶ R} {c : R ⟶ S} {i : Q ⟶ P} (hf : f = a ≫ b ≫ c) (hi : i ≫ a = 𝟙 Q) :
    i ≫ f = b ≫ c := by
  simp [hf, reassoc_of% hi]

variable {hU} {τ : DiscCocone k A E (o.restrict hU)} (hτ : τ.RespectsInclusion hU)

/-- Extended comparisons restrict to the given ones. -/
theorem restrictComm {s r n : ℕ} (c : DiscConfiguration s r)
    (F : ((Fin s → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E)) (F' : ((Fin r → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E))
    (α : FundamentalGroupoid.map c.precomp ⋙ τ.value s ⋙ F ≅ τ.value r ⋙ F')
    (x : FundamentalGroupoid (DiscEmbeddings (o.restrict hU) r)) (X : Fin n → A) :
    ((restrictComparison hU (extendValue hτ) c F F'
          (extendComparison hτ c F F' α)).hom.app x).app X ≫
        (F'.map ((extendIso hτ r).hom.app x)).app X =
      (F.map ((extendIso hτ s).hom.app ((FundamentalGroupoid.map c.precomp).obj x))).app X ≫
        (α.hom.app x).app X :=
  congr_app (comp_comp_cancel (extendComparison_app_hom hτ c F F' α x)
    ((F'.map_comp _ _).symm.trans
      ((congrArg F'.map ((extendIso hτ r).inv_hom_id_app x)).trans (F'.map_id _)))) X

/-- Extended comparisons restrict to the given ones, read backwards. -/
theorem restrictCommInv {s r n : ℕ} (c : DiscConfiguration s r)
    (F : ((Fin s → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E)) (F' : ((Fin r → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E))
    (α : FundamentalGroupoid.map c.precomp ⋙ τ.value s ⋙ F ≅ τ.value r ⋙ F')
    (x : FundamentalGroupoid (DiscEmbeddings (o.restrict hU) r)) (X : Fin n → A) :
    (α.hom.app x).app X ≫ (F'.map ((extendIso hτ r).inv.app x)).app X =
      (F.map ((extendIso hτ s).inv.app ((FundamentalGroupoid.map c.precomp).obj x))).app X ≫
        ((restrictComparison hU (extendValue hτ) c F F'
          (extendComparison hτ c F F' α)).hom.app x).app X :=
  congr_app (cancel_comp_comp (extendComparison_app_hom hτ c F F' α x)
    ((F.map_comp _ _).symm.trans
      ((congrArg F.map ((extendIso hτ s).inv_hom_id_app _)).trans (F.map_id _)))).symm X

/-- An extended cocone restricts to the given one. -/
def extendRestrictIso : (extend hτ).restrictOpen hU ≅ τ where
  hom :=
    { iso := extendIso hτ
      relabel_comm := fun g => by
        ext x X
        exact restrictComm hτ (DiscConfiguration.relabel g) _ (𝟭 _) (τ.relabel g) x X
      fuse_comm := fun r => by
        ext x X
        exact restrictComm hτ (DiscConfiguration.pair r) (𝟭 _) _ (τ.fuse r) x X
      unit_comm := fun r => by
        ext x X
        exact restrictComm hτ (DiscConfiguration.drop r) (𝟭 _) _ (τ.unit r) x X }
  inv :=
    { iso := fun r => (extendIso hτ r).symm
      relabel_comm := fun g => by
        ext x X
        exact restrictCommInv hτ (DiscConfiguration.relabel g) _ (𝟭 _) (τ.relabel g) x X
      fuse_comm := fun r => by
        ext x X
        exact restrictCommInv hτ (DiscConfiguration.pair r) (𝟭 _) _ (τ.fuse r) x X
      unit_comm := fun r => by
        ext x X
        exact restrictCommInv hτ (DiscConfiguration.drop r) (𝟭 _) _ (τ.unit r) x X }
  hom_inv_id := Hom.ext (funext fun r => Iso.self_symm_id _)
  inv_hom_id := Hom.ext (funext fun r => Iso.symm_self_id _)

end DiscCocone

end Canon

end
