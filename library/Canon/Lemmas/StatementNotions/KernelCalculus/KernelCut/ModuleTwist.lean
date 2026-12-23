/-
The total external product with a sheaf in degree zero keeps twists.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelCut.PullTensorAugmentation
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelShift.TwistShift

/-!
# The total external product with a sheaf in degree zero keeps twists

The identification of the total external product with a sheaf `P` in degree zero with the external
product with `P`, term by term, carries the twist of the first complex to the twist of each term.
Each step is proved for functor variables or is a comparison of two terms of one shape, so that the
kernel never unfolds the external product.

## Main results

* `KernelCalculus.KhovanovStudies.KernelCut.ι_externalTotalModule_hom`
* `KernelCalculus.KhovanovStudies.KernelCut.externalTotalModule_twist`
-/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelCut

section Generic

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  {G₁ : C₁ ⥤ C₁} [G₁.Additive] {G₂ : C₂ ⥤ C₂} [G₂.Additive] {H : D ⥤ D} [H.Additive]
  (e : G₁ ⋙ F ⋙ (Functor.whiskeringLeft _ _ _).obj G₂ ≅
    F ⋙ (Functor.whiskeringRight _ _ _).obj H)
  (z : G₂ ≅ 𝟭 C₂) [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]

/-- An identification `Θ` of the total complex with a complex in degree zero with the bifunctor
takes the transport of the total complex to the transport `t` of each term. -/
theorem transport_single_comp [HasZeroObject C₂] (P : C₂) [(F.flip.obj P).Additive]
    (T : CochainComplex C₁ ℤ ⥤ CochainComplex C₂ ℤ ⥤ CochainComplex D ℤ)
    (hT : T = F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ)))
    (τ : G₁.mapHomologicalComplex (up ℤ) ⋙ T ≅
      T ⋙ (Functor.whiskeringRight _ _ _).obj (H.mapHomologicalComplex (up ℤ)))
    (hτ : HEq τ (KernelShift.transportLeftIso e z))
    (Θ : T.flip.obj ((HomologicalComplex.single C₂ (up ℤ) 0).obj P) ≅
      (F.flip.obj P).mapHomologicalComplex (up ℤ))
    (hΘ : ∀ (K : CochainComplex C₁ ℤ) (n : ℤ) (h : π (up ℤ) (up ℤ) (up ℤ) (n, 0) = n),
      HomologicalComplex₂.ιTotal
          (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj
            ((HomologicalComplex.single C₂ (up ℤ) 0).obj P)) (up ℤ) n 0 n h ≫
        eqToHom (by rw [hT]; rfl) ≫ (Θ.hom.app K).f n =
      (F.obj (K.X n)).map (HomologicalComplex.singleObjXSelf (up ℤ) 0 P).hom)
    (t : G₁ ⋙ F.flip.obj P ⟶ F.flip.obj P ⋙ H)
    (ht : ∀ M, t.app M = (F.obj (G₁.obj M)).map (z.inv.app P) ≫ (e.hom.app M).app P)
    (K : CochainComplex C₁ ℤ) :
    (τ.hom.app K).app ((HomologicalComplex.single C₂ (up ℤ) 0).obj P) ≫
      (H.mapHomologicalComplex (up ℤ)).map (Θ.hom.app K) =
    Θ.hom.app ((G₁.mapHomologicalComplex (up ℤ)).obj K) ≫
      (NatTrans.mapHomologicalComplex t (up ℤ)).app K := by
  subst hT
  obtain rfl := eq_of_heq hτ
  let L := (HomologicalComplex.single C₂ (up ℤ) 0).obj P
  let s : L.X 0 ⟶ P := (HomologicalComplex.singleObjXSelf (up ℤ) 0 P).hom
  have hΘ' (K : CochainComplex C₁ ℤ) (n : ℤ) (h) :
      HomologicalComplex₂.ιTotal (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L)
        (up ℤ) n 0 n h ≫ (Θ.hom.app K).f n = (F.obj (K.X n)).map s :=
    (congrArg (_ ≫ ·) (Category.id_comp _).symm).trans (hΘ K n h)
  refine HomologicalComplex.hom_ext _ _ fun n =>
    HomologicalComplex₂.total.hom_ext _ fun p q hpq => ?_
  by_cases hq : q = 0
  swap
  · exact ((F.obj (G₁.obj (K.X p))).map_isZero
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 P q hq)).eq_of_src _ _
  subst hq
  change p + 0 = n at hpq
  obtain rfl : p = n := by omega
  refine (KernelShift.ι_transportLeftIso_hom_assoc e z K L p 0 p hpq
    (H.map ((Θ.hom.app K).f p))).trans ?_
  have he := (e.hom.app (K.X p)).naturality s
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
    Functor.whiskeringRight_obj_obj] at he
  refine (congrArg (fun g => (F.obj (G₁.obj (K.X p))).map (z.inv.app (L.X 0)) ≫
    (e.hom.app (K.X p)).app (L.X 0) ≫ g)
      ((H.map_comp _ _).symm.trans (congrArg H.map (hΘ' K p hpq)))).trans ?_
  erw [← he]
  refine (Functor.map_comp_assoc _ _ _ _).symm.trans ?_
  refine ((congrArg (fun f => (F.obj (G₁.obj (K.X p))).map f ≫ (e.hom.app (K.X p)).app P)
    (z.inv.naturality s).symm).trans (Functor.map_comp_assoc _ _ _ _)).trans ?_
  exact (congrArg₂ (· ≫ ·) (hΘ' ((G₁.mapHomologicalComplex (up ℤ)).obj K) p hpq).symm
    (ht (K.X p)).symm).trans (Category.assoc _ _ _)

/-- The totalisation of a functor that lies in degree zero, on a summand. -/
theorem ι_totalisationIso_singleIso {A D : Type*} [Category A] [Preadditive A] [Category D]
    [Preadditive D] [HasZeroObject D]
    [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
    {Φ : A ⥤ CochainComplex D ℤ} [Φ.PreservesZeroMorphisms] (G : A ⥤ D) [G.PreservesZeroMorphisms]
    (e : Φ ≅ G ⋙ HomologicalComplex.single D (up ℤ) 0) (K : CochainComplex A ℤ) (n : ℤ)
    (h : π (up ℤ) (up ℤ) (up ℤ) (n, 0) = n) :
    HomologicalComplex₂.ιTotal ((Φ.mapHomologicalComplex (up ℤ)).obj K) (up ℤ) n 0 n h ≫
      ((HomologicalComplex₂.totalisationIso e).hom.app K ≫
        (HomologicalComplex₂.totalisationSingleIso G).hom.app K).f n =
      (e.hom.app (K.X n)).f 0 ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 (G.obj (K.X n))).hom := by
  let L := (G.mapHomologicalComplex (up ℤ)).obj K
  refine (congrArg (_ ≫ ·) (HomologicalComplex.comp_f _ _ n)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (HomologicalComplex₂.ιTotal_map _ _ _ (up ℤ) n 0 n h))).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (HomologicalComplex₂.ι_totalDesc ((HomologicalComplex₂.ofRow D).obj L) (c₁₂ := up ℤ)
      (fun p q hpq => HomologicalComplex₂.ofRowDesc L p q n hpq) n 0 h))).trans ?_
  refine congrArg (_ ≫ ·) ((HomologicalComplex₂.ofRowDesc_zero _ n n (add_zero n)).trans ?_)
  exact Category.comp_id _

/-- **On the summands the total complex with an object in degree zero is the bifunctor.** -/
theorem ι_totalModuleIso_hom [HasZeroObject C₂] [HasZeroObject D] (P : C₂)
    [(F.flip.obj P).Additive] (K : CochainComplex C₁ ℤ) (n : ℤ)
    (h : π (up ℤ) (up ℤ) (up ℤ) (n, 0) = n) :
    HomologicalComplex₂.ιTotal
        (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj
          ((HomologicalComplex.single C₂ (up ℤ) 0).obj P)) (up ℤ) n 0 n h ≫
      ((totalModuleIso F P).hom.app K).f n =
    (F.obj (K.X n)).map (HomologicalComplex.singleObjXSelf (up ℤ) 0 P).hom := by
  have e : ((totalModuleIso F P).hom.app K).f n =
      ((HomologicalComplex₂.totalisationIso (rowSingleIso F P)).hom.app K ≫
        (HomologicalComplex₂.totalisationSingleIso (F.flip.obj P)).hom.app K).f n :=
    (HomologicalComplex.comp_f _ _ n).trans (Category.id_comp _)
  have hι := ι_totalisationIso_singleIso (F.flip.obj P) (rowSingleIso F P) K n h
  refine (congrArg (_ ≫ ·) e).trans (hι.trans ?_)
  exact (congrArg (· ≫ _) (HomologicalComplex.singleMapHomologicalComplex_hom_app_self
    (F.obj (K.X n)) (up ℤ) 0 P)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))

end Generic

open _root_.KernelCalculus.AlgebraicGeometry _root_.AlgebraicGeometry
  _root_.KernelCalculus.AlgebraicGeometry.GradedRingDiagram
  _root_.AlgebraicGeometry.GradedRingDiagram

variable {P' : Type} [Preorder P'] {Z : GradedRingDiagram P'}

/-- **On the summands the total external product with a module in degree zero is the external
product.** -/
theorem ι_externalTotalModule_hom (P : Z.Modules) (K : CochainComplex Z.Modules ℤ) (n : ℤ)
    (h : π (up ℤ) (up ℤ) (up ℤ) (n, 0) = n) :
    HomologicalComplex₂.ιTotal
        ((((externalProduct Z Z).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj
          ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P)) (up ℤ) n 0 n h ≫
      ((totalModuleIso (externalProduct Z Z) P).hom.app K).f n =
    ((externalProduct Z Z).obj (K.X n)).map
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 P).hom :=
  ι_totalModuleIso_hom (F := externalProduct Z Z) P K n h

/-- The twist of the total external product in the first variable. -/
def externalTotalTwistLeft (m : ℤ) :
    (Z.twist m).mapHomologicalComplex (up ℤ) ⋙ externalTotal Z Z ≅
      externalTotal Z Z ⋙ (Functor.whiskeringRight _ _ _).obj
        (((Z.prod Z).twist m).mapHomologicalComplex (up ℤ)) :=
  KernelShift.transportLeftIso (externalProductTwistIso Z Z (add_zero m))
    (twistZeroFunctorIso (X := Z))

/-- The generic statement for the external product, the total one and its twist being variables. -/
theorem twist_of_transport (P : Z.Modules) (m : ℤ)
    (T : CochainComplex Z.Modules ℤ ⥤ CochainComplex Z.Modules ℤ ⥤
      CochainComplex (Z.prod Z).Modules ℤ)
    (hT : T = (externalProduct Z Z).mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor (Z.prod Z).Modules (up ℤ) (up ℤ) (up ℤ)))
    (τ : (Z.twist m).mapHomologicalComplex (up ℤ) ⋙ T ≅
      T ⋙ (Functor.whiskeringRight _ _ _).obj (((Z.prod Z).twist m).mapHomologicalComplex (up ℤ)))
    (hτ : HEq τ (KernelShift.transportLeftIso
      (externalProductTwistIso Z Z (add_zero m)) (twistZeroFunctorIso (X := Z))))
    (Θ : T.flip.obj ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P) ≅
      ((externalProduct Z Z).flip.obj P).mapHomologicalComplex (up ℤ))
    (hΘ : ∀ (K : CochainComplex Z.Modules ℤ) (n : ℤ) (h : π (up ℤ) (up ℤ) (up ℤ) (n, 0) = n),
      HomologicalComplex₂.ιTotal
          ((((externalProduct Z Z).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj
            ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P)) (up ℤ) n 0 n h ≫
        eqToHom (by rw [hT]; rfl) ≫ (Θ.hom.app K).f n =
      ((externalProduct Z Z).obj (K.X n)).map (HomologicalComplex.singleObjXSelf (up ℤ) 0 P).hom)
    (t : Z.twist m ⋙ (externalProduct Z Z).flip.obj P ⟶
      (externalProduct Z Z).flip.obj P ⋙ (Z.prod Z).twist m)
    (ht : ∀ M, t.app M = ((externalProduct Z Z).obj ((Z.twist m).obj M)).map
        (twistZeroFunctorIso.inv.app P) ≫
      ((externalProductTwistIso Z Z (add_zero m)).hom.app M).app P)
    (K : CochainComplex Z.Modules ℤ) :
    (τ.hom.app K).app ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P) ≫
      (((Z.prod Z).twist m).mapHomologicalComplex (up ℤ)).map (Θ.hom.app K) =
    Θ.hom.app (((Z.twist m).mapHomologicalComplex (up ℤ)).obj K) ≫
      (NatTrans.mapHomologicalComplex t (up ℤ)).app K :=
  transport_single_comp (externalProductTwistIso Z Z (add_zero m)) (twistZeroFunctorIso (X := Z)) P
    T hT τ hτ Θ hΘ t ht K

/-- **The total external product with a module in degree zero keeps twists**, `t` being the twist
of the external product with the module. -/
theorem externalTotalModule_twist (P : Z.Modules) (m : ℤ)
    (t : Z.twist m ⋙ (externalProduct Z Z).flip.obj P ⟶
      (externalProduct Z Z).flip.obj P ⋙ (Z.prod Z).twist m)
    (ht : ∀ M, t.app M = ((externalProduct Z Z).obj ((Z.twist m).obj M)).map
        (twistZeroFunctorIso.inv.app P) ≫
      ((externalProductTwistIso Z Z (add_zero m)).hom.app M).app P)
    (K : CochainComplex Z.Modules ℤ) :
    ((externalTotalTwistLeft (Z := Z) m).hom.app K).app
        ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P) ≫
      (((Z.prod Z).twist m).mapHomologicalComplex (up ℤ)).map
        ((totalModuleIso (externalProduct Z Z) P).hom.app K) =
    (totalModuleIso (externalProduct Z Z) P).hom.app
      (((Z.twist m).mapHomologicalComplex (up ℤ)).obj K) ≫
      (NatTrans.mapHomologicalComplex t (up ℤ)).app K :=
  twist_of_transport P m (externalTotal Z Z) rfl (externalTotalTwistLeft (Z := Z) m)
    HEq.rfl (totalModuleIso (externalProduct Z Z) P)
    (fun K n h => (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (ι_externalTotalModule_hom P K n h)) t ht K

end KernelCalculus.KhovanovStudies.KernelCut

end
