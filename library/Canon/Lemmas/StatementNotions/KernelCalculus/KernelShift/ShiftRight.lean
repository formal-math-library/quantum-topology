/-
Shifts of the second variable of derived bifunctors.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransformShiftNatural

/-!
# Shifts of the second variable of derived bifunctors

A shift of the second object comes out of a derived bifunctor when one of the second complex comes
out of the total complexes, and it does so in either order with a shift of the first object by two.
As in `EquivariantSheaf/ExternalShiftRight`, but everything is proved for abelian categories and
only then applied to external products, so that the kernel does not unfold complexes of sheaves.

## Main results

* `KernelCalculus.KhovanovStudies.KernelShift.externalShiftRightIso`
* `KernelCalculus.KhovanovStudies.KernelShift.externalShift_exchange`
-/

open CategoryTheory ComplexShape Limits

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelShift

universe w₁ w₂ w₃

open Functor KernelCalculus.CategoryTheory.Functor

section Lift

variable {A A' B B' D D' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* D] [Category* D'] {Q₁ : A ⥤ A'} {Q₂ : B ⥤ B'} {Q₃ : D ⥤ D'} {S : B ⥤ B} {S' : B' ⥤ B'}
  {T : D ⥤ D} {T' : D' ⥤ D'} {G : A ⥤ B ⥤ D} {G' : A' ⥤ B' ⥤ D'}

/-- A bifunctor lifted along three functors commutes with endofunctors of its second variable that
they respect, on the objects in their images. -/
def whiskeringLeft₂CommRightIso (a : S ⋙ Q₂ ≅ Q₂ ⋙ S')
    (l : (((whiskeringLeft₂ D').obj Q₁).obj Q₂).obj G' ≅ G ⋙ (whiskeringRight _ _ _).obj Q₃)
    (e : G ⋙ (whiskeringLeft _ _ _).obj S ≅ G ⋙ (whiskeringRight _ _ _).obj T)
    (b : T ⋙ Q₃ ≅ Q₃ ⋙ T') :
    (((whiskeringLeft₂ D').obj Q₁).obj Q₂).obj (G' ⋙ (whiskeringLeft _ _ _).obj S') ≅
      (((whiskeringLeft₂ D').obj Q₁).obj Q₂).obj (G' ⋙ (whiskeringRight _ _ _).obj T') :=
  isoWhiskerLeft (Q₁ ⋙ G') ((whiskeringLeft _ _ _).mapIso a.symm) ≪≫
    isoWhiskerRight l ((whiskeringLeft _ _ _).obj S) ≪≫
    isoWhiskerRight e ((whiskeringRight _ _ _).obj Q₃) ≪≫
    isoWhiskerLeft G ((whiskeringRight _ _ _).mapIso b) ≪≫
    isoWhiskerRight l.symm ((whiskeringRight _ _ _).obj T')

end Lift

section Commute

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] {G : A ⥤ B ⥤ D} {S₁ : A ⥤ A}
  {S₂ : B ⥤ B} {T₁ T₂ : D ⥤ D}

/-- Exchanges of `G` with endofunctors of its two variables commute up to `c`. -/
def ExchangesCommute (e₁ : S₁ ⋙ G ≅ G ⋙ (whiskeringRight _ _ _).obj T₁)
    (e₂ : G ⋙ (whiskeringLeft _ _ _).obj S₂ ≅ G ⋙ (whiskeringRight _ _ _).obj T₂)
    (c : T₂ ⋙ T₁ ≅ T₁ ⋙ T₂) : Prop :=
  ∀ K L, (e₁.hom.app K).app (S₂.obj L) ≫ T₁.map ((e₂.hom.app K).app L) ≫
      c.hom.app ((G.obj K).obj L) =
    (e₂.hom.app (S₁.obj K)).app L ≫ T₂.map ((e₁.hom.app K).app L)

end Commute

section Exchange

variable {A A' B B' D D' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* D] [Category* D'] {Q₁ : A ⥤ A'} {Q₂ : B ⥤ B'} {Q₃ : D ⥤ D'} {S₁ : A ⥤ A}
  {S₁' : A' ⥤ A'} {S₂ : B ⥤ B} {S₂' : B' ⥤ B'} {T₁ T₂ : D ⥤ D} {T₁' T₂' : D' ⥤ D'}
  {G : A ⥤ B ⥤ D} {G' : A' ⥤ B' ⥤ D'} [Q₁.EssSurj] [Q₂.EssSurj]

/-- **Exchanges with endofunctors of the two variables commute on a lifted bifunctor** when they
do before lifting. -/
theorem whiskeringLeft₂_exchange (a₁ : S₁ ⋙ Q₁ ≅ Q₁ ⋙ S₁') (a₂ : S₂ ⋙ Q₂ ≅ Q₂ ⋙ S₂')
    (b₁ : T₁ ⋙ Q₃ ≅ Q₃ ⋙ T₁') (b₂ : T₂ ⋙ Q₃ ≅ Q₃ ⋙ T₂')
    (l : (((whiskeringLeft₂ D').obj Q₁).obj Q₂).obj G' ≅ G ⋙ (whiskeringRight _ _ _).obj Q₃)
    (e₁ : S₁ ⋙ G ≅ G ⋙ (whiskeringRight _ _ _).obj T₁)
    (e₂ : G ⋙ (whiskeringLeft _ _ _).obj S₂ ≅ G ⋙ (whiskeringRight _ _ _).obj T₂)
    (t : S₁' ⋙ G' ⟶ G' ⋙ (whiskeringRight _ _ _).obj T₁')
    (r : G' ⋙ (whiskeringLeft _ _ _).obj S₂' ⟶ G' ⋙ (whiskeringRight _ _ _).obj T₂')
    (c : T₂ ⋙ T₁ ≅ T₁ ⋙ T₂) (c' : T₂' ⋙ T₁' ⟶ T₁' ⋙ T₂')
    (ht : ∀ K L, (t.app (Q₁.obj K)).app (Q₂.obj L) =
      ((whiskeringLeft₂CommIso a₁ l e₁ b₁).hom.app K).app L)
    (hr : ∀ K L, (r.app (Q₁.obj K)).app (Q₂.obj L) =
      ((whiskeringLeft₂CommRightIso a₂ l e₂ b₂).hom.app K).app L)
    (hc : ∀ Z, b₁.hom.app (T₂.obj Z) ≫ T₁'.map (b₂.hom.app Z) ≫ c'.app (Q₃.obj Z) =
      Q₃.map (c.hom.app Z) ≫ b₂.hom.app (T₁.obj Z) ≫ T₂'.map (b₁.hom.app Z))
    (he : ExchangesCommute e₁ e₂ c)
    (Y : A') (Z : B') :
    (t.app Y).app (S₂'.obj Z) ≫ T₁'.map ((r.app Y).app Z) ≫ c'.app ((G'.obj Y).obj Z) =
      (r.app (S₁'.obj Y)).app Z ≫ T₂'.map ((t.app Y).app Z) := by
  have hY : ∀ {Y Y' : A'} (f : Y ≅ Y') (Z : B'),
      ((t.app Y).app (S₂'.obj Z) ≫ T₁'.map ((r.app Y).app Z) ≫ c'.app ((G'.obj Y).obj Z) =
        (r.app (S₁'.obj Y)).app Z ≫ T₂'.map ((t.app Y).app Z)) →
      (t.app Y').app (S₂'.obj Z) ≫ T₁'.map ((r.app Y').app Z) ≫ c'.app ((G'.obj Y').obj Z) =
        (r.app (S₁'.obj Y')).app Z ≫ T₂'.map ((t.app Y').app Z) := by
    intro Y Y' f Z h
    have h₁ := NatTrans.congr_app (t.naturality f.hom) (S₂'.obj Z)
    have h₂ := congrArg T₁'.map (NatTrans.congr_app (r.naturality f.hom) Z)
    have h₃ := c'.naturality ((G'.map f.hom).app Z)
    have h₄ := NatTrans.congr_app (r.naturality (S₁'.map f.hom)) Z
    have h₅ := congrArg T₂'.map (NatTrans.congr_app (t.naturality f.hom) Z)
    dsimp at h₁ h₂ h₃ h₄ h₅
    simp only [Functor.map_comp] at h₂ h₅
    rw [← cancel_epi ((G'.map (S₁'.map f.hom)).app (S₂'.obj Z)), reassoc_of% h₁, reassoc_of% h₂,
      h₃, reassoc_of% h₄, h₅, reassoc_of% h]
  have hZ : ∀ (Y : A') {Z Z' : B'} (g : Z ≅ Z'),
      ((t.app Y).app (S₂'.obj Z) ≫ T₁'.map ((r.app Y).app Z) ≫ c'.app ((G'.obj Y).obj Z) =
        (r.app (S₁'.obj Y)).app Z ≫ T₂'.map ((t.app Y).app Z)) →
      (t.app Y).app (S₂'.obj Z') ≫ T₁'.map ((r.app Y).app Z') ≫ c'.app ((G'.obj Y).obj Z') =
        (r.app (S₁'.obj Y)).app Z' ≫ T₂'.map ((t.app Y).app Z') := by
    intro Y Z Z' g h
    have h₁ := (t.app Y).naturality (S₂'.map g.hom)
    have h₂ := congrArg T₁'.map ((r.app Y).naturality g.hom)
    have h₃ := c'.naturality ((G'.obj Y).map g.hom)
    have h₄ := (r.app (S₁'.obj Y)).naturality g.hom
    have h₅ := congrArg T₂'.map ((t.app Y).naturality g.hom)
    dsimp at h₁ h₂ h₃ h₄ h₅
    simp only [Functor.map_comp] at h₂ h₅
    rw [← cancel_epi ((G'.obj (S₁'.obj Y)).map (S₂'.map g.hom)), reassoc_of% h₁, reassoc_of% h₂,
      h₃, reassoc_of% h₄, h₅, reassoc_of% h]
  refine hY (Q₁.objObjPreimageIso Y) Z (hZ _ (Q₂.objObjPreimageIso Z) ?_)
  generalize Q₁.objPreimage Y = K
  generalize Q₂.objPreimage Z = L
  have n₁ := (t.app (Q₁.obj K)).naturality (a₂.hom.app L)
  have n₂ := NatTrans.congr_app (r.naturality (a₁.hom.app K)) (Q₂.obj L)
  dsimp at n₁ n₂
  rw [← cancel_epi ((G'.map (a₁.hom.app K)).app (S₂'.obj (Q₂.obj L))),
    ← cancel_epi ((G'.obj (Q₁.obj (S₁.obj K))).map (a₂.hom.app L))]
  have n₃ := (G'.map (a₁.hom.app K)).naturality (a₂.hom.app L)
  dsimp at n₃
  rw [reassoc_of% n₃, reassoc_of% n₁, ht, reassoc_of% n₂, hr, ht, hr]
  dsimp [whiskeringLeft₂CommIso, whiskeringLeft₂CommRightIso]
  have m₂ := b₁.hom.naturality ((e₂.hom.app K).app L)
  have m₃ := b₂.hom.naturality ((e₁.hom.app K).app L)
  have m₄ := c'.naturality ((l.inv.app K).app L)
  have hl₁ : (l.inv.app K).app (S₂.obj L) ≫ (l.hom.app K).app (S₂.obj L) = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id_app]; rfl
  have he' := congrArg Q₃.map (he K L)
  have hcc := hc ((G.obj K).obj L)
  dsimp at m₂ m₃ m₄ he' hcc hl₁ ⊢
  simp only [Functor.map_comp, Category.assoc] at he' hcc ⊢
  have hi₁ : ∀ {W : B'}, (G'.map (a₁.hom.app K)).app W ≫ (G'.map (a₁.inv.app K)).app W = 𝟙 _ := by
    intro W
    rw [← NatTrans.comp_app, ← G'.map_comp, Iso.hom_inv_id_app]
    simp
  have hi₂ : ∀ {W : A'}, (G'.obj W).map (a₂.hom.app L) ≫ (G'.obj W).map (a₂.inv.app L) = 𝟙 _ := by
    intro W
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  have hl₂ : (l.inv.app (S₁.obj K)).app L ≫ (l.hom.app (S₁.obj K)).app L = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id_app]; rfl
  dsimp at hi₁ hi₂ hl₂
  simp only [reassoc_of% hi₁, reassoc_of% hi₂, ← Functor.map_comp_assoc, reassoc_of% hl₁,
    reassoc_of% hl₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% m₂, m₄, reassoc_of% hcc, reassoc_of% he', reassoc_of% m₃]

end Exchange

section Bifunctor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ X₁ : C₁, (F.obj X₁).Additive] [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  (y : ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- **The total complexes of a bifunctor at a shifted second complex.** -/
def mapBifunctorTotalShiftRightIso :
    (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ⋙
        (whiskeringLeft _ _ _).obj (shiftFunctor (CochainComplex C₂ ℤ) y) ≅
      (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ⋙
        (whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex D ℤ) y) :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun L => CochainComplex.mapBifunctorShift₂Iso K L F y)
      fun {L L'} g => HomologicalComplex.hom_ext _ _ fun n =>
        HomologicalComplex₂.total.hom_ext _ fun p q h => by
          simp [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ h (q + y) (n + y) rfl
              rfl,
            CochainComplex.ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ h (q + y) (n + y) rfl
              rfl, HomologicalComplex.XIsoOfEq]
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
            Category.id_comp])
    fun {K K'} f => NatTrans.ext <| funext fun L => HomologicalComplex.hom_ext _ _ fun n =>
      HomologicalComplex₂.total.hom_ext _ fun p q h => by
        simp [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ h (q + y) (n + y) rfl rfl,
          CochainComplex.ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ h (q + y) (n + y) rfl
            rfl,
          HomologicalComplex.XIsoOfEq]
        erw [CategoryTheory.Functor.map_id, Category.id_comp]
        rfl

set_option backward.isDefEq.respectTransparency false in
/-- **A shift by two of the first complex and a shift of the second come out in either order.** -/
theorem mapBifunctorTotalShiftIso_exchange :
    ExchangesCommute (mapBifunctorTotalShiftLeftIso F 2) (mapBifunctorTotalShiftRightIso F y)
      (shiftFunctorComm (CochainComplex D ℤ) y 2) := by
  intro K L
  have h₁ (M : CochainComplex C₂ ℤ) : ((mapBifunctorTotalShiftLeftIso F 2).hom.app K).app M =
      (CochainComplex.mapBifunctorShift₁Iso K M F 2).hom := by
    simp [mapBifunctorTotalShiftLeftIso, mapBifunctorHomologicalComplexShiftLeftIso,
      CochainComplex.mapBifunctorShift₁Iso, HomologicalComplex₂.totalFunctorShiftIso]
  have h₂ (M : CochainComplex C₁ ℤ) : ((mapBifunctorTotalShiftRightIso F y).hom.app M).app L =
      (CochainComplex.mapBifunctorShift₂Iso M L F y).hom := rfl
  have h := congrArg Iso.hom
    (CochainComplex.mapBifunctorShift₁Iso_trans_mapBifunctorShift₂Iso K L F 2 y)
  simp only [Int.negOnePow_even _ (even_two.mul_right y)] at h
  dsimp at h
  simp only [one_smul] at h
  rw [h₁, h₁, h₂, h₂]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  simp only [Category.assoc, ← shiftFunctorComm_symm _ (2 : ℤ) y, Iso.symm_hom]
  erw [Iso.hom_inv_id_app, Category.comp_id]

end Bifunctor

section Derived

variable {A B C : Type*} [Category A] [Category B] [Category C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]
  (T : CochainComplex A ℤ ⥤ CochainComplex B ℤ ⥤ CochainComplex C ℤ)
  (E : DerivedCategory A ⥤ DerivedCategory B ⥤ DerivedCategory C)
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E]

/-- A shift of the second object, on the classes of complexes. -/
def derivedShiftRightIso {y : ℤ}
    (e₂ : T ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (CochainComplex B ℤ) y) ≅
      T ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) y)) :
    E ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory B) y) ≅
      E ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) y) :=
  let F := (((whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
    (E ⋙ (whiskeringRight _ _ _).obj (shiftFunctor _ y))
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
      F (E ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory B) y)) :=
    ⟨whiskeringLeft₂CommRightIso ((DerivedCategory.Q (C := B)).commShiftIso y)
      (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
        (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E)
      e₂ ((DerivedCategory.Q (C := C)).commShiftIso y)⟩
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
      F (E ⋙ (whiskeringRight _ _ _).obj (shiftFunctor _ y)) :=
    ⟨Iso.refl _⟩
  Localization.lift₂NatIso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    F F _ _ (Iso.refl F)

/-- On the classes of complexes the shift of the second object is that of the total complexes. -/
theorem derivedShiftRightIso_hom_app_app {y : ℤ}
    (e₂ : T ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (CochainComplex B ℤ) y) ≅
      T ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) y))
    (K : CochainComplex A ℤ) (L : CochainComplex B ℤ) :
    ((derivedShiftRightIso T E e₂).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      ((whiskeringLeft₂CommRightIso ((DerivedCategory.Q (C := B)).commShiftIso y)
        (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
          (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
          (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E)
        e₂ ((DerivedCategory.Q (C := C)).commShiftIso y)).hom.app K).app L := by
  rw [derivedShiftRightIso]
  dsimp only [Localization.lift₂NatIso, Iso.refl_hom]
  rw [Localization.lift₂NatTrans_app_app]
  dsimp [Localization.Lifting₂.iso]
  simp

/-- A shift of the first object, on the classes of complexes. -/
def derivedShiftLeftIso {s : ℤ} (e₁ : shiftFunctor (CochainComplex A ℤ) s ⋙ T ≅
    T ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) s)) :
    shiftFunctor (DerivedCategory A) s ⋙ E ≅
      E ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) s) :=
  let F := (((whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
    (E ⋙ (whiskeringRight _ _ _).obj (shiftFunctor _ s))
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
      F (shiftFunctor (DerivedCategory A) s ⋙ E) :=
    ⟨whiskeringLeft₂CommIso ((DerivedCategory.Q (C := A)).commShiftIso s)
      (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
        (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E)
      e₁ ((DerivedCategory.Q (C := C)).commShiftIso s)⟩
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
      F (E ⋙ (whiskeringRight _ _ _).obj (shiftFunctor _ s)) :=
    ⟨Iso.refl _⟩
  Localization.lift₂NatIso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    F F _ _ (Iso.refl F)

set_option backward.isDefEq.respectTransparency false in
/-- A shift of the first object by two and a shift of the second come out of a derived bifunctor in
either order when they do on complexes. -/
theorem derivedShiftIso_exchange {y : ℤ}
    (e₁ : shiftFunctor (CochainComplex A ℤ) (2 : ℤ) ⋙ T ≅
      T ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (2 : ℤ)))
    (e₂ : T ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (CochainComplex B ℤ) y) ≅
      T ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) y))
    (he : ExchangesCommute e₁ e₂ (shiftFunctorComm _ y 2))
    (M : DerivedCategory A) (N : DerivedCategory B) :
    ((derivedShiftLeftIso T E e₁).hom.app M).app (N⟦y⟧) ≫
        (((derivedShiftRightIso T E e₂).hom.app M).app N)⟦(2 : ℤ)⟧' ≫
          (shiftFunctorComm _ y 2).hom.app ((E.obj M).obj N) =
      ((derivedShiftRightIso T E e₂).hom.app (M⟦(2 : ℤ)⟧)).app N ≫
        (((derivedShiftLeftIso T E e₁).hom.app M).app N)⟦y⟧' :=
  whiskeringLeft₂_exchange ((DerivedCategory.Q (C := A)).commShiftIso (2 : ℤ))
    ((DerivedCategory.Q (C := B)).commShiftIso y)
    ((DerivedCategory.Q (C := C)).commShiftIso (2 : ℤ))
    ((DerivedCategory.Q (C := C)).commShiftIso y)
    (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
      (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E)
    e₁ e₂ _ _ (shiftFunctorComm _ y 2) (shiftFunctorComm _ y 2).hom
    (fun K L => by
      rw [derivedShiftLeftIso]
      dsimp only [Localization.lift₂NatIso, Iso.refl_hom]
      rw [Localization.lift₂NatTrans_app_app]
      dsimp [Localization.Lifting₂.iso]
      simp)
    (derivedShiftRightIso_hom_app_app T E e₂)
    (fun Z => by simp [Functor.map_shiftFunctorComm_hom_app, ← Functor.map_comp])
    he M N

end Derived

section External

open _root_.KernelCalculus.AlgebraicGeometry _root_.AlgebraicGeometry GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)
  (y : ℤ)

/-- The total external product with a shifted second complex. -/
def totalShiftRightIso :
    externalTotal X Y ⋙ (Functor.whiskeringLeft _ _ _).obj (shiftFunctor _ y) ≅
      externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y) :=
  mapBifunctorTotalShiftRightIso (externalProduct X Y) y

/-- **The derived external product with a shifted second object**, natural in both variables. -/
def externalShiftRightIso :
    derivedExternalProduct X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory Y.Modules) y) ≅
      derivedExternalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y) :=
  derivedShiftRightIso (externalTotal X Y) (derivedExternalProduct X Y)
    (totalShiftRightIso X Y y)

/-- **A shift by two of the first object and a shift of the second come out in either order.** -/
theorem externalShift_exchange (M : DerivedCategory X.Modules) (N : DerivedCategory Y.Modules) :
    ((derivedExternalProductShiftLeftIso X Y 2).hom.app M).app (N⟦y⟧) ≫
        (((externalShiftRightIso X Y y).hom.app M).app N)⟦(2 : ℤ)⟧' ≫
          (shiftFunctorComm _ y 2).hom.app (((derivedExternalProduct X Y).obj M).obj N) =
      ((externalShiftRightIso X Y y).hom.app (M⟦(2 : ℤ)⟧)).app N ≫
        (((derivedExternalProductShiftLeftIso X Y 2).hom.app M).app N)⟦y⟧' := by
  have hl : derivedShiftLeftIso (externalTotal X Y) (derivedExternalProduct X Y)
      (externalTotalShiftLeftIso X Y 2) = derivedExternalProductShiftLeftIso X Y 2 := rfl
  have h := derivedShiftIso_exchange (externalTotal X Y) (derivedExternalProduct X Y)
    (externalTotalShiftLeftIso X Y 2) (totalShiftRightIso X Y y)
    (mapBifunctorTotalShiftIso_exchange (externalProduct X Y) y) M N
  rw [hl] at h
  exact h

end External

end KernelCalculus.KhovanovStudies.KernelShift

end
