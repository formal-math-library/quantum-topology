/-
Shifts of external products with a fixed object.
-/
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelTransform.Steps
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.Exactness
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.SingleExternal

/-!
# Shifts of external products with a fixed object

With the second variable fixed at a complex, the derived external product is induced by a
totalisation, and a map of fixed complexes by a natural map of totalisations, which commutes with
shifts.  As every map of fixed objects is a fraction of maps of complexes, external products,
tensor products and transforms with a map of the fixed objects commute with shifts, and so does
the comparison with the totalisation.

The comparisons are made for bifunctors of abelian categories in general and applied to external
products by their names, so that complexes of sheaves are never compared by unfolding.

## Main results

* `KernelCalculus.KhovanovStudies.KernelTransform.externalInduced`, with `maps_externalMap`
* `KernelCalculus.KhovanovStudies.KernelTransform.commShift_fourierMukai_map`
-/

open CategoryTheory KernelCalculus.CategoryTheory Category Limits ComplexShape AlgebraicGeometry
  GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelTransform

open _root_.KhovanovStudies.KernelTransform

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

section Rows

variable {A₁ A₂ B : Type*} [Category* A₁] [Preadditive A₁] [Category* A₂] [Preadditive A₂]
  [Category* B] [Preadditive B] [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {F : A₁ ⥤ A₂ ⥤ B} [F.Additive] [∀ M : A₁, (F.obj M).Additive] {L L' : CochainComplex A₂ ℤ}
  {Φ Φ' : A₁ ⥤ CochainComplex B ℤ} [Φ.PreservesZeroMorphisms] [Φ'.PreservesZeroMorphisms]

/-- A map of functors to complexes that is, row by row, a bifunctor at a map of complexes. -/
theorem totalisationMap_eq {T : CochainComplex A₁ ℤ ⥤ CochainComplex A₂ ℤ ⥤ CochainComplex B ℤ}
    (hT : F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)) = T)
    (f : L ⟶ L') (τ : Φ ⟶ Φ')
    {c : ∀ M j, (Φ.obj M).X j ≅ (F.obj M).obj (L.X j)}
    {hd : ∀ M i j, (c M i).hom ≫ (F.obj M).map (L.d i j) = (Φ.obj M).d i j ≫ (c M j).hom}
    {hc : ∀ {M M' : A₁} (f : M ⟶ M') (j : ℤ),
      (Φ.map f).f j ≫ (c M' j).hom = (c M j).hom ≫ (F.map f).app (L.X j)}
    {b : HomologicalComplex₂.totalisation Φ ≅ T.flip.obj L}
    (hb : b = hT ▸ HomologicalComplex₂.totalisationRightIso c hd hc)
    {c' : ∀ M j, (Φ'.obj M).X j ≅ (F.obj M).obj (L'.X j)}
    {hd' : ∀ M i j, (c' M i).hom ≫ (F.obj M).map (L'.d i j) = (Φ'.obj M).d i j ≫ (c' M j).hom}
    {hc' : ∀ {M M' : A₁} (f : M ⟶ M') (j : ℤ),
      (Φ'.map f).f j ≫ (c' M' j).hom = (c' M j).hom ≫ (F.map f).app (L'.X j)}
    {b' : HomologicalComplex₂.totalisation Φ' ≅ T.flip.obj L'}
    (hb' : b' = hT ▸ HomologicalComplex₂.totalisationRightIso c' hd' hc')
    (hτ : ∀ M j, (τ.app M).f j ≫ (c' M j).hom = (c M j).hom ≫ (F.obj M).map (f.f j)) :
    HomologicalComplex₂.totalisationMap τ = b.hom ≫ T.flip.map f ≫ b'.inv := by
  subst hT hb hb'
  refine ((Iso.eq_comp_inv (HomologicalComplex₂.totalisationRightIso c' hd' hc')).2 ?_).trans
    (Category.assoc _ _ _)
  ext K : 2
  refine ((HomologicalComplex₂.totalFunctor _ _ _ (up ℤ)).map_comp _ _).symm.trans ((congrArg
    ((HomologicalComplex₂.totalFunctor _ _ _ (up ℤ)).map) ?_).trans
      ((HomologicalComplex₂.totalFunctor _ _ _ (up ℤ)).map_comp _ _))
  exact HomologicalComplex.hom_ext _ _ fun p => HomologicalComplex.hom_ext _ _ fun q => hτ _ _

end Rows

section Bifunctor

/-- A composite of a comparison with an isomorphism of the fixed objects. -/
theorem commShift_comp_map {D₁ D₂ E : Type*} [Category* D₁] [Category* D₂] [Category* E]
    [HasShift D₁ ℤ] [HasShift E ℤ] {G : D₁ ⥤ E} {T : D₁ ⥤ D₂ ⥤ E} {M N : D₂} [G.CommShift ℤ]
    [(T.flip.obj N).CommShift ℤ] {e : G ≅ T.flip.obj N} {a : G ≅ T.flip.obj M} {i : M ≅ N}
    (h : e = a ≪≫ T.flip.mapIso i) (he : NatTrans.CommShift e.hom ℤ) :
    NatTrans.CommShift (a.hom ≫ T.flip.map i.hom) ℤ := by
  subst h
  exact he

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁] {A₂ : Type u₂} [Category.{v₂} A₂]
  [Abelian A₂] {B : Type u₃} [Category.{v₃} B] [Abelian B]
  [HasDerivedCategory.{w₁} A₁] [HasDerivedCategory.{w₂} A₂] [HasDerivedCategory.{w₃} B]
  {T : CochainComplex A₁ ℤ ⥤ CochainComplex A₂ ℤ ⥤ CochainComplex B ℤ}
  (T' : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory B)
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A₁ (up ℤ)) (HomologicalComplex.quasiIso A₂ (up ℤ))
    (T ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) T']
  {G : DerivedCategory A₁ ⥤ DerivedCategory B} {L : CochainComplex A₂ ℤ}

/-- An isomorphism with a localised bifunctor with one object fixed, lifted from complexes. -/
theorem hom_app_of_eq_lift {S : CochainComplex A₁ ℤ ⥤ CochainComplex B ℤ}
    [Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A₁ (up ℤ))
      (S ⋙ DerivedCategory.Q) G]
    {b : S ≅ T.flip.obj L} {a : G ≅ T'.flip.obj (DerivedCategory.Q.obj L)}
    (ha :
      letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A₁ (up ℤ))
          (T.flip.obj L ⋙ DerivedCategory.Q) (T'.flip.obj (DerivedCategory.Q.obj L)) :=
        Localization.Lifting₂.snd DerivedCategory.Q DerivedCategory.Q
          (HomologicalComplex.quasiIso A₁ (up ℤ)) (HomologicalComplex.quasiIso A₂ (up ℤ))
          (T ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) T' L
      a = Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A₁ (up ℤ))
        (S ⋙ DerivedCategory.Q) (T.flip.obj L ⋙ DerivedCategory.Q) G
        (T'.flip.obj (DerivedCategory.Q.obj L)) (Functor.isoWhiskerRight b DerivedCategory.Q))
    (K : CochainComplex A₁ ℤ) :
    a.hom.app (DerivedCategory.Q.obj K) =
      (Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso A₁ (up ℤ))
          (S ⋙ DerivedCategory.Q) G).hom.app K ≫
        DerivedCategory.Q.map (b.hom.app K) ≫ (Functor.derivedFlipIso T T' L).inv.app K := by
  subst ha
  let _ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A₁ (up ℤ))
      (T.flip.obj L ⋙ DerivedCategory.Q) (T'.flip.obj (DerivedCategory.Q.obj L)) :=
    Localization.Lifting₂.snd DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A₁ (up ℤ)) (HomologicalComplex.quasiIso A₂ (up ℤ))
      (T ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) T' L
  exact Localization.liftNatTrans_app ..

variable [G.CommShift ℤ] {s : Induced G} {b : s.functor ≅ T.flip.obj L}
  {a : G ≅ T'.flip.obj (DerivedCategory.Q.obj L)}

/-- A map of fixed complexes induces its values. -/
theorem Induced.maps_fixed {G' : DerivedCategory A₁ ⥤ DerivedCategory B} [G'.CommShift ℤ]
    {t : Induced G'} {L' : CochainComplex A₂ ℤ} {b' : t.functor ≅ T.flip.obj L'}
    {a' : G' ≅ T'.flip.obj (DerivedCategory.Q.obj L')} (f : L ⟶ L')
    (ha : ∀ K, a.hom.app (DerivedCategory.Q.obj K) = s.iso.hom.app K ≫
      DerivedCategory.Q.map (b.hom.app K) ≫ (Functor.derivedFlipIso T T' L).inv.app K)
    (ha' : ∀ K, a'.hom.app (DerivedCategory.Q.obj K) = t.iso.hom.app K ≫
      DerivedCategory.Q.map (b'.hom.app K) ≫ (Functor.derivedFlipIso T T' L').inv.app K)
    {η : s.functor ⟶ t.functor} (hη : η = Induced.mapOfIso b b' (T.flip.map f)) :
    s.Maps t (a.hom ≫ T'.flip.map (DerivedCategory.Q.map f) ≫ a'.inv) η := by
  subst hη
  exact Induced.maps_conj a a' b b' (Functor.derivedFlipIso T T' L)
    (Functor.derivedFlipIso T T' L') ha ha'
    fun M => ((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A₁ (up ℤ)) (HomologicalComplex.quasiIso A₂ (up ℤ))
      (T ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) T').hom.app M).naturality f

end Bifunctor

section Products

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

variable (X) in
/-- The totalised external product with a fixed complex induces the derived totalisation. -/
def externalTotalInduced (L : CochainComplex Y.Modules ℤ) :
    Induced (HomologicalComplex₂.derivedTotalisation (externalRight (X := X) L)
      (isInvertedBy_externalRight X Y L)) :=
  .ofTotalisation (externalRight (X := X) L) (isInvertedBy_externalRight X Y L)
    (fun q =>
      have := ((externalProduct X Y).flip.obj (L.X q)).preservesFiniteLimits_of_preservesHomology
      preservesFiniteLimits_of_natIso (F := (externalProduct X Y).flip.obj (L.X q))
        (NatIso.ofComponents fun _ => Iso.refl _))
    (fun q =>
      have := ((externalProduct X Y).flip.obj (L.X q)).preservesFiniteColimits_of_preservesHomology
      preservesFiniteColimits_of_natIso (F := (externalProduct X Y).flip.obj (L.X q))
        (NatIso.ofComponents fun _ => Iso.refl _))

attribute [local instance] liftingExternalTotal

variable (X) in
/-- The derived totalisation is the external product with the fixed complex. -/
def externalIso (L : CochainComplex Y.Modules ℤ) :
    HomologicalComplex₂.derivedTotalisation (externalRight (X := X) L)
        (isInvertedBy_externalRight X Y L) ≅
      (derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L) :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (up ℤ))
      ((externalTotal X Y).flip.obj L ⋙ DerivedCategory.Q)
      ((derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L)) :=
    Localization.Lifting₂.snd DerivedCategory.Q DerivedCategory.Q _
      (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) _ _
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (up ℤ))
    (HomologicalComplex₂.totalisation (externalRight L) ⋙ DerivedCategory.Q)
    ((externalTotal X Y).flip.obj L ⋙ DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (externalRightIso L) DerivedCategory.Q)

theorem externalIso_hom_app (L : CochainComplex Y.Modules ℤ) (K : CochainComplex X.Modules ℤ) :
    (externalIso X L).hom.app (DerivedCategory.Q.obj K) =
      (externalTotalInduced X L).iso.hom.app K ≫
        DerivedCategory.Q.map ((externalRightIso L).hom.app K) ≫
          (derivedExternalProductFlipIso X L).inv.app K :=
  hom_app_of_eq_lift (derivedExternalProduct X Y) (a := externalIso X L) rfl K

variable (X) in
/-- A map of fixed complexes gives one of totalised external products. -/
def externalMap {L L' : CochainComplex Y.Modules ℤ} (f : L ⟶ L') :
    (externalTotalInduced X L).functor ⟶ (externalTotalInduced X L').functor :=
  Induced.mapOfTotalisation
    { app := fun M => (((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ)).map f
      naturality := fun _ _ u =>
        ((NatTrans.mapHomologicalComplex ((externalProduct X Y).map u) (up ℤ)).naturality f).symm }

instance commShift_externalMap {L L' : CochainComplex Y.Modules ℤ} (f : L ⟶ L') :
    NatTrans.CommShift (externalMap X f) ℤ :=
  Induced.commShift_mapOfTotalisation _

theorem externalMap_eq {L L' : CochainComplex Y.Modules ℤ} (f : L ⟶ L') :
    externalMap X f = Induced.mapOfIso (s := externalTotalInduced X L)
      (t := externalTotalInduced X L') (externalRightIso L) (externalRightIso L')
      ((externalTotal X Y).flip.map f) :=
  totalisationMap_eq (F := externalProduct X Y) (T := externalTotal X Y) rfl f _
    (hc := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (hc' := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (b := externalRightIso L) rfl (b' := externalRightIso L') rfl
    fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- **A map of fixed complexes induces its external products.** -/
theorem maps_externalMap_totalisation {L L' : CochainComplex Y.Modules ℤ} (f : L ⟶ L') :
    (externalTotalInduced X L).Maps (externalTotalInduced X L')
      ((externalIso X L).hom ≫ (derivedExternalProduct X Y).flip.map (DerivedCategory.Q.map f) ≫
        (externalIso X L').inv) (externalMap X f) :=
  Induced.maps_fixed (derivedExternalProduct X Y) f (externalIso_hom_app L) (externalIso_hom_app L')
    (externalMap_eq f)

/-- Between complexes, external products with a map of fixed objects commute with shifts. -/
theorem commShift_conj {L L' : CochainComplex Y.Modules ℤ}
    (g : DerivedCategory.Q.obj L ⟶ DerivedCategory.Q.obj L') :
    NatTrans.CommShift ((externalIso X L).hom ≫ (derivedExternalProduct X Y).flip.map g ≫
      (externalIso X L').inv) ℤ := by
  obtain ⟨L'', s, _, f, rfl⟩ := DerivedCategory.right_fac g
  have hs := (maps_externalMap_totalisation (X := X) s).commShift
  have hf := (maps_externalMap_totalisation (X := X) f).commShift
  let a := externalIso X L'' ≪≫ (derivedExternalProduct X Y).flip.mapIso
    (asIso (DerivedCategory.Q.map s)) ≪≫ (externalIso X L).symm
  have : NatTrans.CommShift a.hom ℤ := hs
  rw [show (externalIso X L).hom ≫ (derivedExternalProduct X Y).flip.map
      (inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map f) ≫ (externalIso X L').inv =
    a.inv ≫ (externalIso X L'').hom ≫
      (derivedExternalProduct X Y).flip.map (DerivedCategory.Q.map f) ≫ (externalIso X L').inv by
    simp [a]]
  infer_instance

/-- The comparison at the chosen complex commutes with shifts by definition. -/
theorem commShift_externalIso_objPreimage (B : DerivedCategory Y.Modules) :
    NatTrans.CommShift ((externalIso X (DerivedCategory.Q.objPreimage B)).hom ≫
      (derivedExternalProduct X Y).flip.map (DerivedCategory.Q.objObjPreimageIso B).hom) ℤ :=
  commShift_comp_map (e := derivedExternalProductRightIso X Y B) rfl
    (Functor.CommShift.ofIso_compatibility _ ℤ)

/-- **External products with a map of the fixed objects commute with shifts.** -/
theorem commShift_external_map {B B' : DerivedCategory Y.Modules} (g : B ⟶ B') :
    NatTrans.CommShift ((derivedExternalProduct X Y).flip.map g) ℤ := by
  let c (B : DerivedCategory Y.Modules) := externalIso X (DerivedCategory.Q.objPreimage B) ≪≫
    (derivedExternalProduct X Y).flip.mapIso (DerivedCategory.Q.objObjPreimageIso B)
  have hc : ∀ B, NatTrans.CommShift (c B).hom ℤ := fun B => commShift_externalIso_objPreimage B
  have := commShift_conj (X := X) ((DerivedCategory.Q.objObjPreimageIso B).hom ≫ g ≫
    (DerivedCategory.Q.objObjPreimageIso B').inv)
  rw [show (derivedExternalProduct X Y).flip.map g = (c B).inv ≫
      ((externalIso X _).hom ≫ (derivedExternalProduct X Y).flip.map
        ((DerivedCategory.Q.objObjPreimageIso B).hom ≫ g ≫
          (DerivedCategory.Q.objObjPreimageIso B').inv) ≫ (externalIso X _).inv) ≫ (c B').hom by
    simp [c, ← Functor.map_comp]]
  have := hc B
  have := hc B'
  infer_instance

/-- The comparison with the totalisation commutes with shifts. -/
theorem commShift_externalIso (L : CochainComplex Y.Modules ℤ) :
    NatTrans.CommShift (externalIso X L).hom ℤ := by
  let ε := DerivedCategory.Q.objObjPreimageIso (DerivedCategory.Q.obj L)
  have := commShift_conj (X := X) ε.inv
  have := commShift_externalIso_objPreimage (X := X) (DerivedCategory.Q.obj L)
  rw [show (externalIso X L).hom = ((externalIso X L).hom ≫
      (derivedExternalProduct X Y).flip.map ε.inv ≫ (externalIso X _).inv) ≫
        (externalIso X _).hom ≫ (derivedExternalProduct X Y).flip.map ε.hom by
    simp [← Functor.map_comp]]
  infer_instance

theorem commShift_externalIso_symm (L : CochainComplex Y.Modules ℤ) :
    NatTrans.CommShift (externalIso X L).symm.hom ℤ :=
  have := commShift_externalIso (X := X) L
  inferInstanceAs (NatTrans.CommShift (externalIso X L).inv ℤ)

attribute [local instance] commShift_externalIso_symm

variable (X) in
/-- **The external product with a fixed complex is induced.** -/
def externalInduced (L : CochainComplex Y.Modules ℤ) :
    Induced ((derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L)) :=
  (externalTotalInduced X L).ofIso (externalIso X L).symm

theorem maps_externalMap {L L' : CochainComplex Y.Modules ℤ} (f : L ⟶ L') :
    (externalInduced X L).Maps (externalInduced X L')
      ((derivedExternalProduct X Y).flip.map (DerivedCategory.Q.map f)) (externalMap X f) :=
  (maps_externalMap_totalisation f).ofIso _ _ (by simp)

end Products

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

/-- **Transforms of maps of kernels commute with shifts.** -/
theorem commShift_fourierMukai_map {K K' : DerivedCategory (X.prod Y).Modules} (g : K ⟶ K') :
    NatTrans.CommShift ((fourierMukai X Y).map g) ℤ := by
  have := commShift_external_map (X := X.prod Y) g
  exact inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (derivedPullback (Map.fst X Y))
    (Functor.whiskerRight (Functor.whiskerRight
      ((derivedExternalProduct (X.prod Y) (X.prod Y)).flip.map g)
        (derivedPullback (Map.diagonal (X.prod Y)))) (derivedPushforwardSnd X Y))) ℤ)

end Transform

end KernelCalculus.KhovanovStudies.KernelTransform

end
