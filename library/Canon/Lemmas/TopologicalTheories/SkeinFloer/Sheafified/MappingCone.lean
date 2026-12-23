/-
Mapping cones and odd parts under exact functors.
-/
import Canon.TopologicalTheories.SkeinFloer.VanishingCycles

/-!
# Mapping cones and odd parts under exact functors

The comparison of the image of a mapping cone with the cone of the image is natural in the functor
and in the map, and composes.  The odd part of an involution commutes with left exact functors.

## Main definitions

* `FarTopology.SkeinFloer.mappingConeCongr`: cones of isomorphic maps are isomorphic.
* `FarTopology.SkeinFloer.oddPartObjIso`: left exact functors commute with odd parts.
-/

open CategoryTheory Limits Opposite CochainComplex

noncomputable section

namespace FarTopology.SkeinFloer

section Cone

variable {A B C : Type*} [Category A] [Category B] [Category C] [Abelian A] [Abelian B] [Abelian C]
  {K L K' L' : CochainComplex A ℤ} (φ : K ⟶ L)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison for mapping cones is natural in the functor. -/
theorem mapConeIso_natTrans {F G : A ⥤ B} [F.Additive] [G.Additive] (τ : F ⟶ G) :
    (NatTrans.mapHomologicalComplex τ _).app (mappingCone φ) ≫
        (mappingCone.mapHomologicalComplexIso φ G).hom =
      (mappingCone.mapHomologicalComplexIso φ F).hom ≫
        mappingCone.map _ _ ((NatTrans.mapHomologicalComplex τ _).app K)
          ((NatTrans.mapHomologicalComplex τ _).app L)
          ((NatTrans.mapHomologicalComplex τ _).naturality φ) := by
  ext n
  simp [mappingCone.mapHomologicalComplexIso, mappingCone.map,
    mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison for mapping cones is natural in the map. -/
theorem mapConeIso_naturality (φ' : K' ⟶ L') (F : A ⥤ B) [F.Additive] (a : K ⟶ K') (b : L ⟶ L')
    (h : φ ≫ b = a ≫ φ') :
    (F.mapHomologicalComplex _).map (mappingCone.map φ φ' a b h) ≫
        (mappingCone.mapHomologicalComplexIso φ' F).hom =
      (mappingCone.mapHomologicalComplexIso φ F).hom ≫
        mappingCone.map _ _ ((F.mapHomologicalComplex _).map a)
          ((F.mapHomologicalComplex _).map b)
          (by rw [← Functor.map_comp, h, Functor.map_comp]) := by
  ext n
  simp [mappingCone.mapHomologicalComplexIso, mappingCone.map,
    mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl,
    mappingCone.ext_to_iff _ _ _ rfl, Preadditive.comp_add, Preadditive.add_comp,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl, ← Functor.map_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparisons for mapping cones of two functors compose. -/
theorem mapConeIso_comp (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] :
    (G.mapHomologicalComplex _).map (mappingCone.mapHomologicalComplexIso φ F).hom ≫
        (mappingCone.mapHomologicalComplexIso ((F.mapHomologicalComplex _).map φ) G).hom =
      (mappingCone.mapHomologicalComplexIso φ (F ⋙ G)).hom := by
  ext n
  simp [mappingCone.mapHomologicalComplexIso,
    mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl,
    mappingCone.ext_to_iff _ _ _ rfl, Preadditive.comp_add, Preadditive.add_comp,
    ← Functor.map_comp_assoc]
  constructor
  · erw [mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v]; simp
  · erw [mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v]; simp

/-- Cones of isomorphic maps are isomorphic. -/
def mappingConeCongr (φ' : K' ⟶ L') (a : K ≅ K') (b : L ≅ L') (h : φ ≫ b.hom = a.hom ≫ φ') :
    mappingCone φ ≅ mappingCone φ' where
  hom := mappingCone.map φ φ' a.hom b.hom h
  inv := mappingCone.map φ' φ a.inv b.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    rw [← mappingCone.map_comp, ← mappingCone.map_id]
    simp
  inv_hom_id := by
    rw [← mappingCone.map_comp, ← mappingCone.map_id]
    simp

end Cone

section Odd

variable {C D D' : Type*} [Category C] [Category D] [Category D'] [Abelian D] [Abelian D']

/-- A transformation of functors maps odd parts to odd parts. -/
def oddPartNat {A A' : Cᵒᵖ ⥤ D} (η : A ⟶ A') (q : C) (τ : q ⟶ q) :
    oddPart A q τ ⟶ oddPart A' q τ :=
  kernel.map _ _ (η.app _) (η.app _) (by
    rw [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      η.naturality])

/-- The map of odd parts of a transformation is its restriction. -/
@[reassoc]
theorem oddPartNat_ι {A A' : Cᵒᵖ ⥤ D} (η : A ⟶ A') (q : C) (τ : q ⟶ q) :
    oddPartNat η q τ ≫ kernel.ι (𝟙 (A'.obj (op q)) + A'.map τ.op) =
      kernel.ι (𝟙 (A.obj (op q)) + A.map τ.op) ≫ η.app (op q) :=
  kernel.lift_ι _ _ _

/-- A map of odd parts is the restriction of the map. -/
@[reassoc]
theorem oddPartMap_ι (A : Cᵒᵖ ⥤ D) {q q' : C} {τ : q ⟶ q} {τ' : q' ⟶ q'} (h : q' ⟶ q)
    (w : τ' ≫ h = h ≫ τ) :
    oddPartMap A h w ≫ kernel.ι (𝟙 (A.obj (op q')) + A.map τ'.op) =
      kernel.ι (𝟙 (A.obj (op q)) + A.map τ.op) ≫ A.map h.op :=
  kernel.lift_ι _ _ _

/-- Transformations commute with maps of odd parts. -/
theorem oddPartNat_oddPartMap {A A' : Cᵒᵖ ⥤ D} (η : A ⟶ A') {q q' : C} {τ : q ⟶ q}
    {τ' : q' ⟶ q'} (h : q' ⟶ q) (w : τ' ≫ h = h ≫ τ) :
    oddPartNat η q τ ≫ oddPartMap A' h w = oddPartMap A h w ≫ oddPartNat η q' τ' := by
  rw [← cancel_mono (kernel.ι _), Category.assoc, Category.assoc, oddPartMap_ι,
    oddPartNat_ι_assoc, oddPartNat_ι, oddPartMap_ι_assoc, η.naturality]

variable (A : Cᵒᵖ ⥤ D) (F : D ⥤ D') [F.Additive] [PreservesFiniteLimits F] (q : C) (τ : q ⟶ q)

/-- A left exact functor commutes with odd parts. -/
def oddPartObjIso : F.obj (oddPart A q τ) ≅ oddPart (A ⋙ F) q τ :=
  PreservesKernel.iso F _ ≪≫ kernelIsoOfEq (by rw [F.map_add, F.map_id]; rfl)

/-- The comparison of odd parts restricts the image of the inclusion. -/
theorem oddPartObjIso_hom_ι :
    (oddPartObjIso A F q τ).hom ≫ kernel.ι (𝟙 ((A ⋙ F).obj (op q)) + (A ⋙ F).map τ.op) =
      F.map (kernel.ι (𝟙 (A.obj (op q)) + A.map τ.op)) := by
  rw [oddPartObjIso, Iso.trans_hom, Category.assoc, kernelIsoOfEq_hom_comp_ι,
    PreservesKernel.iso_hom, kernelComparison_comp_ι]

variable {A q τ}

/-- The comparison of odd parts is natural in the space. -/
theorem map_oddPartMap_oddPartObjIso {q' : C} {τ' : q' ⟶ q'} (h : q' ⟶ q)
    (w : τ' ≫ h = h ≫ τ) :
    F.map (oddPartMap A h w) ≫ (oddPartObjIso A F q' τ').hom =
      (oddPartObjIso A F q τ).hom ≫ oddPartMap (A ⋙ F) h w := by
  rw [← cancel_mono (kernel.ι _), Category.assoc, Category.assoc, oddPartObjIso_hom_ι,
    oddPartMap_ι, ← Category.assoc (oddPartObjIso A F q τ).hom, oddPartObjIso_hom_ι, ← F.map_comp,
    oddPartMap_ι, F.map_comp]
  rfl

/-- The comparison of odd parts is natural in the functor. -/
theorem app_oddPartObjIso {G : D ⥤ D'} [G.Additive] [PreservesFiniteLimits G] (θ : F ⟶ G) :
    θ.app (oddPart A q τ) ≫ (oddPartObjIso A G q τ).hom =
      (oddPartObjIso A F q τ).hom ≫ oddPartNat (Functor.whiskerLeft A θ) q τ := by
  rw [← cancel_mono (kernel.ι _), Category.assoc, Category.assoc, oddPartObjIso_hom_ι,
    oddPartNat_ι, ← Category.assoc (oddPartObjIso A F q τ).hom, oddPartObjIso_hom_ι,
    ← θ.naturality]
  rfl

end Odd

section OddCone

variable {C A₀ B₀ D₀ : Type*} [Category C] [Category A₀] [Category B₀] [Category D₀]
  [Abelian A₀] [Abelian B₀] [Abelian D₀]

/-- The cone of a map of odd parts. -/
abbrev oddCone (A : Cᵒᵖ ⥤ CochainComplex A₀ ℤ) {q q' : C} {τ : q ⟶ q} {τ' : q' ⟶ q'}
    (h : q' ⟶ q) (w : τ' ≫ h = h ≫ τ) : CochainComplex A₀ ℤ :=
  mappingCone (oddPartMap A h w)

variable {A A' A'' : Cᵒᵖ ⥤ CochainComplex A₀ ℤ} {q q' : C} {τ : q ⟶ q} {τ' : q' ⟶ q'}
  (h : q' ⟶ q) (w : τ' ≫ h = h ≫ τ)

/-- A transformation maps cones of odd parts to cones of odd parts. -/
def oddConeNat (η : A ⟶ A') : oddCone A h w ⟶ oddCone A' h w :=
  mappingCone.map _ _ (oddPartNat η q τ) (oddPartNat η q' τ') (oddPartNat_oddPartMap η h w).symm

/-- Maps of odd parts of composite transformations compose. -/
theorem oddPartNat_comp (η : A ⟶ A') (η' : A' ⟶ A'') (q : C) (τ : q ⟶ q) :
    oddPartNat η q τ ≫ oddPartNat η' q τ = oddPartNat (η ≫ η') q τ := by
  rw [← cancel_mono (kernel.ι _), Category.assoc, oddPartNat_ι, oddPartNat_ι_assoc, oddPartNat_ι,
    NatTrans.comp_app]

/-- Maps of cones of odd parts compose. -/
theorem oddConeNat_comp (η : A ⟶ A') (η' : A' ⟶ A'') :
    oddConeNat h w η ≫ oddConeNat h w η' = oddConeNat h w (η ≫ η') := by
  rw [oddConeNat, oddConeNat, ← mappingCone.map_comp]
  simp only [oddPartNat_comp, oddConeNat]

/-- The identity transformation gives the identity of cones of odd parts. -/
theorem oddConeNat_id : oddConeNat h w (𝟙 A) = 𝟙 _ := by
  have e : ∀ (q : C) (τ : q ⟶ q), oddPartNat (𝟙 A) q τ = 𝟙 _ := fun q τ => by
    rw [← cancel_mono (kernel.ι _), oddPartNat_ι, Category.id_comp, NatTrans.id_app,
      Category.comp_id]
  simp only [oddConeNat, e]
  exact mappingCone.map_id _

/-- Isomorphic functors have isomorphic cones of odd parts. -/
def oddConeMapIso (e : A ≅ A') : oddCone A h w ≅ oddCone A' h w where
  hom := oddConeNat h w e.hom
  inv := oddConeNat h w e.inv
  hom_inv_id := by rw [oddConeNat_comp, e.hom_inv_id, oddConeNat_id]
  inv_hom_id := by rw [oddConeNat_comp, e.inv_hom_id, oddConeNat_id]

variable (A) in
/-- An exact functor commutes with cones of odd parts. -/
def oddConeObjIso (F : A₀ ⥤ B₀) [F.Additive] [PreservesFiniteLimits F] :
    (F.mapHomologicalComplex _).obj (oddCone A h w) ≅
      oddCone (A ⋙ F.mapHomologicalComplex _) h w :=
  mappingCone.mapHomologicalComplexIso _ F ≪≫
    mappingConeCongr _ _ (oddPartObjIso A (F.mapHomologicalComplex _) q τ)
      (oddPartObjIso A (F.mapHomologicalComplex _) q' τ')
      (map_oddPartMap_oddPartObjIso (F.mapHomologicalComplex _) h w)

/-- The comparison of cones of odd parts is natural in the functor. -/
theorem app_oddConeObjIso {F G : A₀ ⥤ B₀} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteLimits G] (θ : F ⟶ G) :
    (NatTrans.mapHomologicalComplex θ _).app (oddCone A h w) ≫ (oddConeObjIso A h w G).hom =
      (oddConeObjIso A h w F).hom ≫
        oddConeNat h w (Functor.whiskerLeft A (NatTrans.mapHomologicalComplex θ _)) := by
  simp only [oddConeObjIso, Iso.trans_hom, mappingConeCongr, oddConeNat]
  rw [← Category.assoc, mapConeIso_natTrans, Category.assoc, Category.assoc,
    ← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [app_oddPartObjIso]

/-- The comparison of cones of odd parts is natural in the values. -/
theorem map_oddConeNat_oddConeObjIso (η : A ⟶ A') (F : A₀ ⥤ B₀) [F.Additive]
    [PreservesFiniteLimits F] :
    (F.mapHomologicalComplex _).map (oddConeNat h w η) ≫ (oddConeObjIso A' h w F).hom =
      (oddConeObjIso A h w F).hom ≫
        oddConeNat h w (Functor.whiskerRight η (F.mapHomologicalComplex _)) := by
  have key : ∀ (q : C) (τ : q ⟶ q),
      (F.mapHomologicalComplex _).map (oddPartNat η q τ) ≫
          (oddPartObjIso A' (F.mapHomologicalComplex _) q τ).hom =
        (oddPartObjIso A (F.mapHomologicalComplex _) q τ).hom ≫
          oddPartNat (Functor.whiskerRight η (F.mapHomologicalComplex _)) q τ := fun q τ => by
    rw [← cancel_mono (kernel.ι _), Category.assoc, Category.assoc, oddPartObjIso_hom_ι,
      oddPartNat_ι, ← Category.assoc (oddPartObjIso A _ q τ).hom, oddPartObjIso_hom_ι,
      ← Functor.map_comp, oddPartNat_ι, Functor.map_comp]
    rfl
  simp only [oddConeObjIso, Iso.trans_hom, mappingConeCongr, oddConeNat]
  rw [← Category.assoc, mapConeIso_naturality, Category.assoc, Category.assoc,
    ← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [key]

/-- The two ways of applying two functors to complexes agree. -/
def mapComplexCompHom (F : A₀ ⥤ B₀) (G : B₀ ⥤ D₀) [F.Additive] [G.Additive] :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ G.mapHomologicalComplex _ ⟶
      (F ⋙ G).mapHomologicalComplex _ where
  app _ :=
    { f := fun _ => 𝟙 _
      comm' := fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }
  naturality _ _ _ := HomologicalComplex.hom_ext _ _ fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparisons of cones of odd parts of two functors compose. -/
theorem oddConeObjIso_comp (F : A₀ ⥤ B₀) (G : B₀ ⥤ D₀) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] :
    (G.mapHomologicalComplex _).map (oddConeObjIso A h w F).hom ≫
        (oddConeObjIso (A ⋙ F.mapHomologicalComplex _) h w G).hom ≫
          oddConeNat h w ((Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft A (mapComplexCompHom F G)) =
      (oddConeObjIso A h w (F ⋙ G)).hom := by
  have key : ∀ (q : C) (τ : q ⟶ q),
      (G.mapHomologicalComplex _).map (oddPartObjIso A (F.mapHomologicalComplex _) q τ).hom ≫
          (oddPartObjIso (A ⋙ F.mapHomologicalComplex _) (G.mapHomologicalComplex _) q τ).hom ≫
            oddPartNat ((Functor.associator _ _ _).hom ≫
              Functor.whiskerLeft A (mapComplexCompHom F G)) q τ =
        (oddPartObjIso A ((F ⋙ G).mapHomologicalComplex _) q τ).hom := fun q τ => by
    refine (cancel_mono (kernel.ι (𝟙 ((A ⋙ (F ⋙ G).mapHomologicalComplex _).obj (op q)) +
      (A ⋙ (F ⋙ G).mapHomologicalComplex _).map τ.op))).1 ?_
    refine Eq.trans ?_ (oddPartObjIso_hom_ι A ((F ⋙ G).mapHomologicalComplex _) q τ).symm
    rw [Category.assoc, Category.assoc, oddPartNat_ι,
      ← Category.assoc (oddPartObjIso _ (G.mapHomologicalComplex _) q τ).hom, oddPartObjIso_hom_ι]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (((G.mapHomologicalComplex _).map_comp _ _).symm.trans
      (congrArg _ (oddPartObjIso_hom_ι A (F.mapHomologicalComplex _) q τ)))).trans ?_
    ext p
    simp [mapComplexCompHom]
    exact Category.comp_id _
  simp only [oddConeObjIso, Iso.trans_hom, mappingConeCongr, oddConeNat, Functor.map_comp,
    Category.assoc]
  rw [← Category.assoc (((G.mapHomologicalComplex _).map (mappingCone.map _ _ _ _ _))),
    mapConeIso_naturality, Category.assoc, ← Category.assoc, mapConeIso_comp,
    ← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [key]
  rfl

/-- The cone germ of a transformation `σ` into a composite of functors. -/
theorem app_map_oddConeObjIso {L : A₀ ⥤ B₀} {S : B₀ ⥤ D₀} {V : A₀ ⥤ D₀} [L.Additive] [S.Additive]
    [V.Additive] [PreservesFiniteLimits L] [PreservesFiniteLimits S] [PreservesFiniteLimits V]
    (σ : V ⟶ L ⋙ S) {B : Cᵒᵖ ⥤ CochainComplex B₀ ℤ} (e : A ⋙ L.mapHomologicalComplex _ ⟶ B)
    (η : A ⋙ V.mapHomologicalComplex _ ⟶ B ⋙ S.mapHomologicalComplex _)
    (hη : ∀ o, η.app o = (NatTrans.mapHomologicalComplex σ _).app (A.obj o) ≫
      (S.mapHomologicalComplex _).map (e.app o)) :
    (oddConeObjIso A h w V).hom ≫ oddConeNat h w η ≫ (oddConeObjIso B h w S).inv =
      (NatTrans.mapHomologicalComplex σ _).app (oddCone A h w) ≫
        (S.mapHomologicalComplex _).map ((oddConeObjIso A h w L).hom ≫ oddConeNat h w e) := by
  let e' : A ⋙ (L ⋙ S).mapHomologicalComplex _ ⟶ B ⋙ S.mapHomologicalComplex _ :=
    { app := fun o => (S.mapHomologicalComplex _).map (e.app o)
      naturality := fun _ _ g => (Functor.whiskerRight e (S.mapHomologicalComplex _)).naturality g }
  let ε := (Functor.associator A (L.mapHomologicalComplex (ComplexShape.up ℤ))
    (S.mapHomologicalComplex (ComplexShape.up ℤ))).hom ≫ Functor.whiskerLeft A
      (mapComplexCompHom L S)
  have h₁ : Functor.whiskerRight e (S.mapHomologicalComplex _) = ε ≫ e' := by
    ext o p
    exact ((congrArg (· ≫ _) (Category.id_comp _)).trans (Category.id_comp _)).symm
  have h₂ : Functor.whiskerLeft A (NatTrans.mapHomologicalComplex σ _) ≫ e' = η :=
    NatTrans.ext (funext fun o => (hη o).symm)
  rw [← Category.assoc, Iso.comp_inv_eq, Functor.map_comp]
  refine Eq.symm ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (map_oddConeNat_oddConeObjIso h w e S)))).trans ?_
  rw [h₁, ← oddConeNat_comp]
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (_ ≫ ·) (congrArg (· ≫ oddConeNat h w e')
    (oddConeObjIso_comp h w L S))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ oddConeNat h w e') (app_oddConeObjIso h w σ)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [← h₂, ← oddConeNat_comp]

end OddCone

end FarTopology.SkeinFloer

end
