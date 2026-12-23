import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeFunctor

/-!
# Cones of natural maps and functors

Additive functors take the mapping cones of the components of a natural map to mapping cones.  So
a functor that matches the ends of two natural maps matches their cones.
-/

open CategoryTheory Limits CochainComplex CochainComplex.mappingCone

noncomputable section

namespace StatementNotions.WebsterWilliamson

open _root_.WebsterWilliamson

section Comparison

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the image of a mapping cone with the mapping cone of the image is
natural. -/
theorem map_map_mapHomologicalComplexIso (H : C ⥤ D) [H.Additive] {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    (H.mapHomologicalComplex _).map (map φ₁ φ₂ a b comm) ≫ (mapHomologicalComplexIso φ₂ H).hom =
      (mapHomologicalComplexIso φ₁ H).hom ≫
        map ((H.mapHomologicalComplex _).map φ₁) ((H.mapHomologicalComplex _).map φ₂)
          ((H.mapHomologicalComplex _).map a) ((H.mapHomologicalComplex _).map b)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm]) := by
  ext n
  change H.map ((map φ₁ φ₂ a b comm).f n) ≫ (mapHomologicalComplexXIso' φ₂ H n (n + 1) rfl).hom =
    (mapHomologicalComplexXIso' φ₁ H n (n + 1) rfl).hom ≫ (map _ _ _ _ _).f n
  have e₁ : H.map ((inl φ₂).v (n + 1) n (by lia)) ≫ H.map ((fst φ₂).1.v n (n + 1) rfl) = 𝟙 _ := by
    rw [← H.map_comp, inl_v_fst_v, H.map_id]
  have e₂ : H.map ((inl φ₂).v (n + 1) n (by lia)) ≫ H.map ((snd φ₂).v n n (add_zero n)) = 0 := by
    rw [← H.map_comp, inl_v_snd_v, H.map_zero]
  have e₃ : H.map ((inr φ₂).f n) ≫ H.map ((fst φ₂).1.v n (n + 1) rfl) = 0 := by
    rw [← H.map_comp, inr_f_fst_v, H.map_zero]
  have e₄ : H.map ((inr φ₂).f n) ≫ H.map ((snd φ₂).v n n (add_zero n)) = 𝟙 _ := by
    rw [← H.map_comp, inr_f_snd_v, H.map_id]
  simp only [mapHomologicalComplexXIso'_hom, map, desc_f _ _ _ _ n (n + 1) rfl,
    HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f,
    Functor.map_add, Functor.map_comp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
    reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃, reassoc_of% e₄, zero_comp, comp_zero, add_zero,
    zero_add, inl_v_fst_v_assoc, inl_v_snd_v_assoc, inr_f_fst_v_assoc, inr_f_snd_v_assoc,
    Functor.mapHomologicalComplex_map_f]

/-- An additive functor commutes with the cones of a natural map. -/
def coneMapIso {E : Type*} [Category* E] (H : C ⥤ D) [H.Additive] {A B : E ⥤ CochainComplex C ℤ}
    (τ : A ⟶ B) : coneFunctor τ ⋙ H.mapHomologicalComplex _ ≅
      coneFunctor (Functor.whiskerRight τ (H.mapHomologicalComplex _)) :=
  NatIso.ofComponents (fun E => mapHomologicalComplexIso (τ.app E) H) fun f =>
    map_map_mapHomologicalComplexIso H _ _ (A.map f) (B.map f) (τ.naturality f).symm

end Comparison

section Whisker

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  [Preadditive D] [Preadditive D'] {P : C' ⥤ C} {R : D' ⥤ D} [R.Additive]
  {W' : C' ⥤ CochainComplex D' ℤ} {W : C ⥤ CochainComplex D ℤ}
  (θ : W' ⋙ R.mapHomologicalComplex _ ≅ P ⋙ W) {Γ' : C' ⥤ C'} {Γ : C ⥤ C} (g : Γ' ⋙ P ≅ P ⋙ Γ)

/-- A match of two functors to complexes and a match of two endofunctors, composed. -/
def whiskerIso : (Γ' ⋙ W') ⋙ R.mapHomologicalComplex _ ≅ P ⋙ Γ ⋙ W :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Γ' θ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight g W ≪≫ Functor.associator _ _ _

theorem whiskerIso_hom_app (E : C') :
    (whiskerIso θ g).hom.app E = θ.hom.app (Γ'.obj E) ≫ W.map (g.hom.app E) := by
  simp [whiskerIso]

variable [HasBinaryBiproducts D] [HasBinaryBiproducts D']

/-- If `R` and `P` match two functors to complexes and two endofunctors with their maps to the
identity, they match the cones of these maps. -/
def coneFunctorIsoOfToId (γ' : Γ' ⟶ 𝟭 C') (γ : Γ ⟶ 𝟭 C)
    (h : ∀ E, g.hom.app E ≫ γ.app (P.obj E) = P.map (γ'.app E)) :
    coneFunctor (Functor.whiskerRight γ' W') ⋙ R.mapHomologicalComplex _ ≅
      P ⋙ coneFunctor (Functor.whiskerRight γ W) :=
  coneMapIso R _ ≪≫ coneFunctorIso (φ' := Functor.whiskerLeft P (Functor.whiskerRight γ W))
    (whiskerIso θ g) θ fun E => by
      rw [whiskerIso_hom_app, Category.assoc]
      refine (θ.hom.naturality (γ'.app E)).trans (congrArg (_ ≫ ·) ?_)
      exact (congrArg W.map (h E)).symm.trans (W.map_comp _ _)

/-- If `R` and `P` match two functors to complexes and two endofunctors with their maps from the
identity, they match the cones of these maps. -/
def coneFunctorIsoOfFromId (γ' : 𝟭 C' ⟶ Γ') (γ : 𝟭 C ⟶ Γ)
    (h : ∀ E, P.map (γ'.app E) ≫ g.hom.app E = γ.app (P.obj E)) :
    coneFunctor (Functor.whiskerRight γ' W') ⋙ R.mapHomologicalComplex _ ≅
      P ⋙ coneFunctor (Functor.whiskerRight γ W) :=
  coneMapIso R _ ≪≫ coneFunctorIso (φ' := Functor.whiskerLeft P (Functor.whiskerRight γ W))
    θ (whiskerIso θ g) fun E => by
      rw [whiskerIso_hom_app]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (θ.hom.naturality (γ'.app E))).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
      exact (W.map_comp _ _).symm.trans (congrArg W.map (h E))

instance [Preadditive C] {A B : C ⥤ CochainComplex D ℤ} [A.Additive] [B.Additive] (τ : A ⟶ B) :
    (coneFunctor τ).Additive where
  map_add {E F f g} := by
    change map _ _ _ _ (τ.naturality (f + g)).symm = map _ _ _ _ (τ.naturality f).symm +
      map _ _ _ _ (τ.naturality g).symm
    ext n
    rw [ext_from_iff _ (n + 1) n rfl]
    constructor
    · simp [map, desc_f _ _ _ _ n (n + 1) rfl]
    · simp [map, desc_f _ _ _ _ n (n + 1) rfl]

end Whisker

end StatementNotions.WebsterWilliamson
