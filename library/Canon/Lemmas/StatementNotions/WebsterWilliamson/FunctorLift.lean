import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeTransport

/-!
# Functors over functors

Let `P` be a functor, `Φ` an endofunctor of its target and `σ` a map from `P ⋙ Φ` to `P`, such as
the functor that forgets Frobenius maps, the inverse image and the Frobenius maps. A functor `V`
between the sources of two such `P` may lie over a functor `W` between their targets. Then so do
composites, and the mapping cones of maps between functors to complexes.

## Main definitions

* `StatementNotions.WebsterWilliamson.FunctorLift`: a functor over a functor.
* `StatementNotions.WebsterWilliamson.FunctorLift.IsOver`: a map of functors over a map of functors.
* `StatementNotions.WebsterWilliamson.FunctorLift.cone`: the mapping cone.
-/

open CategoryTheory Limits CochainComplex CochainComplex.mappingCone

noncomputable section

namespace StatementNotions.WebsterWilliamson

open _root_.WebsterWilliamson

section MappingCone

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D] (H : C ⥤ D) [H.Additive]
  {K L K' L' : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)

set_option backward.isDefEq.respectTransparency false in
theorem mapHomologicalComplexIso_fst : (mapHomologicalComplexIso f H).hom.f n ≫
    (fst _).1.v n (n + 1) rfl = H.map ((fst f).1.v n (n + 1) rfl) := by
  change (mapHomologicalComplexXIso' f H n (n + 1) rfl).hom ≫ _ = _
  simp only [mapHomologicalComplexXIso'_hom, Preadditive.add_comp, Category.assoc, inl_v_fst_v,
    inr_f_fst_v, comp_zero, add_zero]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
theorem mapHomologicalComplexIso_snd : (mapHomologicalComplexIso f H).hom.f n ≫
    (snd _).v n n (add_zero n) = H.map ((snd f).v n n (add_zero n)) := by
  change (mapHomologicalComplexXIso' f H n (n + 1) rfl).hom ≫ _ = _
  simp only [mapHomologicalComplexXIso'_hom, Preadditive.add_comp, Category.assoc, inl_v_snd_v,
    inr_f_snd_v, comp_zero, zero_add]
  exact Category.comp_id _

variable {f} {f' : K' ⟶ L'} {a : K ⟶ K'} {b : L ⟶ L'} (h : f ≫ b = a ≫ f')

theorem map_f_fst : (map f f' a b h).f n ≫ (fst f').1.v n (n + 1) rfl =
    (fst f).1.v n (n + 1) rfl ≫ a.f (n + 1) := by
  simp [map, desc_f _ _ _ _ n (n + 1) rfl]

theorem map_f_snd : (map f f' a b h).f n ≫ (snd f').v n n (add_zero n) =
    (snd f).v n n (add_zero n) ≫ b.f n := by
  simp [map, desc_f _ _ _ _ n (n + 1) rfl]

end MappingCone

variable {C C' D D' T T' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  [Category* T] [Category* T'] {P : C' ⥤ C} {Φ : C ⥤ C} (σ : P ⋙ Φ ⟶ P) {Q : D' ⥤ D} {Ψ : D ⥤ D}
  (τ : Q ⋙ Ψ ⟶ Q) {R : T' ⥤ T} {Ω : T ⥤ T} {ρ : R ⋙ Ω ⟶ R}

/-- The functor `V` lies over the functor `W`: without the maps `σ` and `τ` it is `W`, and the map
`τ` at its values comes from `σ` by a transformation from `W` to the values of `W` after `Φ`. -/
structure FunctorLift (V : C' ⥤ D') (W : C ⥤ D) where
  /-- The values of `V`. -/
  iso : V ⋙ Q ≅ P ⋙ W
  /-- The transformation to the values after `Φ`. -/
  trans : W ⋙ Ψ ⟶ Φ ⋙ W
  comm (X : C') : τ.app (V.obj X) ≫ iso.hom.app X =
    Ψ.map (iso.hom.app X) ≫ trans.app (P.obj X) ≫ W.map (σ.app X)

namespace FunctorLift

variable {σ τ}

section Basic

variable {V : C' ⥤ D'} {W W' : C ⥤ D} (x : FunctorLift σ τ V W)

/-- Functors over functors can be composed. -/
def comp {V' : D' ⥤ T'} {W' : D ⥤ T} (y : FunctorLift τ ρ V' W') :
    FunctorLift σ ρ (V ⋙ V') (W ⋙ W') where
  iso := Functor.isoWhiskerLeft V y.iso ≪≫ Functor.isoWhiskerRight x.iso W'
  trans := Functor.whiskerLeft W y.trans ≫ Functor.whiskerRight x.trans W'
  comm X := by
    have h₁ := y.comm (V.obj X)
    have h₂ := congrArg W'.map (x.comm X)
    have h₃ := y.trans.naturality (x.iso.hom.app X)
    simp only [Functor.map_comp] at h₂
    dsimp at h₁ h₂ h₃ ⊢
    rw [reassoc_of% h₁, h₂, Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% h₃]

end Basic

section IsOver

variable {V₁ V₂ : C' ⥤ D'} {W₁ W₂ : C ⥤ D}

/-- The map `t'` of functors lies over the map `t`. -/
structure IsOver (x₁ : FunctorLift σ τ V₁ W₁) (x₂ : FunctorLift σ τ V₂ W₂) (t' : V₁ ⟶ V₂)
    (t : W₁ ⟶ W₂) : Prop where
  iso (X : C') : Q.map (t'.app X) ≫ x₂.iso.hom.app X = x₁.iso.hom.app X ≫ t.app (P.obj X)
  trans (X : C) : Ψ.map (t.app X) ≫ x₂.trans.app X = x₁.trans.app X ≫ t.app (Φ.obj X)

theorem IsOver.comp {x₁ : FunctorLift σ τ V₁ W₁} {x₂ : FunctorLift σ τ V₂ W₂} {t' : V₁ ⟶ V₂}
    {t : W₁ ⟶ W₂} (h : IsOver x₁ x₂ t' t) {V : D' ⥤ T'} {W : D ⥤ T} (y : FunctorLift τ ρ V W) :
    IsOver (x₁.comp y) (x₂.comp y) (Functor.whiskerRight t' V) (Functor.whiskerRight t W) where
  iso X := by
    have h₁ := y.iso.hom.naturality (t'.app X)
    have h₂ := congrArg W.map (h.iso X)
    simp only [Functor.map_comp] at h₂
    dsimp [FunctorLift.comp] at h₁ h₂ ⊢
    rw [reassoc_of% h₁, h₂, Category.assoc]
  trans X := by
    have h₁ := y.trans.naturality (t.app X)
    have h₂ := congrArg W.map (h.trans X)
    simp only [Functor.map_comp] at h₂
    dsimp [FunctorLift.comp] at h₁ h₂ ⊢
    rw [reassoc_of% h₁, h₂, Category.assoc]

variable {A' B' : C' ⥤ C'} {A B : C ⥤ C} (y : FunctorLift σ σ B' B) (g : A' ⋙ P ≅ P ⋙ A)
  (l : A ⋙ Φ ⟶ Φ ⋙ A)

/-- Let maps to the values of `A` be determined by their composites with `t : A ⟶ B`. Then data for
`A` that are compatible with those for `B` make `A'` a functor over `A`. -/
theorem exists_isOver_to (t' : A' ⟶ B') (t : A ⟶ B)
    (hg : ∀ X, P.map (t'.app X) ≫ y.iso.hom.app X = g.hom.app X ≫ t.app (P.obj X))
    (hl : ∀ X, Φ.map (t.app X) ≫ y.trans.app X = l.app X ≫ t.app (Φ.obj X))
    (ht : ∀ (X : C) (f f' : Φ.obj (A.obj X) ⟶ A.obj X), f ≫ t.app X = f' ≫ t.app X → f = f') :
    ∃ x : FunctorLift σ σ A' A, IsOver x y t' t := by
  refine ⟨⟨g, l, fun X ↦ ?_⟩, hg, hl⟩
  have h₁ := σ.naturality (t'.app X)
  have h₂ := t.naturality (σ.app X)
  have h₃ := y.comm X
  have h₄ := congrArg Φ.map (hg X)
  have h₅ : Φ.map (g.inv.app X) ≫ Φ.map (g.hom.app X) = 𝟙 _ := by
    rw [← Φ.map_comp, Iso.inv_hom_id_app, Φ.map_id]
  simp only [Functor.map_comp] at h₄
  dsimp at h₁ h₂ h₃ h₄ ⊢
  rw [← cancel_epi (Φ.map (g.inv.app X)), reassoc_of% h₅]
  refine ht _ _ _ ?_
  simp only [Category.assoc]
  rw [h₂, ← hg, ← reassoc_of% h₁, h₃, reassoc_of% h₄, reassoc_of% h₅, reassoc_of% hl]

/-- Let maps to the values of `A` be determined by their composites with `t : B ⟶ A`. Then data for
`A` that are compatible with those for `B` make `A'` a functor over `A`. -/
theorem exists_isOver_from (t' : B' ⟶ A') (t : B ⟶ A)
    (hg : ∀ X, P.map (t'.app X) ≫ g.hom.app X = y.iso.hom.app X ≫ t.app (P.obj X))
    (hl : ∀ X, Φ.map (t.app X) ≫ l.app X = y.trans.app X ≫ t.app (Φ.obj X))
    (ht : ∀ (X : C) (f f' : Φ.obj (A.obj X) ⟶ A.obj X),
      Φ.map (t.app X) ≫ f = Φ.map (t.app X) ≫ f' → f = f') :
    ∃ x : FunctorLift σ σ A' A, IsOver y x t' t := by
  refine ⟨⟨g, l, fun X ↦ ?_⟩, hg, hl⟩
  have h₁ := σ.naturality (t'.app X)
  have h₂ := t.naturality (σ.app X)
  have h₃ := y.comm X
  have h₄ := congrArg Φ.map (hg X)
  have h₅ : Φ.map (g.inv.app X) ≫ Φ.map (g.hom.app X) = 𝟙 _ := by
    rw [← Φ.map_comp, Iso.inv_hom_id_app, Φ.map_id]
  have h₆ : Φ.map (g.hom.app X) ≫ Φ.map (g.inv.app X) = 𝟙 _ := by
    rw [← Φ.map_comp, Iso.hom_inv_id_app, Φ.map_id]
  simp only [Functor.map_comp] at h₄
  dsimp at h₁ h₂ h₃ h₄ ⊢
  rw [← cancel_epi (Φ.map (g.inv.app X)), reassoc_of% h₅]
  refine ht _ _ _ ?_
  rw [← cancel_epi (Φ.map (y.iso.hom.app X)), ← reassoc_of% h₄, reassoc_of% h₆, reassoc_of% h₁, hg,
    reassoc_of% h₃, h₂, reassoc_of% hl]

end IsOver

variable (σ) in
theorem app_comp_singleIso {X S : C'} {Y Z : C} (e : S ≅ X) (f : Y ≅ P.obj X)
    (g : Z ≅ Φ.obj (P.obj X)) : σ.app S ≫ P.map e.hom ≫ f.inv =
      Φ.map (P.map e.hom ≫ f.inv) ≫ (Φ.map f.hom ≫ g.inv) ≫ g.hom ≫ σ.app X ≫ f.inv := by
  have h := σ.naturality e.hom
  dsimp at h
  rw [← reassoc_of% h]
  simp [← Functor.map_comp_assoc Φ]

variable [Preadditive C] [Preadditive C'] [P.Additive] [Φ.Additive]

variable (σ) in
/-- The map `σ` on complexes. -/
def complexMap : P.mapHomologicalComplex (.up ℤ) ⋙ Φ.mapHomologicalComplex (.up ℤ) ⟶
    P.mapHomologicalComplex (.up ℤ) :=
  NatTrans.mapHomologicalComplex σ (.up ℤ)

section Complexes

variable (σ) in
/-- Complexes with one term. -/
def single [HasZeroObject C] [HasZeroObject C'] : FunctorLift σ (complexMap σ)
    (HomologicalComplex.single C' (.up ℤ) 0) (HomologicalComplex.single C (.up ℤ) 0) where
  iso := HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0
  trans := (HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).hom
  comm X := by
    ext i
    by_cases h : i = 0
    · subst h
      simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        HomologicalComplex.single_map_f_self]
      exact app_comp_singleIso σ _ _ _
    · exact (Φ.map_isZero (P.map_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ h))).eq_of_src _ _

variable (σ) in
/-- The shift of complexes. -/
def shift (n : ℤ) : FunctorLift (complexMap σ) (complexMap σ) (CategoryTheory.shiftFunctor _ n)
    (CategoryTheory.shiftFunctor _ n) where
  iso := (P.mapHomologicalComplex (.up ℤ)).commShiftIso n
  trans := ((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom
  comm X := by
    have key {Y Z : C} (s : Φ.obj Y ⟶ Z) : s ≫ 𝟙 Z = Φ.map (𝟙 Y) ≫ 𝟙 _ ≫ s := by simp
    exact HomologicalComplex.hom_ext _ _ fun i ↦ key _

variable [Preadditive D] [Preadditive D'] [Q.Additive] [Ψ.Additive] {V : C' ⥤ D'} {W : C ⥤ D}
  [V.Additive] [W.Additive]

/-- An additive functor over an additive functor, on complexes. -/
def mapComplex (x : FunctorLift σ τ V W) : FunctorLift (complexMap σ) (complexMap τ)
    (V.mapHomologicalComplex (.up ℤ)) (W.mapHomologicalComplex (.up ℤ)) where
  iso := NatIso.mapHomologicalComplex x.iso (.up ℤ)
  trans := NatTrans.mapHomologicalComplex x.trans (.up ℤ)
  comm K := HomologicalComplex.hom_ext _ _ fun i ↦ x.comm (K.X i)

end Complexes

section Cone

variable [HasBinaryBiproducts C] [HasBinaryBiproducts C']

/-- The map `σ` at a mapping cone, by its values at the two complexes. -/
theorem complexMap_mappingCone {K L : CochainComplex C' ℤ} (f : K ⟶ L) :
    (complexMap σ).app (mappingCone f) ≫ (mapHomologicalComplexIso f P).hom =
      (Φ.mapHomologicalComplex (.up ℤ)).map (mapHomologicalComplexIso f P).hom ≫
        (mapHomologicalComplexIso ((P.mapHomologicalComplex (.up ℤ)).map f) Φ).hom ≫
          map _ _ ((complexMap σ).app K) ((complexMap σ).app L) ((complexMap σ).naturality f) := by
  ext n
  have h₁ := mapHomologicalComplexIso_fst Φ ((P.mapHomologicalComplex (.up ℤ)).map f) n
  have h₂ := mapHomologicalComplexIso_snd Φ ((P.mapHomologicalComplex (.up ℤ)).map f) n
  refine ext_to _ n (n + 1) rfl ?_ ?_
  · simp only [HomologicalComplex.comp_f, Category.assoc, mapHomologicalComplexIso_fst, map_f_fst,
      reassoc_of% h₁]
    refine (σ.naturality _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ σ.app _)
      ((congrArg Φ.map (mapHomologicalComplexIso_fst P f n)).symm.trans (Φ.map_comp _ _))
  · simp only [HomologicalComplex.comp_f, Category.assoc, mapHomologicalComplexIso_snd, map_f_snd,
      reassoc_of% h₂]
    refine (σ.naturality _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ σ.app _)
      ((congrArg Φ.map (mapHomologicalComplexIso_snd P f n)).symm.trans (Φ.map_comp _ _))

variable {V₁ V₂ : T' ⥤ CochainComplex C' ℤ} {W₁ W₂ : T ⥤ CochainComplex C ℤ}
  {x₁ : FunctorLift ρ (complexMap σ) V₁ W₁} {x₂ : FunctorLift ρ (complexMap σ) V₂ W₂}
  {t' : V₁ ⟶ V₂} {t : W₁ ⟶ W₂}

/-- The mapping cone of a map over a map of functors. -/
def cone (h : IsOver x₁ x₂ t' t) :
    FunctorLift ρ (complexMap σ) (coneFunctor t') (coneFunctor t) where
  iso := coneMapIso P t' ≪≫ coneFunctorIso (φ' := Functor.whiskerLeft R t) x₁.iso x₂.iso h.iso
  trans := (coneMapIso Φ t).hom ≫
    coneFunctorMap (φ' := Functor.whiskerLeft Ω t) x₁.trans x₂.trans h.trans
  comm X := by
    have h₁ := map_map_mapHomologicalComplexIso Φ _ _ (x₁.iso.hom.app X) (x₂.iso.hom.app X)
      (h.iso X)
    change (complexMap σ).app (mappingCone (t'.app X)) ≫ (mapHomologicalComplexIso _ P).hom ≫
      map _ _ (x₁.iso.hom.app X) (x₂.iso.hom.app X) (h.iso X) =
        (Φ.mapHomologicalComplex (.up ℤ)).map ((mapHomologicalComplexIso _ P).hom ≫
          map _ _ (x₁.iso.hom.app X) (x₂.iso.hom.app X) (h.iso X)) ≫
            ((mapHomologicalComplexIso _ Φ).hom ≫ map _ _ (x₁.trans.app _) (x₂.trans.app _)
              (h.trans _)) ≫ map _ _ (W₁.map (ρ.app X)) (W₂.map (ρ.app X)) (t.naturality _).symm
    rw [reassoc_of% complexMap_mappingCone, Functor.map_comp, Category.assoc, Category.assoc,
      reassoc_of% h₁, ← map_comp, ← map_comp, ← map_comp]
    simp only [x₁.comm, x₂.comm]

end Cone

end FunctorLift

end StatementNotions.WebsterWilliamson
