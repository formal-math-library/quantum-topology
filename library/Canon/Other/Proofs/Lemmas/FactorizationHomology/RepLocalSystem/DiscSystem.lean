import Canon.Other.Proofs.FactorizationHomology.Rep
import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.Cells

/-!
# Cocones on the disc algebra as systems of functors

A cocone on the disc algebra of a group functor is a functor for each union of discs with an
isomorphism for each inclusion, compatible with identities and composites. The equations are
written on components, so that nothing of the bicategory remains in them.
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace Canon

universe v w u

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {n : ℕ} {M : Type u}
  [TopologicalSpace M]

/-- A functor out of the value of the disc algebra at each union of discs, with compatible
isomorphisms for the inclusions. -/
structure DiscSystem (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (n : ℕ) (M : Type u) [TopologicalSpace M]
    (E : Type w) [Category.{v} E] where
  /-- The functor at a union of discs. -/
  app (U : DiscOpens n M) : AlgebraicRep (groupFunctorPi k G U.components) ⥤ E
  /-- The isomorphism of an inclusion. -/
  iso {U V : DiscOpens n M} (h : U ≤ V) : discRestrict G n M h ⋙ app V ≅ app U
  /-- The inclusion of a union in itself gives the identity. -/
  iso_refl (U : DiscOpens n M) (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (iso (le_refl U)).hom.app W =
      eqToHom (congrArg (fun L => (app U).obj (Functor.obj L W)) (discRestrict_refl G n M U))
  /-- A composite inclusion gives the composite isomorphism. -/
  iso_trans {U V V' : DiscOpens n M} (h : U ≤ V) (h' : V ≤ V')
    (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (iso (h.trans h')).hom.app W =
      eqToHom (congrArg (fun L => (app V').obj (Functor.obj L W))
        (discRestrict_trans G n M h h')) ≫
      (iso h').hom.app ((discRestrict G n M h).obj W) ≫ (iso h).hom.app W

section Cocone

variable {E : PresentableLinearCategory.{u, u, u + 1} k}
  {hobj : ∀ U : DiscOpens n M,
    IsLocallyPresentable.{u} (AlgebraicRep (groupFunctorPi k G U.components))}
  {hmap : ∀ ⦃U V : DiscOpens n M⦄ (h : U ≤ V),
    PreservesColimitsOfSize.{u, u} (discRestrict G n M h)}

open PresentableLinearCategory

/-- The isomorphism of functors of a cocone at an inclusion. -/
def coconeIso (σ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ E)
    {U V : DiscOpens n M} (h : U ≤ V) :
    discRestrict G n M h ⋙ (σ.app ⟨V⟩).functor ≅ (σ.app ⟨U⟩).functor :=
  (σ.naturality (a := ⟨U⟩) (b := ⟨V⟩) ⟨homOfLE h⟩).hom.iso ≪≫ Functor.rightUnitor _

theorem coconeIso_app (σ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ E)
    {U V : DiscOpens n M} (h : U ≤ V) (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (coconeIso σ h).hom.app W =
      (σ.naturality (a := ⟨U⟩) (b := ⟨V⟩) ⟨homOfLE h⟩).hom.iso.hom.app W :=
  Category.comp_id _

section Components

variable {k' : Type u} [CommRing k'] {C C' C'' E' : PresentableLinearCategory.{u, u, u + 1} k'}

/-- The component of the unit law of a cocone. -/
theorem naturality_id_component {L : C ⟶ C} (p : L ≅ 𝟙 C) (a : C ⟶ E')
    (ν : L ≫ a ≅ a ≫ 𝟙 E')
    (e : ν.hom ≫ a ◁ (Iso.refl (𝟙 E')).hom = p.hom ▷ a ≫ (λ_ a).hom ≫ (ρ_ a).inv) (X : C) :
    ν.hom.iso.hom.app X = a.functor.map (p.hom.iso.hom.app X) := by
  have e' : ν.hom.iso.hom.app X ≫ 𝟙 _ = a.functor.map (p.hom.iso.hom.app X) ≫ 𝟙 _ ≫ 𝟙 _ :=
    congrArg (fun z => z.iso.hom.app X) e
  simpa using e'

/-- The component of the composition law of a cocone. -/
theorem naturality_comp_component {L₁ : C ⟶ C'} {L₂ : C' ⟶ C''} {L₁₂ : C ⟶ C''}
    (q : L₁₂ ≅ L₁ ≫ L₂) (a : C ⟶ E') (b : C' ⟶ E') (c : C'' ⟶ E') (ν₁₂ : L₁₂ ≫ c ≅ a ≫ 𝟙 E')
    (ν₁ : L₁ ≫ b ≅ a ≫ 𝟙 E') (ν₂ : L₂ ≫ c ≅ b ≫ 𝟙 E')
    (e : ν₁₂.hom ≫ a ◁ (λ_ (𝟙 E')).symm.hom = q.hom ▷ c ≫ (α_ _ _ _).hom ≫ L₁ ◁ ν₂.hom ≫
      (α_ _ _ _).inv ≫ ν₁.hom ▷ (𝟙 E') ≫ (α_ _ _ _).hom) (X : C) :
    ν₁₂.hom.iso.hom.app X = c.functor.map (q.hom.iso.hom.app X) ≫
      ν₂.hom.iso.hom.app (L₁.functor.obj X) ≫ ν₁.hom.iso.hom.app X := by
  have e' : ν₁₂.hom.iso.hom.app X ≫ 𝟙 _ = c.functor.map (q.hom.iso.hom.app X) ≫ 𝟙 _ ≫
      ν₂.hom.iso.hom.app (L₁.functor.obj X) ≫ 𝟙 _ ≫ ν₁.hom.iso.hom.app X ≫ 𝟙 _ :=
    congrArg (fun z => z.iso.hom.app X) e
  simpa using e'

variable {X₀ X₁ X₂ X₃ : C}

/-- Identities do not change a component. -/
theorem unit_component {x y : X₀ ⟶ X₁} (e : x = y) :
    (x ≫ 𝟙 X₁) ≫ 𝟙 X₁ = y ≫ 𝟙 X₁ ≫ 𝟙 X₁ := by simp [e]

/-- Identities do not change a composite component. -/
theorem comp_component {x : X₀ ⟶ X₃} {p : X₀ ⟶ X₁} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃}
    (e : x = p ≫ a ≫ b) :
    (x ≫ 𝟙 X₃) ≫ 𝟙 X₃ = p ≫ 𝟙 X₁ ≫ (a ≫ 𝟙 X₂) ≫ 𝟙 X₂ ≫ (b ≫ 𝟙 X₃) ≫ 𝟙 X₃ := by simp [e]

end Components

/-- A cocone on the disc algebra as a system of functors. -/
def DiscSystem.ofCocone (σ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ E) :
    DiscSystem G n M E.carrier where
  app U := (σ.app ⟨U⟩).functor
  iso h := coconeIso σ h
  iso_refl U W := by
    rw [coconeIso_app]
    refine (naturality_id_component _ _ _ (σ.naturality_id ⟨U⟩) W).trans ?_
    refine (congrArg ((σ.app ⟨U⟩).functor.map) ?_).trans
      (eqToHom_map _ (congrArg (fun L => Functor.obj L W) (discRestrict_refl G n M U)))
    exact eqToHom_app (discRestrict_refl G n M U) W
  iso_trans {U V V'} h h' W := by
    rw [coconeIso_app, coconeIso_app, coconeIso_app]
    refine (naturality_comp_component _ _ _ _ _ _ _
      (σ.naturality_comp (a := ⟨U⟩) (b := ⟨V⟩) (c := ⟨V'⟩) ⟨homOfLE h⟩ ⟨homOfLE h'⟩) W).trans ?_
    refine congrArg (· ≫ _) ?_
    refine (congrArg ((σ.app ⟨V'⟩).functor.map) ?_).trans
      (eqToHom_map _ (congrArg (fun L => Functor.obj L W) (discRestrict_trans G n M h h')))
    exact eqToHom_app (discRestrict_trans G n M h h') W

/-- A system of cocontinuous linear functors as a cocone on the disc algebra. -/
def DiscSystem.toCocone (T : DiscSystem G n M E.carrier)
    [ha : ∀ U, (T.app U).Additive] [hl : ∀ U, (T.app U).Linear k]
    [hc : ∀ U, PreservesColimitsOfSize.{u, u} (T.app U)] :
    repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ E where
  app U :=
    { functor := T.app U.as, additive := ha U.as, linear := hl U.as, preservesColimits := hc U.as }
  naturality f := isoMk (T.iso (leOfHom f.as) ≪≫ (Functor.rightUnitor _).symm)
  naturality_naturality {U V f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _]
    simp
  naturality_id U := hom₂_ext fun W =>
    have e : (T.iso (le_refl U.as)).hom.app W =
        (T.app U.as).map ((eqToIso (discRestrict_refl G n M U.as)).hom.app W) :=
      (T.iso_refl U.as W).trans ((congrArg _ (eqToHom_app (discRestrict_refl G n M U.as) W)).trans
        (eqToHom_map _ _)).symm
    unit_component e
  naturality_comp {U V V'} f g := hom₂_ext fun W =>
    have e : (T.iso ((leOfHom f.as).trans (leOfHom g.as))).hom.app W =
        (T.app V'.as).map ((eqToIso
          (discRestrict_trans G n M (leOfHom f.as) (leOfHom g.as))).hom.app W) ≫
          (T.iso (leOfHom g.as)).hom.app ((discRestrict G n M (leOfHom f.as)).obj W) ≫
            (T.iso (leOfHom f.as)).hom.app W :=
      (T.iso_trans _ _ W).trans (congrArg (· ≫ _)
        ((congrArg _ (eqToHom_app (discRestrict_trans G n M (leOfHom f.as) (leOfHom g.as)) W)).trans
          (eqToHom_map _ _)).symm)
    comp_component e

/-- The system of a cocone made from a system has its isomorphisms. -/
theorem DiscSystem.coconeIso_toCocone (T : DiscSystem G n M E.carrier)
    [∀ U, (T.app U).Additive] [∀ U, (T.app U).Linear k]
    [∀ U, PreservesColimitsOfSize.{u, u} (T.app U)] {U V : DiscOpens n M} (h : U ≤ V)
    (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    ((DiscSystem.ofCocone (T.toCocone (hobj := hobj) (hmap := hmap))).iso h).hom.app W =
      (T.iso h).hom.app W :=
  (coconeIso_app (T.toCocone (hobj := hobj) (hmap := hmap)) h W).trans
    (Category.comp_id ((T.iso h).hom.app W))

/-- Isomorphisms of the functors of two cocones which commute with their isomorphisms at the
inclusions give an isomorphism of cocones. -/
def coconeIsoMk {σ τ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ E}
    (e : ∀ U : DiscOpens n M, (σ.app ⟨U⟩).functor ≅ (τ.app ⟨U⟩).functor)
    (he : ∀ ⦃U V : DiscOpens n M⦄ (h : U ≤ V)
      (W : AlgebraicRep (groupFunctorPi k G U.components)),
      (e V).hom.app ((discRestrict G n M h).obj W) ≫ (coconeIso τ h).hom.app W =
        (coconeIso σ h).hom.app W ≫ (e U).hom.app W) : σ ≅ τ :=
  Pseudofunctor.StrongTrans.isoMk (fun U => isoMk (e U.as)) fun {U V} f => hom₂_ext fun W => by
    exact (congrArg _ (coconeIso_app τ (leOfHom f.as) W)).symm.trans
      ((he (leOfHom f.as) W).trans (congrArg (· ≫ _) (coconeIso_app σ (leOfHom f.as) W)))

/-- A modification of cocones commutes with their isomorphisms at the inclusions. -/
theorem modification_app_comm {σ τ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ E}
    (m : σ ⟶ τ) {U V : DiscOpens n M} (h : U ≤ V)
    (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (m.as.app ⟨V⟩).iso.hom.app ((discRestrict G n M h).obj W) ≫ (coconeIso τ h).hom.app W =
      (coconeIso σ h).hom.app W ≫ (m.as.app ⟨U⟩).iso.hom.app W := by
  rw [coconeIso_app, coconeIso_app]
  exact congrArg (fun z => z.iso.hom.app W)
    (m.as.naturality (a := ⟨U⟩) (b := ⟨V⟩) ⟨homOfLE h⟩)

/-- The isomorphism at an inclusion of a cocone composed with a morphism out of its apex. -/
theorem coconeIso_postcomp {D : PresentableLinearCategory.{u, u, u + 1} k}
    (σ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ D) (f : D ⟶ E)
    {U V : DiscOpens n M} (h : U ≤ V) (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (coconeIso (σ ≫ constPseudofunctorMap f) h).hom.app W =
      f.functor.map ((coconeIso σ h).hom.app W) := by
  rw [coconeIso_app, coconeIso_app]
  exact postcomp_naturality_app σ f (a := ⟨U⟩) (b := ⟨V⟩) ⟨homOfLE h⟩ W

end Cocone

end Canon

end
