/-
The algebra of internal endomorphisms of a generator is separable when the dual category is
semisimple, and connected when the generator is simple.
-/
import Canon.Lemmas.Ostrik.Lineator
import Canon.Lemmas.TensorCat.AlphaInduction
import Canon.TensorCat.ModuleEnd
import Canon.TensorCat.SeparableAlgebra
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Separability and connectedness of the algebra of internal endomorphisms

Let a linear monoidal category `C` act bilinearly on `M`, with a choice `ih` of internal Homs
out of an object `m`, and let `A = Hom(m, m)`.

* `TensorCat.Ostrik.isSeparableAlgebra_endMon`: if the lineators are isomorphisms, `m`
  generates `M`, and every epimorphism of module endofunctors of `M` splits, then `A` is
  separable. The module endofunctor `n ↦ Hom(m, n) ⊙ₗ m` maps onto the identity by the
  evaluation; a section `σ` of the evaluation among module functors gives the section
  `Hom(m, σ_m)` of the multiplication `A ⊗ A ≅ Hom(m, A ⊙ₗ m) ⟶ Hom(m, m)`.
* `TensorCat.Ostrik.finrank_hom_endMon`, `TensorCat.Ostrik.finrank_unit_hom_endMon`: the
  space `Hom(Y, A)` has the dimension of `Hom(Y ⊙ₗ m, m)`, and `Hom(𝟙, A)` that of `Hom(m, m)`.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat.Ostrik

section Section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- The multiplication of the algebra of internal endomorphisms is the lineator followed by the
internal Hom of the evaluation. -/
theorem comp_eq_tau_comp_ihomMap_ev :
    InternalHom.comp (ih m) (ih m) (ih m) = tau ih (ih m).obj m ≫ ihomMap ih (ih m).ev := by
  apply (ih m).hom_ext_ev
  rw [InternalHom.comp_ev, comp_actionHomLeft, Category.assoc, ihomMap_ev, tau_ev_assoc]

/-- A section `σ` of the evaluation `Hom(m, m) ⊙ₗ m ⟶ m` which is compatible with the action of
`Hom(m, m)` gives a section of the multiplication of `Hom(m, m)` that commutes with the left and
the right multiplication, when the lineator at `(Hom(m, m), m)` is an isomorphism. -/
theorem exists_section_comp [IsIso (tau ih (ih m).obj m)]
    (σ : m ⟶ (ih m).obj ⊙ₗ m) (h₁ : σ ≫ (ih m).ev = 𝟙 m)
    (h₂ : (ih m).ev ≫ σ = (ih m).obj ⊴ₗ σ ≫ (αₗ (ih m).obj (ih m).obj m).inv ≫
      InternalHom.comp (ih m) (ih m) (ih m) ⊵ₗ m) :
    ∃ s : (ih m).obj ⟶ (ih m).obj ⊗ (ih m).obj,
      s ≫ InternalHom.comp (ih m) (ih m) (ih m) = 𝟙 (ih m).obj ∧
      (ih m).obj ◁ s ≫ (α_ (ih m).obj (ih m).obj (ih m).obj).inv ≫
          InternalHom.comp (ih m) (ih m) (ih m) ▷ (ih m).obj =
        InternalHom.comp (ih m) (ih m) (ih m) ≫ s ∧
      s ▷ (ih m).obj ≫ (α_ (ih m).obj (ih m).obj (ih m).obj).hom ≫
          (ih m).obj ◁ InternalHom.comp (ih m) (ih m) (ih m) =
        InternalHom.comp (ih m) (ih m) (ih m) ≫ s := by
  have hμ := comp_eq_tau_comp_ihomMap_ev ih (m := m)
  refine ⟨ihomMap ih σ ≫ inv (tau ih (ih m).obj m), ?_, ?_, ?_⟩
  · rw [hμ, Category.assoc, IsIso.inv_hom_id_assoc, ← ihomMap_comp, h₁, ihomMap_id]
  · have hassoc : tau ih ((ih m).obj ⊗ (ih m).obj) m =
        (α_ (ih m).obj (ih m).obj (ih m).obj).hom ≫ (ih m).obj ◁ tau ih (ih m).obj m ≫
          tau ih (ih m).obj ((ih m).obj ⊙ₗ m) ≫
            ihomMap ih (αₗ (ih m).obj (ih m).obj m).inv := by
      have h := tau_associativity ih (ih m).obj (ih m).obj m
      calc tau ih ((ih m).obj ⊗ (ih m).obj) m
          = tau ih ((ih m).obj ⊗ (ih m).obj) m ≫ ihomMap ih (αₗ (ih m).obj (ih m).obj m).hom ≫
              ihomMap ih (αₗ (ih m).obj (ih m).obj m).inv := by
            rw [← ihomMap_comp, Iso.hom_inv_id, ihomMap_id, Category.comp_id]
        _ = _ := by rw [reassoc_of% h]
    rw [← cancel_mono (tau ih (ih m).obj m)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [tau_naturality_left, hassoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_inv_hom'_assoc]
    rw [tau_naturality_right_assoc, ← ihomMap_comp, ← ihomMap_comp, ← h₂, ihomMap_comp, hμ,
      Category.assoc]
  · have hr : inv (tau ih (ih m).obj m) ▷ (ih m).obj ≫
        (α_ (ih m).obj (ih m).obj (ih m).obj).hom ≫ (ih m).obj ◁ ract ih m =
        ract ih ((ih m).obj ⊙ₗ m) ≫ inv (tau ih (ih m).obj m) := by
      rw [← cancel_epi (tau ih (ih m).obj m ▷ (ih m).obj), ← cancel_mono (tau ih (ih m).obj m)]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hom_inv_whiskerRight'_assoc]
      exact (tau_ract ih (ih m).obj m).symm
    change _ ▷ _ ≫ _ ≫ _ ◁ ract ih m = ract ih m ≫ _
    rw [comp_whiskerRight, Category.assoc, hr, ract_ihomMap_assoc]

/-- The structure isomorphism `X ⊙ₗ (Hom(m, n) ⊙ₗ m) ≅ Hom(m, X ⊙ₗ n) ⊙ₗ m` of the functor
`n ↦ Hom(m, n) ⊙ₗ m`: the associativity constraint of the action followed by the lineator of the
internal Hom functor. -/
noncomputable def homActIso (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (X : C) (n : M) :
    X ⊙ₗ (ih n).obj ⊙ₗ m ≅ (ih (X ⊙ₗ n)).obj ⊙ₗ m :=
  (αₗ X (ih n).obj m).symm ≪≫
    (actionRight C m).mapIso (@asIso _ _ _ _ (tau ih X n) (hiso X n))

/-- The structure isomorphism is the associator of the action followed by the lineator. -/
theorem homActIso_hom (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (X : C) (n : M) :
    (homActIso ih hiso X n).hom = (αₗ X (ih n).obj m).inv ≫ tau ih X n ⊵ₗ m := rfl

/-- The structure isomorphism is natural in the acting object. -/
theorem homActIso_naturality_left (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) {X X' : C}
    (f : X ⟶ X') (n : M) :
    f ⊵ₗ ((ih n).obj ⊙ₗ m) ≫ (homActIso ih hiso X' n).hom =
      (homActIso ih hiso X n).hom ≫ ihomMap ih (f ⊵ₗ n) ⊵ₗ m := by
  rw [homActIso_hom, homActIso_hom, Category.assoc, ← comp_actionHomLeft,
    ← tau_naturality_left, comp_actionHomLeft, whiskerRight_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The structure isomorphism is natural in the object acted on. -/
theorem homActIso_naturality_right (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (X : C)
    {n n' : M} (g : n ⟶ n') :
    X ⊴ₗ (ihomMap ih g ⊵ₗ m) ≫ (homActIso ih hiso X n').hom =
      (homActIso ih hiso X n).hom ≫ ihomMap ih (X ⊴ₗ g) ⊵ₗ m := by
  rw [homActIso_hom, homActIso_hom, Category.assoc, ← comp_actionHomLeft,
    ← tau_naturality_right, comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The structure isomorphism is compatible with the associativity constraints. -/
theorem homActIso_associativity (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (X Y : C)
    (n : M) :
    (homActIso ih hiso (X ⊗ Y) n).hom ≫ ihomMap ih (αₗ X Y n).hom ⊵ₗ m =
      (αₗ X Y ((ih n).obj ⊙ₗ m)).hom ≫ X ⊴ₗ (homActIso ih hiso Y n).hom ≫
        (homActIso ih hiso X (Y ⊙ₗ n)).hom := by
  rw [homActIso_hom, homActIso_hom, homActIso_hom, Category.assoc, ← comp_actionHomLeft,
    tau_associativity, comp_actionHomLeft, comp_actionHomLeft, actionHomRight_comp,
    Category.assoc, Iso.inv_comp_eq, ← associator_actionHom_assoc,
    ← actionHomRight_comp_assoc, Iso.hom_inv_id, actionHomRight_id, Category.id_comp,
    whiskerLeft_actionHomLeft, Category.assoc, Category.assoc]

/-- The structure isomorphism is compatible with the unit constraints. -/
theorem homActIso_unitality (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (n : M) :
    (λₗ ((ih n).obj ⊙ₗ m)).hom =
      (homActIso ih hiso (𝟙_ C) n).hom ≫ ihomMap ih (λₗ n).hom ⊵ₗ m := by
  rw [homActIso_hom, Category.assoc, ← comp_actionHomLeft, ← tau_unitality,
    leftUnitor_actionHom, Iso.inv_hom_id_assoc]

/-- The module structure of the functor `n ↦ Hom(m, n) ⊙ₗ m`, when the lineators of the
internal Hom functor are isomorphisms. -/
@[instance_reducible]
noncomputable def homActLeftLinear (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) :
    (ihom ih ⋙ actionRight C m).LeftLinear C :=
  leftLinearOfIso (ihom ih ⋙ actionRight C m) (homActIso ih hiso)
    (fun f n => homActIso_naturality_left ih hiso f n)
    (fun X _ _ g => homActIso_naturality_right ih hiso X g)
    (fun X Y n => homActIso_associativity ih hiso X Y n)
    (fun n => homActIso_unitality ih hiso n)

end Section

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

include k in
/-- The functor `X ↦ X ⊙ₗ m` is additive when the action is bilinear. -/
theorem actionRight_additive (m : M) : (actionRight C m).Additive :=
  ⟨fun {_ _} {f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩

/-- The functor `X ↦ X ⊙ₗ m` is linear when the action is bilinear. -/
theorem actionRight_linear (m : M) : (actionRight C m).Linear k :=
  ⟨fun {_ _} f r => ActionLinear.smul_actionHomLeft r f m⟩

include k in
/-- The functor `n ↦ Hom(m, n) ⊙ₗ m` is additive when the action is bilinear. -/
theorem homAct_additive : (ihom ih ⋙ actionRight C m).Additive := by
  have := ihom_additive (k := k) ih
  have := actionRight_additive k (C := C) m
  infer_instance

/-- The functor `n ↦ Hom(m, n) ⊙ₗ m` is linear when the action is bilinear. -/
theorem homAct_linear : (ihom ih ⋙ actionRight C m).Linear k := by
  have := ihom_additive (k := k) ih
  have := ihom_linear (k := k) ih
  have := actionRight_additive k (C := C) m
  have := actionRight_linear k (C := C) m
  infer_instance

/-- The module endofunctor `n ↦ Hom(m, n) ⊙ₗ m` of `M`, when the lineators of the internal Hom
functor are isomorphisms and additive endofunctors of `M` preserve finite colimits. -/
noncomputable def homActEnd (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n))
    (hcolim : ∀ (F : M ⥤ M) [F.Additive], PreservesFiniteColimits F) : ModuleEnd k C M where
  toFunctor := ihom ih ⋙ actionRight C m
  additive := homAct_additive k ih
  linear := homAct_linear k ih
  preservesFiniteColimits := @hcolim _ (homAct_additive k ih)
  leftLinear := homActLeftLinear ih hiso

/-- The evaluation `Hom(m, n) ⊙ₗ m ⟶ n`, as a morphism of module endofunctors to the identity. -/
noncomputable def evEnd (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n))
    (hcolim : ∀ (F : M ⥤ M) [F.Additive], PreservesFiniteColimits F) :
    homActEnd k ih hiso hcolim ⟶ 𝟙_ (ModuleEnd k C M) :=
  ⟨{ app := fun n => (ih n).ev
     naturality := fun _ _ f => ihomMap_ev ih f }, fun X n => by
    change (homActIso ih hiso X n).inv ≫ X ⊴ₗ (ih n).ev = (ih (X ⊙ₗ n)).ev ≫ 𝟙 _
    rw [Category.comp_id, Iso.inv_comp_eq, homActIso_hom, Category.assoc, tau_ev,
      Iso.inv_hom_id_assoc]⟩

/-- The evaluation is an epimorphism of module endofunctors when every object of `M` is a
retract of an object `X ⊙ₗ m`. -/
theorem epi_evEnd (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n))
    (hcolim : ∀ (F : M ⥤ M) [F.Additive], PreservesFiniteColimits F)
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n) :
    Epi (evEnd k ih hiso hcolim) := by
  refine ⟨fun {Z} g h w => ModuleEnd.hom_ext fun n => ?_⟩
  obtain ⟨X, i, r, hir⟩ := hgen n
  obtain ⟨gn, hgn⟩ : ∃ f : n ⟶ Z.toFunctor.obj n, f = (ModuleEnd.natTrans g).app n := ⟨_, rfl⟩
  obtain ⟨hn, hhn⟩ : ∃ f : n ⟶ Z.toFunctor.obj n, f = (ModuleEnd.natTrans h).app n := ⟨_, rfl⟩
  have hw : (ih n).ev ≫ gn = (ih n).ev ≫ hn := by
    rw [hgn, hhn]
    exact congrArg (fun f => (ModuleEnd.natTrans f).app n) w
  have hsec : (i ≫ (ih (X ⊙ₗ m)).homEquiv X (𝟙 _) ⊵ₗ m ≫ ihomMap ih r ⊵ₗ m) ≫ (ih n).ev =
      𝟙 n := by
    rw [Category.assoc, Category.assoc, ihomMap_ev, ← Category.assoc (_ ⊵ₗ m),
      InternalHom.homEquiv_actionHomLeft_comp_ev, Category.id_comp, hir]
  rw [← hgn, ← hhn]
  calc gn = ((i ≫ (ih (X ⊙ₗ m)).homEquiv X (𝟙 _) ⊵ₗ m ≫ ihomMap ih r ⊵ₗ m) ≫ (ih n).ev) ≫ gn := by
        rw [hsec, Category.id_comp]
    _ = ((i ≫ (ih (X ⊙ₗ m)).homEquiv X (𝟙 _) ⊵ₗ m ≫ ihomMap ih r ⊵ₗ m) ≫ (ih n).ev) ≫ hn := by
        rw [Category.assoc, hw, ← Category.assoc]
    _ = hn := by rw [hsec, Category.id_comp]

/-- The algebra of internal endomorphisms of a generator is separable when every epimorphism
of module endofunctors splits, the lineators of the internal Hom functor being isomorphisms
and additive endofunctors of `M` preserving finite colimits. -/
theorem isSeparableAlgebra_endMon (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n))
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n)
    (hcolim : ∀ (F : M ⥤ M) [F.Additive], PreservesFiniteColimits F)
    (hsplit : ∀ {F G : ModuleEnd k C M} (f : F ⟶ G), Epi f → ∃ s : G ⟶ F, s ≫ f = 𝟙 G) :
    IsSeparableAlgebra (endMon ih).X := by
  obtain ⟨σ, hσ⟩ := hsplit (evEnd k ih hiso hcolim) (epi_evEnd k ih hiso hcolim hgen)
  have := hiso (ih m).obj m
  obtain ⟨σm, hσm⟩ : ∃ f : m ⟶ (ih m).obj ⊙ₗ m, f = (ModuleEnd.natTrans σ).app m := ⟨_, rfl⟩
  obtain ⟨σA, hσA⟩ : ∃ f : (ih m).obj ⊙ₗ m ⟶ (ih ((ih m).obj ⊙ₗ m)).obj ⊙ₗ m,
    f = (ModuleEnd.natTrans σ).app ((ih m).obj ⊙ₗ m) := ⟨_, rfl⟩
  have h₁ : σm ≫ (ih m).ev = 𝟙 m := by
    rw [hσm]
    exact congrArg (fun f => (ModuleEnd.natTrans f).app m) hσ
  have hnat : (ih m).ev ≫ σm = σA ≫ ihomMap ih (ih m).ev ⊵ₗ m := by
    rw [hσm, hσA]
    exact (ModuleEnd.natTrans σ).naturality (ih m).ev
  have hmod : (ih m).obj ⊴ₗ σm = σA ≫ (homActIso ih hiso (ih m).obj m).inv := by
    rw [hσm, hσA]
    exact (Category.id_comp _).symm.trans (ModuleEnd.δₗ_natTrans σ (ih m).obj m)
  have h₂ : (ih m).ev ≫ σm = (ih m).obj ⊴ₗ σm ≫ (αₗ (ih m).obj (ih m).obj m).inv ≫
      InternalHom.comp (ih m) (ih m) (ih m) ⊵ₗ m := by
    rw [hnat, hmod, Category.assoc, comp_eq_tau_comp_ihomMap_ev, comp_actionHomLeft,
      ← Category.assoc (αₗ (ih m).obj (ih m).obj m).inv, ← homActIso_hom ih hiso,
      Iso.inv_hom_id_assoc]
  exact exists_section_comp ih σm h₁ h₂


/-- The morphisms from an object `Y` to the algebra of internal endomorphisms of `m` form a
space of the dimension of the morphisms `Y ⊙ₗ m ⟶ m`. -/
theorem finrank_hom_endMon (Y : C) :
    Module.finrank k (Y ⟶ (endMon ih).X) = Module.finrank k (Y ⊙ₗ m ⟶ m) := by
  let e : (Y ⊙ₗ m ⟶ m) ≃ₗ[k] (Y ⟶ (ih m).obj) :=
    { toFun := (ih m).homEquiv Y
      map_add' := fun a b => InternalHom.homEquiv_add _
        (fun f g => ActionLinear.add_actionHomLeft (k := k) f g m) a b
      map_smul' := fun r a => InternalHom.homEquiv_smul _
        (fun r _ _ f => ActionLinear.smul_actionHomLeft (k := k) r f m) r a
      invFun := ((ih m).homEquiv Y).symm
      left_inv := ((ih m).homEquiv Y).left_inv
      right_inv := ((ih m).homEquiv Y).right_inv }
  exact e.finrank_eq.symm

/-- The morphisms from the unit object to the algebra of internal endomorphisms of `m` form a
space of the dimension of the endomorphisms of `m`. -/
theorem finrank_unit_hom_endMon :
    Module.finrank k (𝟙_ C ⟶ (endMon ih).X) = Module.finrank k (m ⟶ m) :=
  (finrank_hom_endMon k ih (𝟙_ C)).trans
    (Linear.homCongr k (λₗ[C] m) (Iso.refl m)).finrank_eq

end TensorCat.Ostrik
