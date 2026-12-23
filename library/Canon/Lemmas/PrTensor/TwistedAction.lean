/-
The unit law of the relative Deligne–Kelly tensor product for a twisted regular action.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The unit law for a twisted regular action

Let `Φ` be a monoidal endofunctor of a monoidal category `C` with a monoidal isomorphism
`φ : Φ ≅ 𝟭 C`. Then `C` acts on itself from the left by `c ⊙ₗ c' = Φ c ⊗ c'`, and for every
right `C`-module category `M` the action functor `M × C → M` is balanced for this twisted
action, by `(m ⊙ᵣ c) ⊙ᵣ c' ≅ m ⊙ᵣ (c ⊗ c') ≅ m ⊙ᵣ (Φ c ⊗ c')`. In the presentable setting it
exhibits `M` as the relative Deligne–Kelly tensor product of `M` and `C` over `C`.

* `PrTensorLemmas.twistedLeftAction Φ`: the left action `c ⊙ₗ c' = Φ c ⊗ c'`.
* `PrTensorLemmas.twistedBalancing Φ φ`, `PrTensorLemmas.twistedOfRightAction Φ φ hφ h`: the
  balancing and the balanced functor.
* `PrTensorLemmas.isRelativeDeligneKellyProduct_twistedOfRightAction`: the unit law.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ v₂ u₁ u₂ u

section Twist

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

attribute [local instance] endofunctorMonoidalCategory

/-- The left action of a monoidal category `C` on itself twisted by a monoidal endofunctor
`Φ`: `c ⊙ₗ c' = Φ c ⊗ c'`. -/
@[instance_reducible]
noncomputable def twistedLeftAction (Φ : C ⥤ C) [Φ.Monoidal] : MonoidalLeftAction C C :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (Φ ⋙ MonoidalLeftAction.curriedActionMop C C)

variable {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction C M]

/-- The balancing `(m ⊙ᵣ c) ⊙ᵣ c' ≅ m ⊙ᵣ (c ⊗ c') ≅ m ⊙ᵣ (Φ c ⊗ c')` of the action functor
`M × C → M` of a right module category, for the left action of `C` on itself twisted by an
endofunctor `Φ` isomorphic to the identity: the associator of the action followed by the
inverse of the isomorphism `φ : Φ ≅ 𝟭 C` at `c`. -/
noncomputable def twistedBalancing (Φ : C ⥤ C) (φ : Φ ≅ 𝟭 C) (m : M) (c c' : C) :
    (m ⊙ᵣ c) ⊙ᵣ c' ≅ m ⊙ᵣ (Φ.obj c ⊗ c') :=
  (αᵣ m c c').symm ≪≫
    ((MonoidalRightAction.curriedAction C M).mapIso
      (whiskerRightIso (φ.symm.app c) c')).app m

/-- The forward direction of the twisted balancing: the inverse associator of the right action
followed by the action of `φ⁻¹_c ▷ c'`. -/
theorem twistedBalancing_hom (Φ : C ⥤ C) (φ : Φ ≅ 𝟭 C) (m : M) (c c' : C) :
    (twistedBalancing Φ φ m c c').hom = (αᵣ m c c').inv ≫ (m ⊴ᵣ (φ.inv.app c ▷ c')) :=
  rfl

/-- The twisted balancing is natural in the three variables. -/
theorem twistedBalancing_naturality (Φ : C ⥤ C) (φ : Φ ≅ 𝟭 C) {m m' : M} {c d c' d' : C}
    (f : m ⟶ m') (g : c ⟶ d) (h : c' ⟶ d') :
    (f ⊙ᵣₘ g) ⊵ᵣ c' ≫ (m' ⊙ᵣ d) ⊴ᵣ h ≫ (twistedBalancing Φ φ m' d d').hom =
      (twistedBalancing Φ φ m c c').hom ≫ f ⊵ᵣ (Φ.obj c ⊗ c') ≫
        m' ⊴ᵣ (Φ.map g ▷ c' ≫ Φ.obj d ◁ h) := by
  have h1 : (f ⊙ᵣₘ g) ⊵ᵣ c' ≫ (m' ⊙ᵣ d) ⊴ᵣ h ≫ (αᵣ m' d d').inv =
      (αᵣ m c c').inv ≫ f ⊵ᵣ (c ⊗ c') ≫ m' ⊴ᵣ (g ⊗ₘ h) := by
    rw [← Category.assoc, ← MonoidalRightAction.actionHom_def,
      ← MonoidalRightAction.actionHom_def, Iso.comp_inv_eq, Category.assoc,
      MonoidalRightAction.actionAssocIso_hom_naturality, Iso.inv_hom_id_assoc]
  have h2 : (g ⊗ₘ h) ≫ (φ.inv.app d ▷ d') =
      (φ.inv.app c ▷ c') ≫ (Φ.map g ▷ c' ≫ Φ.obj d ◁ h) := by
    have h3 : g ≫ φ.inv.app d = φ.inv.app c ≫ Φ.map g := φ.inv.naturality g
    rw [tensorHom_def, Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc, h3,
      comp_whiskerRight_assoc]
  rw [twistedBalancing_hom, twistedBalancing_hom, reassoc_of% h1, Category.assoc,
    MonoidalRightAction.action_exchange_assoc, ← MonoidalRightAction.actionHomRight_comp,
    ← MonoidalRightAction.actionHomRight_comp, h2]

/-- The comultiplication `Φ (c ⊗ c') ⟶ Φ c ⊗ Φ c'` of `Φ` followed by the tensor product of the
components at `c` and `c'` of a monoidal isomorphism `φ : Φ ≅ 𝟭 C` is the component of `φ` at
`c ⊗ c'`. -/
theorem δ_comp_hom_app_tensor (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom) (c c' : C) :
    Functor.OplaxMonoidal.δ Φ c c' ≫ (φ.hom.app c ⊗ₘ φ.hom.app c') = φ.hom.app (c ⊗ c') := by
  have h := hφ.tensor c c'
  rw [Functor.LaxMonoidal.id_μ, Category.comp_id] at h
  rw [← h, Functor.Monoidal.δ_μ_assoc]

/-- The inverse of a monoidal isomorphism `φ : Φ ≅ 𝟭 C` followed by the comultiplication
`Φ (c ⊗ c') ⟶ Φ c ⊗ Φ c'` of `Φ` is the tensor product of its components at `c` and `c'`. -/
theorem inv_app_tensor_comp_δ (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom) (c c' : C) :
    φ.inv.app (c ⊗ c') ≫ Functor.OplaxMonoidal.δ Φ c c' = φ.inv.app c ⊗ₘ φ.inv.app c' := by
  rw [← cancel_mono (φ.hom.app c ⊗ₘ φ.hom.app c'), Category.assoc,
    δ_comp_hom_app_tensor Φ φ hφ]
  simp [tensorHom_comp_tensorHom]

/-- The component at the unit object of the inverse of a monoidal isomorphism `φ : Φ ≅ 𝟭 C`
is inverse to the counit `Φ (𝟙_ C) ⟶ 𝟙_ C` of `Φ`. -/
theorem inv_app_unit_comp_η (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom) :
    φ.inv.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η Φ = 𝟙 _ := by
  have h := hφ.unit
  rw [Functor.LaxMonoidal.id_ε] at h
  rw [← cancel_mono (Functor.LaxMonoidal.ε Φ ≫ φ.hom.app (𝟙_ C)), Category.assoc,
    Functor.Monoidal.η_ε_assoc, ← NatTrans.comp_app, φ.inv_hom_id, h]
  simp

/-- The pentagon for the twisted balancing: balancing `c ⊗ c'` at once and then applying the
associator `Φ (c ⊗ c') ⊗ c'' ≅ Φ c ⊗ (Φ c' ⊗ c'')` of the twisted action is applying the
associator of the right action and then balancing `c'` and `c` in turn. -/
theorem twistedBalancing_pentagon (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom) (m : M) (c c' c'' : C) :
    (αᵣ m c c').hom ⊵ᵣ c'' ≫ (twistedBalancing Φ φ (m ⊙ᵣ c) c' c'').hom ≫
        (twistedBalancing Φ φ m c (Φ.obj c' ⊗ c'')).hom =
      (twistedBalancing Φ φ m (c ⊗ c') c'').hom ≫
        m ⊴ᵣ (Functor.OplaxMonoidal.δ Φ c c' ▷ c'' ≫ (α_ (Φ.obj c) (Φ.obj c') c'').hom) := by
  have hpent : (αᵣ m c c').hom ⊵ᵣ c'' ≫ (αᵣ (m ⊙ᵣ c) c' c'').inv ≫ (αᵣ m c (c' ⊗ c'')).inv =
      (αᵣ m (c ⊗ c') c'').inv ≫ m ⊴ᵣ (α_ c c' c'').hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← MonoidalRightAction.actionHom_associator]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hnat : (m ⊙ᵣ c) ⊴ᵣ (φ.inv.app c' ▷ c'') ≫ (αᵣ m c (Φ.obj c' ⊗ c'')).inv =
      (αᵣ m c (c' ⊗ c'')).inv ≫ m ⊴ᵣ (c ◁ (φ.inv.app c' ▷ c'')) := by
    rw [MonoidalRightAction.whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  have hC : (α_ c c' c'').hom ≫ c ◁ (φ.inv.app c' ▷ c'') ≫ φ.inv.app c ▷ (Φ.obj c' ⊗ c'') =
      φ.inv.app (c ⊗ c') ▷ c'' ≫ Functor.OplaxMonoidal.δ Φ c c' ▷ c'' ≫
        (α_ (Φ.obj c) (Φ.obj c') c'').hom := by
    have e : (φ.inv.app c ⊗ₘ φ.inv.app c') ▷ c'' ≫ (α_ (Φ.obj c) (Φ.obj c') c'').hom =
        (α_ c c' c'').hom ≫ c ◁ (φ.inv.app c' ▷ c'') ≫ φ.inv.app c ▷ (Φ.obj c' ⊗ c'') := by
      rw [← tensorHom_id (φ.inv.app c ⊗ₘ φ.inv.app c') c'', associator_naturality,
        tensorHom_id, tensorHom_def']
      rfl
    rw [← comp_whiskerRight_assoc, inv_app_tensor_comp_δ Φ φ hφ, e]
  rw [twistedBalancing_hom, twistedBalancing_hom, twistedBalancing_hom]
  simp only [Category.assoc]
  rw [reassoc_of% hnat, reassoc_of% hpent, ← MonoidalRightAction.actionHomRight_comp,
    ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp, hC]

/-- The triangle for the twisted balancing: balancing the unit object and then removing
`Φ (𝟙_ C)` with the unitor of the twisted action is removing the unit object with the unitor of
the right action. -/
theorem twistedBalancing_triangle (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom) (m : M) (c : C) :
    (twistedBalancing Φ φ m (𝟙_ C) c).hom ≫
        m ⊴ᵣ (Functor.OplaxMonoidal.η Φ ▷ c ≫ (λ_ c).hom) = (ρᵣ m).hom ⊵ᵣ c := by
  rw [twistedBalancing_hom, Category.assoc, ← MonoidalRightAction.actionHomRight_comp,
    ← comp_whiskerRight_assoc, inv_app_unit_comp_η Φ φ hφ]
  simp

end Twist

section TwistedUnit

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction C M]

/-- The action functor `M × C → M` of a right module category, as a balanced functor for
the left action of `C` on itself twisted by a monoidal endofunctor `Φ` with a monoidal
isomorphism `φ : Φ ≅ 𝟭 C`; the balancing is `twistedBalancing Φ φ`. -/
noncomputable def twistedOfRightAction (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom)
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    letI := twistedLeftAction Φ
    BalancedFunctor k C M C M :=
  letI := twistedLeftAction Φ
  { functor := (MonoidalRightAction.curriedAction C M).flip
    isRightExactBilinear := ⟨h.2, h.1⟩
    balancing := fun m c c' => twistedBalancing Φ φ m c c'
    balancing_naturality := fun f g h => twistedBalancing_naturality Φ φ f g h
    pentagon := fun m c c' c'' => twistedBalancing_pentagon Φ φ hφ m c c' c''
    triangle := fun m c => twistedBalancing_triangle Φ φ hφ m c }

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- Composition with the action functor `M × C → M`, balanced for the twisted regular action,
is faithful: a transformation of functors on `M` is determined by its components at the
objects `m ⊙ᵣ c`. -/
theorem twistedOfRightAction_postcompFunctor_faithful (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom)
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    letI := twistedLeftAction Φ
    ((twistedOfRightAction Φ φ hφ h).postcompFunctor L).Faithful := by
  let := twistedLeftAction Φ
  refine ⟨fun {G G'} θ θ' e => ?_⟩
  apply ObjectProperty.hom_ext
  refine RightActionUnit.natTrans_ext_of_unit (C := C) fun m => ?_
  exact congrArg (fun η => (η.natTrans.app m).app (𝟙_ C)) e

/-- Composition with the action functor `M × C → M`, balanced for the twisted regular action,
is full: a balanced transformation between two composites comes from the transformation read
off at the unit object. -/
theorem twistedOfRightAction_postcompFunctor_full (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom)
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    letI := twistedLeftAction Φ
    ((twistedOfRightAction Φ φ hφ h).postcompFunctor L).Full := by
  let := twistedLeftAction Φ
  refine ⟨fun {G G'} η => ?_⟩
  let comp : ∀ (m : M) (c : C), G.obj.obj (m ⊙ᵣ c) ⟶ G'.obj.obj (m ⊙ᵣ c) :=
    fun m c => (η.natTrans.app m).app c
  have hr : ∀ (m : M) {c c' : C} (g : c ⟶ c'),
      G.obj.map (m ⊴ᵣ g) ≫ comp m c' = comp m c ≫ G'.obj.map (m ⊴ᵣ g) :=
    fun m _ _ g => (η.natTrans.app m).naturality g
  have hl : ∀ {m m' : M} (f : m ⟶ m'),
      G.obj.map (f ⊵ᵣ (𝟙_ C)) ≫ comp m' (𝟙_ C) = comp m (𝟙_ C) ≫ G'.obj.map (f ⊵ᵣ (𝟙_ C)) :=
    fun f => congrArg (fun t => t.app (𝟙_ C)) (η.natTrans.naturality f)
  have hα : ∀ (m : M) (c c' : C),
      G.obj.map (αᵣ m c c').inv ≫ comp m (c ⊗ c') =
        comp (m ⊙ᵣ c) c' ≫ G'.obj.map (αᵣ m c c').inv := by
    intro m c c'
    have h1 : G.obj.map ((αᵣ m c c').inv ≫ m ⊴ᵣ (φ.inv.app c ▷ c')) ≫
          comp m (Φ.obj c ⊗ c') =
        comp (m ⊙ᵣ c) c' ≫ G'.obj.map ((αᵣ m c c').inv ≫ m ⊴ᵣ (φ.inv.app c ▷ c')) :=
      η.comm m c c'
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hr m (φ.inv.app c ▷ c')] at h1
    rw [← cancel_mono (G'.obj.map (m ⊴ᵣ (φ.inv.app c ▷ c'))), Category.assoc, Category.assoc]
    exact h1
  refine ⟨ObjectProperty.homMk
    { app := RightActionUnit.descApp comp
      naturality := fun m m' f => RightActionUnit.descApp_naturality _ hl f }, ?_⟩
  apply BalancedFunctor.Hom.ext
  ext m c
  exact RightActionUnit.descApp_action _ hr hα m c

/-- A functor `F` on `M × C` that is balanced for the twisted regular action is isomorphic,
as a balanced functor, to the action `M × C → M` followed by the restriction `F (-, 𝟙_ C)` of
`F` to the unit object. -/
theorem nonempty_twistedOfRightAction_postcomp_iso (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom)
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    letI := twistedLeftAction Φ
    ∀ F : BalancedFunctor k C M C L,
      Nonempty ((twistedOfRightAction Φ φ hφ h).postcomp (F.functor.flip.obj (𝟙_ C))
        (F.isRightExactBilinear.2 (𝟙_ C)) ≅ F) := by
  let := twistedLeftAction Φ
  intro F
  -- the balancing of `F`, with the twisted action spelled out
  let b : ∀ (m : M) (c c' : C),
      (F.functor.obj (m ⊙ᵣ c)).obj c' ≅ (F.functor.obj m).obj (Φ.obj c ⊗ c') :=
    fun m c c' => F.balancing m c c'
  have hbnat : ∀ {m m' : M} {c₁ c₂ c₃ c₄ : C} (f : m ⟶ m') (g : c₁ ⟶ c₂) (h' : c₃ ⟶ c₄),
      (F.functor.map (f ⊙ᵣₘ g)).app c₃ ≫ (F.functor.obj (m' ⊙ᵣ c₂)).map h' ≫
          (b m' c₂ c₄).hom =
        (b m c₁ c₃).hom ≫ (F.functor.map f).app (Φ.obj c₁ ⊗ c₃) ≫
          (F.functor.obj m').map (Φ.map g ▷ c₃ ≫ Φ.obj c₂ ◁ h') :=
    fun f g h' => F.balancing_naturality f g h'
  have hbpent : ∀ (m : M) (c c' c'' : C),
      (F.functor.map (αᵣ m c c').hom).app c'' ≫ (b (m ⊙ᵣ c) c' c'').hom ≫
          (b m c (Φ.obj c' ⊗ c'')).hom =
        (b m (c ⊗ c') c'').hom ≫ (F.functor.obj m).map
          (Functor.OplaxMonoidal.δ Φ c c' ▷ c'' ≫ (α_ (Φ.obj c) (Φ.obj c') c'').hom) :=
    fun m c c' c'' => F.pentagon m c c' c''
  -- the balancing of `F` for the untwisted regular action
  let β : ∀ (m : M) (c c' : C), (F.functor.obj (m ⊙ᵣ c)).obj c' ≅ (F.functor.obj m).obj (c ⊗ c') :=
    fun m c c' => b m c c' ≪≫ (F.functor.obj m).mapIso (whiskerRightIso (φ.app c) c')
  have hβhom : ∀ (m : M) (c c' : C), (β m c c').hom =
      (b m c c').hom ≫ (F.functor.obj m).map (φ.hom.app c ▷ c') := fun _ _ _ => rfl
  have hβ : ∀ {m m' : M} {c₁ c₂ c₃ c₄ : C} (f : m ⟶ m') (g : c₁ ⟶ c₂) (h' : c₃ ⟶ c₄),
      (F.functor.map (f ⊙ᵣₘ g)).app c₃ ≫ (F.functor.obj (m' ⊙ᵣ c₂)).map h' ≫ (β m' c₂ c₄).hom =
        (β m c₁ c₃).hom ≫ (F.functor.map f).app (c₁ ⊗ c₃) ≫ (F.functor.obj m').map (g ⊗ₘ h') := by
    intro m m' c₁ c₂ c₃ c₄ f g h'
    have h2 : (Φ.map g ▷ c₃ ≫ Φ.obj c₂ ◁ h') ≫ (φ.hom.app c₂ ▷ c₄) =
        (φ.hom.app c₁ ▷ c₃) ≫ (g ⊗ₘ h') := by
      have h3 : Φ.map g ≫ φ.hom.app c₂ = φ.hom.app c₁ ≫ g := φ.hom.naturality g
      rw [Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc, h3,
        comp_whiskerRight_assoc, ← tensorHom_def]
    have hn : (F.functor.obj m).map (φ.hom.app c₁ ▷ c₃) ≫ (F.functor.map f).app (c₁ ⊗ c₃) =
        (F.functor.map f).app (Φ.obj c₁ ⊗ c₃) ≫ (F.functor.obj m').map (φ.hom.app c₁ ▷ c₃) :=
      (F.functor.map f).naturality (φ.hom.app c₁ ▷ c₃)
    rw [hβhom, hβhom, reassoc_of% (hbnat f g h'), ← Functor.map_comp, h2, Functor.map_comp,
      Category.assoc, reassoc_of% hn]
  have hpent : ∀ (m : M) (c c' c'' : C),
      (F.functor.map (αᵣ m c c').hom).app c'' ≫ (β (m ⊙ᵣ c) c' c'').hom ≫
          (β m c (c' ⊗ c'')).hom =
        (β m (c ⊗ c') c'').hom ≫ (F.functor.obj m).map (α_ c c' c'').hom := by
    intro m c c' c''
    have h2 : (F.functor.obj (m ⊙ᵣ c)).map (φ.hom.app c' ▷ c'') ≫ (b m c (c' ⊗ c'')).hom =
        (b m c (Φ.obj c' ⊗ c'')).hom ≫
          (F.functor.obj m).map (Φ.obj c ◁ (φ.hom.app c' ▷ c'')) := by
      have h3 := hbnat (𝟙 m) (𝟙 c) (φ.hom.app c' ▷ c'')
      simpa using h3
    have hC : (Functor.OplaxMonoidal.δ Φ c c' ▷ c'' ≫ (α_ (Φ.obj c) (Φ.obj c') c'').hom) ≫
          Φ.obj c ◁ (φ.hom.app c' ▷ c'') ≫ φ.hom.app c ▷ (c' ⊗ c'') =
        φ.hom.app (c ⊗ c') ▷ c'' ≫ (α_ c c' c'').hom := by
      have e := associator_naturality (φ.hom.app c) (φ.hom.app c') (𝟙 c'')
      rw [tensorHom_id, tensorHom_id, tensorHom_def' (φ.hom.app c) (φ.hom.app c' ▷ c'')] at e
      rw [← δ_comp_hom_app_tensor Φ φ hφ, comp_whiskerRight, Category.assoc, Category.assoc]
      exact congrArg (fun t => Functor.OplaxMonoidal.δ Φ c c' ▷ c'' ≫ t) e.symm
    rw [hβhom, hβhom, hβhom]
    simp only [Category.assoc]
    rw [reassoc_of% h2, reassoc_of% (hbpent m c c' c''), ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, hC]
  refine ⟨BalancedFunctor.isoMk
    (NatIso.ofComponents (fun m => NatIso.ofComponents
      (fun c => RightActionUnit.unitIso F.functor β m c)
      (fun {c c'} g => RightActionUnit.unitIso_naturality_right hβ m g))
      (fun {m m'} f => by
        ext c
        exact RightActionUnit.unitIso_naturality_left hβ f c))
    (fun m c c' => ?_)⟩
  have u1 := RightActionUnit.unitIso_comm hβ hpent m c c'
  have u2 : (F.functor.map (m ⊴ᵣ (φ.inv.app c ▷ c'))).app (𝟙_ C) ≫
        (RightActionUnit.unitIso F.functor β m (Φ.obj c ⊗ c')).hom =
      (RightActionUnit.unitIso F.functor β m (c ⊗ c')).hom ≫
        (F.functor.obj m).map (φ.inv.app c ▷ c') :=
    RightActionUnit.unitIso_naturality_right hβ m (φ.inv.app c ▷ c')
  show (F.functor.map ((αᵣ m c c').inv ≫ m ⊴ᵣ (φ.inv.app c ▷ c'))).app (𝟙_ C) ≫
      (RightActionUnit.unitIso F.functor β m (Φ.obj c ⊗ c')).hom =
    (RightActionUnit.unitIso F.functor β (m ⊙ᵣ c) c').hom ≫ (b m c c').hom
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, u2, reassoc_of% u1, hβhom,
    Category.assoc, ← Functor.map_comp, ← comp_whiskerRight, ← NatTrans.comp_app,
    φ.hom_inv_id]
  simp

/-- The unit law for a twisted regular action: the action functor `M × C → M` of a locally
presentable right module category whose action is cocontinuous and linear in each variable,
balanced for the left action of `C` on itself twisted by `Φ ≅ 𝟭 C`, exhibits `M` as a
relative Deligne–Kelly tensor product of `M` and `C` over `C`. -/
theorem isRelativeDeligneKellyProduct_twistedOfRightAction (Φ : C ⥤ C) [Φ.Monoidal]
    (φ : Φ ≅ 𝟭 C) (hφ : NatTrans.IsMonoidal φ.hom) (hM : IsLocallyPresentable.{u} M)
    (h : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C M)) :
    letI := twistedLeftAction Φ
    IsRelativeDeligneKellyProduct k (twistedOfRightAction Φ φ hφ h.isRightExactBilinear) := by
  let := twistedLeftAction Φ
  refine ⟨hM, ⟨h.2, h.1⟩, fun L _ _ _ _ => ?_⟩
  have hfaithful := twistedOfRightAction_postcompFunctor_faithful (L := L) Φ φ hφ
    h.isRightExactBilinear
  have hfull := twistedOfRightAction_postcompFunctor_full (L := L) Φ φ hφ h.isRightExactBilinear
  let Ψ := postcompBalanced k L (twistedOfRightAction Φ φ hφ h.isRightExactBilinear) ⟨h.2, h.1⟩
  have e : Ψ ⋙ (cocontinuousBalanced k C M C L).ι ≅
      ObjectProperty.ιOfLE
          (show cocontinuousLinear k M L ≤ TensorCat.rightExactLinear k M L from
            fun _ hG => IsCocontinuousLinear.isRightExactLinear k hG) ⋙
        (twistedOfRightAction Φ φ hφ h.isRightExactBilinear).postcompFunctor L :=
    Iso.refl _
  have hΨfaithful : Ψ.Faithful := Functor.Faithful.of_comp_iso e
  have hΨfull : Ψ.Full := Functor.Full.of_comp_faithful_iso e
  refine { faithful := hΨfaithful, full := hΨfull, essSurj := ⟨fun F => ?_⟩ }
  obtain ⟨i⟩ := nonempty_twistedOfRightAction_postcomp_iso Φ φ hφ h.isRightExactBilinear F.obj
  exact ⟨⟨F.obj.functor.flip.obj (𝟙_ C), F.property.2 (𝟙_ C)⟩, ⟨ObjectProperty.isoMk _ i⟩⟩

end TwistedUnit

end PrTensorLemmas
