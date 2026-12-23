/-
The left unit law of the relative Deligne–Kelly tensor product for a twisted regular action.
-/
import Canon.Lemmas.PrTensor.TwistedAction

/-!
# The left unit law for a twisted regular action

Let `Φ` be a monoidal endofunctor of a monoidal category `C` with a monoidal isomorphism
`φ : Φ ≅ 𝟭 C`. Then `C` acts on itself from the right by `c ⊙ᵣ c' = c ⊗ Φ c'`, and for every left
`C`-module category `N` the action functor `C × N → N` is balanced for this twisted action, by
`(m ⊗ Φ c) ⊙ₗ n ≅ (m ⊗ c) ⊙ₗ n ≅ m ⊙ₗ (c ⊙ₗ n)`. In the presentable setting it exhibits `N` as the
relative Deligne–Kelly tensor product of `C` and `N` over `C`. This is the mirror image of
`PrTensorLemmas.isRelativeDeligneKellyProduct_twistedOfRightAction`.

* `PrTensorLemmas.twistedRightAction Φ`: the right action `c ⊙ᵣ c' = c ⊗ Φ c'`.
* `PrTensorLemmas.leftTwistedBalancing Φ φ`, `PrTensorLemmas.twistedOfLeftAction Φ φ hφ h`: the
  balancing and the balanced functor.
* `PrTensorLemmas.isRelativeDeligneKellyProduct_twistedOfLeftAction`: the unit law.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ v₂ u₁ u₂ u

section Twist

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

attribute [local instance] endofunctorMonoidalCategory

/-- The right action of a monoidal category `C` on itself twisted by a monoidal endofunctor
`Φ`: `c ⊙ᵣ c' = c ⊗ Φ c'`. -/
@[instance_reducible]
noncomputable def twistedRightAction (Φ : C ⥤ C) [Φ.Monoidal] : MonoidalRightAction C C :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (Φ ⋙ MonoidalRightAction.curriedAction C C)

variable {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction C N]

/-- The balancing `(m ⊗ Φ c) ⊙ₗ n ≅ (m ⊗ c) ⊙ₗ n ≅ m ⊙ₗ (c ⊙ₗ n)` of the action functor
`C × N → N` of a left module category, for the right action of `C` on itself twisted by an
endofunctor `Φ` isomorphic to the identity. -/
noncomputable def leftTwistedBalancing (Φ : C ⥤ C) (φ : Φ ≅ 𝟭 C) (m c : C) (n : N) :
    (m ⊗ Φ.obj c) ⊙ₗ n ≅ m ⊙ₗ (c ⊙ₗ n) :=
  ((MonoidalLeftAction.curriedAction C N).mapIso (whiskerLeftIso m (φ.app c))).app n ≪≫
    αₗ m c n

/-- The forward direction of the twisted balancing of a left action. -/
theorem leftTwistedBalancing_hom (Φ : C ⥤ C) (φ : Φ ≅ 𝟭 C) (m c : C) (n : N) :
    (leftTwistedBalancing Φ φ m c n).hom = (m ◁ φ.hom.app c) ⊵ₗ n ≫ (αₗ m c n).hom :=
  rfl

/-- The twisted balancing of a left action is natural in the three variables. -/
theorem leftTwistedBalancing_naturality (Φ : C ⥤ C) (φ : Φ ≅ 𝟭 C) {m m' c c' : C} {n n' : N}
    (f : m ⟶ m') (g : c ⟶ c') (h : n ⟶ n') :
    (f ▷ Φ.obj c ≫ m' ◁ Φ.map g) ⊵ₗ n ≫ (m' ⊗ Φ.obj c') ⊴ₗ h ≫
        (leftTwistedBalancing Φ φ m' c' n').hom =
      (leftTwistedBalancing Φ φ m c n).hom ≫ f ⊵ₗ (c ⊙ₗ n) ≫ m' ⊴ₗ (g ⊙ₗₘ h) := by
  have h1 : (f ▷ Φ.obj c ≫ m' ◁ Φ.map g) ≫ m' ◁ φ.hom.app c' =
      m ◁ φ.hom.app c ≫ (f ⊗ₘ g) := by
    have h3 : Φ.map g ≫ φ.hom.app c' = φ.hom.app c ≫ g := φ.hom.naturality g
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h3,
      MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, ← tensorHom_def]
  have h2 : (f ⊗ₘ g) ⊵ₗ n ≫ (m' ⊗ c') ⊴ₗ h ≫ (αₗ m' c' n').hom =
      (αₗ m c n).hom ≫ f ⊵ₗ (c ⊙ₗ n) ≫ m' ⊴ₗ (g ⊙ₗₘ h) := by
    rw [← MonoidalLeftAction.actionHom_def_assoc, MonoidalLeftAction.actionAssocIso_hom_naturality,
      ← MonoidalLeftAction.actionHom_def]
  rw [leftTwistedBalancing_hom, leftTwistedBalancing_hom, MonoidalLeftAction.action_exchange_assoc,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, h1, MonoidalLeftAction.comp_actionHomLeft,
    Category.assoc, Category.assoc]
  exact congrArg (fun t => (m ◁ φ.hom.app c) ⊵ₗ n ≫ t) h2

/-- The pentagon for the twisted balancing of a left action. -/
theorem leftTwistedBalancing_pentagon (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom) (m c c' : C) (n : N) :
    (m ◁ Functor.OplaxMonoidal.δ Φ c c' ≫ (α_ m (Φ.obj c) (Φ.obj c')).inv) ⊵ₗ n ≫
        (leftTwistedBalancing Φ φ (m ⊗ Φ.obj c) c' n).hom ≫
        (leftTwistedBalancing Φ φ m c (c' ⊙ₗ n)).hom =
      (leftTwistedBalancing Φ φ m (c ⊗ c') n).hom ≫ m ⊴ₗ (αₗ c c' n).hom := by
  have hC : (m ◁ Functor.OplaxMonoidal.δ Φ c c' ≫ (α_ m (Φ.obj c) (Φ.obj c')).inv) ≫
        (m ⊗ Φ.obj c) ◁ φ.hom.app c' ≫ (m ◁ φ.hom.app c) ▷ c' =
      m ◁ φ.hom.app (c ⊗ c') ≫ (α_ m c c').inv := by
    rw [← δ_comp_hom_app_tensor Φ φ hφ, tensorHom_def']
    simp
  have hpent : (α_ m c c').inv ⊵ₗ n ≫ (αₗ (m ⊗ c) c' n).hom ≫ (αₗ m c (c' ⊙ₗ n)).hom =
      (αₗ m (c ⊗ c') n).hom ≫ m ⊴ₗ (αₗ c c' n).hom := by
    rw [← MonoidalLeftAction.associator_actionHom, MonoidalLeftAction.inv_hom_actionHomLeft_assoc]
  have hnat : (αₗ (m ⊗ Φ.obj c) c' n).hom ≫ (m ◁ φ.hom.app c) ⊵ₗ (c' ⊙ₗ n) =
      ((m ◁ φ.hom.app c) ▷ c') ⊵ₗ n ≫ (αₗ (m ⊗ c) c' n).hom := by
    rw [MonoidalLeftAction.actionHomLeft_action]
    simp
  rw [leftTwistedBalancing_hom, leftTwistedBalancing_hom, leftTwistedBalancing_hom]
  simp only [Category.assoc]
  rw [reassoc_of% hnat, ← hpent]
  have e := congrArg (fun t => t ⊵ₗ n) hC
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- The triangle for the twisted balancing of a left action. -/
theorem leftTwistedBalancing_triangle (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom) (m : C) (n : N) :
    (leftTwistedBalancing Φ φ m (𝟙_ C) n).hom ≫ m ⊴ₗ (λₗ[C] n).hom =
      (m ◁ Functor.OplaxMonoidal.η Φ ≫ (ρ_ m).hom) ⊵ₗ n := by
  have h : φ.hom.app (𝟙_ C) = Functor.OplaxMonoidal.η Φ := by
    rw [← cancel_epi (φ.inv.app (𝟙_ C)), inv_app_unit_comp_η Φ φ hφ, ← NatTrans.comp_app,
      φ.inv_hom_id]
    rfl
  rw [leftTwistedBalancing_hom, h, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  simp

end Twist

section TwistedUnit

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N]

/-- The action functor `C × N → N` of a left module category, as a balanced functor for the right
action of `C` on itself twisted by a monoidal endofunctor `Φ` with a monoidal isomorphism
`φ : Φ ≅ 𝟭 C`; the balancing is `leftTwistedBalancing Φ φ`. -/
noncomputable def twistedOfLeftAction (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom)
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    letI := twistedRightAction Φ
    BalancedFunctor k C C N N :=
  letI := twistedRightAction Φ
  { functor := MonoidalLeftAction.curriedAction C N
    isRightExactBilinear := h
    balancing := fun m c n => leftTwistedBalancing Φ φ m c n
    balancing_naturality := fun f g h => leftTwistedBalancing_naturality Φ φ f g h
    pentagon := fun m c c' n => leftTwistedBalancing_pentagon Φ φ hφ m c c' n
    triangle := fun m n => leftTwistedBalancing_triangle Φ φ hφ m n }

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- Composition with the action functor `C × N → N`, balanced for the twisted regular action, is
faithful. -/
theorem twistedOfLeftAction_postcompFunctor_faithful (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom)
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    letI := twistedRightAction Φ
    ((twistedOfLeftAction Φ φ hφ h).postcompFunctor L).Faithful := by
  let := twistedRightAction Φ
  refine ⟨fun {G G'} θ θ' e => ?_⟩
  apply ObjectProperty.hom_ext
  refine LeftActionUnit.natTrans_ext_of_unit (C := C) fun n => ?_
  exact congrArg (fun η => (η.natTrans.app (𝟙_ C)).app n) e

/-- Composition with the action functor `C × N → N`, balanced for the twisted regular action, is
full. -/
theorem twistedOfLeftAction_postcompFunctor_full (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom)
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    letI := twistedRightAction Φ
    ((twistedOfLeftAction Φ φ hφ h).postcompFunctor L).Full := by
  let := twistedRightAction Φ
  refine ⟨fun {G G'} η => ?_⟩
  let comp : ∀ (c : C) (n : N), G.obj.obj (c ⊙ₗ n) ⟶ G'.obj.obj (c ⊙ₗ n) :=
    fun c n => (η.natTrans.app c).app n
  have hl : ∀ {c c' : C} (g : c ⟶ c') (n : N),
      G.obj.map (g ⊵ₗ n) ≫ comp c' n = comp c n ≫ G'.obj.map (g ⊵ₗ n) :=
    fun g n => congrArg (fun t => t.app n) (η.natTrans.naturality g)
  have hr : ∀ {n n' : N} (f : n ⟶ n'),
      G.obj.map ((𝟙_ C) ⊴ₗ f) ≫ comp (𝟙_ C) n' = comp (𝟙_ C) n ≫ G'.obj.map ((𝟙_ C) ⊴ₗ f) :=
    fun f => (η.natTrans.app (𝟙_ C)).naturality f
  have hα : ∀ (c c' : C) (n : N),
      G.obj.map (αₗ c c' n).hom ≫ comp c (c' ⊙ₗ n) =
        comp (c ⊗ c') n ≫ G'.obj.map (αₗ c c' n).hom := by
    intro c c' n
    have h1 : G.obj.map ((c ◁ φ.hom.app c') ⊵ₗ n ≫ (αₗ c c' n).hom) ≫ comp c (c' ⊙ₗ n) =
        comp (c ⊗ Φ.obj c') n ≫ G'.obj.map ((c ◁ φ.hom.app c') ⊵ₗ n ≫ (αₗ c c' n).hom) :=
      η.comm c c' n
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, ← reassoc_of% hl] at h1
    exact (cancel_epi (G.obj.map ((c ◁ φ.hom.app c') ⊵ₗ n))).1 h1
  refine ⟨ObjectProperty.homMk
    { app := LeftActionUnit.descApp comp
      naturality := fun n n' f => LeftActionUnit.descApp_naturality _ hr f }, ?_⟩
  apply BalancedFunctor.Hom.ext
  ext c n
  exact LeftActionUnit.descApp_action _ hl hα c n

/-- A functor `F` on `C × N` that is balanced for the twisted regular action is isomorphic, as a
balanced functor, to the action `C × N → N` followed by the restriction `F (𝟙_ C, -)` of `F` to
the unit object. -/
theorem nonempty_twistedOfLeftAction_postcomp_iso (Φ : C ⥤ C) [Φ.Monoidal] (φ : Φ ≅ 𝟭 C)
    (hφ : NatTrans.IsMonoidal φ.hom)
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    letI := twistedRightAction Φ
    ∀ F : BalancedFunctor k C C N L,
      Nonempty ((twistedOfLeftAction Φ φ hφ h).postcomp (F.functor.obj (𝟙_ C))
        (F.isRightExactBilinear.1 (𝟙_ C)) ≅ F) := by
  let := twistedRightAction Φ
  intro F
  -- the balancing of `F`, with the twisted action spelled out
  let b : ∀ (m c : C) (n : N),
      (F.functor.obj (m ⊗ Φ.obj c)).obj n ≅ (F.functor.obj m).obj (c ⊙ₗ n) :=
    fun m c n => F.balancing m c n
  have hbnat : ∀ {m m' c c' : C} {n n' : N} (f : m ⟶ m') (g : c ⟶ c') (h' : n ⟶ n'),
      (F.functor.map (f ▷ Φ.obj c ≫ m' ◁ Φ.map g)).app n ≫
          (F.functor.obj (m' ⊗ Φ.obj c')).map h' ≫ (b m' c' n').hom =
        (b m c n).hom ≫ (F.functor.map f).app (c ⊙ₗ n) ≫ (F.functor.obj m').map (g ⊙ₗₘ h') :=
    fun f g h' => F.balancing_naturality f g h'
  have hbpent : ∀ (m c c' : C) (n : N),
      (F.functor.map (m ◁ Functor.OplaxMonoidal.δ Φ c c' ≫
          (α_ m (Φ.obj c) (Φ.obj c')).inv)).app n ≫ (b (m ⊗ Φ.obj c) c' n).hom ≫
          (b m c (c' ⊙ₗ n)).hom =
        (b m (c ⊗ c') n).hom ≫ (F.functor.obj m).map (αₗ c c' n).hom :=
    fun m c c' n => F.pentagon m c c' n
  -- the balancing of `F` for the untwisted regular action
  let β : ∀ (m c : C) (n : N),
      (F.functor.obj (m ⊗ c)).obj n ≅ (F.functor.obj m).obj (c ⊙ₗ n) :=
    fun m c n => (F.functor.mapIso (whiskerLeftIso m (φ.symm.app c))).app n ≪≫ b m c n
  have hβhom : ∀ (m c : C) (n : N), (β m c n).hom =
      (F.functor.map (m ◁ φ.inv.app c)).app n ≫ (b m c n).hom := fun _ _ _ => rfl
  have hβ : ∀ {c₁ c₂ c₃ c₄ : C} {n n' : N} (f : c₁ ⟶ c₂) (g : c₃ ⟶ c₄) (h' : n ⟶ n'),
      (F.functor.map (f ⊗ₘ g)).app n ≫ (F.functor.obj (c₂ ⊗ c₄)).map h' ≫ (β c₂ c₄ n').hom =
        (β c₁ c₃ n).hom ≫ (F.functor.map f).app (c₃ ⊙ₗ n) ≫
          (F.functor.obj c₂).map (g ⊙ₗₘ h') := by
    intro c₁ c₂ c₃ c₄ n n' f g h'
    have h2 : (f ⊗ₘ g) ≫ c₂ ◁ φ.inv.app c₄ =
        c₁ ◁ φ.inv.app c₃ ≫ (f ▷ Φ.obj c₃ ≫ c₂ ◁ Φ.map g) := by
      have h3 : g ≫ φ.inv.app c₄ = φ.inv.app c₃ ≫ Φ.map g := φ.inv.naturality g
      rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h3,
        MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
      rfl
    have hn : (F.functor.obj (c₂ ⊗ c₄)).map h' ≫ (F.functor.map (c₂ ◁ φ.inv.app c₄)).app n' =
        (F.functor.map (c₂ ◁ φ.inv.app c₄)).app n ≫ (F.functor.obj (c₂ ⊗ Φ.obj c₄)).map h' :=
      (F.functor.map (c₂ ◁ φ.inv.app c₄)).naturality h'
    rw [hβhom, hβhom, reassoc_of% hn, ← NatTrans.comp_app_assoc, ← Functor.map_comp, h2,
      Functor.map_comp, NatTrans.comp_app, Category.assoc, hbnat, Category.assoc]
  have hpent : ∀ (c c' c'' : C) (n : N),
      (F.functor.map (α_ c c' c'').inv).app n ≫ (β (c ⊗ c') c'' n).hom ≫
          (β c c' (c'' ⊙ₗ n)).hom =
        (β c (c' ⊗ c'') n).hom ≫ (F.functor.obj c).map (αₗ c' c'' n).hom := by
    intro c c' c'' n
    have h2 : (b (c ⊗ c') c'' n).hom ≫ (F.functor.map (c ◁ φ.inv.app c')).app (c'' ⊙ₗ n) =
        (F.functor.map ((c ◁ φ.inv.app c') ▷ Φ.obj c'')).app n ≫
          (b (c ⊗ Φ.obj c') c'' n).hom := by
      have h3 := hbnat (c ◁ φ.inv.app c') (𝟙 c'') (𝟙 n)
      simpa using h3.symm
    have hC : (α_ c c' c'').inv ≫ (c ⊗ c') ◁ φ.inv.app c'' ≫
          (c ◁ φ.inv.app c') ▷ Φ.obj c'' =
        c ◁ φ.inv.app (c' ⊗ c'') ≫ c ◁ Functor.OplaxMonoidal.δ Φ c' c'' ≫
          (α_ c (Φ.obj c') (Φ.obj c'')).inv := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, inv_app_tensor_comp_δ Φ φ hφ, tensorHom_def']
      simp
    rw [hβhom, hβhom, hβhom]
    simp only [Category.assoc]
    rw [reassoc_of% h2, ← hbpent c c' c'' n, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      Category.assoc, hC]
  refine ⟨BalancedFunctor.isoMk
    (NatIso.ofComponents (fun c => NatIso.ofComponents
      (fun n => LeftActionUnit.unitIso F.functor β c n)
      (fun {n n'} g => LeftActionUnit.unitIso_naturality_right hβ c g))
      (fun {c c'} f => by
        ext n
        exact LeftActionUnit.unitIso_naturality_left hβ f n))
    (fun m c n => ?_)⟩
  have u1 := LeftActionUnit.unitIso_comm hβ hpent m c n
  have u2 : (F.functor.obj (𝟙_ C)).map ((m ◁ φ.hom.app c) ⊵ₗ n) ≫
        (LeftActionUnit.unitIso F.functor β (m ⊗ c) n).hom =
      (LeftActionUnit.unitIso F.functor β (m ⊗ Φ.obj c) n).hom ≫
        (F.functor.map (m ◁ φ.hom.app c)).app n :=
    LeftActionUnit.unitIso_naturality_left hβ (m ◁ φ.hom.app c) n
  show (F.functor.obj (𝟙_ C)).map ((m ◁ φ.hom.app c) ⊵ₗ n ≫ (αₗ m c n).hom) ≫
      (LeftActionUnit.unitIso F.functor β m (c ⊙ₗ n)).hom =
    (LeftActionUnit.unitIso F.functor β (m ⊗ Φ.obj c) n).hom ≫ (b m c n).hom
  rw [Functor.map_comp, Category.assoc, u1, reassoc_of% u2, hβhom, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp, ← NatTrans.comp_app, φ.hom_inv_id]
  simp

/-- The left unit law for a twisted regular action: the action functor `C × N → N` of a locally
presentable left module category whose action is cocontinuous and linear in each variable,
balanced for the right action of `C` on itself twisted by `Φ ≅ 𝟭 C`, exhibits `N` as a relative
Deligne–Kelly tensor product of `C` and `N` over `C`. -/
theorem isRelativeDeligneKellyProduct_twistedOfLeftAction (Φ : C ⥤ C) [Φ.Monoidal]
    (φ : Φ ≅ 𝟭 C) (hφ : NatTrans.IsMonoidal φ.hom) (hN : IsLocallyPresentable.{u} N)
    (h : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C N)) :
    letI := twistedRightAction Φ
    IsRelativeDeligneKellyProduct k (twistedOfLeftAction Φ φ hφ h.isRightExactBilinear) := by
  let := twistedRightAction Φ
  refine ⟨hN, h, fun L _ _ _ _ => ?_⟩
  have hfaithful := twistedOfLeftAction_postcompFunctor_faithful (L := L) Φ φ hφ
    h.isRightExactBilinear
  have hfull := twistedOfLeftAction_postcompFunctor_full (L := L) Φ φ hφ h.isRightExactBilinear
  let Ψ := postcompBalanced k L (twistedOfLeftAction Φ φ hφ h.isRightExactBilinear) h
  have e : Ψ ⋙ (cocontinuousBalanced k C C N L).ι ≅
      ObjectProperty.ιOfLE
          (show cocontinuousLinear k N L ≤ TensorCat.rightExactLinear k N L from
            fun _ hG => IsCocontinuousLinear.isRightExactLinear k hG) ⋙
        (twistedOfLeftAction Φ φ hφ h.isRightExactBilinear).postcompFunctor L :=
    Iso.refl _
  have hΨfaithful : Ψ.Faithful := Functor.Faithful.of_comp_iso e
  have hΨfull : Ψ.Full := Functor.Full.of_comp_faithful_iso e
  refine { faithful := hΨfaithful, full := hΨfull, essSurj := ⟨fun F => ?_⟩ }
  obtain ⟨i⟩ := nonempty_twistedOfLeftAction_postcomp_iso Φ φ hφ h.isRightExactBilinear F.obj
  exact ⟨⟨F.obj.functor.obj (𝟙_ C), F.property.1 (𝟙_ C)⟩, ⟨ObjectProperty.isoMk _ i⟩⟩

end TwistedUnit

end PrTensorLemmas
