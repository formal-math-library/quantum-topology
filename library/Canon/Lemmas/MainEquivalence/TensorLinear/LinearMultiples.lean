import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionLeftMate
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.MainEquivalence.TensorLinear.LinearFunctors

/-!
# Multiples of one object under linear functors

Let `S` be a functor to a monoidal category `𝒮` that is linear over a monoidal functor `T`, with a
left adjoint `e`.  Then `e` commutes with the action of the objects that have duals.  If `S (e B)`
is the product of `B` with one object `A`, naturally in `B`, then the isomorphisms for the products
`T U ⊗ E` can be chosen to be compatible with the morphisms of the factors `U` and with the action.

## Main results

* `SatakeTheory.MainEquivalence.IsLinearOver.isIso_mate`: left adjoints of linear functors.
* `SatakeTheory.MainEquivalence.IsLinearOver.existsUnique_step`: morphisms between the multiples.
* `SatakeTheory.MainEquivalence.IsLinearOver.exists_multiples`: the isomorphisms.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {ℛ 𝒞 𝒮 : Type*} [Category* ℛ] [MonoidalCategory ℛ] [Category* 𝒞] [Category* 𝒮]
  [MonoidalCategory 𝒮] {T : ℛ ⥤ 𝒮} [T.Monoidal] {S : 𝒞 ⥤ 𝒮} {W : ℛ → 𝒞 ⥤ 𝒞}
  {w : ∀ V, W V ⋙ S ≅ S ⋙ tensorLeft (T.obj V)}

/-- **Left adjoints of linear functors** commute with the action of an object that has a dual. -/
theorem IsLinearOver.isIso_mate (h : IsLinearOver T S w) {e : 𝒮 ⥤ 𝒞} (adj : e ⊣ S)
    (V V' : ℛ) [ExactPairing V' V] (B : 𝒮) :
    IsIso ((adj.homEquiv _ _).symm (T.obj V ◁ adj.unit.app B ≫ (w V).inv.app _)) := by
  obtain ⟨adjM, hM⟩ := h.exists_adjunction V V'
  let _ : ExactPairing (T.obj V') (T.obj V) := Functor.Monoidal.mapExactPairing T V' V
  exact Adjunction.isIso_homEquiv_symm_of_adjunctions adjM
    (tensorLeftAdjunction (T.obj V') (T.obj V)) adj (w V) (w V') (fun F => (hM F).trans (by
      change _ = (λ_ _).inv ≫ η_ _ _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ 𝟙 _
      rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rfl)) B

/-- **Steps between multiples**: each morphism `T V ⊗ B ⟶ B'` belongs to exactly one morphism from
the action of `V` on `e B` to `e B'`. -/
theorem IsLinearOver.existsUnique_step (h : IsLinearOver T S w) {e : 𝒮 ⥤ 𝒞} (adj : e ⊣ S)
    (V V' : ℛ) [ExactPairing V' V] {B B' : 𝒮} (b : T.obj V ⊗ B ⟶ B') :
    ∃! g : (W V).obj (e.obj B) ⟶ e.obj B',
      T.obj V ◁ adj.unit.app B ≫ (w V).inv.app _ ≫ S.map g = b ≫ adj.unit.app B' := by
  let κ : e.obj (T.obj V ⊗ B) ⟶ (W V).obj (e.obj B) :=
    (adj.homEquiv _ _).symm (T.obj V ◁ adj.unit.app B ≫ (w V).inv.app _)
  have : IsIso κ := h.isIso_mate adj V V' B
  have hκ (g : (W V).obj (e.obj B) ⟶ e.obj B') : adj.homEquiv _ _ (κ ≫ g) =
      T.obj V ◁ adj.unit.app B ≫ (w V).inv.app _ ≫ S.map g := by
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc]
  have hb : adj.homEquiv _ _ (e.map b) = b ≫ adj.unit.app B' :=
    (adj.homEquiv_unit ..).trans (adj.unit_naturality b)
  refine ⟨inv κ ≫ e.map b, ?_, fun g hg => ?_⟩
  · dsimp only
    rw [← hκ, IsIso.hom_inv_id_assoc, hb]
  · rw [IsIso.eq_inv_comp, ← (adj.homEquiv _ _).apply_eq_iff_eq, hκ, hb]
    exact hg

/-- **Multiples of one object**: if a left adjoint `e` of a linear functor `S` makes `S (e B)` the
product of `B` and `A`, then this is so for the products with the objects of `ℛ` that have duals,
compatibly with their morphisms and their products. -/
theorem IsLinearOver.exists_multiples (h : IsLinearOver T S w) {e : 𝒮 ⥤ 𝒞} (adj : e ⊣ S) {A : 𝒮}
    (ν : e ⋙ S ≅ tensorRight A) :
    ∃ ω : ∀ U, (∃ U', Nonempty (ExactPairing U' U)) → ∀ E,
        S.obj (e.obj (T.obj U ⊗ E)) ≅ (T.obj U ⊗ E) ⊗ A,
      (∀ {U U'} hU hU' (f : U ⟶ U') {E E'} (g : E ⟶ E'),
        S.map (e.map (T.map f ⊗ₘ g)) ≫ (ω U' hU' E').hom = (ω U hU E).hom ≫ (T.map f ⊗ₘ g) ▷ A) ∧
      ∀ {V U U'} (_ : ∃ V', Nonempty (ExactPairing V' V)) hU hU' (b : V ⊗ U ⟶ U') {E}
        {g : (W V).obj (e.obj (T.obj U ⊗ E)) ⟶ e.obj (T.obj U' ⊗ E)},
        T.obj V ◁ adj.unit.app _ ≫ (w V).inv.app _ ≫ S.map g =
          (α_ _ _ _).inv ≫ (μ T V U ≫ T.map b) ▷ E ≫ adj.unit.app _ →
        S.map g ≫ (ω U' hU' E).hom = (w V).hom.app _ ≫ T.obj V ◁ (ω U hU E).hom ≫
          (α_ _ _ _).inv ≫ ((α_ _ _ _).inv ≫ (μ T V U ≫ T.map b) ▷ E) ▷ A := by
  let η (B : 𝒮) : B ⟶ S.obj (e.obj B) := adj.unit.app B
  have hη {B B'} (f : B ⟶ B') : η B ≫ S.map (e.map f) = f ≫ η B' := adj.unit_naturality f
  have hη' {B F} (f : e.obj B ⟶ F) : adj.homEquiv _ _ f = η B ≫ S.map f := adj.homEquiv_unit ..
  let ν' (B : 𝒮) : S.obj (e.obj B) ⟶ B ⊗ A := ν.hom.app B
  have hν {B B'} (f : B ⟶ B') : S.map (e.map f) ≫ ν' B' = ν' B ≫ f ▷ A := ν.hom.naturality f
  let κ (U : ℛ) (B : 𝒮) : e.obj (T.obj U ⊗ B) ⟶ (W U).obj (e.obj B) :=
    (adj.homEquiv _ _).symm (T.obj U ◁ η B ≫ (w U).inv.app _)
  have hκ' (U) (hU : ∃ U', Nonempty (ExactPairing U' U)) (B) : IsIso (κ U B) := by
    obtain ⟨U', ⟨_⟩⟩ := hU
    exact h.isIso_mate adj U U' B
  have hκ₀ (U B) : η _ ≫ S.map (κ U B) = T.obj U ◁ η B ≫ (w U).inv.app _ := by
    rw [← hη', Equiv.apply_symm_apply]
  have hκ (U B) : η _ ≫ S.map (κ U B) ≫ (w U).hom.app _ = T.obj U ◁ η B := by
    rw [reassoc_of% hκ₀, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hw (U) {F F'} (f : F ⟶ F') :
      S.map ((W U).map f) ≫ (w U).hom.app F' = (w U).hom.app F ≫ T.obj U ◁ S.map f :=
    (w U).hom.naturality f
  refine ⟨fun U hU E => @asIso _ _ _ _ (S.map (κ U E)) (have := hκ' U hU E; inferInstance) ≪≫
    (w U).app _ ≪≫ whiskerLeftIso _ (ν.app E) ≪≫ (α_ _ _ _).symm,
    fun {U U'} hU hU' f {E E'} g => ?_, fun {V U U'} hV hU hU' b {E g} hg => ?_⟩
  · obtain ⟨m, hm⟩ := h.exists_map f
    have h₁ : e.map (T.map f ⊗ₘ g) ≫ κ U' E' = κ U E ≫ (W U).map (e.map g) ≫ m.app _ := by
      rw [← (adj.homEquiv _ _).apply_eq_iff_eq, hη', hη', ← cancel_mono ((w U').hom.app _)]
      simp only [S.map_comp, Category.assoc, hm, reassoc_of% hw]
      rw [reassoc_of% hη (T.map f ⊗ₘ g), hκ, reassoc_of% hκ, tensorHom_def', Category.assoc,
        ← whisker_exchange (T.map f), ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hη]
    change S.map (e.map (T.map f ⊗ₘ g)) ≫ S.map (κ U' E') ≫ (w U').hom.app _ ≫ T.obj U' ◁ ν' E' ≫
      (α_ _ _ _).inv = (S.map (κ U E) ≫ (w U).hom.app _ ≫ T.obj U ◁ ν' E ≫ (α_ _ _ _).inv) ≫ _
    rw [← S.map_comp_assoc, h₁, S.map_comp_assoc, S.map_comp_assoc, reassoc_of% hm,
      reassoc_of% hw]
    rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hν]
    simp [tensorHom_def']
  · obtain ⟨m, hm⟩ := h.exists_product V U
    obtain ⟨m', hm'⟩ := h.exists_map b
    have := hκ' V hV (T.obj U ⊗ E)
    let β : T.obj V ⊗ T.obj U ⊗ E ⟶ T.obj U' ⊗ E := (α_ _ _ _).inv ≫ (μ T V U ≫ T.map b) ▷ E
    have h₁ : κ V _ ≫ g = e.map β := by
      rw [← (adj.homEquiv _ _).apply_eq_iff_eq, hη', hη', S.map_comp, hη β, reassoc_of% hκ₀]
      exact hg.trans (by simp only [β, η, Category.assoc])
    have h₂ : g ≫ κ U' E = (W V).map (κ U E) ≫ m.app _ ≫ m'.app _ := by
      rw [← cancel_epi (κ V _), reassoc_of% h₁, ← (adj.homEquiv _ _).apply_eq_iff_eq, hη', hη',
        ← cancel_mono ((w U').hom.app _)]
      simp only [S.map_comp, Category.assoc, hm', reassoc_of% hm, reassoc_of% hw]
      rw [reassoc_of% hη β, hκ, reassoc_of% hκ, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc (η _), hκ,
        associator_inv_naturality_right_assoc, ← comp_whiskerRight, Category.assoc,
        ← whisker_exchange]
    change S.map g ≫ S.map (κ U' E) ≫ (w U').hom.app _ ≫ T.obj U' ◁ ν' E ≫ (α_ _ _ _).inv =
      (w V).hom.app _ ≫ T.obj V ◁ (S.map (κ U E) ≫ (w U).hom.app _ ≫ T.obj U ◁ ν' E ≫
        (α_ _ _ _).inv) ≫ _
    rw [← S.map_comp_assoc, h₂, S.map_comp_assoc, S.map_comp_assoc, reassoc_of% hm',
      reassoc_of% hm, reassoc_of% hw]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
    rw [associator_inv_naturality_left, associator_inv_naturality_left_assoc, pentagon_inv_assoc]

end SatakeTheory.MainEquivalence
