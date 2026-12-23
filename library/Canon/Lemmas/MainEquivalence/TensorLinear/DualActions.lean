import Canon.Lemmas.MainEquivalence.Reducible.Pairings
import Canon.Lemmas.MainEquivalence.TensorLinear.LinearMultiples

/-!
# Actions of dual objects under linear functors

Let `S` be a functor to a monoidal category that is linear over a monoidal functor `T`, with a left
adjoint `e`.  Then `e` commutes with the action of the objects that have duals, and dual objects act
by adjoint functors, which `S` carries to the tensor products with dual objects.

## Main results

* `SatakeTheory.MainEquivalence.IsLinearOver.exists_tensorLeft_comp_iso`: left adjoints are linear.
* `SatakeTheory.MainEquivalence.IsLinearOver.exists_adjunction_counit`: the counit is the evaluation.
* `SatakeTheory.MainEquivalence.IsLinearOver.exists_dualActions`: the actions of dual objects.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {ℛ 𝒞 𝒮 : Type*} [Category* ℛ] [MonoidalCategory ℛ] [Category* 𝒞] [Category* 𝒮]
  [MonoidalCategory 𝒮] {T : ℛ ⥤ 𝒮} [T.Monoidal] {S : 𝒞 ⥤ 𝒮} {W : ℛ → 𝒞 ⥤ 𝒞}
  {w : ∀ V, W V ⋙ S ≅ S ⋙ tensorLeft (T.obj V)}

/-- **Left adjoints of linear functors are linear** over the objects that have duals. -/
theorem IsLinearOver.exists_tensorLeft_comp_iso (h : IsLinearOver T S w) {e : 𝒮 ⥤ 𝒞} (adj : e ⊣ S)
    (V V' : ℛ) [ExactPairing V' V] : ∃ s : tensorLeft (T.obj V) ⋙ e ≅ e ⋙ W V, ∀ B,
      T.obj V ◁ adj.unit.app B ≫ (w V).inv.app _ = adj.unit.app _ ≫ S.map (s.hom.app B) := by
  let η (B : 𝒮) : B ⟶ S.obj (e.obj B) := adj.unit.app B
  let κ (B : 𝒮) : e.obj (T.obj V ⊗ B) ⟶ (W V).obj (e.obj B) :=
    (adj.homEquiv _ _).symm (T.obj V ◁ η B ≫ (w V).inv.app _)
  have hη' {B F} (f : e.obj B ⟶ F) : adj.homEquiv _ _ f = η B ≫ S.map f := adj.homEquiv_unit ..
  have hκ (B) : η _ ≫ S.map (κ B) = T.obj V ◁ η B ≫ (w V).inv.app _ := by
    rw [← hη', Equiv.apply_symm_apply]
  have hκ' (B) : IsIso (κ B) := h.isIso_mate adj V V' B
  have hw {F F'} (f : F ⟶ F') : T.obj V ◁ S.map f ≫ (w V).inv.app F' =
      (w V).inv.app F ≫ S.map ((W V).map f) := (w V).inv.naturality f
  have hη {B B'} (f : B ⟶ B') : η B ≫ S.map (e.map f) = f ≫ η B' := adj.unit_naturality f
  refine ⟨NatIso.ofComponents (fun B => asIso (κ B)) fun {B B'} f => ?_, fun B => (hκ B).symm⟩
  refine (adj.homEquiv _ _).injective ?_
  change adj.homEquiv _ _ (e.map (T.obj V ◁ f) ≫ κ B') =
    adj.homEquiv _ _ (κ B ≫ (W V).map (e.map f))
  rw [hη', hη', S.map_comp, S.map_comp, reassoc_of% hη (T.obj V ◁ f), hκ, reassoc_of% hκ, ← hw,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hη]

/-- **Dual objects act by adjoint functors**, and the counit is the evaluation. -/
theorem IsLinearOver.exists_adjunction_counit (h : IsLinearOver T S w) (V V' : ℛ)
    [ExactPairing V' V] : ∃ adj : W V ⊣ W V', ∀ F,
      (w V).inv.app ((W V').obj F) ≫ S.map (adj.counit.app F) = T.obj V ◁ (w V').hom.app F ≫
        (α_ _ _ _).inv ≫ mapPairing T (ε_ V' V) ▷ S.obj F ≫ (λ_ _).hom := by
  obtain ⟨adj, hadj⟩ := h.exists_adjunction V V'
  let _ : ExactPairing (T.obj V') (T.obj V) := Functor.Monoidal.mapExactPairing T V' V
  let E {Y Z} := tensorLeftHomEquiv (C := 𝒮) Y (T.obj V') (T.obj V) Z
  let c (F) : (W V).obj ((W V').obj F) ⟶ F := adj.counit.app F
  let u (F) : F ⟶ (W V').obj ((W V).obj F) := adj.unit.app F
  have hE {Y Z} (f : T.obj V ⊗ Y ⟶ Z) : E f =
      (λ_ _).inv ≫ (ε T ≫ T.map (η_ V' V) ≫ δ T V' V) ▷ Y ≫ (α_ _ _ _).hom ≫ _ ◁ f := rfl
  have hw {F F'} (f : F ⟶ F') : S.map ((W V').map f) ≫ (w V').hom.app F' =
      (w V').hom.app F ≫ T.obj V' ◁ S.map f := (w V').hom.naturality f
  have ht (F) : S.map (u ((W V').obj F)) ≫ S.map ((W V').map (c F)) = 𝟙 _ :=
    (S.map_comp _ _).symm.trans
      ((congrArg S.map (adj.right_triangle_components F)).trans (S.map_id _))
  have hu (F) : S.map (u F) ≫ (w V').hom.app _ ≫ T.obj V' ◁ (w V).hom.app F =
    (λ_ _).inv ≫ (ε T ≫ T.map (η_ V' V) ≫ δ T V' V) ▷ S.obj F ≫ (α_ _ _ _).hom := hadj F
  have hi (F) : T.obj V' ◁ (w V).hom.app F ≫ T.obj V' ◁ (w V).inv.app F = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app]
    exact MonoidalCategory.whiskerLeft_id _ _
  refine ⟨adj, fun F => (E.injective (Eq.trans ?_ (E.apply_symm_apply ((w V').hom.app F)).symm) :
    (w V).inv.app ((W V').obj F) ≫ S.map (c F) = _)⟩
  rw [hE, ← reassoc_of% hu, MonoidalCategory.whiskerLeft_comp, reassoc_of% hi, ← hw,
    reassoc_of% ht]

/-- **Actions of dual objects**, for dual objects `C`, `C'` that are isomorphic to the images of two
dual objects, compatibly with the evaluations. -/
theorem IsLinearOver.exists_dualActions (h : IsLinearOver T S w) {e : 𝒮 ⥤ 𝒞} (adj : e ⊣ S)
    {V V' : ℛ} [ExactPairing V' V] {C C' : 𝒮} [ExactPairing C' C] (τ : C ≅ T.obj V)
    (τ' : C' ≅ T.obj V') (hτ : (τ.hom ⊗ₘ τ'.hom) ≫ mapPairing T (ε_ V' V) = ε_ C' C) :
    ∃ (adjW : W V ⊣ W V') (w₁ : W V ⋙ S ≅ S ⋙ tensorLeft C) (w' : W V' ⋙ S ≅ S ⋙ tensorLeft C')
      (s : tensorLeft C ⋙ e ≅ e ⋙ W V),
      (∀ B, C ◁ adj.unit.app B ≫ w₁.inv.app _ = adj.unit.app _ ≫ S.map (s.hom.app B)) ∧
      (∀ {F F'} (g : (W V).obj F ⟶ F'), S.map (adjW.homEquiv _ _ g) =
        (tensorLeftAdjunction C' C).homEquiv _ _ (w₁.inv.app F ≫ S.map g) ≫ w'.inv.app F') ∧
      ∀ F, w'.inv.app F = τ'.hom ▷ S.obj F ≫ (w V').inv.app F := by
  obtain ⟨adjW, hW⟩ := h.exists_adjunction_counit V V'
  obtain ⟨s, hs⟩ := h.exists_tensorLeft_comp_iso adj V V'
  let η (B : 𝒮) : B ⟶ S.obj (e.obj B) := adj.unit.app B
  have hη {B B'} (f : B ⟶ B') : η B ≫ S.map (e.map f) = f ≫ η B' := adj.unit_naturality f
  have hs' (B) : T.obj V ◁ η B ≫ (w V).inv.app _ = η (T.obj V ⊗ B) ≫ S.map (s.hom.app B) := hs B
  let w' : W V' ⋙ S ≅ S ⋙ tensorLeft C' :=
    w V' ≪≫ Functor.isoWhiskerLeft S ((tensoringLeft 𝒮).mapIso τ'.symm)
  refine ⟨adjW, w V ≪≫ Functor.isoWhiskerLeft S ((tensoringLeft 𝒮).mapIso τ.symm), w',
    Functor.isoWhiskerRight ((tensoringLeft 𝒮).mapIso τ) e ≪≫ s, fun B => ?_, fun {F F'} g => ?_,
    fun F => rfl⟩
  · change C ◁ η B ≫ τ.hom ▷ _ ≫ (w V).inv.app _ = η _ ≫ S.map (e.map (τ.hom ▷ B) ≫ s.hom.app B)
    rw [S.map_comp, reassoc_of% hη (τ.hom ▷ B), ← hs', whisker_exchange_assoc]
  · have h₁ : C ◁ τ'.inv ▷ S.obj F' ≫ (α_ _ _ _).inv ≫ (τ.hom ⊗ₘ τ'.hom) ▷ S.obj F' =
        τ.hom ▷ _ ≫ (α_ _ _ _).inv := by
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, tensorHom_def',
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, associator_inv_naturality_left]
    let a : F ⟶ (W V').obj F' := adjW.homEquiv _ _ g
    let c : (W V).obj ((W V').obj F') ⟶ F' := adjW.counit.app F'
    have ha : (W V).map a ≫ c = g :=
      (adjW.homEquiv_counit ..).symm.trans ((adjW.homEquiv _ _).symm_apply_apply g)
    have hw : T.obj V ◁ S.map a ≫ (w V).inv.app _ = (w V).inv.app F ≫ S.map ((W V).map a) :=
      (w V).inv.naturality a
    let b : S.obj ((W V').obj F') ⟶ T.obj V' ⊗ S.obj F' := (w V').hom.app F'
    have hc : T.obj V ◁ b ≫ (α_ _ _ _).inv ≫ mapPairing T (ε_ V' V) ▷ S.obj F' ≫
      (λ_ _).hom = (w V).inv.app ((W V').obj F') ≫ S.map c := (hW F').symm
    let f : C ⊗ S.obj F ⟶ S.obj F' := (τ.hom ▷ _ ≫ (w V).inv.app F) ≫ S.map g
    have hg : C ◁ (S.map a ≫ w'.hom.app F') ≫ (α_ _ _ _).inv ≫ ε_ C' C ▷ _ ≫ (λ_ _).hom = f := by
      have hb : w'.hom.app F' = b ≫ τ'.inv ▷ S.obj F' := rfl
      rw [hb, ← hτ, MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalCategory.whiskerLeft_comp_assoc, comp_whiskerRight, Category.assoc, reassoc_of% h₁,
        whisker_exchange_assoc, hc, whisker_exchange_assoc, reassoc_of% hw, ← S.map_comp, ha,
        ← Category.assoc]
    rw [tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    exact (Iso.eq_comp_inv (w'.app F')).2
      (((tensorLeftHomEquiv (S.obj F) C' C (S.obj F')).symm_apply_eq).1 hg)

end SatakeTheory.MainEquivalence
