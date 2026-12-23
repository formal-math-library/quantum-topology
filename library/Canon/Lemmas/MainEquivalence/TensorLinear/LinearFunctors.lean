import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Linear functors

Let the objects `V` of a monoidal category act on a category by functors `W V`, and on a second
monoidal category by the tensor products with their images under a monoidal functor.  A functor from
the first category to the second one is linear if it carries one action to the other.  Linear
functors restrict to full subcategories that the action preserves, and can be followed by monoidal
functors.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsLinearOver`: linear functors to a monoidal category.
* `SatakeTheory.MainEquivalence.IsLinearOver.comp`: restrictions to full subcategories.
* `SatakeTheory.MainEquivalence.IsLinearOver.comp_monoidal`: composites with monoidal functors.
* `SatakeTheory.MainEquivalence.IsLinearOver.of_iso`: isomorphic functors.
* `SatakeTheory.MainEquivalence.IsLinearOver.exists_restriction`: both at once.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {ℛ 𝒞 𝒞₁ 𝒮 𝒮₁ : Type*} [Category* ℛ] [MonoidalCategory ℛ] [Category* 𝒞] [Category* 𝒞₁]
  [Category* 𝒮] [MonoidalCategory 𝒮] [Category* 𝒮₁] [MonoidalCategory 𝒮₁]

/-- A functor `S` to a monoidal category is **linear** over a monoidal functor `T`: it carries
functors `W V` to the tensor products with `T V`, compatibly with morphisms, products and duals. -/
structure IsLinearOver (T : ℛ ⥤ 𝒮) [T.Monoidal] (S : 𝒞 ⥤ 𝒮) {W : ℛ → 𝒞 ⥤ 𝒞}
    (w : ∀ V, W V ⋙ S ≅ S ⋙ tensorLeft (T.obj V)) : Prop where
  exists_map {V V' : ℛ} (f : V ⟶ V') : ∃ m : W V ⟶ W V', ∀ F,
    S.map (m.app F) ≫ (w V').hom.app F = (w V).hom.app F ≫ T.map f ▷ S.obj F
  exists_product (V V' : ℛ) : ∃ m : W V' ⋙ W V ⟶ W (V ⊗ V'), ∀ F,
    S.map (m.app F) ≫ (w (V ⊗ V')).hom.app F =
      (w V).hom.app _ ≫ T.obj V ◁ (w V').hom.app F ≫ (α_ _ _ _).inv ≫ μ T V V' ▷ S.obj F
  exists_adjunction (V V' : ℛ) [ExactPairing V' V] : ∃ adj : W V ⊣ W V', ∀ F,
    S.map (adj.unit.app F) ≫ (w V').hom.app _ ≫ T.obj V' ◁ (w V).hom.app F =
      (λ_ _).inv ≫ (ε T ≫ T.map (η_ V' V) ≫ δ T V' V) ▷ S.obj F ≫ (α_ _ _ _).hom

variable {T : ℛ ⥤ 𝒮} [T.Monoidal] {S : 𝒞 ⥤ 𝒮} {W : ℛ → 𝒞 ⥤ 𝒞}
  {w : ∀ V, W V ⋙ S ≅ S ⋙ tensorLeft (T.obj V)}

/-- Linear functors restrict to full subcategories. -/
theorem IsLinearOver.comp (h : IsLinearOver T S w) {I : 𝒞₁ ⥤ 𝒞} [I.Full] [I.Faithful]
    {W₁ : ℛ → 𝒞₁ ⥤ 𝒞₁} (β : ∀ V, W₁ V ⋙ I ≅ I ⋙ W V)
    {w₁ : ∀ V, W₁ V ⋙ I ⋙ S ≅ (I ⋙ S) ⋙ tensorLeft (T.obj V)}
    (h₁ : ∀ V F, (w₁ V).hom.app F = S.map ((β V).hom.app F) ≫ (w V).hom.app (I.obj F)) :
    IsLinearOver T (I ⋙ S) w₁ := by
  have hw (V) {F F'} (f : F ⟶ F') : S.map ((W V).map f) ≫ (w V).hom.app F' =
      (w V).hom.app F ≫ T.obj V ◁ S.map f := (w V).hom.naturality f
  let hI := Functor.FullyFaithful.ofFullyFaithful I
  have hp {G G' : 𝒞₁ ⥤ 𝒞₁} (m : G ⋙ I ⟶ G' ⋙ I) :
      ∃ n : G ⟶ G', ∀ F, I.map (n.app F) = m.app F :=
    ⟨(hI.whiskeringRight _).preimage m, fun F =>
      congr_app ((hI.whiskeringRight _).map_preimage m) F⟩
  refine ⟨fun {V V'} f => ?_, fun V V' => ?_, fun V V' _ => ?_⟩
  · obtain ⟨m, hm⟩ := h.exists_map f
    obtain ⟨n, hn⟩ := hp ((β V).hom ≫ I.whiskerLeft m ≫ (β V').inv)
    refine ⟨n, fun F => ?_⟩
    rw [h₁, h₁]
    change S.map (I.map (n.app F)) ≫ S.map ((β V').hom.app F) ≫ (w V').hom.app _ =
      (S.map ((β V).hom.app F) ≫ (w V).hom.app _) ≫ T.map f ▷ S.obj (I.obj F)
    have : I.map (n.app F) ≫ (β V').hom.app F = (β V).hom.app F ≫ m.app (I.obj F) := by
      simp [hn]
    rw [← S.map_comp_assoc, this, S.map_comp_assoc, hm, Category.assoc]
  · obtain ⟨m, hm⟩ := h.exists_product V V'
    obtain ⟨n, hn⟩ := hp ((Functor.associator _ _ _).hom ≫ (W₁ V').whiskerLeft (β V).hom ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (β V').hom (W V) ≫
        (Functor.associator _ _ _).hom ≫ I.whiskerLeft m ≫ (β (V ⊗ V')).inv)
    refine ⟨n, fun F => ?_⟩
    rw [h₁, h₁, h₁]
    change S.map (I.map (n.app F)) ≫ S.map ((β _).hom.app F) ≫ (w _).hom.app _ =
      (S.map ((β V).hom.app _) ≫ (w V).hom.app _) ≫
        T.obj V ◁ (S.map ((β V').hom.app F) ≫ (w V').hom.app _) ≫ (α_ _ _ _).inv ≫ _ ▷ _
    have : I.map (n.app F) ≫ (β (V ⊗ V')).hom.app F =
        (β V).hom.app _ ≫ (W V).map ((β V').hom.app F) ≫ m.app (I.obj F) := by
      simp [hn]
    have e : S.map ((W V).map ((β V').hom.app F)) ≫ (w V).hom.app ((W V').obj (I.obj F)) =
        (w V).hom.app (I.obj ((W₁ V').obj F)) ≫ T.obj V ◁ S.map ((β V').hom.app F) := hw V _
    rw [← S.map_comp_assoc, this, S.map_comp_assoc, S.map_comp_assoc, hm, Category.assoc,
      reassoc_of% e, MonoidalCategory.whiskerLeft_comp_assoc]
  · obtain ⟨adj, hadj⟩ := h.exists_adjunction V V'
    refine ⟨adj.restrictFullyFaithful hI hI (β V).symm (β V').symm, fun F => ?_⟩
    have := adj.map_restrictFullyFaithful_unit_app hI hI (β V).symm (β V').symm F
    rw [h₁, h₁]
    change S.map (I.map _) ≫ (S.map ((β V').hom.app _) ≫ (w V').hom.app _) ≫
      T.obj V' ◁ (S.map ((β V).hom.app F) ≫ (w V).hom.app _) = _
    rw [this]
    simp only [Functor.map_comp, Category.assoc, Iso.symm_hom]
    have e : S.map ((W V').map ((β V).inv.app F)) ≫ (w V').hom.app (I.obj ((W₁ V).obj F)) =
        (w V').hom.app ((W V).obj (I.obj F)) ≫ T.obj V' ◁ S.map ((β V).inv.app F) := hw V' _
    have e₁ : S.map ((β V').inv.app ((W₁ V).obj F)) ≫ S.map ((β V').hom.app ((W₁ V).obj F)) =
        𝟙 _ := by rw [← S.map_comp, Iso.inv_hom_id_app, S.map_id]
    have e₂ : S.map ((β V).inv.app F) ≫ S.map ((β V).hom.app F) = 𝟙 _ := by
      rw [← S.map_comp, Iso.inv_hom_id_app, S.map_id]
    rw [reassoc_of% e₁, reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp, reassoc_of% e₂]
    exact hadj _

/-- Linear functors restrict to full subcategories. -/
theorem IsLinearOver.exists_comp (h : IsLinearOver T S w) {I : 𝒞₁ ⥤ 𝒞} [I.Full] [I.Faithful]
    {W₁ : ℛ → 𝒞₁ ⥤ 𝒞₁} (hW : ∀ V, Nonempty (W₁ V ⋙ I ≅ I ⋙ W V)) :
    ∃ w₁ : ∀ V, W₁ V ⋙ I ⋙ S ≅ (I ⋙ S) ⋙ tensorLeft (T.obj V), IsLinearOver T (I ⋙ S) w₁ :=
  ⟨fun V => Functor.isoWhiskerRight (hW V).some S ≪≫ Functor.isoWhiskerLeft I (w V),
    h.comp (fun V => (hW V).some) fun _ _ => rfl⟩

/-- Linear functors followed by monoidal functors are linear. -/
theorem IsLinearOver.comp_monoidal (h : IsLinearOver T S w) (ρ : 𝒮 ⥤ 𝒮₁) [ρ.Monoidal]
    {w₁ : ∀ V, W V ⋙ S ⋙ ρ ≅ (S ⋙ ρ) ⋙ tensorLeft ((T ⋙ ρ).obj V)}
    (h₁ : ∀ V F, (w₁ V).hom.app F = ρ.map ((w V).hom.app F) ≫ δ ρ _ _) :
    IsLinearOver (T ⋙ ρ) (S ⋙ ρ) w₁ := by
  refine ⟨fun {V V'} f => ?_, fun V V' => ?_, fun V V' _ => ?_⟩
  · obtain ⟨m, hm⟩ := h.exists_map f
    refine ⟨m, fun F => ?_⟩
    rw [h₁, h₁]
    change ρ.map (S.map (m.app F)) ≫ ρ.map ((w V').hom.app F) ≫ δ ρ _ _ =
      (ρ.map ((w V).hom.app F) ≫ δ ρ _ _) ≫ ρ.map (T.map f) ▷ ρ.obj (S.obj F)
    rw [← ρ.map_comp_assoc, hm, Category.assoc, δ_natural_left, ρ.map_comp_assoc]
  · obtain ⟨m, hm⟩ := h.exists_product V V'
    refine ⟨m, fun F => ?_⟩
    rw [h₁, h₁, h₁]
    change ρ.map (S.map (m.app F)) ≫ ρ.map ((w (V ⊗ V')).hom.app F) ≫ δ ρ _ _ =
      (ρ.map ((w V).hom.app _) ≫ δ ρ _ _) ≫ ρ.obj (T.obj V) ◁ (ρ.map ((w V').hom.app F) ≫
        δ ρ _ _) ≫ (α_ _ _ _).inv ≫ μ (T ⋙ ρ) V V' ▷ ρ.obj (S.obj F)
    rw [← ρ.map_comp_assoc, hm, Functor.LaxMonoidal.comp_μ]
    simp
  · obtain ⟨adj, hadj⟩ := h.exists_adjunction V V'
    refine ⟨adj, fun F => ?_⟩
    rw [h₁, h₁]
    change ρ.map (S.map (adj.unit.app F)) ≫ (ρ.map ((w V').hom.app _) ≫ δ ρ _ _) ≫
      ρ.obj (T.obj V') ◁ (ρ.map ((w V).hom.app F) ≫ δ ρ _ _) = _
    have e := congrArg (fun f => ρ.map f ≫ δ ρ _ _ ≫ ρ.obj (T.obj V') ◁ δ ρ _ _) (hadj F)
    simpa using e

/-- Linear functors followed by monoidal functors are linear. -/
theorem IsLinearOver.exists_comp_monoidal (h : IsLinearOver T S w) (ρ : 𝒮 ⥤ 𝒮₁) [ρ.Monoidal] :
    ∃ w₁ : ∀ V, W V ⋙ S ⋙ ρ ≅ (S ⋙ ρ) ⋙ tensorLeft ((T ⋙ ρ).obj V),
      IsLinearOver (T ⋙ ρ) (S ⋙ ρ) w₁ :=
  ⟨fun V => Functor.isoWhiskerRight (w V) ρ ≪≫ Functor.isoWhiskerLeft S
    (Functor.Monoidal.commTensorLeft ρ (T.obj V)).symm, h.comp_monoidal ρ fun _ _ => rfl⟩

/-- Functors that are isomorphic to linear functors are linear. -/
theorem IsLinearOver.of_iso (h : IsLinearOver T S w) {S' : 𝒞 ⥤ 𝒮} (γ : S' ≅ S)
    {w' : ∀ V, W V ⋙ S' ≅ S' ⋙ tensorLeft (T.obj V)} (h' : ∀ V F, (w' V).hom.app F =
      γ.hom.app _ ≫ (w V).hom.app F ≫ T.obj V ◁ γ.inv.app F) : IsLinearOver T S' w' := by
  have hγ {F F'} (f : F ⟶ F') : S'.map f ≫ γ.hom.app F' = γ.hom.app F ≫ S.map f :=
    γ.hom.naturality f
  have he (A : 𝒮) (F : 𝒞) : A ◁ γ.inv.app F ≫ A ◁ γ.hom.app F = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_app, MonoidalCategory.whiskerLeft_id]
  refine ⟨fun {V V'} f => ?_, fun V V' => ?_, fun V V' _ => ?_⟩
  · obtain ⟨m, hm⟩ := h.exists_map f
    refine ⟨m, fun F => ?_⟩
    rw [h', h']
    change S'.map (m.app F) ≫ γ.hom.app _ ≫ (w V').hom.app F ≫ T.obj V' ◁ γ.inv.app F =
      (γ.hom.app _ ≫ (w V).hom.app F ≫ T.obj V ◁ γ.inv.app F) ≫ T.map f ▷ S'.obj F
    rw [reassoc_of% hγ, reassoc_of% hm, Category.assoc, Category.assoc, whisker_exchange]
  · obtain ⟨m, hm⟩ := h.exists_product V V'
    refine ⟨m, fun F => ?_⟩
    rw [h', h', h']
    change S'.map (m.app F) ≫ γ.hom.app _ ≫ (w (V ⊗ V')).hom.app F ≫ _ ◁ γ.inv.app F =
      (γ.hom.app _ ≫ (w V).hom.app _ ≫ T.obj V ◁ γ.inv.app _) ≫ T.obj V ◁ (γ.hom.app _ ≫
        (w V').hom.app F ≫ T.obj V' ◁ γ.inv.app F) ≫ (α_ _ _ _).inv ≫ μ T V V' ▷ S'.obj F
    rw [reassoc_of% hγ, reassoc_of% hm]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% he, associator_inv_naturality_right_assoc, whisker_exchange]
    rfl
  · obtain ⟨adj, hadj⟩ := h.exists_adjunction V V'
    refine ⟨adj, fun F => ?_⟩
    rw [h', h']
    change S'.map (adj.unit.app F) ≫ (γ.hom.app _ ≫ (w V').hom.app _ ≫ T.obj V' ◁ γ.inv.app _) ≫
      T.obj V' ◁ (γ.hom.app _ ≫ (w V).hom.app F ≫ T.obj V ◁ γ.inv.app F) = _
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% he, reassoc_of% hγ, reassoc_of% hadj F, ← associator_naturality_right,
      ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
    exact γ.hom_inv_id_app_assoc F _

/-- Functors that are isomorphic to linear functors are linear. -/
theorem IsLinearOver.exists_of_iso (h : IsLinearOver T S w) {S' : 𝒞 ⥤ 𝒮} (γ : S' ≅ S) :
    ∃ w' : ∀ V, W V ⋙ S' ≅ S' ⋙ tensorLeft (T.obj V), IsLinearOver T S' w' :=
  ⟨fun V => Functor.isoWhiskerLeft (W V) γ ≪≫ w V ≪≫ Functor.isoWhiskerRight γ.symm (tensorLeft _),
    h.of_iso γ fun _ _ => rfl⟩

/-- **Restrictions of linear functors**: on a full subcategory that the action preserves, a functor
is linear if it is a linear functor followed by a monoidal functor. -/
theorem IsLinearOver.exists_restriction {T₁ : ℛ ⥤ 𝒮₁} [T₁.Monoidal] {S₁ : 𝒞₁ ⥤ 𝒮₁}
    {W₁ : ℛ → 𝒞₁ ⥤ 𝒞₁} {w₁ : ∀ V, W₁ V ⋙ S₁ ≅ S₁ ⋙ tensorLeft (T₁.obj V)}
    (h : IsLinearOver T₁ S₁ w₁) {I : 𝒞 ⥤ 𝒞₁} [I.Full] [I.Faithful] {R : 𝒞₁ ⥤ 𝒞} (i : I ⋙ R ≅ 𝟭 𝒞)
    {S : 𝒞 ⥤ 𝒮} {ρ : 𝒮₁ ⥤ 𝒮} [ρ.Monoidal] (r : R ⋙ S ≅ S₁ ⋙ ρ) {W : ℛ → 𝒞 ⥤ 𝒞}
    (hW : ∀ V, Nonempty (W V ⋙ I ≅ I ⋙ W₁ V)) :
    ∃ w : ∀ V, W V ⋙ S ≅ S ⋙ tensorLeft ((T₁ ⋙ ρ).obj V), IsLinearOver (T₁ ⋙ ρ) S w := by
  obtain ⟨_, h'⟩ := h.exists_comp hW
  obtain ⟨_, h''⟩ := h'.exists_comp_monoidal ρ
  exact h''.exists_of_iso (S.leftUnitor.symm ≪≫ Functor.isoWhiskerRight i.symm S ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft I r)

end SatakeTheory.MainEquivalence
