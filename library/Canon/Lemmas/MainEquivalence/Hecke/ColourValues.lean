import Canon.Lemmas.MainEquivalence.Hecke.ValueFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.LabelledActions

/-!
# Values of colours on modules

Let the objects of a category over the operators without scalars be colours with a module.  Then
colours have values on modules, natural in all maps of colours, of labels and of modules.  Colours
that act in turn have the value of their product.

## Main definitions and results

* `SatakeTheory.ColourValues`: the values, with the colours beside the modules.
* `SatakeTheory.IsColouring.exists_colourValues`: they exist.
* `SatakeTheory.ColourValues.exists_actInTurn`: colours that act in turn act as their product.
-/

universe w

open CategoryTheory LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}

/-- Two cocartesian arrows over one map differ by an isomorphism. -/
theorem MainEquivalence.exists_iso_of_isStronglyCocartesian {𝒮 𝒵 : Type*} [Category* 𝒮]
    [Category* 𝒵] {p : 𝒵 ⥤ 𝒮} {R S : 𝒮} {f : R ⟶ S} {a b b' : 𝒵} {φ : a ⟶ b} {φ' : a ⟶ b'}
    (h : p.IsStronglyCocartesian f φ) (h' : p.IsStronglyCocartesian f φ') :
    ∃ e : b ≅ b', p.IsHomLift (𝟙 S) e.hom ∧ φ ≫ e.hom = φ' :=
  ⟨Functor.IsCocartesian.codomainUniqueUpToIso p f φ φ',
    Functor.IsCocartesian.map_isHomLift p f φ φ', Functor.IsCocartesian.fac p f φ φ'⟩

variable {𝒜 : Type*} [Category* 𝒜]

/-- **Natural arrows to pairs** are natural arrows of the colours and of the modules. -/
theorem IsColouring.existsUnique_natTrans (hc : IsColouring P P' c) {X X' : 𝒜 ⥤ PlainOperator.{w}}
    {W W' M : 𝒜 ⥤ 𝒴} {t : W' ⟶ M}
    (hW : ∀ {a b : 𝒜} (f : a ⟶ b), P'.IsHomLift (X.map f) (W.map f))
    (hW' : ∀ {a b : 𝒜} (f : a ⟶ b), P'.IsHomLift (X'.map f) (W'.map f))
    (ht : ∀ a, P'.IsStronglyCocartesian (X'.obj a).toModule (t.app a)) (α : X ⟶ X')
    {θ : W ⋙ c ⟶ W' ⋙ c} (hθ : ∀ a, P.IsHomLift (PlainOperator.colours.map (α.app a)) (θ.app a))
    {m : W ⟶ M} (hm : ∀ a, P'.IsHomLift (α.app a ≫ (X'.obj a).toModule) (m.app a)) :
    ∃! g : W ⟶ W', (∀ a, P'.IsHomLift (α.app a) (g.app a)) ∧ Functor.whiskerRight g c = θ ∧
      g ≫ t = m := by
  choose g hg hu using fun a => hc.existsUnique (ht a) (α.app a) (hθ a) (hm a)
  refine ⟨{
    app := g
    naturality := fun a b f => ?_ }, ⟨fun a => (hg a).1, ?_, ?_⟩, fun g' h => ?_⟩
  · have := hW f
    have := hW' f
    have := (hg a).1
    have := (hg b).1
    have := hm b
    have h : P'.IsHomLift (X.map f ≫ α.app b) (g a ≫ W'.map f) := by
      rw [α.naturality]
      infer_instance
    have h' : P'.IsHomLift ((X.map f ≫ α.app b) ≫ (X'.obj b).toModule) (W.map f ≫ m.app b) := by
      rw [Category.assoc]
      infer_instance
    refine (hc.existsUnique (ht b) (X.map f ≫ α.app b) (hc.isHomLift h) h').unique
      ⟨inferInstance, ?_, ?_⟩ ⟨h, rfl, ?_⟩
    · rw [c.map_comp, c.map_comp, (hg b).2.1, (hg a).2.1]
      exact θ.naturality f
    · rw [Category.assoc, (hg b).2.2]
    · rw [Category.assoc, t.naturality, ← Category.assoc, (hg a).2.2, m.naturality]
  · ext a
    exact (hg a).2.1
  · ext a
    exact (hg a).2.2
  · ext a
    exact hu a _ ⟨h.1 a, NatTrans.congr_app h.2.1 a, NatTrans.congr_app h.2.2 a⟩

variable {V C T : 𝒜 ⥤ 𝒳} {M M₁ N N' : 𝒜 ⥤ 𝒴}

/-- The modules `N` are the values of the colours `F` on the modules `M`, by the operation `α`. -/
structure ColourValues (P : 𝒳 ⥤ FactorisationOperad.{w}) (P' : 𝒴 ⥤ PlainOperator.{w}) (c : 𝒴 ⥤ 𝒳)
    {X Y : 𝒜 ⥤ PlainOperator.{w}} (α : X ⟶ Y) (F : 𝒜 ⥤ 𝒳) (M N : 𝒜 ⥤ 𝒴) where
  /-- The colours with the modules. -/
  pair : 𝒜 ⥤ 𝒴
  /-- The modules. -/
  toModule : pair ⟶ M
  /-- The colours. -/
  colour : pair ⋙ c ≅ F
  /-- The colours act. -/
  act : pair ⟶ N
  isHomLift_pair {a b : 𝒜} (f : a ⟶ b) : P'.IsHomLift (X.map f) (pair.map f)
  isHomLift_value {a b : 𝒜} (f : a ⟶ b) : P'.IsHomLift (Y.map f) (N.map f)
  isStronglyCocartesian_toModule (a : 𝒜) :
    P'.IsStronglyCocartesian (X.obj a).toModule (toModule.app a)
  isHomLift_colour (a : 𝒜) : P.IsHomLift (𝟙 (X.obj a).points) (colour.hom.app a)
  isStronglyCocartesian_act (a : 𝒜) : P'.IsStronglyCocartesian (α.app a) (act.app a)

/-- **Colours with modules have values**, natural in all of them. -/
theorem IsColouring.exists_colourValues (hc : IsColouring P P' c) {X Y : 𝒜 ⥤ PlainOperator.{w}}
    (α : X ⟶ Y) {F : 𝒜 ⥤ 𝒳}
    (hF : ∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift (PlainOperator.colours.map (X.map f)) (F.map f))
    (hM : ∀ {a b : 𝒜} (f : a ⟶ b), ∃ μ, X.map f ≫ (X.obj b).toModule =
      (X.obj a).toModule ≫ μ ∧ P'.IsHomLift μ (M.map f)) :
    ∃ N, Nonempty (ColourValues P P' c α F M N) := by
  obtain ⟨W, t, γ, hW, ht, hγ⟩ := hc.exists_pairs hF hM
  obtain ⟨N, η, hN, hη⟩ := MainEquivalence.exists_cocartesianValues α hW fun a =>
    hc.exists_lift (α.app a) (IsHomLift.domain_eq P' (X.obj a).toModule (t.app a))
  exact ⟨N, ⟨⟨W, t, γ, η, hW, hN, ht, hγ, hη⟩⟩⟩

/-- **Natural arrows of pairs** are cocartesian when their colours and modules are. -/
theorem IsColouring.exists_natTrans (hc : IsColouring P P' c) {X X' : 𝒜 ⥤ PlainOperator.{w}}
    {W W' : 𝒜 ⥤ 𝒴} (hW : ∀ {a b : 𝒜} (f : a ⟶ b), P'.IsHomLift (X.map f) (W.map f))
    (hW' : ∀ {a b : 𝒜} (f : a ⟶ b), P'.IsHomLift (X'.map f) (W'.map f)) {t : W' ⟶ M}
    (ht : ∀ a, P'.IsStronglyCocartesian (X'.obj a).toModule (t.app a)) {K F : 𝒜 ⥤ 𝒳}
    {γ : W ⋙ c ≅ K} (hγ : ∀ a, P.IsHomLift (𝟙 (X.obj a).points) (γ.hom.app a)) {γ' : W' ⋙ c ≅ F}
    (hγ' : ∀ a, P.IsHomLift (𝟙 (X'.obj a).points) (γ'.hom.app a)) {α : X ⟶ X'} {k : K ⟶ F}
    (hk : ∀ a, P.IsStronglyCocartesian (PlainOperator.colours.map (α.app a)) (k.app a))
    {m : W ⟶ M} (hm : ∀ a, P'.IsStronglyCocartesian (α.app a ≫ (X'.obj a).toModule) (m.app a)) :
    ∃ g : W ⟶ W', (∀ a, P'.IsStronglyCocartesian (α.app a) (g.app a)) ∧
      Functor.whiskerRight g c ≫ γ'.hom = γ.hom ≫ k ∧ g ≫ t = m := by
  have hθ (a : 𝒜) : P.IsStronglyCocartesian (PlainOperator.colours.map (α.app a))
      ((γ.hom ≫ k ≫ γ'.inv).app a) := by
    have h₁ : P.IsHomLift (𝟙 (PlainOperator.colours.obj (X.obj a))) (γ.app a).hom := hγ a
    have h₂ : P.IsHomLift (𝟙 (PlainOperator.colours.obj (X'.obj a))) (γ'.app a).symm.hom :=
      @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (γ'.app a) (hγ' a)
    have h₃ : P.IsStronglyCocartesian (𝟙 _ ≫ PlainOperator.colours.map (α.app a) ≫ 𝟙 _)
      ((γ.app a).hom ≫ k.app a ≫ (γ'.app a).symm.hom) := inferInstance
    rwa [Category.id_comp, Category.comp_id] at h₃
  obtain ⟨g, ⟨hg, hgc, hgm⟩, -⟩ := hc.existsUnique_natTrans hW hW' ht α
    (fun a => (hθ a).toIsHomLift) fun a => (hm a).toIsHomLift
  refine ⟨g, fun a => hc.isStronglyCocartesian_of_parts (ht a) (hg a) ?_ ?_, ?_, hgm⟩
  · exact (congrArg (P.IsStronglyCocartesian _) (NatTrans.congr_app hgc a)).mpr (hθ a)
  · exact (congrArg (P'.IsStronglyCocartesian _) (NatTrans.congr_app hgm a)).mpr (hm a)
  · rw [hgc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Values along one operation** are naturally isomorphic. -/
theorem MainEquivalence.exists_iso_values {𝒯 : Type*} [Category* 𝒯] {p : 𝒴 ⥤ 𝒯} {X Y : 𝒜 ⥤ 𝒯}
    {α : X ⟶ Y} {W N N' : 𝒜 ⥤ 𝒴} {η : W ⟶ N} {η' : W ⟶ N'}
    (hη : ∀ a, p.IsStronglyCocartesian (α.app a) (η.app a))
    (hη' : ∀ a, p.IsStronglyCocartesian (α.app a) (η'.app a))
    (hN : ∀ {a b : 𝒜} (f : a ⟶ b), p.IsHomLift (Y.map f) (N.map f))
    (hN' : ∀ {a b : 𝒜} (f : a ⟶ b), p.IsHomLift (Y.map f) (N'.map f)) :
    ∃ e : N ≅ N', (∀ a, p.IsHomLift (𝟙 (Y.obj a)) (e.hom.app a)) ∧ η ≫ e.hom = η' := by
  choose e he h using fun a => exists_iso_of_isStronglyCocartesian (hη a) (hη' a)
  refine ⟨NatIso.ofComponents e fun {a b} f => ?_, he, NatTrans.ext (funext h)⟩
  have := hη a
  have := he a
  have := he b
  have := hN f
  have := hN' f
  refine Functor.IsStronglyCocartesian.ext p (α.app a) (η.app a) (Y.map f) ?_
  rw [← Category.assoc, ← η.naturality, Category.assoc, h, ← Category.assoc, h, η'.naturality]

section InTurn

variable {X₃ X₁ X₂ X Y₁ Y : 𝒜 ⥤ PlainOperator.{w}} {β₁ : X₁ ⟶ Y₁} {β₂ : X₂ ⟶ Y} {β : X ⟶ Y}
  (v₁ : ColourValues P P' c β₁ V M M₁) (v₂ : ColourValues P P' c β₂ C M₁ N)
  (v : ColourValues P P' c β T M N') {K : 𝒜 ⥤ 𝒳} {k₁ : K ⟶ V} {k₂ : K ⟶ C} {k : K ⟶ T}

/-- The isomorphism `i` of values says that the colours `V` and `C`, which are the parts `K`, act in
turn as their product `T`: it is compatible with the actions of all three. -/
def ColourValues.ActInTurn (π : X₃ ⟶ X₁) (α : X₃ ⟶ X₂) (κ : X₃ ⟶ X) (k₁ : K ⟶ V) (k₂ : K ⟶ C)
    (k : K ⟶ T) (i : N ≅ N') : Prop :=
  ∃ (W : 𝒜 ⥤ 𝒴) (t : W ⟶ M) (γ : W ⋙ c ≅ K) (g₁ : W ⟶ v₁.pair) (g₂ : W ⟶ v₂.pair)
    (g : W ⟶ v.pair), (∀ a, P'.IsStronglyCocartesian (X₃.obj a).toModule (t.app a)) ∧
    (∀ a, P.IsHomLift (𝟙 (X₃.obj a).points) (γ.hom.app a)) ∧
    (∀ a, P'.IsStronglyCocartesian (π.app a) (g₁.app a)) ∧
    (∀ a, P'.IsStronglyCocartesian (α.app a) (g₂.app a)) ∧
    (∀ a, P'.IsStronglyCocartesian (κ.app a) (g.app a)) ∧
    Functor.whiskerRight g₁ c ≫ v₁.colour.hom = γ.hom ≫ k₁ ∧
    Functor.whiskerRight g₂ c ≫ v₂.colour.hom = γ.hom ≫ k₂ ∧
    Functor.whiskerRight g c ≫ v.colour.hom = γ.hom ≫ k ∧
    g₁ ≫ v₁.toModule = t ∧ g₂ ≫ v₂.toModule = g₁ ≫ v₁.act ∧ g ≫ v.toModule = t ∧
    g₂ ≫ v₂.act ≫ i.hom = g ≫ v.act

/-- **Colours that act in turn act as their product.** -/
theorem ColourValues.exists_actInTurn (hc : IsColouring P P' c) {π : X₃ ⟶ X₁} {α : X₃ ⟶ X₂}
    {κ : X₃ ⟶ X} (e : α ≫ β₂ = κ ≫ β)
    (hK : ∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift (PlainOperator.colours.map (X₃.map f)) (K.map f))
    (hM : ∀ {a b : 𝒜} (f : a ⟶ b), ∃ μ, X₃.map f ≫ (X₃.obj b).toModule =
      (X₃.obj a).toModule ≫ μ ∧ P'.IsHomLift μ (M.map f))
    (h₁ : ∀ {a v} {φ : a ⟶ v} {b}, P'.IsStronglyCocartesian (X₃.obj b).toModule φ →
      P'.IsStronglyCocartesian (π.app b ≫ (X₁.obj b).toModule) φ)
    (h₂ : ∀ {a v} {φ : a ⟶ v} {b}, P'.IsStronglyCocartesian (π.app b ≫ β₁.app b) φ →
      P'.IsStronglyCocartesian (α.app b ≫ (X₂.obj b).toModule) φ)
    (h : ∀ {a v} {φ : a ⟶ v} {b}, P'.IsStronglyCocartesian (X₃.obj b).toModule φ →
      P'.IsStronglyCocartesian (κ.app b ≫ (X.obj b).toModule) φ)
    (hk₁ : ∀ a, P.IsStronglyCocartesian (PlainOperator.colours.map (π.app a)) (k₁.app a))
    (hk₂ : ∀ a, P.IsStronglyCocartesian (PlainOperator.colours.map (α.app a)) (k₂.app a))
    (hk : ∀ a, P.IsStronglyCocartesian (PlainOperator.colours.map (κ.app a)) (k.app a)) :
    ∃ i : N ≅ N', (∀ a, P'.IsHomLift (𝟙 (Y.obj a)) (i.hom.app a)) ∧
      v₁.ActInTurn v₂ v π α κ k₁ k₂ k i := by
  obtain ⟨W, t, γ, hW, ht, hγ⟩ := hc.exists_pairs hK hM
  obtain ⟨g₁, hg₁, hc₁, ht₁⟩ := hc.exists_natTrans hW v₁.isHomLift_pair
    v₁.isStronglyCocartesian_toModule hγ v₁.isHomLift_colour hk₁ fun a => h₁ (ht a)
  obtain ⟨g₂, hg₂, hc₂, ht₂⟩ := hc.exists_natTrans hW v₂.isHomLift_pair
    v₂.isStronglyCocartesian_toModule hγ v₂.isHomLift_colour hk₂ (m := g₁ ≫ v₁.act) fun a =>
    h₂ (by
      have := hg₁ a
      have := v₁.isStronglyCocartesian_act a
      rw [NatTrans.comp_app]
      infer_instance)
  obtain ⟨g, hg, hcg, htg⟩ := hc.exists_natTrans hW v.isHomLift_pair
    v.isStronglyCocartesian_toModule hγ v.isHomLift_colour hk fun a => h (ht a)
  have h₃ (a : 𝒜) : P'.IsStronglyCocartesian ((α ≫ β₂).app a) ((g₂ ≫ v₂.act).app a) := by
    have := hg₂ a
    have := v₂.isStronglyCocartesian_act a
    rw [NatTrans.comp_app, NatTrans.comp_app]
    infer_instance
  have h₄ (a : 𝒜) : P'.IsStronglyCocartesian ((α ≫ β₂).app a) ((g ≫ v.act).app a) := by
    have := hg a
    have := v.isStronglyCocartesian_act a
    rw [e, NatTrans.comp_app, NatTrans.comp_app]
    infer_instance
  obtain ⟨i, hi, e'⟩ :=
    MainEquivalence.exists_iso_values h₃ h₄ v₂.isHomLift_value v.isHomLift_value
  exact ⟨i, hi, W, t, γ, g₁, g₂, g, ht, hγ, hg₁, hg₂, hg, hc₁, hc₂, hcg, ht₁, ht₂, htg,
    (Category.assoc _ _ _).symm.trans e'⟩

end InTurn

end SatakeTheory

end
