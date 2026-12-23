import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation

/-!
# Values of colours as functors

Let the objects of a category over the operators without scalars be colours with a module.  A
functor to colours and one to modules give a functor to pairs of a colour and a module, and arrows
that are cocartesian over given operations give its values.  So the values of colours are natural in
all maps of colours, including those that change their labels, and in the module.

## Main results

* `SatakeTheory.MainEquivalence.exists_cocartesianValues`: values along a natural operation.
* `SatakeTheory.MainEquivalence.existsUnique_natTrans_values`: arrows out of them.
* `SatakeTheory.IsColouring.exists_pairs`: pairs of colours and modules.
-/

universe w

open CategoryTheory LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {𝒜 𝒳 𝒴 𝒯 : Type*} [Category* 𝒜] [Category* 𝒳] [Category* 𝒴] [Category* 𝒯]

/-- **Values along a natural operation** are a functor, if they exist. -/
theorem MainEquivalence.exists_cocartesianValues {P : 𝒴 ⥤ 𝒯} {X Y : 𝒜 ⥤ 𝒯} (α : X ⟶ Y)
    {W : 𝒜 ⥤ 𝒴} (hW : ∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift (X.map f) (W.map f))
    (h : ∀ a, ∃ (v : 𝒴) (η : W.obj a ⟶ v), P.IsStronglyCocartesian (α.app a) η) :
    ∃ (V : 𝒜 ⥤ 𝒴) (η : W ⟶ V), (∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift (Y.map f) (V.map f)) ∧
      ∀ a, P.IsStronglyCocartesian (α.app a) (η.app a) := by
  choose v η hη using h
  have hl {a b : 𝒜} (f : a ⟶ b) : P.IsHomLift (X.map f ≫ α.app b) (W.map f ≫ η b) := by
    have := hW f
    have := (hη b).toIsHomLift
    infer_instance
  let m {a b : 𝒜} (f : a ⟶ b) : v a ⟶ v b :=
    have := hη a
    have := hl f
    Functor.IsStronglyCocartesian.map P (α.app a) (η a) (α.naturality f) (W.map f ≫ η b)
  have hm {a b : 𝒜} (f : a ⟶ b) : P.IsHomLift (Y.map f) (m f) ∧ η a ≫ m f = W.map f ≫ η b := by
    have := hη a
    have := hl f
    exact ⟨Functor.IsStronglyCocartesian.map_isHomLift P (α.app a) (η a) (α.naturality f) _,
      Functor.IsStronglyCocartesian.fac P (α.app a) (η a) (α.naturality f) _⟩
  have hu {a b : 𝒜} (f : a ⟶ b) {g : v a ⟶ v b} (hg : P.IsHomLift (Y.map f) g)
      (e : η a ≫ g = W.map f ≫ η b) : g = m f := by
    have := hη a
    have := hl f
    exact Functor.IsStronglyCocartesian.map_uniq P (α.app a) (η a) (α.naturality f) _ g e
  refine ⟨{
    obj := v
    map := m
    map_id := fun a => (hu (𝟙 a) ?_ ?_).symm
    map_comp := fun {a b d} f g => (hu (f ≫ g) ?_ ?_).symm },
    { app := η, naturality := fun _ _ f => (hm f).2.symm }, fun f => (hm f).1, hη⟩
  · rw [Y.map_id]
    have := (hη a).toIsHomLift
    exact IsHomLift.id (IsHomLift.codomain_eq P (α.app a) (η a))
  · rw [W.map_id, Category.comp_id, Category.id_comp]
  · have := (hm f).1
    have := (hm g).1
    rw [Y.map_comp]
    infer_instance
  · rw [W.map_comp, Category.assoc, ← (hm g).2, ← Category.assoc, (hm f).2, Category.assoc]

/-- **Arrows out of the values** are arrows out of the given objects over composite operations. -/
theorem MainEquivalence.existsUnique_natTrans_values {P : 𝒴 ⥤ 𝒯} {X Y Y' : 𝒜 ⥤ 𝒯} {α : X ⟶ Y}
    {β : Y ⟶ Y'} {W V V' : 𝒜 ⥤ 𝒴} {η : W ⟶ V}
    (hη : ∀ a, P.IsStronglyCocartesian (α.app a) (η.app a))
    (hV : ∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift (Y.map f) (V.map f))
    (hV' : ∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift (Y'.map f) (V'.map f)) {g : W ⟶ V'}
    (hg : ∀ a, P.IsHomLift (α.app a ≫ β.app a) (g.app a)) :
    ∃! d : V ⟶ V', (∀ a, P.IsHomLift (β.app a) (d.app a)) ∧ η ≫ d = g := by
  have h (a : 𝒜) : ∃! d : V.obj a ⟶ V'.obj a, P.IsHomLift (β.app a) d ∧ η.app a ≫ d = g.app a := by
    have := hη a
    have := hg a
    exact Functor.IsStronglyCocartesian.universal_property (p := P) (f := α.app a) (φ := η.app a)
      (β.app a) _ rfl (g.app a)
  choose d hd hu using h
  refine ⟨{
    app := d
    naturality := fun a b f => ?_ }, ⟨fun a => (hd a).1, NatTrans.ext (funext fun a => (hd a).2)⟩,
      fun d' h' => NatTrans.ext (funext fun a => hu a _ ⟨h'.1 a, NatTrans.congr_app h'.2 a⟩)⟩
  have := hη a
  have := hV f
  have := hV' f
  have := (hd a).1
  have := (hd b).1
  have h₁ : P.IsHomLift (Y.map f ≫ β.app b) (d a ≫ V'.map f) := by
    rw [β.naturality]
    infer_instance
  refine Functor.IsStronglyCocartesian.ext P (α.app a) (η.app a) (Y.map f ≫ β.app b) ?_
  rw [← Category.assoc, ← η.naturality, Category.assoc, (hd b).2, g.naturality, ← Category.assoc,
    (hd a).2]

variable {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}

/-- **Pairs of colours and modules** are a functor. -/
theorem IsColouring.exists_pairs (hc : IsColouring P P' c) {X : 𝒜 ⥤ PlainOperator.{w}} {F : 𝒜 ⥤ 𝒳}
    (hF : ∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift (PlainOperator.colours.map (X.map f)) (F.map f))
    {M : 𝒜 ⥤ 𝒴} (hM : ∀ {a b : 𝒜} (f : a ⟶ b), ∃ μ, X.map f ≫ (X.obj b).toModule =
      (X.obj a).toModule ≫ μ ∧ P'.IsHomLift μ (M.map f)) :
    ∃ (W : 𝒜 ⥤ 𝒴) (t : W ⟶ M) (γ : W ⋙ c ≅ F),
      (∀ {a b : 𝒜} (f : a ⟶ b), P'.IsHomLift (X.map f) (W.map f)) ∧
      (∀ a, P'.IsStronglyCocartesian (X.obj a).toModule (t.app a)) ∧
      ∀ a, P.IsHomLift (𝟙 (X.obj a).points) (γ.hom.app a) := by
  have hF₀ (a : 𝒜) : P.obj (F.obj a) = (X.obj a).points := by
    have := hF (𝟙 a)
    exact (IsHomLift.domain_eq P (PlainOperator.colours.map (X.map (𝟙 a))) (F.map (𝟙 a)) :)
  have hM₀ (a : 𝒜) : P'.obj (M.obj a) = PlainOperator.moduleObject (X.obj a).size := by
    obtain ⟨μ, -, h⟩ := hM (𝟙 a)
    exact IsHomLift.domain_eq P' μ (M.map (𝟙 a))
  choose v m γ hm hγ using fun a => hc.exists_pair (X.obj a) (hM₀ a) (hF₀ a)
  have hγ' (a : 𝒜) : P.IsHomLift (𝟙 (X.obj a).points) (γ a).inv :=
    @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (γ a) (hγ a)
  have h {a b : 𝒜} (f : a ⟶ b) : ∃! g : v a ⟶ v b, P'.IsHomLift (X.map f) g ∧
      c.map g = (γ a).hom ≫ F.map f ≫ (γ b).inv ∧ g ≫ m b = m a ≫ M.map f := by
    obtain ⟨μ, e, hμ⟩ := hM f
    have : P.IsHomLift (𝟙 (PlainOperator.colours.obj (X.obj a))) (γ a).hom := hγ a
    have : P.IsHomLift (𝟙 (PlainOperator.colours.obj (X.obj b))) (γ b).inv := hγ' b
    have := hF f
    have := (hm a).toIsHomLift
    refine hc.existsUnique (hm b) (X.map f) ?_ ?_
    · infer_instance
    · rw [e]
      infer_instance
  choose g hg hu using fun (a b : 𝒜) (f : a ⟶ b) => h f
  have hv (a : 𝒜) : P'.obj (v a) = X.obj a := by
    have := (hm a).toIsHomLift
    exact IsHomLift.domain_eq P' (X.obj a).toModule (m a)
  refine ⟨{
    obj := v
    map := fun {a b} f => g a b f
    map_id := fun a => (hu a a (𝟙 a) _ ⟨?_, ?_, ?_⟩).symm
    map_comp := fun {a b d} f f' => (hu a d (f ≫ f') _ ⟨?_, ?_, ?_⟩).symm },
    { app := m, naturality := fun a b f => (hg a b f).2.2 },
    NatIso.ofComponents γ fun {a b} f => ?_, fun {a b} f => (hg a b f).1, hm, hγ⟩
  · rw [X.map_id]
    exact IsHomLift.id (hv a)
  · simp
  · simp
  · have := (hg a b f).1
    have := (hg b d f').1
    rw [X.map_comp]
    infer_instance
  · simp [(hg a b f).2.1, (hg b d f').2.1]
  · have e : g b d f' ≫ m d = m b ≫ M.map f' := (hg b d f').2.2
    have e' : g a b f ≫ m b = m a ≫ M.map f := (hg a b f).2.2
    rw [Category.assoc, e, reassoc_of% e', M.map_comp]
  · simp [(hg a b f).2.1]

end SatakeTheory

end
