import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.AdjointActions

/-!
# Further labels for the actions of colours

Let the objects of a category be colours with a module.  A colour acts on modules, naturally in the
module, and further labels are added before or after it acts.  If this keeps the couniversal arrows
from the values of the colour, then its universal actions stay universal with all further labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main definitions and results

* `SatakeTheory.IsFibreEquivalence`: equivalences to the objects over one object of the base.
* `SatakeTheory.NaturalAction`: the action of a colour, naturally in the modules.
* `SatakeTheory.NaturalAction.exists_iso`: labels are added before or after a colour acts.
* `SatakeTheory.ActionArrow.IsUniversal.existsUnique_pulledAction`: universal actions, with further
  labels.
-/

universe w

open CategoryTheory Functor LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

open NewLabels

section Fibre

variable {𝒦 ℰ 𝒴 𝒮 : Type*} [Category* 𝒦] [Category* ℰ] [Category* 𝒴] [Category* 𝒮]

/-- The functor `Λ` is an equivalence to the objects and arrows over `X`. -/
structure IsFibreEquivalence (P : 𝒴 ⥤ 𝒮) (X : 𝒮) (Λ : ℰ ⥤ 𝒴) : Prop where
  isHomLift_map {a b : ℰ} (f : a ⟶ b) : P.IsHomLift (𝟙 X) (Λ.map f)
  existsUnique {a b : ℰ} {φ : Λ.obj a ⟶ Λ.obj b} (_ : P.IsHomLift (𝟙 X) φ) : ∃! f, Λ.map f = φ
  exists_iso {v : 𝒴} (_ : P.obj v = X) : ∃ (a : ℰ) (e : Λ.obj a ≅ v), P.IsHomLift (𝟙 X) e.hom

variable {P : 𝒴 ⥤ 𝒮} {X Z : 𝒮} {Λ : ℰ ⥤ 𝒴}

/-- Arrows over the end of a cocartesian arrow factor through it. -/
theorem IsFibreEquivalence.existsUnique_comp (h : IsFibreEquivalence P Z Λ) {f : X ⟶ Z} {v : 𝒴}
    {a b : ℰ} {ω : v ⟶ Λ.obj a} (_ : P.IsStronglyCocartesian f ω) {φ : v ⟶ Λ.obj b}
    (_ : P.IsHomLift f φ) : ∃! g : a ⟶ b, ω ≫ Λ.map g = φ := by
  let ψ := IsStronglyCocartesian.map P f ω (Category.comp_id f).symm φ
  obtain ⟨g, hg, hg'⟩ := h.existsUnique (φ := ψ) inferInstance
  refine ⟨g, (congrArg (ω ≫ ·) hg).trans (IsStronglyCocartesian.fac ..), fun g' h' => hg' g' ?_⟩
  have := h.isHomLift_map g'
  exact IsStronglyCocartesian.map_uniq P f ω _ φ _ h'

/-- Ends of cocartesian arrows are isomorphic, naturally. -/
theorem IsFibreEquivalence.exists_iso_of_isStronglyCocartesian (h : IsFibreEquivalence P Z Λ)
    {W : 𝒦 ⥤ 𝒴} {F G : 𝒦 ⥤ ℰ} {f : X ⟶ Z} {ω : W ⟶ F ⋙ Λ} {χ : W ⟶ G ⋙ Λ}
    (hω : ∀ k, P.IsStronglyCocartesian f (ω.app k))
    (hχ : ∀ k, P.IsStronglyCocartesian f (χ.app k)) :
    ∃ α : F ≅ G, ∀ k, ω.app k ≫ Λ.map (α.hom.app k) = χ.app k := by
  have ext {F : 𝒦 ⥤ ℰ} {ω : W ⟶ F ⋙ Λ} (hω : ∀ k, P.IsStronglyCocartesian f (ω.app k)) {k : 𝒦}
      {e : ℰ} {g g' : F.obj k ⟶ e} (hg : ω.app k ≫ Λ.map g = ω.app k ≫ Λ.map g') : g = g' := by
    have h₁ := hω k
    have h₂ := h.isHomLift_map g'
    have h₃ : P.IsHomLift (f ≫ 𝟙 Z) (ω.app k ≫ Λ.map g') := inferInstance
    exact (h.existsUnique_comp h₁ (Category.comp_id f ▸ h₃)).unique hg rfl
  choose i hi _ using fun k => h.existsUnique_comp (hω k) (hχ k).toIsHomLift
  choose j hj _ using fun k => h.existsUnique_comp (hχ k) (hω k).toIsHomLift
  refine ⟨NatIso.ofComponents (fun k => ⟨i k, j k, ext hω ?_, ext hχ ?_⟩) fun {k k'} g =>
    ext hω ?_, hi⟩
  · rw [Λ.map_comp, reassoc_of% hi k, hj, Λ.map_id]
    exact (Category.comp_id _).symm
  · rw [Λ.map_comp, reassoc_of% hj k, hi, Λ.map_id]
    exact (Category.comp_id _).symm
  · dsimp
    rw [Λ.map_comp, Λ.map_comp, reassoc_of% hi k]
    have h₁ := ω.naturality g
    have h₂ := χ.naturality g
    dsimp at h₁ h₂
    rw [← reassoc_of% h₁, hi, h₂]

end Fibre

variable {𝒟 𝒳 𝒴 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}

/-- Arrows to a pair are equal if their colours and modules are. -/
theorem IsColouring.hom_ext (hc : IsColouring P P' c) {X T : PlainOperator.{w}} {a v z : 𝒴}
    {m : a ⟶ v} (hm : P'.IsStronglyCocartesian X.toModule m) {f : T ⟶ X} {g g' : z ⟶ a}
    (hg : P'.IsHomLift f g) (hg' : P'.IsHomLift f g') (h : c.map g = c.map g')
    (h' : g ≫ m = g' ≫ m) : g = g' := by
  have : P'.IsHomLift (f ≫ X.toModule) (g' ≫ m) := inferInstance
  exact (hc.existsUnique hm f (hc.isHomLift hg') this).unique ⟨hg, h, h'⟩ ⟨hg', rfl, rfl⟩

/-- An arrow of pairs is cocartesian if its colours and modules are. -/
theorem IsColouring.isStronglyCocartesian_of_parts (hc : IsColouring P P' c)
    {X T : PlainOperator.{w}} {a v z : 𝒴} {m : a ⟶ v}
    (hm : P'.IsStronglyCocartesian X.toModule m) {f : T ⟶ X} {g : z ⟶ a} (hg : P'.IsHomLift f g)
    (hγ : P.IsStronglyCocartesian (PlainOperator.colours.map f) (c.map g))
    (hb : P'.IsStronglyCocartesian (f ≫ X.toModule) (g ≫ m)) : P'.IsStronglyCocartesian f g := by
  obtain ⟨w, φ, hφ⟩ := hc.exists_lift f (IsHomLift.domain_eq P' f g)
  have hcφ := hc.isStronglyCocartesian hφ
  let i := IsStronglyCocartesian.map P' f φ (Category.comp_id f).symm g
  have hi : φ ≫ i = g := IsStronglyCocartesian.fac ..
  have hi' : P'.IsHomLift (𝟙 X) i := inferInstance
  have hw : P'.IsStronglyCocartesian X.toModule (i ≫ m) := by
    have h : P'.IsHomLift (𝟙 X ≫ X.toModule) (i ≫ m) := inferInstance
    have h' : P'.IsStronglyCocartesian (f ≫ X.toModule) (φ ≫ i ≫ m) := by
      rwa [← Category.assoc, hi]
    rw [Category.id_comp] at h
    exact IsStronglyCocartesian.of_comp (p := P') (f := f) (φ := φ)
  -- the arrow from the end of a cocartesian one is an isomorphism
  have hci : P.IsHomLift (𝟙 (PlainOperator.colours.obj X)) (c.map i) := by
    rw [← PlainOperator.colours.map_id]
    exact hc.isHomLift hi'
  have : P.IsStronglyCocartesian (𝟙 (PlainOperator.colours.obj X)) (c.map i) := by
    have : P.IsStronglyCocartesian (PlainOperator.colours.map f ≫ 𝟙 (PlainOperator.colours.obj X))
        (c.map φ ≫ c.map i) := by
      rwa [← c.map_comp, hi, Category.comp_id]
    exact IsStronglyCocartesian.of_comp (p := P) (f := PlainOperator.colours.map f) (φ := c.map φ)
  have := IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (PlainOperator.colours.obj X)) (c.map i)
  have h₁ : P.IsHomLift (PlainOperator.colours.map (𝟙 X)) (inv (c.map i)) := by
    rw [PlainOperator.colours.map_id]
    infer_instance
  have h₂ : P'.IsHomLift (𝟙 X ≫ X.toModule) m := by
    rw [Category.id_comp]
    infer_instance
  obtain ⟨j, ⟨hj, hcj, hjm⟩, -⟩ := hc.existsUnique hw (𝟙 X) h₁ h₂
  have hji : j ≫ i = 𝟙 a := hc.hom_ext hm (f := 𝟙 X) inferInstance
    (IsHomLift.id (IsHomLift.domain_eq P' X.toModule m)) (by rw [c.map_comp, hcj]; simp)
      (by rw [Category.assoc, hjm, Category.id_comp])
  have hij : i ≫ j = 𝟙 w := hc.hom_ext hw (f := 𝟙 X) inferInstance
    (IsHomLift.id (IsHomLift.domain_eq P' X.toModule (i ≫ m))) (by rw [c.map_comp, hcj]; simp)
      (by rw [Category.assoc, hjm, Category.id_comp])
  have : IsIso i := ⟨j, hij, hji⟩
  have h : P'.IsStronglyCocartesian (f ≫ 𝟙 X) (φ ≫ i) := inferInstance
  rwa [Category.comp_id, hi] at h

/-- Pairs are mapped to each other by cocartesian arrows of their colours and modules. -/
theorem IsColouring.exists_isStronglyCocartesian (hc : IsColouring P P' c)
    {X T : PlainOperator.{w}} {a v z : 𝒴} {m : a ⟶ v}
    (hm : P'.IsStronglyCocartesian X.toModule m) {f : T ⟶ X} {γ : c.obj z ⟶ c.obj a}
    (hγ : P.IsStronglyCocartesian (PlainOperator.colours.map f) γ) {b : z ⟶ v}
    (hb : P'.IsStronglyCocartesian (f ≫ X.toModule) b) :
    ∃ g : z ⟶ a, P'.IsStronglyCocartesian f g ∧ c.map g = γ ∧ g ≫ m = b := by
  obtain ⟨g, ⟨hg, hcg, hgm⟩, -⟩ := hc.existsUnique hm f hγ.toIsHomLift hb.toIsHomLift
  exact ⟨g, hc.isStronglyCocartesian_of_parts hm hg (hcg ▸ hγ) (hgm ▸ hb), hcg, hgm⟩

/-- The colour `C` acts on the modules `m` along the operation `f`, with the values `a`. -/
structure NaturalAction {𝒦 : Type*} [Category* 𝒦] (P : 𝒳 ⥤ FactorisationOperad.{w})
    (P' : 𝒴 ⥤ PlainOperator.{w}) (c : 𝒴 ⥤ 𝒳) (C : 𝒳) {K : FactorisationOperad.{w}} {s : ℕ}
    {Z : PlainOperator.{w}} (f : (⟨K, s⟩ : PlainOperator.{w}) ⟶ Z) (m a : 𝒦 ⥤ 𝒴) where
  /-- The colour beside the modules. -/
  pair : 𝒦 ⥤ 𝒴
  /-- The modules. -/
  toModule : pair ⟶ m
  /-- The colour. -/
  colour : pair ⋙ c ≅ (Functor.const _).obj C
  /-- The action. -/
  act : pair ⟶ a
  isHomLift_pair {k k' : 𝒦} (g : k ⟶ k') :
    P'.IsHomLift (𝟙 (⟨K, s⟩ : PlainOperator.{w})) (pair.map g)
  isStronglyCocartesian_toModule (k : 𝒦) :
    P'.IsStronglyCocartesian (PlainOperator.toModule ⟨K, s⟩) (toModule.app k)
  isHomLift_colour (k : 𝒦) : P.IsHomLift (𝟙 K) (colour.hom.app k)
  isStronglyCocartesian_act (k : 𝒦) : P'.IsStronglyCocartesian f (act.app k)

section Labels

variable {𝒩 ℛ 𝒯 : Type*} [Category* 𝒩] [Category* ℛ] [Category* 𝒯] {C : 𝒳}
  {K : FactorisationOperad.{w}} {s s' : ℕ} {Z Z' : PlainOperator.{w}}
  {f : (⟨K, s⟩ : PlainOperator.{w}) ⟶ Z} {f' : (⟨K, s'⟩ : PlainOperator.{w}) ⟶ Z'}
  {D : 𝒟 ⥤ 𝒴} {N : 𝒩 ⥤ 𝒴} {R : ℛ ⥤ 𝒴} {T : 𝒯 ⥤ 𝒴} (hT : IsFibreEquivalence P' Z' T)
  {b : 𝒟 ⥤ ℛ} {a : 𝒩 ⥤ 𝒯} (β : NaturalAction P P' c C f D (b ⋙ R))
  (α : NaturalAction P P' c C f' N (a ⋙ T)) {t : (⟨K, s⟩ : PlainOperator.{w}) ⟶ ⟨K, s'⟩}
  (ht : PlainOperator.colours.map t = 𝟙 K)
  {l : PlainOperator.moduleObject.{w} s ⟶ PlainOperator.moduleObject s'}
  (hl : t ≫ PlainOperator.toModule ⟨K, s'⟩ = PlainOperator.toModule ⟨K, s⟩ ≫ l) {l' : Z ⟶ Z'}
  (hl' : t ≫ f' = f ≫ l') {p : 𝒟 ⥤ 𝒩} {τ : D ⟶ p ⋙ N}
  (hτ : ∀ M, P'.IsStronglyCocartesian l (τ.app M)) {q : ℛ ⥤ 𝒯} {σ : R ⟶ q ⋙ T}
  (hσ : ∀ M, P'.IsStronglyCocartesian l' (σ.app M))

include hT ht hl hl' hτ hσ in
/-- Labels may be added before or after a colour acts. -/
theorem NaturalAction.exists_iso (hc : IsColouring P P' c) :
    ∃ (e : β.pair ⟶ p ⋙ α.pair) (i : p ⋙ a ≅ b ⋙ q),
      (∀ M, P'.IsStronglyCocartesian t (e.app M)) ∧
      ∀ M, e.app M ≫ α.act.app (p.obj M) ≫ T.map (i.hom.app M) =
        β.act.app M ≫ σ.app (b.obj M) := by
  let γ (M : 𝒟) : c.obj (β.pair.obj M) ≅ c.obj (α.pair.obj (p.obj M)) :=
    β.colour.app M ≪≫ (α.colour.app (p.obj M)).symm
  have key (M : 𝒟) : ∃ g : β.pair.obj M ⟶ α.pair.obj (p.obj M), P'.IsStronglyCocartesian t g ∧
      c.map g = (γ M).hom ∧ g ≫ α.toModule.app (p.obj M) = β.toModule.app M ≫ τ.app M := by
    have h₁ : P.IsHomLift (𝟙 K) (β.colour.app M).hom := β.isHomLift_colour M
    have h₂ : P.IsHomLift (𝟙 K) (α.colour.app (p.obj M)).hom := α.isHomLift_colour (p.obj M)
    have h₃ := β.isStronglyCocartesian_toModule M
    have h₄ := hτ M
    refine hc.exists_isStronglyCocartesian (α.isStronglyCocartesian_toModule (p.obj M)) ?_ ?_
    · have h : P.IsHomLift (𝟙 K ≫ 𝟙 K) (γ M).hom :=
        inferInstanceAs (P.IsHomLift _ ((β.colour.app M).hom ≫ (α.colour.app (p.obj M)).inv))
      rw [Category.comp_id, ← ht] at h
      have h : P.IsHomLift (PlainOperator.colours.map t) (γ M).hom := h
      infer_instance
    · rw [hl]
      infer_instance
  choose g hg hgc hgm using key
  let e : β.pair ⟶ p ⋙ α.pair :=
    { app := g
      naturality := fun M M' k => by
        have h₁ := hg M
        have h₂ := hg M'
        have h₃ := β.isHomLift_pair k
        have h₄ := α.isHomLift_pair (p.map k)
        have h₅ := β.toModule.naturality k
        have h₆ := α.toModule.naturality (p.map k)
        have h₇ := τ.naturality k
        have h₈ := β.colour.hom.naturality k
        have h₉ := α.colour.inv.naturality (p.map k)
        dsimp at h₅ h₆ h₇ h₈ h₉ ⊢
        refine hc.hom_ext (α.isStronglyCocartesian_toModule (p.obj M')) (f := t) ?_ ?_ ?_ ?_
        · have h : P'.IsHomLift (𝟙 _ ≫ t) (β.pair.map k ≫ g M') := inferInstance
          rwa [Category.id_comp] at h
        · have h : P'.IsHomLift (t ≫ 𝟙 _) (g M ≫ α.pair.map (p.map k)) := inferInstance
          rwa [Category.comp_id] at h
        · rw [c.map_comp, c.map_comp, hgc, hgc]
          dsimp [γ]
          rw [reassoc_of% h₈, Category.assoc, ← h₉, Category.id_comp]
        · rw [Category.assoc, hgm, reassoc_of% h₅, h₇, Category.assoc, h₆, reassoc_of% hgm M] }
  obtain ⟨i, hi⟩ := hT.exists_iso_of_isStronglyCocartesian (F := p ⋙ a) (G := b ⋙ q)
    (ω := e ≫ Functor.whiskerLeft p α.act) (χ := β.act ≫ Functor.whiskerLeft b σ) (f := f ≫ l')
    (fun M => by
      have h₁ := hg M
      have h₂ := α.isStronglyCocartesian_act (p.obj M)
      rw [← hl']
      exact inferInstanceAs (P'.IsStronglyCocartesian _ (g M ≫ α.act.app (p.obj M))))
    (fun M => by
      have h₁ := β.isStronglyCocartesian_act M
      have h₂ := hσ (b.obj M)
      exact inferInstanceAs (P'.IsStronglyCocartesian _ (β.act.app M ≫ σ.app (b.obj M))))
  exact ⟨e, i, hg, fun M => (Category.assoc _ _ _).symm.trans (hi M)⟩

end Labels

section Couniversal

variable {𝒩 ℛ 𝒯 : Type*} [Category* 𝒩] [Category* ℛ] [Category* 𝒯] {B : 𝒳 ⥤ 𝒴} {D : 𝒟 ⥤ 𝒴}
  {S : SheafEvaluation P P' B D} {J Q : NewLabels.{w} 0} {C : 𝒳} {G F : 𝒟} {R : ℛ ⥤ 𝒴}
  (hR : IsFibreEquivalence P' (labelledModule.obj Q) R) {b : 𝒟 ⥤ ℛ}
  (β : NaturalAction P P' c C (actOnModule Q) D (b ⋙ R))

include hR in
/-- A universal action is given by a couniversal arrow from the values of the colour. -/
theorem ActionArrow.IsUniversal.exists_couniversal (hc : IsColouring P P' c)
    {A : ActionArrow S c Q C G F} (hA : A.IsUniversal) :
    ∃ (Y : ℛ) (κ : b.obj G ⟶ Y) (y : R.obj Y ≅ S.pull.obj (F, Q)) (u : A.pair ≅ β.pair.obj G),
      P'.IsHomLift (𝟙 (labelledModule.obj Q)) y.hom ∧
      P'.IsHomLift (𝟙 (PlainOperator.besideModule.obj (NewLabels.colour.obj Q))) u.hom ∧
      c.map u.hom ≫ β.colour.hom.app G = A.colour.hom ∧
      u.hom ≫ β.act.app G ≫ R.map κ ≫ y.hom = A.act ∧
      ∀ L, Function.Bijective fun g : L ⟶ G => b.map g ≫ κ := by
  have h₁ := A.isHomLift_colour
  have h₂ (L : 𝒟) : P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) (β.colour.app L).hom :=
    β.isHomLift_colour L
  have h₃ := A.isHomLift_act
  let ω (L : 𝒟) : β.pair.obj L ⟶ R.obj (b.obj L) := β.act.app L
  have h₄ (L : 𝒟) : P'.IsStronglyCocartesian (actOnModule Q) (ω L) := β.isStronglyCocartesian_act L
  obtain ⟨u, hu, huc, hum⟩ := hc.exists_iso
    (X := PlainOperator.besideModule.obj (NewLabels.colour.obj Q)) A.isStronglyCocartesian
    (β.isStronglyCocartesian_toModule G) (A.colour ≪≫ (β.colour.app G).symm) (by
      have h := h₂ G
      have : P.IsHomLift (𝟙 (NewLabels.colour.obj Q) ≫ 𝟙 (NewLabels.colour.obj Q))
        (A.colour.hom ≫ (β.colour.app G).inv) := inferInstance
      rwa [Category.id_comp] at this)
  obtain ⟨Y, y, hy⟩ := hR.exists_iso (IsHomLift.codomain_eq P' (actOnModule Q) A.act)
  obtain ⟨κ, hκ, -⟩ := hR.existsUnique_comp (h₄ G) (φ := u.inv ≫ A.act ≫ y.inv) (by
    have h : P'.IsHomLift (𝟙 _ ≫ actOnModule Q ≫ 𝟙 _) (u.inv ≫ A.act ≫ y.inv) := inferInstance
    rwa [Category.id_comp, Category.comp_id] at h)
  refine ⟨Y, κ, y, u, hy, hu, ?_, ?_, fun L => ?_⟩
  · rw [huc]
    simp
  · rw [reassoc_of% hκ]
    simp
  · rw [Function.bijective_iff_existsUnique]
    intro h
    let A' : ActionArrow S c Q C L F :=
      { pair := β.pair.obj L
        toModule := β.toModule.app L
        colour := β.colour.app L
        act := β.act.app L ≫ R.map h ≫ y.hom
        isStronglyCocartesian := β.isStronglyCocartesian_toModule L
        isHomLift_colour := h₂ L
        isHomLift_act := by
          have := hR.isHomLift_map h
          have h : P'.IsHomLift (actOnModule Q ≫ 𝟙 _ ≫ 𝟙 _) (ω L ≫ R.map h ≫ y.hom) := inferInstance
          rwa [Category.id_comp, Category.comp_id] at h }
    refine (existsUnique_congr fun f => ?_).1 (hA A')
    -- the map of pairs with the colour over `f`
    have hX : PlainOperator.besideModule.map (NewLabels.colour.map (𝟙 Q)) = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    have hF : S.pull.map ((𝟙 F, 𝟙 Q) : (F, Q) ⟶ (F, Q)) = 𝟙 _ := S.pull.map_id (F, Q)
    have h₅ : P'.IsHomLift (𝟙 (PlainOperator.besideModule.obj (NewLabels.colour.obj Q)))
      (β.pair.map f) := β.isHomLift_pair f
    have h₆ : P'.IsHomLift (𝟙 (PlainOperator.besideModule.obj (NewLabels.colour.obj Q)))
      (β.pair.map f ≫ u.inv) := inferInstance
    have hm : (β.pair.map f ≫ u.inv) ≫ A.toModule = β.toModule.app L ≫ D.map f := by
      rw [← hum, Category.assoc, u.inv_hom_id_assoc, β.toModule.naturality]
    have hγ : c.map (β.pair.map f ≫ u.inv) ≫ A.colour.hom = (β.colour.app L).hom := by
      have h : c.map (β.pair.map f) ≫ (β.colour.app G).hom = (β.colour.app L).hom :=
        (β.colour.hom.naturality f).trans (Category.comp_id _)
      have h' : c.map u.hom ≫ (β.colour.app G).hom = A.colour.hom := by simp [huc]
      rw [← h', ← c.map_comp_assoc, Category.assoc, u.inv_hom_id, Category.comp_id, h]
    have ha : (β.pair.map f ≫ u.inv) ≫ A.act = β.act.app L ≫ R.map (b.map f ≫ κ) ≫ y.hom := by
      have h := β.act.naturality f
      dsimp at h
      rw [Category.assoc, R.map_comp, Category.assoc, ← reassoc_of% h, reassoc_of% hκ,
        y.inv_hom_id, Category.comp_id]
    constructor
    · rintro ⟨e, he, hem, hec, hea⟩
      rw [hX] at he
      rw [hF, Category.comp_id] at hea
      rw [Category.comp_id, ← hγ, cancel_mono] at hec
      rw [hc.hom_ext A.isStronglyCocartesian he h₆ hec (hem.trans hm.symm), ha] at hea
      have h₇ := hR.isHomLift_map h
      have h₈ : P'.IsHomLift (actOnModule Q ≫ 𝟙 _) ((ω L) ≫ R.map h) := inferInstance
      rw [Category.comp_id] at h₈
      exact (hR.existsUnique_comp (h₄ L) h₈).unique ((cancel_mono y.hom).1
        ((Category.assoc _ _ _).trans (hea.trans (Category.assoc _ _ _).symm))) rfl
    · rintro rfl
      refine ⟨β.pair.map f ≫ u.inv, hX ▸ h₆, hm, ?_, ?_⟩
      · exact hγ.trans (Category.comp_id _).symm
      · rw [hF, Category.comp_id, ha]

variable {N : 𝒩 ⥤ 𝒴} (hN : IsFibreEquivalence P' (labelledModule.obj J) N) {T : 𝒯 ⥤ 𝒴}
  (hT : IsFibreEquivalence P' (labelledModule.obj (union.obj (J, Q))) T) {p : 𝒟 ⥤ 𝒩}
  {τ : D ⟶ p ⋙ N} (hτ : ∀ M, P'.IsStronglyCocartesian (LabelledOperator.toRelabel.app
    ((NewLabels.over (PlainOperator.moduleObject 0)).obj J)) (τ.app M)) {q : ℛ ⥤ 𝒯}
  {σ : R ⟶ q ⋙ T} (hσ : ∀ M, P'.IsStronglyCocartesian (addLabels J Q) (σ.app M)) {a : 𝒩 ⥤ 𝒯}
  (α : NaturalAction P P' c C (actBeside.app (J, Q)) N (a ⋙ T))
  (h : ∀ (i : p ⋙ a ≅ b ⋙ q) {M : 𝒟} {Y : ℛ} {κ : b.obj M ⟶ Y},
    (∀ L, Function.Bijective fun g : L ⟶ M => b.map g ≫ κ) →
      ∀ L, Function.Bijective fun g : L ⟶ p.obj M => a.map g ≫ i.hom.app M ≫ q.map κ)

include hN hR hT hτ hσ β α h in
/-- **Universal actions stay universal** after further labels are added, if the action of the colour
keeps couniversal arrows. -/
theorem ActionArrow.IsUniversal.existsUnique_pulledAction (hc : IsColouring P P' c)
    {A : ActionArrow S c Q C G F} (hA : A.IsUniversal) (A' : PulledAction A J) {v : 𝒴}
    {γ : c.obj v ⟶ c.obj A'.pair} [IsIso γ] {ψ : v ⟶ S.pull.obj (F, union.obj (J, Q))}
    (hγ : P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) γ)
    (hψ : P'.IsHomLift (actBeside.app (J, Q)) ψ) :
    ∃! g : v ⟶ A'.pair,
      P'.IsHomLift (𝟙 (LabelledOperator.relabel.obj (besideColour.obj (J, Q)))) g ∧
        c.map g = γ ∧ g ≫ A'.act = ψ := by
  obtain ⟨e, i, he, hi⟩ := NaturalAction.exists_iso hT β α
    (colours_map_toRelabel (besideColour.obj (J, Q))) (toRelabel_comp_toModule J Q)
      (toRelabel_comp_actBeside J Q) hτ hσ hc
  obtain ⟨Y, κ, y, u, hy, hu, huc, hua, hκ⟩ := hA.exists_couniversal hR β hc
  obtain ⟨a₀, ha₀, hFa, hAa⟩ := A'.exists_comp
  let X := LabelledOperator.relabel.obj (besideColour.obj (J, Q))
  let t := LabelledOperator.toRelabel.app (besideColour.obj (J, Q))
  -- the module of the target with all labels
  have ha₀ : P'.IsStronglyCocartesian (addLabels J Q) a₀ := by
    have h₁ := S.isStronglyCocartesian_toPull (F, Q)
    have h₂ := S.isStronglyCocartesian_toPull (F, union.obj (J, Q))
    rw [← hFa, ← toRelabel_comp_addLabels] at h₂
    have h₃ : P'.IsStronglyCocartesian (LabelledOperator.toRelabel.app
        ((NewLabels.over (PlainOperator.moduleObject 0)).obj Q) ≫ addLabels J Q)
          (S.toPull.app (F, Q) ≫ a₀) := h₂
    exact IsStronglyCocartesian.of_comp (p := P') (f := LabelledOperator.toRelabel.app
      ((NewLabels.over (PlainOperator.moduleObject 0)).obj Q)) (φ := S.toPull.app (F, Q))
  have hσY := hσ Y
  have hya : P'.IsStronglyCocartesian (addLabels J Q) (y.hom ≫ a₀) :=
    ha₀.comp_left_id (IsStronglyCocartesian.of_iso P' (𝟙 (labelledModule.obj Q)) y)
  let y₁ := IsCocartesian.codomainUniqueUpToIso P' (addLabels J Q) (σ.app Y) (y.hom ≫ a₀)
  have hy₁ : σ.app Y ≫ y₁.hom = y.hom ≫ a₀ :=
    IsCocartesian.fac P' (addLabels J Q) (σ.app Y) (y.hom ≫ a₀)
  have hy₁' : P'.IsHomLift (𝟙 (labelledModule.obj (union.obj (J, Q)))) y₁.hom :=
    IsCocartesian.map_isHomLift P' (addLabels J Q) (σ.app Y) (y.hom ≫ a₀)
  -- the pairs with the first labels
  have ht := A'.isStronglyCocartesian
  have hue : P'.IsStronglyCocartesian t (u.hom ≫ e.app G) :=
    (he G).comp_left_id (IsStronglyCocartesian.of_iso P' (𝟙 (PlainOperator.besideModule.obj
      (NewLabels.colour.obj Q))) u)
  let u₁ := IsCocartesian.codomainUniqueUpToIso P' t A'.toPair (u.hom ≫ e.app G)
  have hu₁ : A'.toPair ≫ u₁.hom = u.hom ≫ e.app G :=
    IsCocartesian.fac P' t A'.toPair (u.hom ≫ e.app G)
  have hu₁' : P'.IsHomLift (𝟙 X) u₁.hom :=
    IsCocartesian.map_isHomLift P' t A'.toPair (u.hom ≫ e.app G)
  let κ' : a.obj (p.obj G) ⟶ q.obj Y := i.hom.app G ≫ q.map κ
  have hω (L : 𝒩) {g : a.obj L ⟶ q.obj Y} :
      P'.IsHomLift (actBeside.app (J, Q)) (α.act.app L ≫ T.map g ≫ y₁.hom) :=
    (α.isStronglyCocartesian_act L).toIsHomLift.comp_of_eq
      ((hT.isHomLift_map g).comp_of_eq hy₁' (Category.id_comp _)) (Category.comp_id _)
  have hact : A'.act = u₁.hom ≫ α.act.app (p.obj G) ≫ T.map κ' ≫ y₁.hom := by
    have h₁ := A'.isHomLift_act
    have h₂ := hu₁'.comp_of_eq (hω (p.obj G) (g := κ')) (Category.id_comp _)
    refine IsStronglyCocartesian.ext P' t A'.toPair (actBeside.app (J, Q)) ?_
    rw [hAa, reassoc_of% hu₁, T.map_comp, Category.assoc, reassoc_of% hi G]
    have h := σ.naturality κ
    dsimp at h
    rw [← reassoc_of% h, hy₁, reassoc_of% hua]
  -- the source is a pair with the colour `C`
  obtain ⟨v', m, hm⟩ := hc.exists_lift X.toModule (IsHomLift.domain_eq P' (actBeside.app (J, Q)) ψ)
  have hv' : P'.obj v' = PlainOperator.moduleObject X.size :=
    IsHomLift.codomain_eq P' X.toModule m
  obtain ⟨L, n, hn⟩ := hN.exists_iso hv'
  have hmn : P'.IsStronglyCocartesian X.toModule (m ≫ n.inv) :=
    hm.comp_right_id (IsStronglyCocartesian.of_isIso P' (𝟙 (labelledModule.obj J)) n.inv)
  let γ' : c.obj v ≅ c.obj (α.pair.obj L) :=
    asIso γ ≪≫ c.mapIso u₁ ≪≫ α.colour.app (p.obj G) ≪≫ (α.colour.app L).symm
  have hα (L : 𝒩) : P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) (α.colour.app L).hom :=
    α.isHomLift_colour L
  have hγ' : P.IsHomLift (𝟙 (PlainOperator.colours.obj X)) γ'.hom := by
    have h₁ := hc.isHomLift hu₁'
    rw [PlainOperator.colours.map_id] at h₁
    have h₂ := hα L
    have h₃ : P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) (α.colour.app L).inv := inferInstance
    exact hγ.comp_of_eq (h₁.comp_of_eq ((hα (p.obj G)).comp_of_eq h₃ (Category.comp_id _))
      (Category.comp_id _)) (Category.comp_id _)
  obtain ⟨w, hw, hwγ, hwm⟩ := hc.exists_iso (X := X) hmn (α.isStronglyCocartesian_toModule L) γ' hγ'
  have hw' : P'.IsHomLift (𝟙 X) w.inv := inferInstance
  have hu₁'' : P'.IsHomLift (𝟙 X) u₁.inv := inferInstance
  have hy₁'' : P'.IsHomLift (𝟙 (labelledModule.obj (union.obj (J, Q)))) y₁.inv := inferInstance
  -- arrows to the target are given by arrows of the modules
  have key (f : L ⟶ p.obj G) : (w.hom ≫ α.pair.map f ≫ u₁.inv) ≫ A'.act =
      w.hom ≫ α.act.app L ≫ T.map (a.map f ≫ κ') ≫ y₁.hom := by
    have h := α.act.naturality f
    dsimp at h
    simp only [hact, Category.assoc, u₁.inv_hom_id_assoc, T.map_comp, reassoc_of% h]
  have hcf (f : L ⟶ p.obj G) :
      c.map (α.pair.map f) = (α.colour.app L).hom ≫ (α.colour.app (p.obj G)).inv :=
    (Iso.eq_comp_inv _).2 ((α.colour.hom.naturality f).trans (Category.comp_id _))
  obtain ⟨g, hg, hg'⟩ := hT.existsUnique_comp (α.isStronglyCocartesian_act L)
    (φ := w.inv ≫ ψ ≫ y₁.inv) (hw'.comp_of_eq (hψ.comp_of_eq hy₁'' (Category.comp_id _))
      (Category.id_comp _))
  obtain ⟨f, hf, hf'⟩ := Function.bijective_iff_existsUnique _ |>.1 (h i hκ L) g
  refine ⟨w.hom ≫ α.pair.map f ≫ u₁.inv, ⟨?_, ?_, ?_⟩, fun g' ⟨h₁, h₂, h₃⟩ => ?_⟩
  · exact hw.comp_of_eq ((α.isHomLift_pair f).comp_of_eq hu₁'' (Category.comp_id _))
      (Category.comp_id _)
  · have h : c.map u₁.hom ≫ c.map u₁.inv = 𝟙 _ := by rw [← c.map_comp, u₁.hom_inv_id, c.map_id]
    rw [c.map_comp, c.map_comp, hwγ, hcf]
    simp [γ', h]
  · rw [key, hf, reassoc_of% hg]
    simp
  · have h₄ : P'.IsHomLift X.toModule (w.inv ≫ g' ≫ u₁.hom ≫ α.toModule.app (p.obj G)) :=
      hw'.comp_of_eq (h₁.comp_of_eq (hu₁'.comp_of_eq
        (α.isStronglyCocartesian_toModule _).toIsHomLift (Category.id_comp _))
          (Category.id_comp _)) (Category.id_comp _)
    obtain ⟨f', hm', -⟩ := hN.existsUnique_comp (α.isStronglyCocartesian_toModule L) h₄
    have h₅ : w.inv ≫ g' ≫ u₁.hom = α.pair.map f' := by
      refine hc.hom_ext (α.isStronglyCocartesian_toModule (p.obj G)) (f := 𝟙 X)
        (hw'.comp_of_eq (h₁.comp_of_eq hu₁' (Category.comp_id _)) (Category.comp_id _))
        (α.isHomLift_pair f') ?_ ?_
      · have h : c.map w.inv ≫ c.map w.hom = 𝟙 _ := by rw [← c.map_comp, w.inv_hom_id, c.map_id]
        have h' : γ ≫ c.map u₁.hom =
            c.map w.hom ≫ (α.colour.app L).hom ≫ (α.colour.app (p.obj G)).inv := by simp [hwγ, γ']
        rw [c.map_comp, c.map_comp, h₂, hcf, h', reassoc_of% h]
      · rw [Category.assoc, Category.assoc, ← hm', α.toModule.naturality]
    obtain rfl : g' = w.hom ≫ α.pair.map f' ≫ u₁.inv := by simp [← h₅]
    rw [hf' f' (hg' _ ?_)]
    rw [← h₃, key]
    simp [κ']

end Couniversal

end SatakeTheory
