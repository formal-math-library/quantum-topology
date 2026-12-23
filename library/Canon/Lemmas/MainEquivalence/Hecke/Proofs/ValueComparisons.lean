import Canon.Lemmas.MainEquivalence.Families.Proofs.CancelledComparisons
import Canon.Lemmas.MainEquivalence.Hecke.ColoursAlone
import Canon.Lemmas.MainEquivalence.Hecke.ColourValues

/-!
# Comparisons of the values of colours

Let comparisons of colours and of modules give comparisons of colours with modules, and let these
give comparisons of values.  Then comparisons of colours and modules that commute with arrows give
comparisons of the values of the colours on the modules that do so.  They are compatible with
colours that act in turn.

## Main definitions and results

* `SatakeTheory.ColourBeside`: a colour beside a module.
* `SatakeTheory.MainEquivalence.ComparesValues`: the hypotheses.
* `SatakeTheory.ColourValues.Compares`: comparisons of values, given by those of colours and modules.
* `SatakeTheory.ColourValues.existsUnique_compares`: they exist.
* `SatakeTheory.ColourValues.Compares.commutes`: they commute with arrows.
* `SatakeTheory.ColourValues.ActInTurn.commutes`: they are compatible with colours that act in turn.
-/

universe u w

open CategoryTheory InfinityCat LanglandsStatement
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory

section Pairs

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴]

/-- **A colour beside a module.** -/
structure ColourBeside (P : 𝒳 ⥤ FactorisationOperad.{w}) (P' : 𝒴 ⥤ PlainOperator.{w}) (c : 𝒴 ⥤ 𝒳)
    (C : BaseChange PlainOperator.colours P) (M W : 𝒴) where
  /-- The colour. -/
  colour : c.obj W ≅ C.total
  /-- The module. -/
  toModule : W ⟶ M
  isHomLift_colour : P.IsHomLift (𝟙 C.base.points) colour.hom
  isStronglyCocartesian_toModule : P'.IsStronglyCocartesian C.base.toModule toModule

variable {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}

namespace ColourBeside

variable {C C' : BaseChange PlainOperator.colours P} {M M' W W' : 𝒴}
  (v : ColourBeside P P' c C M W) (v' : ColourBeside P P' c C' M' W')

include v in
theorem obj_eq : P'.obj W = C.base :=
  have := v.isStronglyCocartesian_toModule
  IsHomLift.domain_eq P' C.base.toModule v.toModule

theorem exists_toColour (z : ColoursAlone P P' c) : ∃ e : W ⟶ z.alone.obj C,
    P'.IsHomLift (𝟙 C.base) e ∧ c.map e ≫ z.colour.hom.app C = v.colour.hom := by
  refine (z.existsUnique (𝟙 C.base) v.obj_eq ?_).exists
  rw [CategoryTheory.Functor.map_id]
  exact v.isHomLift_colour

/-- The colour alone. -/
def toColour (z : ColoursAlone P P' c) : W ⟶ z.alone.obj C :=
  (v.exists_toColour z).choose

theorem isHomLift_toColour (z : ColoursAlone P P' c) : P'.IsHomLift (𝟙 C.base) (v.toColour z) :=
  (v.exists_toColour z).choose_spec.1

theorem map_toColour (z : ColoursAlone P P' c) :
    c.map (v.toColour z) ≫ z.colour.hom.app C = v.colour.hom :=
  (v.exists_toColour z).choose_spec.2

theorem isIso_map_toColour (z : ColoursAlone P P' c) : IsIso (c.map (v.toColour z)) := by
  have := (congrArg (fun f => IsIso f) (v.map_toColour z)).mpr v.colour.isIso_hom
  exact IsIso.of_isIso_comp_right _ (z.colour.hom.app C)

/-- Arrows of colours with modules are those of colours alone. -/
theorem comp_toColour (z : ColoursAlone P P' c) {g : W ⟶ W'} (n : C ⟶ C')
    (hg : P'.IsHomLift n.base g) (h : c.map g ≫ v'.colour.hom = v.colour.hom ≫ n.total) :
    g ≫ v'.toColour z = v.toColour z ≫ z.alone.map n := by
  have := v.isHomLift_toColour z
  have := v'.isHomLift_toColour z
  have := z.isHomLift_map n
  have h₂ : P'.IsHomLift (n.base ≫ 𝟙 _) (g ≫ v'.toColour z) := inferInstance
  have h₃ : P'.IsHomLift (𝟙 _ ≫ n.base) (v.toColour z ≫ z.alone.map n) := inferInstance
  rw [Category.comp_id] at h₂
  rw [Category.id_comp] at h₃
  have h₄ : P.IsHomLift (𝟙 _ ≫ PlainOperator.colours.map n.base) (v.colour.hom ≫ n.total) := by
    have : P.IsHomLift (𝟙 (PlainOperator.colours.obj C.base)) v.colour.hom := v.isHomLift_colour
    infer_instance
  rw [Category.id_comp] at h₄
  refine (z.existsUnique n.base v.obj_eq h₄).unique ⟨h₂, ?_⟩ ⟨h₃, ?_⟩
  · refine (congrArg (· ≫ _) (c.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (v'.map_toColour z)).trans h
  · refine (congrArg (· ≫ _) (c.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (z.colour.hom.naturality n)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ n.total) (v.map_toColour z)))

end ColourBeside

variable {𝒜 : Type*} [Category* 𝒜] {X Y : 𝒜 ⥤ PlainOperator.{w}} {α : X ⟶ Y} {F : 𝒜 ⥤ 𝒳}
  {M N : 𝒜 ⥤ 𝒴} (v : ColourValues P P' c α F M N)

namespace ColourValues

/-- The colour at an index. -/
def colourAt (a : 𝒜) : BaseChange PlainOperator.colours P :=
  ⟨X.obj a, F.obj a,
    have := v.isHomLift_colour a
    (IsHomLift.codomain_eq P (𝟙 (X.obj a).points) (v.colour.hom.app a) :)⟩

/-- The colours beside the modules. -/
def beside (a : 𝒜) : ColourBeside P P' c (v.colourAt a) (M.obj a) (v.pair.obj a) where
  colour := v.colour.app a
  toModule := v.toModule.app a
  isHomLift_colour := v.isHomLift_colour a
  isStronglyCocartesian_toModule := v.isStronglyCocartesian_toModule a

/-- Maps of colours. -/
def colourMap (hc : IsColouring P P' c) {a b : 𝒜} (f : a ⟶ b) : v.colourAt a ⟶ v.colourAt b :=
  ⟨X.map f, F.map f, by
    have h₁ : P.IsHomLift (𝟙 (PlainOperator.colours.obj (X.obj a))) (v.colour.app a).inv :=
      @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (v.colour.app a) (v.isHomLift_colour a)
    have h₂ : P.IsHomLift (𝟙 (PlainOperator.colours.obj (X.obj b))) (v.colour.hom.app b) :=
      v.isHomLift_colour b
    have h₃ := hc.isHomLift (v.isHomLift_pair f)
    have h : P.IsHomLift (𝟙 _ ≫ PlainOperator.colours.map (X.map f) ≫ 𝟙 _)
      ((v.colour.app a).inv ≫ c.map (v.pair.map f) ≫ v.colour.hom.app b) := inferInstance
    rw [Category.id_comp, Category.comp_id] at h
    exact (congrArg (P.IsHomLift _) ((congrArg (_ ≫ ·) (v.colour.hom.naturality f)).trans
      (Iso.inv_hom_id_assoc (v.colour.app a) _))).mp h⟩

end ColourValues

end Pairs

open MainEquivalence

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒴₁ 𝒳₂ 𝒴₂ : Type*} [Category* 𝒳₁] [Category* 𝒴₁] [Category* 𝒳₂] [Category* 𝒴₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {P₂' : 𝒴₂ ⥤ PlainOperator.{u + 1}} {c₂ : 𝒴₂ ⥤ 𝒳₂}
  {t : PlainOperator.{u + 1} ⥤ O}

namespace MainEquivalence

/-- **Comparisons of values.**  Comparisons of a colour and a module are the same as comparisons of
the colour beside the module.  Over operations with a target in `𝒯` they extend to values. -/
structure ComparesValues (R₁ : ImagedReadings hlift hfac (P₁' ⋙ t))
    (R₂ : ImagedReadings hlift hfac (P₂' ⋙ t)) (Z : ObjectProperty (Operation π))
    (z₁ : ColoursAlone P₁ P₁' c₁) (z₂ : ColoursAlone P₂ P₂' c₂)
    (𝒯 : ObjectProperty PlainOperator.{u + 1}) : Prop where
  existsUnique_pair {C₁ C₂} (_ : C₁.base = C₂.base) {M₁ W₁ M₂ W₂}
    (w₁ : ColourBeside P₁ P₁' c₁ C₁ M₁ W₁) (w₂ : ColourBeside P₂ P₂' c₂ C₂ M₂ W₂)
    (κ : Comparison R₁ R₂ Z (z₁.alone.obj C₁) (z₂.alone.obj C₂)) (d : Comparison R₁ R₂ Z M₁ M₂) :
    ∃! b : Comparison R₁ R₂ Z W₁ W₂, b.Commutes κ (w₁.toColour z₁) (w₂.toColour z₂) ∧
      b.Commutes d w₁.toModule w₂.toModule
  commutes {C₁ C₂} (_ : C₁.base = C₂.base) {M₁ W₁ M₂ W₂}
    (w₁ : ColourBeside P₁ P₁' c₁ C₁ M₁ W₁) (w₂ : ColourBeside P₂ P₂' c₂ C₂ M₂ W₂)
    {κ : Comparison R₁ R₂ Z (z₁.alone.obj C₁) (z₂.alone.obj C₂)} {d : Comparison R₁ R₂ Z M₁ M₂}
    {b : Comparison R₁ R₂ Z W₁ W₂} (_ : b.Commutes κ (w₁.toColour z₁) (w₂.toColour z₂))
    (_ : b.Commutes d w₁.toModule w₂.toModule) {V₁ V₂} {b₀ : Comparison R₁ R₂ Z V₁ V₂}
    {g₁ : V₁ ⟶ W₁} {g₂ : V₂ ⟶ W₂}
    (_ : b₀.Commutes κ (g₁ ≫ w₁.toColour z₁) (g₂ ≫ w₂.toColour z₂))
    (_ : b₀.Commutes d (g₁ ≫ w₁.toModule) (g₂ ≫ w₂.toModule)) : b₀.Commutes b g₁ g₂
  existsUnique_value {S T} {f : S ⟶ T} (_ : 𝒯 T) {x₁ y₁} {φ₁ : x₁ ⟶ y₁}
    (_ : P₁'.IsStronglyCocartesian f φ₁) {x₂ y₂} {φ₂ : x₂ ⟶ y₂} (_ : P₂'.IsHomLift f φ₂)
    (c : Comparison R₁ R₂ Z x₁ x₂) : ∃! d : Comparison R₁ R₂ Z y₁ y₂, c.Commutes d φ₁ φ₂

end MainEquivalence

variable {R₁ : ImagedReadings hlift hfac (P₁' ⋙ t)} {R₂ : ImagedReadings hlift hfac (P₂' ⋙ t)}
  {Z : ObjectProperty (Operation π)} {z₁ : ColoursAlone P₁ P₁' c₁} {z₂ : ColoursAlone P₂ P₂' c₂}
  {𝒯 : ObjectProperty PlainOperator.{u + 1}} (H : ComparesValues R₁ R₂ Z z₁ z₂ 𝒯)

include H in
/-- **The first arrow can be cancelled**, if it gives values. -/
theorem MainEquivalence.ComparesValues.commutes_of_comp (hc : IsColouring P₁ P₁' c₁)
    {S T T' : PlainOperator.{u + 1}} {f : S ⟶ T} {f' : T ⟶ T'} (hT' : 𝒯 T') {x₁ y₁ w₁ : 𝒴₁}
    {x₂ y₂ w₂ : 𝒴₂} {φ₁ : x₁ ⟶ y₁} (hφ₁ : P₁'.IsStronglyCocartesian f φ₁) {ψ₁ : y₁ ⟶ w₁}
    (hψ₁ : P₁'.IsHomLift f' ψ₁) {φ₂ : x₂ ⟶ y₂} (hφ₂ : P₂'.IsHomLift f φ₂) {ψ₂ : y₂ ⟶ w₂}
    (hψ₂ : P₂'.IsHomLift f' ψ₂) {c : Comparison R₁ R₂ Z x₁ x₂}
    {d : Comparison R₁ R₂ Z y₁ y₂} {e : Comparison R₁ R₂ Z w₁ w₂} (h : c.Commutes d φ₁ φ₂)
    (h' : c.Commutes e (φ₁ ≫ ψ₁) (φ₂ ≫ ψ₂)) : d.Commutes e ψ₁ ψ₂ := by
  obtain ⟨y, r, hr⟩ := hc.exists_lift f' (IsHomLift.codomain_eq P₁' f φ₁)
  obtain ⟨g, ⟨hg, rfl⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property (p := P₁') (f := f')
    (φ := r) (𝟙 T') f' (Category.comp_id _).symm ψ₁
  have hw : P₁'.obj y = P₁'.obj w₁ :=
    (IsHomLift.codomain_eq P₁' f' r).trans (IsHomLift.codomain_eq P₁' (𝟙 T') g).symm
  have hg' : P₁'.map g = eqToHom hw := by
    rw [IsHomLift.fac' P₁' (𝟙 T') g]
    simp
  refine h.of_comp h' (congrArg t.obj hw) ((congrArg t.map hg').trans (eqToHom_map t hw))
    (H.existsUnique_value hT' hr hψ₂ d).exists fun s s' hs hs' => ?_
  have : P₁'.IsStronglyCocartesian (f ≫ f') (φ₁ ≫ r) := inferInstance
  have h₂ : P₂'.IsHomLift (f ≫ f') (φ₂ ≫ ψ₂) := inferInstance
  exact (H.existsUnique_value hT' this h₂ c).unique hs hs'

namespace ColourValues

variable {𝒜 : Type*} [Category* 𝒜] {X Y : 𝒜 ⥤ PlainOperator.{u + 1}} {α : X ⟶ Y} {F₁ : 𝒜 ⥤ 𝒳₁}
  {M₁ N₁ : 𝒜 ⥤ 𝒴₁} {F₂ : 𝒜 ⥤ 𝒳₂} {M₂ N₂ : 𝒜 ⥤ 𝒴₂} (v₁ : ColourValues P₁ P₁' c₁ α F₁ M₁ N₁)
  (v₂ : ColourValues P₂ P₂' c₂ α F₂ M₂ N₂)

/-- **The comparison `δ` of values** at an index is given by those of the colour and of the
module. -/
def Compares (a : 𝒜)
    (κ : Comparison R₁ R₂ Z (z₁.alone.obj (v₁.colourAt a)) (z₂.alone.obj (v₂.colourAt a)))
    (d : Comparison R₁ R₂ Z (M₁.obj a) (M₂.obj a))
    (δ : Comparison R₁ R₂ Z (N₁.obj a) (N₂.obj a)) : Prop :=
  ∃ b : Comparison R₁ R₂ Z (v₁.pair.obj a) (v₂.pair.obj a),
    b.Commutes κ ((v₁.beside a).toColour z₁) ((v₂.beside a).toColour z₂) ∧
      b.Commutes d (v₁.toModule.app a) (v₂.toModule.app a) ∧
        b.Commutes δ (v₁.act.app a) (v₂.act.app a)

variable {v₁ v₂} {a : 𝒜}
  {κ : Comparison R₁ R₂ Z (z₁.alone.obj (v₁.colourAt a)) (z₂.alone.obj (v₂.colourAt a))}
  {d : Comparison R₁ R₂ Z (M₁.obj a) (M₂.obj a)}

include H in
/-- **Comparisons of a colour and a module give one comparison of values.** -/
theorem existsUnique_compares (hY : 𝒯 (Y.obj a)) : ∃! δ, v₁.Compares v₂ a κ d δ := by
  obtain ⟨b, hb, hu⟩ := H.existsUnique_pair rfl (v₁.beside a) (v₂.beside a) κ d
  obtain ⟨δ, hδ, hu'⟩ := H.existsUnique_value hY (v₁.isStronglyCocartesian_act a)
    (v₂.isStronglyCocartesian_act a).toIsHomLift b
  refine ⟨δ, ⟨b, hb.1, hb.2, hδ⟩, fun δ' ⟨b', h₁, h₂, h₃⟩ => ?_⟩
  obtain rfl := hu b' ⟨h₁, h₂⟩
  exact hu' _ h₃

include H in
/-- **Comparisons of values commute with arrows** if those of colours and modules do. -/
theorem Compares.commutes {a' : 𝒜} (hY : 𝒯 (Y.obj a')) (hc₁ : IsColouring P₁ P₁' c₁)
    (hc₂ : IsColouring P₂ P₂' c₂) {δ : Comparison R₁ R₂ Z (N₁.obj a) (N₂.obj a)}
    (hδ : v₁.Compares v₂ a κ d δ)
    {κ' : Comparison R₁ R₂ Z (z₁.alone.obj (v₁.colourAt a')) (z₂.alone.obj (v₂.colourAt a'))}
    {d' : Comparison R₁ R₂ Z (M₁.obj a') (M₂.obj a')}
    {δ' : Comparison R₁ R₂ Z (N₁.obj a') (N₂.obj a')} (hδ' : v₁.Compares v₂ a' κ' d' δ')
    (f : a ⟶ a') (hκ : κ.Commutes κ' (z₁.alone.map (v₁.colourMap hc₁ f))
      (z₂.alone.map (v₂.colourMap hc₂ f))) (hd : d.Commutes d' (M₁.map f) (M₂.map f)) :
    δ.Commutes δ' (N₁.map f) (N₂.map f) := by
  obtain ⟨b, h₁, h₂, h₃⟩ := hδ
  obtain ⟨b', h₁', h₂', h₃'⟩ := hδ'
  have hb : b.Commutes b' (v₁.pair.map f) (v₂.pair.map f) := by
    refine H.commutes rfl (v₁.beside a') (v₂.beside a') h₁' h₂' ?_ ?_
    · rw [(v₁.beside a).comp_toColour (v₁.beside a') z₁ (v₁.colourMap hc₁ f)
          (v₁.isHomLift_pair f) (v₁.colour.hom.naturality f),
        (v₂.beside a).comp_toColour (v₂.beside a') z₂ (v₂.colourMap hc₂ f)
          (v₂.isHomLift_pair f) (v₂.colour.hom.naturality f)]
      exact h₁.comp hκ
    · have e₁ : v₁.pair.map f ≫ (v₁.beside a').toModule = v₁.toModule.app a ≫ M₁.map f :=
        v₁.toModule.naturality f
      have e₂ : v₂.pair.map f ≫ (v₂.beside a').toModule = v₂.toModule.app a ≫ M₂.map f :=
        v₂.toModule.naturality f
      rw [e₁, e₂]
      exact h₂.comp hd
  refine H.commutes_of_comp hc₁ hY (v₁.isStronglyCocartesian_act a) (v₁.isHomLift_value f)
    (v₂.isStronglyCocartesian_act a).toIsHomLift (v₂.isHomLift_value f) h₃ ?_
  rw [← v₁.act.naturality, ← v₂.act.naturality]
  exact hb.comp h₃'

section InTurn

variable {X₀ X₁ X₂ X₃ Y₁ Y₂ : 𝒜 ⥤ PlainOperator.{u + 1}} {β₁ : X₁ ⟶ Y₁} {β₂ : X₂ ⟶ Y₂}
  {β₃ : X₃ ⟶ Y₂} {α₁ : X₀ ⟶ X₁} {α₂ : X₀ ⟶ X₂} {α₃ : X₀ ⟶ X₃}
  -- the first group
  {U₀ U₁ U₂ U₃ : 𝒜 ⥤ 𝒳₁} {M L N N' : 𝒜 ⥤ 𝒴₁} {u₁ : ColourValues P₁ P₁' c₁ β₁ U₁ M L}
  {u₂ : ColourValues P₁ P₁' c₁ β₂ U₂ L N} {u₃ : ColourValues P₁ P₁' c₁ β₃ U₃ M N'} {k₁ : U₀ ⟶ U₁}
  {k₂ : U₀ ⟶ U₂} {k₃ : U₀ ⟶ U₃} {i : N ≅ N'}
  -- the second group
  {V₀ V₁ V₂ V₃ : 𝒜 ⥤ 𝒳₂} {S T W W' : 𝒜 ⥤ 𝒴₂} {v₁ : ColourValues P₂ P₂' c₂ β₁ V₁ S T}
  {v₂ : ColourValues P₂ P₂' c₂ β₂ V₂ T W} {v₃ : ColourValues P₂ P₂' c₂ β₃ V₃ S W'} {l₁ : V₀ ⟶ V₁}
  {l₂ : V₀ ⟶ V₂} {l₃ : V₀ ⟶ V₃} {j : W ≅ W'}
  -- comparisons
  {a : 𝒜} {κ₁ : Comparison R₁ R₂ Z (z₁.alone.obj (u₁.colourAt a)) (z₂.alone.obj (v₁.colourAt a))}
  {κ₂ : Comparison R₁ R₂ Z (z₁.alone.obj (u₂.colourAt a)) (z₂.alone.obj (v₂.colourAt a))}
  {κ₃ : Comparison R₁ R₂ Z (z₁.alone.obj (u₃.colourAt a)) (z₂.alone.obj (v₃.colourAt a))}
  {d : Comparison R₁ R₂ Z (M.obj a) (S.obj a)} {δ : Comparison R₁ R₂ Z (L.obj a) (T.obj a)}
  {ε : Comparison R₁ R₂ Z (N.obj a) (W.obj a)} {ε' : Comparison R₁ R₂ Z (N'.obj a) (W'.obj a)}

include H in
/-- **Comparisons of values are compatible with colours that act in turn.** -/
theorem ActInTurn.commutes (hY : 𝒯 (Y₂.obj a)) (hc : IsColouring P₁ P₁' c₁)
    (hi : u₁.ActInTurn u₂ u₃ α₁ α₂ α₃ k₁ k₂ k₃ i)
    (hi' : P₁'.IsHomLift (𝟙 (Y₂.obj a)) (i.hom.app a))
    (hj : v₁.ActInTurn v₂ v₃ α₁ α₂ α₃ l₁ l₂ l₃ j)
    (hj' : P₂'.IsHomLift (𝟙 (Y₂.obj a)) (j.hom.app a)) (hδ : u₁.Compares v₁ a κ₁ d δ)
    (hε : u₂.Compares v₂ a κ₂ δ ε) (hε' : u₃.Compares v₃ a κ₃ d ε') {h₀ h₀'}
    {κ : Comparison R₁ R₂ Z (z₁.alone.obj ⟨X₀.obj a, U₀.obj a, h₀⟩)
      (z₂.alone.obj ⟨X₀.obj a, V₀.obj a, h₀'⟩)} {h₁ h₁' h₂ h₂' h₃ h₃'}
    (hκ₁ : κ.Commutes κ₁ (z₁.alone.map ⟨α₁.app a, k₁.app a, h₁⟩)
      (z₂.alone.map ⟨α₁.app a, l₁.app a, h₁'⟩))
    (hκ₂ : κ.Commutes κ₂ (z₁.alone.map ⟨α₂.app a, k₂.app a, h₂⟩)
      (z₂.alone.map ⟨α₂.app a, l₂.app a, h₂'⟩))
    (hκ₃ : κ.Commutes κ₃ (z₁.alone.map ⟨α₃.app a, k₃.app a, h₃⟩)
      (z₂.alone.map ⟨α₃.app a, l₃.app a, h₃'⟩)) :
    ε.Commutes ε' (i.hom.app a) (j.hom.app a) := by
  obtain ⟨A, t, γ, g₁, g₂, g₃, ht, hγ, hg₁, hg₂, hg₃, e₁, e₂, e₃, m₁, m₂, m₃, e⟩ := hi
  obtain ⟨A', t', γ', g₁', g₂', g₃', ht', hγ', hg₁', hg₂', hg₃', e₁', e₂', e₃', m₁', m₂', m₃',
    e'⟩ := hj
  let w : ColourBeside P₁ P₁' c₁ ⟨X₀.obj a, U₀.obj a, h₀⟩ (M.obj a) (A.obj a) :=
    ⟨γ.app a, t.app a, hγ a, ht a⟩
  let w' : ColourBeside P₂ P₂' c₂ ⟨X₀.obj a, V₀.obj a, h₀'⟩ (S.obj a) (A'.obj a) :=
    ⟨γ'.app a, t'.app a, hγ' a, ht' a⟩
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := H.existsUnique_pair rfl w w' κ d
  obtain ⟨b₁, p₁, q₁, r₁⟩ := hδ
  obtain ⟨b₂, p₂, q₂, r₂⟩ := hε
  obtain ⟨b₃, p₃, q₃, r₃⟩ := hε'
  have s₁ : b.Commutes b₁ (g₁.app a) (g₁'.app a) := by
    refine H.commutes rfl (u₁.beside a) (v₁.beside a) p₁ q₁ ?_ ?_
    · rw [w.comp_toColour (u₁.beside a) z₁ ⟨α₁.app a, k₁.app a, h₁⟩ (hg₁ a).toIsHomLift
          (NatTrans.congr_app e₁ a), w'.comp_toColour (v₁.beside a) z₂ ⟨α₁.app a, l₁.app a, h₁'⟩
          (hg₁' a).toIsHomLift (NatTrans.congr_app e₁' a)]
      exact hb.comp hκ₁
    · have e₀ : g₁.app a ≫ (u₁.beside a).toModule = w.toModule := NatTrans.congr_app m₁ a
      have e₀' : g₁'.app a ≫ (v₁.beside a).toModule = w'.toModule := NatTrans.congr_app m₁' a
      rwa [e₀, e₀']
  have s₂ : b.Commutes b₂ (g₂.app a) (g₂'.app a) := by
    refine H.commutes rfl (u₂.beside a) (v₂.beside a) p₂ q₂ ?_ ?_
    · rw [w.comp_toColour (u₂.beside a) z₁ ⟨α₂.app a, k₂.app a, h₂⟩ (hg₂ a).toIsHomLift
          (NatTrans.congr_app e₂ a), w'.comp_toColour (v₂.beside a) z₂ ⟨α₂.app a, l₂.app a, h₂'⟩
          (hg₂' a).toIsHomLift (NatTrans.congr_app e₂' a)]
      exact hb.comp hκ₂
    · have e₀ : g₂.app a ≫ (u₂.beside a).toModule = g₁.app a ≫ u₁.act.app a :=
        NatTrans.congr_app m₂ a
      have e₀' : g₂'.app a ≫ (v₂.beside a).toModule = g₁'.app a ≫ v₁.act.app a :=
        NatTrans.congr_app m₂' a
      rw [e₀, e₀']
      exact s₁.comp r₁
  have s₃ : b.Commutes b₃ (g₃.app a) (g₃'.app a) := by
    refine H.commutes rfl (u₃.beside a) (v₃.beside a) p₃ q₃ ?_ ?_
    · rw [w.comp_toColour (u₃.beside a) z₁ ⟨α₃.app a, k₃.app a, h₃⟩ (hg₃ a).toIsHomLift
          (NatTrans.congr_app e₃ a), w'.comp_toColour (v₃.beside a) z₂ ⟨α₃.app a, l₃.app a, h₃'⟩
          (hg₃' a).toIsHomLift (NatTrans.congr_app e₃' a)]
      exact hb.comp hκ₃
    · have e₀ : g₃.app a ≫ (u₃.beside a).toModule = w.toModule := NatTrans.congr_app m₃ a
      have e₀' : g₃'.app a ≫ (v₃.beside a).toModule = w'.toModule := NatTrans.congr_app m₃' a
      rwa [e₀, e₀']
  have := hg₂ a
  have := u₂.isStronglyCocartesian_act a
  have := (hg₂' a).toIsHomLift
  have := (v₂.isStronglyCocartesian_act a).toIsHomLift
  have hφ : P₁'.IsStronglyCocartesian (α₂.app a ≫ β₂.app a) (g₂.app a ≫ u₂.act.app a) :=
    inferInstance
  have hφ' : P₂'.IsHomLift (α₂.app a ≫ β₂.app a) (g₂'.app a ≫ v₂.act.app a) := inferInstance
  refine H.commutes_of_comp hc hY hφ hi' hφ' hj' (s₂.comp r₂) ?_
  have e₄ : (g₂.app a ≫ u₂.act.app a) ≫ i.hom.app a = g₃.app a ≫ u₃.act.app a :=
    (Category.assoc _ _ _).trans (NatTrans.congr_app e a)
  have e₄' : (g₂'.app a ≫ v₂.act.app a) ≫ j.hom.app a = g₃'.app a ≫ v₃.act.app a :=
    (Category.assoc _ _ _).trans (NatTrans.congr_app e' a)
  rw [e₄, e₄']
  exact s₃.comp r₃

end InTurn

end ColourValues

end SatakeTheory

end
