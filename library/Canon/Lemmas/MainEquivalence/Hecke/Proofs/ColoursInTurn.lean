import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComposedColours

/-!
# Comparisons of colours in turn

Comparisons of colours can be composed, and maps of colours are comparisons.

## Main definitions and results

* `SatakeTheory.PlainOperator.exists_comp_eq`: operations factor through tuples of colours.
* `SatakeTheory.MainEquivalence.ColourComparison.trans`, `ColourComparison.ofHom`
* `SatakeTheory.MainEquivalence.ColourComparison.Commutes.comp`: comparisons commute with composites
  if no colour is forgotten after the first arrow.
-/

universe u w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory

namespace PlainOperator

variable {X Y : PlainOperator.{w}} {D : FactorisationOperad.{w}}

/-- **Operations factor through a tuple of colours** none of which is forgotten later. -/
theorem exists_comp_eq (g : X ⟶ Y) {u : X.points ⟶ D} {v : D ⟶ Y.points}
    (h : u ≫ v = colours.map g) (hv : ∀ b, v.index b ≠ none) :
    ∃ (f : X ⟶ ⟨D, Y.size⟩) (r : (⟨D, Y.size⟩ : PlainOperator.{w}) ⟶ Y),
      colours.map f = u ∧ colours.map r = v ∧ f ≫ r = g := by
  obtain ⟨gp, gs, gact, gind, gcl, gl, gb, gab, gbi, gbt, gbtot⟩ := g
  obtain rfl : u ≫ v = gp := h
  have hu {a} (ha : (gact a).isSome) : u.index a = none := by
    by_contra hb
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hb
    exact hv b ((congrArg (Option.bind · v.index) hb).symm.trans (gind a ha))
  let f : X ⟶ ⟨D, Y.size⟩ :=
    { points := u
      scalars := fun i => Fin.elim0 i
      act := gact
      index_of_act a ha := hu ha
      cluster_of_act := gcl
      label := gl
      before := gb
      acting_of_before := gab
      before_irrefl := gbi
      before_trans := gbt
      before_total := gbtot : Hom X.operator ⟨D, MarkedFin.of 0, Y.size⟩ }
  let r : (⟨D, Y.size⟩ : PlainOperator.{w}) ⟶ Y := ofPoints v id
  refine ⟨f, r, rfl, rfl, ?_⟩
  have hr (a) : compAct f r a = gact a := by
    rcases hb : u.index a with _ | b
    · refine (compAct_of_none f r hb).trans ?_
      change (gact a).map (fun l i => id (l i)) = gact a
      exact congrFun Option.map_id (gact a)
    · refine (compAct_of_index f r hb).trans ?_
      change none = gact a
      exact (Option.not_isSome_iff_eq_none.1 fun ha => by cases hb.symm.trans (hu ha)).symm
  have hs {a} : IsActingHecke (compAct f r) a ↔ IsActingHecke gact a := by
    rw [IsActingHecke, IsActingHecke, hr]
  refine Hom.ext_of rfl (funext fun i => Fin.elim0 i) hr rfl fun a a' => ⟨?_, fun hlt => ?_⟩
  · rintro ⟨h, h', ⟨-, -, hlt⟩ | ⟨-, hn⟩ | ⟨b, -, hb, -⟩⟩
    · exact hlt
    · exact absurd (hs.1 h').1 hn
    · exact absurd (hs.1 h).1 (not_isSome_act f hb)
  · obtain ⟨h, h'⟩ := gab a a' hlt
    exact ⟨hs.2 h, hs.2 h', .inl ⟨h.1, h'.1, hlt⟩⟩

end PlainOperator

namespace MainEquivalence.Comparison

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ 𝒴₃ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] [Category* 𝒴₃] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {P₃ : 𝒴₃ ⥤ O} {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {R₃ : ImagedReadings hlift hfac P₃} {Z : ObjectProperty (Operation π)} {x₁ y₁ v₁ w₁ : 𝒴₁}
  {x₂ y₂ : 𝒴₂} {x₃ y₃ : 𝒴₃}

/-- Comparisons in turn commute with arrows if both do. -/
theorem Commutes.trans {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {c' : Comparison R₂ R₃ Z x₂ x₃} {d' : Comparison R₂ R₃ Z y₂ y₃} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    {a₃ : x₃ ⟶ y₃} (h : c.Commutes d a₁ a₂) (h' : c'.Commutes d' a₂ a₃) :
    (c.trans c').Commutes (d.trans d') a₁ a₃ where
  map_eq := by
    rw [h.map_eq, h'.map_eq]
    simp
  map_comp_app {ρ} hρ Y Y' f h₁ h₃ h₁' h₃' e₁ e₃ := by
    have h₂ : P₂.obj x₂ = (RootTuple.operator ρ).obj Y := c.obj_eq.symm.trans h₁
    have h₂' : P₂.obj y₂ = (RootTuple.operator ρ).obj Y' := d.obj_eq.symm.trans h₁'
    have e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂ := IsHomLift.of_fac P₂ _ a₂ h₂ h₂' (by
      rw [IsHomLift.fac P₁ ((RootTuple.operator ρ).map f) a₁, h.map_eq]
      simp)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (h.map_comp_app hρ f h₁ h₂ h₁' h₂' e₁ e₂)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (h'.map_comp_app hρ f h₂ h₃ h₂' h₃' e₂ e₃)).trans (Category.assoc _ _ _).symm)

/-- Comparisons of arrows commute with arrows that commute with these. -/
theorem commutes_ofHom {a : x₁ ⟶ w₁} {h : P₁.obj x₁ = P₁.obj w₁} {ha : P₁.map a = eqToHom h}
    {b : y₁ ⟶ v₁} {h' : P₁.obj y₁ = P₁.obj v₁} {hb : P₁.map b = eqToHom h'} {r : x₁ ⟶ y₁}
    {s : w₁ ⟶ v₁} (e : r ≫ b = a ≫ s) :
    (ofHom (R₁ := R₁) (Z := Z) a h ha).Commutes (ofHom b h' hb) r s where
  map_eq := by
    have e := congrArg P₁.map e
    rw [P₁.map_comp, P₁.map_comp, ha, hb] at e
    exact ((comp_eqToHom_iff h' _ _).1 e).trans (Category.assoc _ _ _)
  map_comp_app {ρ} hρ Y Y' f h₁ h₂ h₁' h₂' e₁ e₂ := by
    refine ((R₁.read ρ).map_comp _ _).symm.trans (Eq.trans ?_ ((R₁.read ρ).map_comp _ _))
    exact congrArg (R₁.read ρ).map
      (BaseChange.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) e)

end MainEquivalence.Comparison

namespace MainEquivalence

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ 𝒳₃ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] [Category* 𝒳₃]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {P₃ : 𝒳₃ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {R₃ : ColourReadings hlift hfac P₃} {S₁ T₁ U₁ V₁ : 𝒳₁}
  {S₂ T₂ U₂ : 𝒳₂} {S₃ T₃ : 𝒳₃}

namespace ColourComparison

/-- **Comparisons of colours in turn.** -/
def trans (c : ColourComparison R₁ R₂ T₁ T₂) (d : ColourComparison R₂ R₃ T₂ T₃) :
    ColourComparison R₁ R₃ T₁ T₃ where
  obj_eq := c.obj_eq.trans d.obj_eq
  app h₁ h₃ := (c.app h₁ (c.obj_eq.symm.trans h₁)).trans (d.app (c.obj_eq.symm.trans h₁) h₃)
  commutes g h₁ h₃ h₁' h₃' e₁ e₃ :=
    have e₂ := isHomLift_id e₁ c.obj_eq
    (c.commutes g h₁ _ h₁' _ e₁ e₂).trans (d.commutes g _ h₃ _ h₃' e₂ e₃)

/-- Arrows over one map are over the same maps. -/
theorem isHomLift_of_isHomLift {A B A' B' : FactorisationOperad.{u + 1}} {s : A ⟶ B} {g : A' ⟶ B'}
    {a₁ : S₁ ⟶ T₁} {a₂ : S₂ ⟶ T₂} (h₁ : P₁.IsHomLift s a₁) (h₂ : P₂.IsHomLift s a₂)
    (h : P₁.IsHomLift g a₁) : P₂.IsHomLift g a₂ := by
  subst_hom_lift P₁ s a₁
  have hA := IsHomLift.domain_eq P₁ g a₁
  have hB := IsHomLift.codomain_eq P₁ g a₁
  subst hA hB
  obtain rfl : g = P₁.map a₁ := by simpa using IsHomLift.fac P₁ g a₁
  exact h₂

/-- Comparisons in turn commute with arrows if both do. -/
theorem Commutes.trans {c : ColourComparison R₁ R₂ S₁ S₂} {d : ColourComparison R₁ R₂ T₁ T₂}
    {c' : ColourComparison R₂ R₃ S₂ S₃} {d' : ColourComparison R₂ R₃ T₂ T₃} {a₁ : S₁ ⟶ T₁}
    {a₂ : S₂ ⟶ T₂} {a₃ : S₃ ⟶ T₃} (h : c.Commutes d a₁ a₂) (h' : c'.Commutes d' a₂ a₃)
    {A B : FactorisationOperad.{u + 1}} {s : A ⟶ B} (hs₁ : P₁.IsHomLift s a₁)
    (hs₂ : P₂.IsHomLift s a₂) : (c.trans c').Commutes (d.trans d') a₁ a₃ :=
  fun g _ _ _ _ e₁ e₃ =>
    have e₂ := isHomLift_of_isHomLift hs₁ hs₂ e₁
    (h g _ _ _ _ e₁ e₂).trans (h' g _ _ _ _ e₂ e₃)

/-- **Maps of colours** are comparisons. -/
def ofHom (a : S₁ ⟶ T₁) {C : FactorisationOperad.{u + 1}} (ha : P₁.IsHomLift (𝟙 C) a) :
    ColourComparison R₁ R₁ S₁ T₁ where
  obj_eq := obj_eq_of_isHomLift_id ha
  app {X} h₁ h₂ := Comparison.ofHom (besideHom ha h₁ h₂) rfl (PlainOperator.toHecke.map_id X)
  commutes g _ _ _ _ _ _ := Comparison.commutes_ofHom (BaseChange.Hom.ext
    ((Category.comp_id g).trans (Category.id_comp g).symm)
      ((Category.id_comp a).trans (Category.comp_id a).symm))

/-- Comparisons of maps commute with arrows if these commute with the maps. -/
theorem commutes_ofHom {a : S₁ ⟶ T₁} {a' : U₁ ⟶ V₁} {C D : FactorisationOperad.{u + 1}}
    {ha : P₁.IsHomLift (𝟙 C) a} {ha' : P₁.IsHomLift (𝟙 D) a'} {r : S₁ ⟶ U₁} {s : T₁ ⟶ V₁}
    (h : r ≫ a' = a ≫ s) : (ofHom (R₁ := R₁) a ha).Commutes (ofHom a' ha') r s :=
  fun {X Y} g h₁ h₂ h₁' h₂' _ _ => Comparison.commutes_ofHom (a := besideHom ha h₁ h₂)
    (b := besideHom ha' h₁' h₂') (ha := PlainOperator.toHecke.map_id X)
      (hb := PlainOperator.toHecke.map_id Y) (BaseChange.Hom.ext
        ((Category.comp_id g).trans (Category.id_comp g).symm) h)

/-- **Comparisons commute with composites** if no colour is forgotten after the first arrow. -/
theorem Commutes.comp {c : ColourComparison R₁ R₂ S₁ S₂} {d : ColourComparison R₁ R₂ T₁ T₂}
    {e : ColourComparison R₁ R₂ U₁ U₂} {a₁ : S₁ ⟶ T₁} {a₂ : S₂ ⟶ T₂} {b₁ : T₁ ⟶ U₁} {b₂ : T₂ ⟶ U₂}
    (h : c.Commutes d a₁ a₂) (h' : d.Commutes e b₁ b₂) {A B C : FactorisationOperad.{u + 1}}
    {s : A ⟶ B} (hs₁ : P₁.IsHomLift s a₁) (hs₂ : P₂.IsHomLift s a₂) {t : B ⟶ C}
    (ht₁ : P₁.IsHomLift t b₁) (ht₂ : P₂.IsHomLift t b₂) (ht : ∀ i, (t.index i).isSome) :
    c.Commutes e (a₁ ≫ b₁) (a₂ ≫ b₂) := by
  intro X Y g h₁ h₂ h₁' h₂' e₁ e₂
  obtain rfl : A = X.points := (IsHomLift.domain_eq P₁ s a₁).symm.trans h₁
  obtain rfl : C = Y.points := (IsHomLift.codomain_eq P₁ t b₁).symm.trans h₁'
  have hg : s ≫ t = PlainOperator.colours.map g := by
    have q₁ := IsHomLift.fac P₁ (s ≫ t) (a₁ ≫ b₁)
    exact q₁.trans (IsHomLift.fac P₁ (PlainOperator.colours.map g) (a₁ ≫ b₁)).symm
  have k₁ : P₁.obj T₁ = B := IsHomLift.codomain_eq P₁ s a₁
  have k₂ : P₂.obj T₂ = B := IsHomLift.codomain_eq P₂ s a₂
  obtain ⟨f, r, rfl, rfl, rfl⟩ := PlainOperator.exists_comp_eq g hg
    fun i => Option.isSome_iff_ne_none.1 (ht i)
  exact (h f h₁ h₂ k₁ k₂ hs₁ hs₂).comp (h' r k₁ k₂ h₁' h₂' ht₁ ht₂)

end ColourComparison

end MainEquivalence

end SatakeTheory

end
