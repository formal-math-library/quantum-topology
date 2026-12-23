import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons

/-!
# The sheaves of colours do not depend on the labels of the module

Colours of a family are read, without a module, beside any number of labels.  If one colour is read
for all objects of a functor to the colours, this gives a functor to the sheaves.  It does not
depend on the labels, up to isomorphism.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ColourReadings.readColours`: the sheaves of a functor to the colours.
* `SatakeTheory.MainEquivalence.ColourReadings.IsRead.exists_readColours_iso`: they do not depend on
  the labels.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.HeckeSteps (IsKeptColour)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 𝒜 : Type*} [Category* 𝒳] [Category* 𝒜] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}

/-- Colours beside labels of the module, with one position of the tuple. -/
def singleColours (c : 𝒜 ⥤ 𝒳) {X : PlainOperator.{u + 1}}
    (hc : ∀ {A B : 𝒜} (f : A ⟶ B), P.IsHomLift (𝟙 X.points) (c.map f))
    {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {i : Fin X.operator.positions}
    (v : ρ ⟶ Operation.identity X.operator i) : 𝒜 ⥤ BaseChange (RootTuple.operator ρ)
      (BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke) :=
  let G : 𝒜 ⥤ BaseChange PlainOperator.colours P :=
    BaseChange.lift PlainOperator.colours P ((Functor.const 𝒜).obj X) c
      fun f => (PlainOperator.colours.map_id X).symm ▸ hc f
  have h : (RootTuple.operator ρ).map (𝟙 (RootTuple.single v)) = PlainOperator.toHecke.map (𝟙 X) :=
    (CategoryTheory.Functor.map_id _ _).trans (CategoryTheory.Functor.map_id _ _).symm
  BaseChange.lift (RootTuple.operator ρ) _ ((Functor.const 𝒜).obj (RootTuple.single v)) G fun f =>
    (congrArg (fun t => (BaseChange.toBase PlainOperator.colours P ⋙
      PlainOperator.toHecke).IsHomLift t (G.map f)) h).mpr (IsHomLift.map _ (G.map f))

/-- **The sheaves of a family of colours** where one of them is read. -/
def ColourReadings.readColours (R : ColourReadings hlift hfac P) (c : 𝒜 ⥤ 𝒳)
    {X₀ : PlainOperator.{u + 1}}
    (hc : ∀ {A B : 𝒜} (f : A ⟶ B), P.IsHomLift (𝟙 X₀.points) (c.map f))
    {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {i : Fin X₀.operator.positions}
    (v : ρ ⟶ Operation.identity X₀.operator i) :
    𝒜 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory :=
  singleColours c hc v ⋙ R.read ρ

/-- The labels of the module are changed beside all colours. -/
def singleColoursMap {c : 𝒜 ⥤ 𝒳} {X Y : PlainOperator.{u + 1}}
    (hc : ∀ {A B : 𝒜} (f : A ⟶ B), P.IsHomLift (𝟙 X.points) (c.map f))
    (hc' : ∀ {A B : 𝒜} (f : A ⟶ B), P.IsHomLift (𝟙 Y.points) (c.map f)) (g : X ⟶ Y)
    (hg : ∀ A, P.IsHomLift (PlainOperator.colours.map g) (𝟙 (c.obj A)))
    {ρ σ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (u : ρ ⟶ σ)
    {i : Fin X.operator.positions} {j : Fin Y.operator.positions}
    {v : ρ ⟶ Operation.identity X.operator i} {w : σ ⟶ Operation.identity Y.operator j}
    (f : RootTuple.single v ⟶ (RootTuple.along u).obj (RootTuple.single w))
    (hf : (RootTuple.operator ρ).map f = PlainOperator.toHecke.map g) :
    singleColours c hc v ⟶ singleColours c hc' w ⋙ moveBase _ (RootTuple.along u) rfl where
  app A := ⟨f, ⟨g, 𝟙 _, hg A⟩, hf ▸ IsHomLift.map (BaseChange.toBase PlainOperator.colours P ⋙
    PlainOperator.toHecke) (⟨g, 𝟙 _, hg A⟩ : (⟨X, c.obj A, _⟩ : BaseChange _ _) ⟶ ⟨Y, c.obj A, _⟩)⟩
  naturality _ _ _ := BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    (BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- **Readings of colours do not depend on the labels of the module.** -/
theorem ColourReadings.IsRead.exists_readColours_iso {R : ColourReadings hlift hfac P}
    (hR : R.IsRead) {c : 𝒜 ⥤ 𝒳} {X₀ Y₀ : PlainOperator.{u + 1}}
    (hc : ∀ {A B : 𝒜} (f : A ⟶ B), P.IsHomLift (𝟙 X₀.points) (c.map f))
    (hc' : ∀ {A B : 𝒜} (f : A ⟶ B), P.IsHomLift (𝟙 Y₀.points) (c.map f)) (g : X₀ ⟶ Y₀)
    (hg : ∀ A, P.IsHomLift (PlainOperator.colours.map g) (𝟙 (c.obj A)))
    {ρ σ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (hρ : moduleOutputs ρ) (u : ρ ⟶ σ)
    {i : Fin X₀.points.index.card} {j : Fin Y₀.points.index.card} (hj : IsKeptColour g j)
    (v : ρ ⟶ Operation.identity X₀.operator (Fin.castAdd _ i))
    (w : σ ⟶ Operation.identity Y₀.operator (Fin.castAdd _ j))
    (f : RootTuple.single v ⟶ (RootTuple.along u).obj (RootTuple.single w))
    (hf : (RootTuple.operator ρ).map f = PlainOperator.toHecke.map g) :
    ∃ ν : R.readColours c hc v ≅ R.readColours c hc' w ⋙ pullImaged u,
      ∀ A, (imagedIndex hlift hfac ρ).IsHomLift ((RootTuple.part ρ).map f) (ν.hom.app A) := by
  let α := singleColoursMap hc hc' g hg u f hf
  have hα (A : 𝒜) : IsIso ((Functor.whiskerRight α (R.read ρ)).app A) :=
    hR.isIso_read hρ (⟨g, 𝟙 _, hg A⟩ : (⟨X₀, c.obj A, _⟩ : BaseChange _ P) ⟶ ⟨Y₀, c.obj A, _⟩)
      (@Functor.IsStronglyCocartesian.of_isIso _ _ _ _ P _ _ _ _ _ (𝟙 (c.obj A)) (hg A)
        inferInstance) hj v (u ≫ w) f _
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight α (R.read ρ))
  have e : (singleColours c hc' w ⋙ moveBase _ (RootTuple.along u) rfl) ⋙ R.read ρ =
      R.readColours c hc' w ⋙ pullImaged u :=
    congrArg (singleColours c hc' w ⋙ ·) (R.moveBase_read u)
  refine ⟨@asIso _ _ _ _ (Functor.whiskerRight α (R.read ρ)) this ≪≫ eqToIso e, fun A => ?_⟩
  have h := isHomLift_of_comp_eq (R.read_index ρ) (α.app A)
  have h' : (eqToHom e).app A = eqToHom (Functor.congr_obj e A) := eqToHom_app e A
  change (imagedIndex hlift hfac ρ).IsHomLift _ ((R.read ρ).map (α.app A) ≫ (eqToHom e).app A)
  rw [h']
  exact @IsHomLift.eqToHom_comp_lift _ _ _ _ _ _ _ _ _ _ _ h _ (Functor.congr_obj e A)

end SatakeTheory.MainEquivalence
