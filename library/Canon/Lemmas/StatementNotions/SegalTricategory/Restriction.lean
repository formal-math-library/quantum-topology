/-
Restriction of comparisons of composites along pseudofunctors.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.Strings

/-!
# Restriction of comparisons of composites

The composite of two arrows of a Segal diagram of bicategories is given by a pseudofunctor `comp`.
A comparison of such composites on a bicategory `A` restricts along a pseudofunctor `B ⥤ᵖ A`. The
source of the restriction is a composite again, but only up to a propositional equality of
pseudofunctors; this file gives the restrictions as comparisons of composites.

* `StatementNotions.SegalTricategory.tensorOf`, `identityOf`: composites and identities, as
  pseudofunctors.
* `StatementNotions.SegalTricategory.pullComposite`, `pullIdentity`: the restrictions.
-/

universe w v u uO w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

noncomputable section

open CategoryTheory Opposite CobordismLurie AlgebraicTricategory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

open Trifunctor

section Whiskering

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {E : Type u₄} [Bicategory.{w₄, v₄} E]

/-- Transformations between equal pseudofunctors are equal if their components and their
naturality squares are. -/
theorem strongTrans_heq {P P' Q Q' : A ⥤ᵖ B} (hP : P = P') (hQ : Q = Q') {σ : P ⟶ Q}
    {σ' : P' ⟶ Q'} (h₁ : ∀ a, σ.app a ≍ σ'.app a)
    (h₂ : ∀ {a b} (f : a ⟶ b), σ.naturality f ≍ σ'.naturality f) : σ ≍ σ' := by
  subst hP hQ
  obtain ⟨app, nat, _, _, _⟩ := σ
  obtain ⟨app', nat', _, _, _⟩ := σ'
  obtain rfl : app = app' := funext fun a => eq_of_heq (h₁ a)
  obtain rfl : @nat = @nat' := by
    funext a b f
    exact eq_of_heq (h₂ f)
  rfl

/-- Restriction respects equality of transformations between equal pseudofunctors. -/
theorem preWhisker_heq {F F' G G' : B ⥤ᵖ C} (hF : F = F') (hG : G = G') {σ : F ⟶ G}
    {σ' : F' ⟶ G'} (h : σ ≍ σ') (R : A ⥤ᵖ B) : σ.preWhisker R ≍ σ'.preWhisker R := by
  subst hF hG
  rw [eq_of_heq h]

/-- Composition of pseudofunctors is strictly associative. -/
theorem comp_assoc (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ E) :
    F.comp (G.comp H) = (F.comp G).comp H := by
  apply Bicat.pseudofunctor_ext <;> first
  | rfl
  | (apply heq_of_eq; ext; exact ((H.map₂_comp _ _ =≫ _).trans (Category.assoc _ _ _)).symm)

/-- Two successive restrictions are the restriction along the composite. -/
theorem preWhisker_preWhisker {F G : C ⥤ᵖ E} (σ : F ⟶ G) (S : A ⥤ᵖ B) (R : B ⥤ᵖ C) :
    (σ.preWhisker R).preWhisker S ≍ σ.preWhisker (S.comp R) :=
  strongTrans_heq (comp_assoc _ _ _) (comp_assoc _ _ _) (fun _ => .rfl) fun _ => .rfl

end Whiskering

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}
  (comp : ∀ a b c : O, Arrow D a b × Arrow D b c ⥤ᵖ Arrow D a c)
  (id : ∀ a : O, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Arrow D a a)

/-- The composite of two arrows, as a pseudofunctor. -/
abbrev tensorOf {A : Type u₁} [Bicategory.{w₁, v₁} A] {a b c : O} (F : A ⥤ᵖ Arrow D a b)
    (G : A ⥤ᵖ Arrow D b c) : A ⥤ᵖ Arrow D a c :=
  (diag A).toPseudofunctor.comp ((F.prod G).comp (comp a b c))

/-- The constant pseudofunctor at an identity. -/
abbrev identityOf (A : Type u₁) [Bicategory.{w₁, v₁} A] (a : O) : A ⥤ᵖ Arrow D a a :=
  ((Bicategory.Prod.sectL A pt).toPseudofunctor.comp (Bicategory.Prod.snd A _).toPseudofunctor).comp
    (id a)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B] (R : B ⥤ᵖ A)
  {a b c : O}

section Equality

variable (F : A ⥤ᵖ Arrow D a b) (G : A ⥤ᵖ Arrow D b c)

private theorem map₂_comp_aux (T : B ⥤ᵖ A) {X Y : B} {f g k : X ⟶ Y} {z : T.obj X ⟶ T.obj Y}
    (η : f ⟶ g) (θ : g ⟶ k) (ζ : T.map k ⟶ z) {ε : T.map g ⟶ T.map g} {ε' : T.map f ⟶ T.map f}
    (hε : ε = 𝟙 _) (hε' : ε' = 𝟙 _) :
    T.map₂ η ≫ ε ≫ T.map₂ θ ≫ ζ = ε' ≫ T.map₂ (η ≫ θ) ≫ ζ := by
  rw [hε, hε', PrelaxFunctor.map₂_comp, Category.id_comp, Category.id_comp, Category.assoc]

/-- The unit constraint of a restricted composite. -/
theorem tensorOf_mapId (X : B) : ((R.comp (tensorOf comp F G)).mapId X).hom =
    ((tensorOf comp (R.comp F) (R.comp G)).mapId X).hom :=
  map₂_comp_aux _ _ _ _ (((F.prod G).comp (comp a b c)).map₂_id _)
    ((((R.comp F).prod (R.comp G)).comp (comp a b c)).map₂_id _)

/-- The composition constraint of a restricted composite. -/
theorem tensorOf_mapComp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((R.comp (tensorOf comp F G)).mapComp f g).hom =
      ((tensorOf comp (R.comp F) (R.comp G)).mapComp f g).hom :=
  map₂_comp_aux _ _ _ _ (((F.prod G).comp (comp a b c)).map₂_id _)
    ((((R.comp F).prod (R.comp G)).comp (comp a b c)).map₂_id _)

/-- The restriction of a composite is the composite of the restrictions. -/
theorem comp_tensorOf : R.comp (tensorOf comp F G) = tensorOf comp (R.comp F) (R.comp G) :=
  Bicat.pseudofunctor_ext rfl .rfl .rfl
    (heq_of_eq (funext fun X => Iso.ext (tensorOf_mapId comp R F G X)))
    (heq_of_eq (by ext X Y Z f g; exact tensorOf_mapComp comp R F G f g))

private theorem map₂_id_comp_aux {X Y : LocallyDiscrete (Discrete PUnit.{1})} {f : X ⟶ Y}
    {z : (id a).obj X ⟶ (id a).obj Y} (η : f ⟶ f) (ζ : (id a).map f ⟶ z) :
    (id a).map₂ η ≫ ζ = ζ := by
  rw [Subsingleton.elim η (𝟙 f), PrelaxFunctor.map₂_id, Category.id_comp]

/-- The unit constraint of a restricted identity. -/
theorem identityOf_mapId (X : B) : ((R.comp (identityOf id A a)).mapId X).hom =
    ((identityOf id B a).mapId X).hom :=
  map₂_id_comp_aux id _ _

/-- The composition constraint of a restricted identity. -/
theorem identityOf_mapComp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((R.comp (identityOf id A a)).mapComp f g).hom = ((identityOf id B a).mapComp f g).hom :=
  map₂_id_comp_aux id _ _

/-- The restriction of an identity is an identity. -/
theorem comp_identityOf : R.comp (identityOf id A a) = identityOf id B a :=
  Bicat.pseudofunctor_ext rfl .rfl .rfl
    (heq_of_eq (funext fun X => Iso.ext (identityOf_mapId id R X)))
    (heq_of_eq (by ext X Y Z f g; exact identityOf_mapComp id R f g))

end Equality

variable {comp id} {F : A ⥤ᵖ Arrow D a b} {G : A ⥤ᵖ Arrow D b c} {H : A ⥤ᵖ Arrow D a c}
  {K : A ⥤ᵖ Arrow D a a}

/-- The restriction of a comparison of composites along a pseudofunctor. -/
def pullComposite (χ : tensorOf comp F G ⟶ H) :
    tensorOf comp (R.comp F) (R.comp G) ⟶ R.comp H where
  app X := χ.app (R.obj X)
  naturality f := χ.naturality (R.map f)
  naturality_naturality η := χ.naturality_naturality (R.map₂ η)
  naturality_id X := ((χ.preWhisker R).naturality_id X).trans
    (congrArg (fun t => t ▷ _ ≫ _) (tensorOf_mapId comp R F G X))
  naturality_comp f g := ((χ.preWhisker R).naturality_comp f g).trans
    (congrArg (fun t => t ▷ _ ≫ _) (tensorOf_mapComp comp R F G f g))

/-- The restriction of a comparison of identities along a pseudofunctor. -/
def pullIdentity (ι : identityOf id A a ⟶ K) : identityOf id B a ⟶ R.comp K where
  app X := ι.app (R.obj X)
  naturality f := ι.naturality (R.map f)
  naturality_naturality η := ι.naturality_naturality (R.map₂ η)
  naturality_id X := ((ι.preWhisker R).naturality_id X).trans
    (congrArg (fun t => t ▷ _ ≫ _) (identityOf_mapId id R X))
  naturality_comp f g := ((ι.preWhisker R).naturality_comp f g).trans
    (congrArg (fun t => t ▷ _ ≫ _) (identityOf_mapComp id R f g))

/-- The restriction of a comparison of composites is its restriction as a transformation. -/
theorem preWhisker_heq_pullComposite (χ : tensorOf comp F G ⟶ H) :
    χ.preWhisker R ≍ pullComposite R χ :=
  strongTrans_heq (comp_tensorOf ..) rfl (fun _ => .rfl) fun _ => .rfl

/-- The restriction of a comparison of identities is its restriction as a transformation. -/
theorem preWhisker_heq_pullIdentity (ι : identityOf id A a ⟶ K) :
    ι.preWhisker R ≍ pullIdentity R ι :=
  strongTrans_heq (comp_identityOf ..) rfl (fun _ => .rfl) fun _ => .rfl

end StatementNotions.SegalTricategory
