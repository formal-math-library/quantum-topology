import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.TestMaps
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ValueComposites

/-!
# Values of arrows of sheaves on classes

An arrow between sheaves over tuples of colours, up to homotopy, takes the classes at the inputs of
an operation at a test point to a class at its output.

## Main definitions

* `SatakeTheory.operationAt f b`: an arrow of operators at a position of its target.
* `SatakeTheory.ArrowValue`: the value of an arrow of sheaves at a test point.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral
open SSet (Quasicategory)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}

section Operations

variable {R S U : O}

/-- The operation of an arrow of operators at a position of its target. -/
@[reducible] def operationAt (f : R ⟶ S) (b : Fin (π.obj S).card) : Operation π := ⟨R, S, f, b⟩

/-- The map to an input. -/
def toInputAt {f : R ⟶ S} {a : Fin (π.obj R).card} {b : Fin (π.obj S).card}
    (h : positionMap π f a = some b) : operationAt f b ⟶ operationAt (𝟙 R) a :=
  ⟨𝟙 R, f, (Category.id_comp _).trans (Category.id_comp _), h⟩

/-- The map to the output. -/
def toOutput (f : R ⟶ S) (b : Fin (π.obj S).card) : operationAt f b ⟶ operationAt (𝟙 S) b :=
  ⟨f, 𝟙 S, (congrArg _ (Category.id_comp _)).trans (Category.comp_id _), by rw [positionMap_id]⟩

variable {f : R ⟶ S} {f' : S ⟶ U} {f'' : R ⟶ U} (w : f ≫ f' = f'')

/-- The map from a composite to its first operation. -/
def toFirst {b : Fin (π.obj S).card} {c : Fin (π.obj U).card} (h : positionMap π f' b = some c) :
    operationAt f'' c ⟶ operationAt f b :=
  ⟨𝟙 R, f', (Category.id_comp _).trans w, h⟩

/-- The map from a composite to its second operation. -/
def toSecond (c : Fin (π.obj U).card) : operationAt f'' c ⟶ operationAt f' c :=
  ⟨f, 𝟙 U, (congrArg (f ≫ ·) (Category.comp_id f')).trans w, by rw [positionMap_id]⟩

/-- Inputs of the first operation are inputs of the composite. -/
theorem toFirst_toInputAt {a : Fin (π.obj R).card} {b : Fin (π.obj S).card} {c : Fin (π.obj U).card}
    (ha : positionMap π f a = some b) (hb : positionMap π f' b = some c)
    (h : positionMap π f'' a = some c) : toFirst w hb ≫ toInputAt ha = toInputAt h :=
  Operation.Hom.ext (Category.comp_id _) w

/-- Outputs of the first operation are inputs of the second one. -/
theorem toFirst_toOutput {b : Fin (π.obj S).card} {c : Fin (π.obj U).card}
    (hb : positionMap π f' b = some c) :
    toFirst w hb ≫ toOutput f b = toSecond w c ≫ toInputAt hb :=
  Operation.Hom.ext ((Category.id_comp f).trans (Category.comp_id f).symm)
    ((Category.id_comp f').trans (Category.comp_id f').symm)

/-- The output of the second operation is that of the composite. -/
theorem toSecond_toOutput (c : Fin (π.obj U).card) :
    toSecond w c ≫ toOutput f' c = toOutput f'' c :=
  Operation.Hom.ext w (Category.comp_id _)

end Operations

variable {k : Type u} [CommRing k] {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest o) ⟶ W} (hG : G ≫ ω = smallNerveMap (Comma.snd _ _))

/-- Values of edges of the family only depend on the edge. -/
theorem isValue_congr {σ σ' : ComposableArrows O 1} {s : partPoints ω σ ⟶ moduleFamily k}
    {s' : partPoints ω σ' ⟶ moduleFamily k} {hs hs'}
    (h : (⟨σ, s, hs⟩ : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋1⦌) = ⟨σ', s', hs'⟩)
    {b : Fin (π.obj (σ.obj 1)).card} {b' : Fin (π.obj (σ'.obj 1)).card} (hb : b ≍ b') {z : T}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ (Fin.zero_le 1) b)}
    {g' : o.obj z ⟶ (SubOperation.toOperation σ').obj (intervalPart σ' (Fin.zero_le 1) b')}
    (hg : g ≍ g') {ξ : Fin (π.obj (σ.obj 0)).card → ClassTuple k}
    {ξ' : Fin (π.obj (σ'.obj 0)).card → ClassTuple k} (hξ : ξ ≍ ξ') {η : ClassTuple k} :
    IsValue hG s (Fin.zero_le 1) b g ξ η ↔ IsValue hG s' (Fin.zero_le 1) b' g' ξ' η := by
  cases h
  cases hb
  cases hg
  cases hξ
  rfl

variable (ω β) in
/-- The homotopy category of the family of sheaves on correspondences. -/
@[reducible] def SheafHo : Type (u + 1) :=
  ((SSet.truncation 2).obj (correspondenceFamily ω β (moduleFamilyProj k))).HomotopyCategory

/-- An edge of the family represents an arrow of its homotopy category. -/
def IsRepresentedBy {A B : SheafHo ω β} (φ : A ⟶ B)
    (e : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋1⦌) : Prop :=
  ∃ h : SSet.Edge (X := correspondenceFamily ω β (moduleFamilyProj k)) A.as.as B.as.as,
    h.edge = e ∧ (HomotopyCategory.homMk h.toTruncated : A ⟶ B) = φ

variable {R S U : O} {A B C : SheafHo ω β}

/-- **The value of an arrow of sheaves at a test point**: some edge over the operation represents
the arrow and takes the classes at the inputs to the class at the output. -/
def ArrowValue (f : R ⟶ S) (φ : A ⟶ B) (b : Fin (π.obj S).card) {z : T}
    (g : o.obj z ⟶ operationAt f b) (ξ : Fin (π.obj R).card → ClassTuple k) (η : ClassTuple k) :
    Prop :=
  ∃ (s : partPoints ω (ComposableArrows.mk₁ f) ⟶ moduleFamily k)
    (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) (ComposableArrows.mk₁ f) s),
    IsRepresentedBy φ ⟨ComposableArrows.mk₁ f, s, hs⟩ ∧
      IsValue hG s (i := 0) (j := 1) (Fin.zero_le 1) b g ξ η

/-- An arrow is determined by its chain. -/
theorem exists_cases_mk₁ {C : Type*} [Category* C] {X X' Y Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f') : ∃ (h₀ : X = X') (h₁ : Y = Y'),
      f = eqToHom h₀ ≫ f' ≫ eqToHom h₁.symm := by
  have h' := congrArg ComposableArrows.arrowEquiv h
  exact ((Arrow.mk_eq_mk_iff _ _).1 h')

/-- The chain of the image of an arrow over another one. -/
theorem mk₁_map_of_isHomLift {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D} {a b : C}
    {X Y : D} {f : X ⟶ Y} {φ : a ⟶ b} (h : P.IsHomLift f φ) :
    ComposableArrows.mk₁ (P.map φ) = ComposableArrows.mk₁ f := by
  subst_hom_lift P f φ
  rfl

/-- A triangle of edges over operators comes from a section over both. -/
theorem exists_section_of_comp [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
    {f : R ⟶ S} {f' : S ⟶ U} {f'' : R ⟶ U} {φ : A ⟶ B} {ψ : B ⟶ C} {s₁ hs₁ s₂ hs₂ s₃ hs₃}
    (h₁ : IsRepresentedBy φ ⟨ComposableArrows.mk₁ f, s₁, hs₁⟩)
    (h₂ : IsRepresentedBy ψ ⟨ComposableArrows.mk₁ f', s₂, hs₂⟩)
    (h₃ : IsRepresentedBy (φ ≫ ψ) ⟨ComposableArrows.mk₁ f'', s₃, hs₃⟩) :
    ∃ s hs, (correspondenceFamily ω β (moduleFamilyProj k)).δ 2
        ⟨ComposableArrows.mk₂ f f', s, hs⟩ = ⟨ComposableArrows.mk₁ f, s₁, hs₁⟩ ∧
      (correspondenceFamily ω β (moduleFamilyProj k)).δ 0
        ⟨ComposableArrows.mk₂ f f', s, hs⟩ = ⟨ComposableArrows.mk₁ f', s₂, hs₂⟩ ∧
      (correspondenceFamily ω β (moduleFamilyProj k)).δ 1
        ⟨ComposableArrows.mk₂ f f', s, hs⟩ = ⟨ComposableArrows.mk₁ f'', s₃, hs₃⟩ := by
  obtain ⟨e₁, he₁, rfl⟩ := h₁
  obtain ⟨e₂, he₂, rfl⟩ := h₂
  obtain ⟨e₃, he₃, h⟩ := h₃
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e₁ e₂ e₃).2 h.symm
  have t₂ := t.d₂.trans he₁
  have t₀ := t.d₀.trans he₂
  have t₁ := t.d₁.trans he₃
  generalize t.simplex = τ at t₀ t₁ t₂
  obtain ⟨σ, s, hs⟩ := τ
  obtain ⟨R', S', U', g, g', rfl⟩ := σ.mk₂_surjective
  obtain ⟨rfl, rfl, w⟩ := exists_cases_mk₁ ((nerve.δ₂_mk₂_eq g g').symm.trans (Sigma.mk.inj t₂).1)
  obtain ⟨_, rfl, w'⟩ := exists_cases_mk₁ ((nerve.δ₀_mk₂_eq g g').symm.trans (Sigma.mk.inj t₀).1)
  obtain rfl : g = f := by simpa using w
  obtain rfl : g' = f' := by simpa using w'
  exact ⟨s, hs, t₂, t₀, t₁⟩

section Faces

variable {f : R ⟶ S} {f' : S ⟶ U} {f'' : R ⟶ U}
  {s : partPoints ω (ComposableArrows.mk₂ f f') ⟶ moduleFamily k} {hs}

/-- The values of the first of two operators. -/
theorem isValue_first_iff {s₁ hs₁} (h : (correspondenceFamily ω β (moduleFamilyProj k)).δ 2
      ⟨ComposableArrows.mk₂ f f', s, hs⟩ = ⟨ComposableArrows.mk₁ f, s₁, hs₁⟩)
    {b : Fin (π.obj S).card} {z : T} {g : o.obj z ⟶ operationAt f b}
    {ξ : Fin (π.obj R).card → ClassTuple k} {η : ClassTuple k} :
    IsValue hG s₁ (i := 0) (j := 1) (Fin.zero_le 1) b g ξ η ↔
      IsValue hG s (i := 0) (j := 1) (Fin.zero_le 1) b g ξ η := by
  refine (isValue_congr hG h.symm HEq.rfl HEq.rfl HEq.rfl).trans ?_
  exact isValue_restrict_iff hG s (SimplexCategory.δ (n := 1) 2).toOrderHom (Fin.zero_le 1) b g ξ η

/-- The values of the second of two operators. -/
theorem isValue_second_iff {s₂ hs₂} (h : (correspondenceFamily ω β (moduleFamilyProj k)).δ 0
      ⟨ComposableArrows.mk₂ f f', s, hs⟩ = ⟨ComposableArrows.mk₁ f', s₂, hs₂⟩)
    {c : Fin (π.obj U).card} {z : T} {g : o.obj z ⟶ operationAt f' c}
    {ξ : Fin (π.obj S).card → ClassTuple k} {η : ClassTuple k} :
    IsValue hG s₂ (i := 0) (j := 1) (Fin.zero_le 1) c g ξ η ↔
      IsValue hG s (i := 1) (j := 2) (Fin.le_last 1) c g ξ η := by
  refine (isValue_congr hG h.symm HEq.rfl HEq.rfl HEq.rfl).trans ?_
  exact isValue_restrict_iff hG s (SimplexCategory.δ (n := 1) 0).toOrderHom (i := 0) (j := 1)
    (Fin.zero_le 1) (show Fin (π.obj U).card from c) g ξ η

/-- The values of the composite of two operators. -/
theorem isValue_comp_iff (w : f ≫ f' = f'') {s₃ hs₃}
    (h : (correspondenceFamily ω β (moduleFamilyProj k)).δ 1
      ⟨ComposableArrows.mk₂ f f', s, hs⟩ = ⟨ComposableArrows.mk₁ f'', s₃, hs₃⟩)
    {c : Fin (π.obj U).card} {z : T} {g : o.obj z ⟶ operationAt f'' c}
    {ξ : Fin (π.obj R).card → ClassTuple k} {η : ClassTuple k} :
    IsValue hG s₃ (i := 0) (j := 1) (Fin.zero_le 1) c g ξ η ↔
      IsValue hG s (i := 0) (j := 2) (Fin.zero_le 2) c
        (⟨g.pre, g.post, w ▸ g.fac, g.map_root⟩ : o.obj z ⟶ operationAt (f ≫ f') c) ξ η := by
  subst w
  refine (isValue_congr hG h.symm HEq.rfl HEq.rfl HEq.rfl).trans ?_
  exact isValue_restrict_iff hG s (SimplexCategory.δ (n := 1) 1).toOrderHom (Fin.zero_le 1) c g ξ η

end Faces

variable [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]

/-- An arrow over an operator is represented by an edge over it. -/
theorem exists_isRepresentedBy {f : R ⟶ S} (φ : A ⟶ B)
    [hφ : (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ] :
    ∃ (s : partPoints ω (ComposableArrows.mk₁ f) ⟶ moduleFamily k)
      (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) (ComposableArrows.mk₁ f) s),
      IsRepresentedBy φ ⟨ComposableArrows.mk₁ f, s, hs⟩ := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := correspondenceFamily ω β (moduleFamilyProj k))
    (x := A.as.as) (y := B.as.as) φ
  have h : e.edge.1 = ComposableArrows.mk₁ f :=
    (mk₁_arrowBelow (correspondenceFamily.proj ω β (moduleFamilyProj k)) e).symm.trans
      ((congrArg ComposableArrows.mk₁ (indexFunctor_map _ e).symm).trans (mk₁_map_of_isHomLift hφ))
  obtain ⟨⟨σ, s, hs⟩, he⟩ : ∃ τ, τ = e.edge := ⟨_, rfl⟩
  obtain rfl : σ = ComposableArrows.mk₁ f := (congrArg Sigma.fst he).trans h
  exact ⟨s, hs, e, he.symm, rfl⟩

variable [Algebra ℚ k]

/-- **Composites of arrows have the values of the values**, with the sign of regrouping. -/
theorem ArrowValue.exists_comp {f : R ⟶ S} {f' : S ⟶ U} {f'' : R ⟶ U} (w : f ≫ f' = f'')
    {φ : A ⟶ B} {ψ : B ⟶ C}
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f' ψ]
    {c : Fin (π.obj U).card} {z : T} {g : o.obj z ⟶ operationAt f'' c}
    {ξ : Fin (π.obj R).card → ClassTuple k} {θ : ClassTuple k}
    (h : ArrowValue hG f'' (φ ≫ ψ) c g ξ θ) {e : Fin (π.obj R).card → ℤ}
    (he : ∀ a, positionMap π f'' a = some c → ∀ p, ((ξ a).cls p).1 = e a) :
    ∃ η, (∀ b (hb : positionMap π f' b = some c),
        ArrowValue hG f φ b (g ≫ toFirst w hb) ξ (η b)) ∧
      ArrowValue hG f' ψ c (g ≫ toSecond w c) η (θ.smul (crossing (positionMap π f)
        ({a | positionMap π f'' a = some c} : Finset _) e).negOnePow) := by
  obtain ⟨s₃, hs₃, h₃, hv⟩ := h
  obtain ⟨s₁, hs₁, h₁⟩ := exists_isRepresentedBy (f := f) φ
  obtain ⟨s₂, hs₂, h₂⟩ := exists_isRepresentedBy (f := f') ψ
  obtain ⟨s, hs, t₂, t₀, t₁⟩ := exists_section_of_comp h₁ h₂ h₃
  obtain ⟨η, hη, hη'⟩ := exists_isValue_comp hG (i := 0) (j := 1) (l := 2) (Fin.zero_le 1)
    (Fin.le_last 1) hs ((isValue_comp_iff hG w t₁).1 hv) (e := e) (by subst w; exact he)
  refine ⟨η, fun b hb => ⟨s₁, hs₁, h₁, (isValue_first_iff hG t₂).2 ?_⟩, s₂, hs₂, h₂,
    (isValue_second_iff hG t₀).2 ?_⟩
  · subst w
    exact hη b hb
  · subst w
    exact hη'

end SatakeTheory
