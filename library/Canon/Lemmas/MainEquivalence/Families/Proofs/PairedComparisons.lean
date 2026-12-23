import Canon.Lemmas.MainEquivalence.Families.Proofs.CommutingPositions
import Canon.Lemmas.MainEquivalence.Families.Proofs.KeptInputs
import Canon.Lemmas.MainEquivalence.Families.Proofs.OnePosition

/-!
# Comparisons of pairs

A pair of colours and a module has an arrow to the colours, with the zero module, and an arrow to
the module.  If these are read as such (`ReadsPair`), then comparisons of pairs are those of the
colours and of the modules (`ReadsPair.existsUnique_comparison`), and an arrow of pairs commutes
with comparisons if its colours and its module do (`ReadsPair.commutes`).

## Main definitions and results

* `SatakeTheory.MainEquivalence.ReadsPair`: pairs, as they are read.
* `SatakeTheory.MainEquivalence.ReadsPair.existsUnique_comparison`: comparisons of pairs.
* `SatakeTheory.MainEquivalence.ReadsPair.commutes`: arrows of pairs.
-/

universe u w

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Functors over the base keep and reflect lifts. -/
theorem isHomLift_map_iff {A B C : Type*} [Category* A] [Category* B] [Category* C] {F : A ⥤ B}
    {p : B ⥤ C} {q : A ⥤ C} (h : F ⋙ p = q) {S T : C} {f : S ⟶ T} {x y : A} {φ : x ⟶ y} :
    p.IsHomLift f (F.map φ) ↔ q.IsHomLift f φ := by
  subst h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst_hom_lift p f (F.map φ)
    exact IsHomLift.map (F ⋙ p) φ
  · subst_hom_lift (F ⋙ p) f φ
    exact IsHomLift.map p (F.map φ)

namespace RootTuple

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {ρ σ : Operation π} {X n : O}
  {m : Fin (π.obj X).card} {r : Fin (π.obj n).card}

/-- Tuples with the same positions and the same maps are equal. -/
theorem mk_ofSet_congr {S S' : Set (Fin (π.obj X).card)} (hS : S = S') {p p' : ρ.src ⟶ X}
    (hp : p = p') {q q' : X ⟶ ρ.tgt} (hq : q = q') (a b a' b') :
    (⟨PartTuple.ofSet X S, p, q, a, b⟩ : RootTuple ρ) = ⟨PartTuple.ofSet X S', p', q', a', b'⟩ := by
  subst hS hp hq
  rfl

/-- A map of tuples over a map that sends one position to another one, and no other. -/
def singleMap (t : X ⟶ n) (ht : ∀ i, InfinityCat.positionMap π t i = some r → i = m)
    {u : ρ ⟶ Operation.identity X m} {u' : ρ ⟶ Operation.identity n r} (h : u.pre ≫ t = u'.pre)
    (h' : t ≫ u'.post = u.post) : single u ⟶ single u' where
  map := PartTuple.homMk t fun i hi => Option.bind_eq_none_iff.2 fun _ hj =>
    PartTuple.select_ofSet.2 fun hj' =>
      PartTuple.select_ofSet.1 hi (ht i (hj.trans (congrArg some hj')))
  pre_map := h
  map_post := h'

end RootTuple

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 𝒴₁ 𝒴₂ : Type*} [Category* 𝒴] [Category* 𝒴₁] [Category* 𝒴₂] {P : 𝒴 ⥤ O} {P₁ : 𝒴₁ ⥤ O}
  {P₂ : 𝒴₂ ⥤ O} {R : ImagedReadings hlift hfac P} {R₁ : ImagedReadings hlift hfac P₁}
  {R₂ : ImagedReadings hlift hfac P₂} {Z : ObjectProperty (Operation π)}
  {X n : O} {t : X ⟶ n} {m : Fin (π.obj X).card} {r : Fin (π.obj n).card}

variable (R Z t m r) in
/-- **Pairs, as they are read**: `e` keeps the colours and has a zero module for the module, `a`
keeps the module alone. -/
structure ReadsPair {W A F : 𝒴} (e : W ⟶ A) (a : W ⟶ F) : Prop where
  /-- The colours lie over the same tuple. -/
  isHomLift_left : P.IsHomLift (𝟙 X) e
  /-- The module lies over its own tuple. -/
  isHomLift_right : P.IsHomLift t a
  /-- The colours are read at their positions. -/
  isIso {ρ : Operation π} (hρ : Z ρ) {i : Fin (π.obj X).card} (hi : i ≠ m)
    (u : ρ ⟶ Operation.identity X i) (h h') : IsIso ((R.read ρ).map
      (⟨𝟙 _, e, isHomLift_left⟩ :
        (⟨RootTuple.single u, W, h⟩ : BaseChange _ P) ⟶ ⟨RootTuple.single u, A, h'⟩))
  /-- The zero module is read as zero. -/
  eq_of_map_eq {ρ : Operation π} (hρ : Z ρ) (u : ρ ⟶ Operation.identity X m) {h b}
    {f g : b ⟶ (R.read ρ).obj ⟨RootTuple.single u, A, h⟩} :
    (imagedIndex hlift hfac ρ).map f = (imagedIndex hlift hfac ρ).map g → f = g
  /-- The module is read as a selection of the pair. -/
  isStronglyCocartesian (h h') : (imagedIndex hlift hfac (operationAt t r)).IsStronglyCocartesian
    ((RootTuple.part _).map (RootTuple.operation (operationAt t r)))
      ((R.read _).map (⟨RootTuple.operation (operationAt t r), a, isHomLift_right⟩ :
        (⟨_, W, h⟩ : BaseChange _ P) ⟶ ⟨_, F, h'⟩))

/-- Maps that an arrow over an identity lifts are lifted by identities. -/
theorem isHomLift_id_of {S : O} {f : S ⟶ X} {x y : 𝒴} {e : x ⟶ y} (h : P.IsHomLift f e)
    (h' : P.IsHomLift (𝟙 X) e) : P.IsHomLift f (𝟙 x) := by
  obtain rfl : S = X := (IsHomLift.domain_eq P f e).symm.trans (IsHomLift.domain_eq P (𝟙 X) e)
  obtain rfl : f = 𝟙 S := (IsHomLift.fac P f e).trans (IsHomLift.fac P (𝟙 S) e).symm
  exact IsHomLift.id (IsHomLift.domain_eq P (𝟙 S) e)

/-- Isomorphisms of readings do not depend on the presentation of the tuples. -/
theorem isIso_read_congr {ρ : Operation π} {W F : 𝒴} {a : W ⟶ F} {Y Y' V V' : RootTuple ρ}
    (hY : Y = V) (hY' : Y' = V') {f : Y ⟶ Y'} {g : V ⟶ V'}
    (hf : HEq ((RootTuple.operator ρ).map f) ((RootTuple.operator ρ).map g)) {h h' l l'}
    (e : P.IsHomLift ((RootTuple.operator ρ).map f) a)
    (e' : P.IsHomLift ((RootTuple.operator ρ).map g) a)
    (H : IsIso ((R.read ρ).map (⟨f, a, e⟩ : (⟨Y, W, h⟩ : BaseChange _ P) ⟶ ⟨Y', F, h'⟩))) :
    IsIso ((R.read ρ).map (⟨g, a, e'⟩ : (⟨V, W, l⟩ : BaseChange _ P) ⟶ ⟨V', F, l'⟩)) := by
  subst hY hY'
  obtain rfl : f = g := RootTuple.hom_ext (eq_of_heq hf)
  exact H

variable (R) in
/-- The reading of a map over the identity at a single position. -/
@[reducible] def ImagedReadings.mapSingle {ρ : Operation π} {i : Fin (π.obj X).card}
    (u : ρ ⟶ Operation.identity X i) {x y : 𝒴} {e : x ⟶ y} (he : P.IsHomLift (𝟙 X) e)
    (h : P.obj x = X) (h' : P.obj y = X) :
    (R.read ρ).obj ⟨RootTuple.single u, x, h⟩ ⟶ (R.read ρ).obj ⟨RootTuple.single u, y, h'⟩ :=
  (R.read ρ).map ⟨𝟙 _, e, he⟩

namespace ReadsPair

variable {W A F : 𝒴} {e : W ⟶ A} {a : W ⟶ F}

/-- The module is read at the position that is kept. -/
theorem isIso_right (H : ReadsPair R Z t m r e a)
    (ht : ∀ i, InfinityCat.positionMap π t i = some r ↔ i = m)
    {ρ : Operation π} {u : ρ ⟶ Operation.identity X m} {u' : ρ ⟶ Operation.identity n r}
    (f : RootTuple.single u ⟶ RootTuple.single u') (hf : (RootTuple.operator ρ).map f = t) (h h')
    (l : P.IsHomLift ((RootTuple.operator ρ).map f) a) : IsIso ((R.read ρ).map
      (⟨f, a, l⟩ : (⟨.single u, W, h⟩ : BaseChange _ P) ⟶ ⟨.single u', F, h'⟩)) := by
  have hpost : t ≫ u'.post = u.post := hf ▸ RootTuple.Hom.map_post f
  have hpre : u.pre ≫ t = u'.pre := hf ▸ RootTuple.Hom.pre_map f
  have hS : {i | InfinityCat.positionMap π t i = some r} = {m} := Set.ext ht
  have := H.isStronglyCocartesian h h'
  have hi : IsIso ((RootTuple.part _).map (RootTuple.operation (operationAt t r))) := by
    refine isIso_of_card_eq_one
      ((congrArg (fun S => (PartTuple.ofSet X S : PartTuple π).part.card) hS).trans
        (PartTuple.card_ofSet_singleton m)) (PartTuple.card_ofSet_singleton r) fun j hj => ?_
    exact PartTuple.select_ofSet.1 ((congrArg (Option.bind · _) (PartTuple.position_mem_ofSet
      (s := {i | InfinityCat.positionMap π t i = some r}) j)).symm.trans hj) rfl
  let g : (⟨RootTuple.inputs _, W, h⟩ : BaseChange (RootTuple.operator (operationAt t r)) P) ⟶
    ⟨RootTuple.output _, F, h'⟩ := ⟨RootTuple.operation _, a, H.isHomLift_right⟩
  have hc : (imagedIndex hlift hfac _).IsStronglyCocartesian
    ((RootTuple.part _).map (RootTuple.operation (operationAt t r))) ((R.read _).map g) :=
      H.isStronglyCocartesian h h'
  have hr : IsIso ((R.read (operationAt t r)).map g) :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso (imagedIndex hlift hfac _)
      ((RootTuple.part _).map (RootTuple.operation (operationAt t r))) _
  let w : ρ ⟶ operationAt t r := ⟨u.pre, u'.post, (congrArg (u.pre ≫ ·) (hpost.trans
    (Category.id_comp _).symm)).trans u.fac, u'.map_root⟩
  have key := Functor.congr_hom (R.moveBase_read w) g
  have hp : IsIso ((R.read _ ⋙ pullImaged w).map g) :=
    inferInstanceAs (IsIso ((pullImaged w).map ((R.read _).map g)))
  have hw : IsIso ((moveBase P (RootTuple.along w) rfl ⋙ R.read ρ).map g) := by
    rw [key]
    infer_instance
  exact isIso_read_congr (f := (RootTuple.along w).map (RootTuple.operation (operationAt t r)))
    (RootTuple.mk_ofSet_congr hS (Category.comp_id _) hpost _ _ _ _)
    (RootTuple.mk_ofSet_congr rfl hpre (Category.id_comp _) _ _ _ _) (heq_of_eq hf.symm) _ l hw

/-- **Arrows of pairs commute with comparisons** if their colours and their modules do. -/
theorem commutes [CharZero k] (hR₂ : R₂.KeepsSelections) {V₁ W₁ A₁ F₁ : 𝒴₁} {V₂ W₂ A₂ F₂ : 𝒴₂}
    {e₁ : W₁ ⟶ A₁} {q₁ : W₁ ⟶ F₁} {e₂ : W₂ ⟶ A₂} {q₂ : W₂ ⟶ F₂} (he₁ : P₁.IsHomLift (𝟙 X) e₁)
    (hq₁ : P₁.IsHomLift t q₁) (H : ReadsPair R₂ Z t m r e₂ q₂)
    (ht : ∀ i, InfinityCat.positionMap π t i = some r ↔ i = m) {S : O} {α : S ⟶ X} {γ : S ⟶ n}
    (w : α ≫ t = γ) (hα : Z (operationAt α m)) (hγ : Z (operationAt γ r))
    (hE : (pullImaged (hlift := hlift) (hfac := hfac) (toFirst w ((ht m).2 rfl))).Faithful)
    {a₁ : V₁ ⟶ W₁} {a₂ : V₂ ⟶ W₂} (ha₁ : P₁.IsHomLift α a₁) (ha₂ : P₂.IsHomLift α a₂)
    {c : Comparison R₁ R₂ Z V₁ V₂} {b : Comparison R₁ R₂ Z W₁ W₂} {κ : Comparison R₁ R₂ Z A₁ A₂}
    {d : Comparison R₁ R₂ Z F₁ F₂} (hκ : b.Commutes κ e₁ e₂) (hd : b.Commutes d q₁ q₂)
    (hκ' : c.Commutes κ (a₁ ≫ e₁) (a₂ ≫ e₂)) (hd' : c.Commutes d (a₁ ≫ q₁) (a₂ ≫ q₂)) :
    c.Commutes b a₁ a₂ := by
  have h₁ : P₁.obj W₁ = X := IsHomLift.domain_eq P₁ (𝟙 X) e₁
  have h₂ : P₂.obj W₂ = X := b.obj_eq.symm.trans h₁
  refine Comparison.commutes_of_single hR₂ ha₁ ha₂ h₁ h₂ fun {ρ} hρ {i} u {Y} f k₁ k₂ l₁ l₂ => ?_
  have he₂ := H.isHomLift_left
  have hq₂ := H.isHomLift_right
  have hV₁ : P₁.obj V₁ = S := IsHomLift.domain_eq P₁ α a₁
  have hV₂ : P₂.obj V₂ = S := IsHomLift.domain_eq P₂ α a₂
  have h₂' : P₂.obj A₂ = X := IsHomLift.codomain_eq P₂ (𝟙 X) e₂
  have h₂'' : P₂.obj F₂ = n := IsHomLift.codomain_eq P₂ t q₂
  by_cases hi : i = m
  · subst hi
    let v := toFirst w ((ht i).2 rfl)
    let g : RootTuple.single (v ≫ toOutput α i) ⟶ RootTuple.single (toOutput γ r) :=
      RootTuple.singleMap t (fun j => (ht j).1) ((congrArg (· ≫ t) (Category.id_comp α)).trans w)
        ((Category.comp_id t).trans (Category.id_comp t).symm)
    refine Comparison.map_comp_app_of_operation hρ hα ha₁ ha₂ (h₁ := hV₁) (h₂ := hV₂) ?_ u f
      k₁ k₂ l₁ l₂
    refine Comparison.read_comp_app_of_along hγ hα v hE (RootTuple.operation _) ha₁ ha₂ ?_
    have := H.isIso_right ht g rfl h₂ h₂'' hq₂
    refine (cancel_mono ((R₂.read _).map (⟨g, q₂, hq₂⟩ :
      (⟨.single _, W₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨.single _, F₂, h₂''⟩))).1 ?_
    exact hd.comp_read_eq hd' hγ ((RootTuple.along v).map (RootTuple.operation _)) g ha₁ ha₂ hq₁ hq₂
  · have := H.isIso hρ hi u h₂ h₂'
    refine (cancel_mono ((R₂.read ρ).map (⟨𝟙 _, e₂, he₂⟩ :
      (⟨.single u, W₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨.single u, A₂, h₂'⟩))).1 ?_
    exact hκ.comp_read_eq hκ' hρ f (𝟙 _) l₁ l₂ he₁ he₂

/-- The maps at single positions that are given by the colours and by one map of modules. -/
theorem exists_map {W₁ A₁ : 𝒴₁} {W₂ A₂ F₂ : 𝒴₂} {e₁ : W₁ ⟶ A₁} {e₂ : W₂ ⟶ A₂} {q₂ : W₂ ⟶ F₂}
    (he₁ : P₁.IsHomLift (𝟙 X) e₁) (H : ReadsPair R₂ Z t m r e₂ q₂)
    (κ : Comparison R₁ R₂ Z A₁ A₂) (h₁ : P₁.obj W₁ = X) (h₂ : P₂.obj W₂ = X) (h₁' : P₁.obj A₁ = X)
    (h₂' : P₂.obj A₂ = X)
    {β : (R₁.read _).obj ⟨RootTuple.output (Operation.identity X m), W₁, h₁⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.output (Operation.identity X m), W₂, h₂⟩}
    (hβ : (imagedIndex hlift hfac _).IsHomLift
      (𝟙 ((RootTuple.part _).obj (RootTuple.output (Operation.identity X m)))) β)
    {ρ : Operation π} (hρ : Z ρ) {i : Fin (π.obj X).card} (u : ρ ⟶ Operation.identity X i) :
    ∃ μ : (R₁.read ρ).obj ⟨RootTuple.single u, W₁, h₁⟩ ⟶
        (R₂.read ρ).obj ⟨RootTuple.single u, W₂, h₂⟩,
      (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u))) μ ∧
        μ ≫ R₂.mapSingle u H.isHomLift_left h₂ h₂' =
          R₁.mapSingle u he₁ h₁ h₁' ≫ κ.app hρ (RootTuple.single u) h₁' h₂' ∧
        ∀ hi : i = m, HEq μ ((pullImaged (hi ▸ u : ρ ⟶ Operation.identity X m)).map β) := by
  have l₁ : (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u)))
      (R₁.mapSingle u he₁ h₁ h₁') := isHomLift_of_comp_eq (R₁.read_index ρ) (⟨𝟙 _, e₁, he₁⟩ :
        (⟨RootTuple.single u, W₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨RootTuple.single u, A₁, h₁'⟩)
  have l₂ : (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u)))
      (R₂.mapSingle u H.isHomLift_left h₂ h₂') := isHomLift_of_comp_eq (R₂.read_index ρ)
        (⟨𝟙 _, e₂, H.isHomLift_left⟩ :
          (⟨RootTuple.single u, W₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨RootTuple.single u, A₂, h₂'⟩)
  have l₃ := κ.isHomLift hρ (RootTuple.single u) h₁' h₂'
  by_cases hi : i = m
  · subst hi
    have l : (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u)))
        ((pullImaged u).map β) := (isHomLift_map_iff (pullImaged_index u)).2 hβ
    refine ⟨eqToHom (R₁.read_single h₁ u) ≫ (pullImaged u).map β ≫
      eqToHom (R₂.read_single h₂ u).symm, inferInstance, H.eq_of_map_eq hρ u ?_, fun _ => ?_⟩
    · refine (IsHomLift.fac' (imagedIndex hlift hfac ρ)
        (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u))) _).trans
          (IsHomLift.fac' (imagedIndex hlift hfac ρ)
            (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u))) _).symm
    · exact (conj_eqToHom_iff_heq _ _ (R₁.read_single h₁ u) (R₂.read_single h₂ u)).1 rfl
  · let i₂ := @asIso _ _ _ _ _ (H.isIso hρ hi u h₂ h₂')
    have l₂' : (imagedIndex hlift hfac ρ).IsHomLift
      (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u))) i₂.hom := l₂
    exact ⟨(R₁.mapSingle u he₁ h₁ h₁' ≫ κ.app hρ (RootTuple.single u) h₁' h₂') ≫ i₂.inv,
      inferInstance, (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) i₂.inv_hom_id).trans
        (Category.comp_id _)), fun h => absurd h hi⟩

/-- These maps are compatible with inverse images. -/
theorem map_along {W₁ A₁ : 𝒴₁} {W₂ A₂ F₂ : 𝒴₂} {e₁ : W₁ ⟶ A₁} {e₂ : W₂ ⟶ A₂} {q₂ : W₂ ⟶ F₂}
    {he₁ : P₁.IsHomLift (𝟙 X) e₁} (H : ReadsPair R₂ Z t m r e₂ q₂)
    {κ : Comparison R₁ R₂ Z A₁ A₂} {h₁ : P₁.obj W₁ = X} {h₂ : P₂.obj W₂ = X} {h₁' : P₁.obj A₁ = X}
    {h₂' : P₂.obj A₂ = X}
    {β : (R₁.read _).obj ⟨RootTuple.output (Operation.identity X m), W₁, h₁⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.output (Operation.identity X m), W₂, h₂⟩}
    {ρ σ : Operation π} (hρ : Z ρ) (hσ : Z σ) (v : ρ ⟶ σ) {i : Fin (π.obj X).card}
    (u : σ ⟶ Operation.identity X i)
    {μ : (R₁.read σ).obj ⟨RootTuple.single u, W₁, h₁⟩ ⟶
      (R₂.read σ).obj ⟨RootTuple.single u, W₂, h₂⟩}
    (hμ : μ ≫ R₂.mapSingle u H.isHomLift_left h₂ h₂' =
      R₁.mapSingle u he₁ h₁ h₁' ≫ κ.app hσ (RootTuple.single u) h₁' h₂')
    (kμ : ∀ hi : i = m, HEq μ ((pullImaged (hi ▸ u : σ ⟶ Operation.identity X m)).map β))
    {ν : (R₁.read ρ).obj ⟨RootTuple.single (v ≫ u), W₁, h₁⟩ ⟶
      (R₂.read ρ).obj ⟨RootTuple.single (v ≫ u), W₂, h₂⟩}
    (hν : ν ≫ R₂.mapSingle (v ≫ u) H.isHomLift_left h₂ h₂' =
      R₁.mapSingle (v ≫ u) he₁ h₁ h₁' ≫ κ.app hρ (RootTuple.single (v ≫ u)) h₁' h₂')
    (kν : ∀ hi : i = m, HEq ν ((pullImaged (hi ▸ v ≫ u : ρ ⟶ Operation.identity X m)).map β)) :
    HEq ν ((pullImaged v).map μ) := by
  have E₁ := Functor.congr_obj (R₁.moveBase_read v) ⟨RootTuple.single u, W₁, h₁⟩
  have E₂ := Functor.congr_obj (R₂.moveBase_read v) ⟨RootTuple.single u, W₂, h₂⟩
  by_cases hi : i = m
  · subst hi
    refine (kν rfl).trans ((Functor.hcongr_hom (pullImaged_comp v u) β).trans ?_)
    change (pullImaged v).map ((pullImaged u).map β) ≍ (pullImaged v).map μ
    congr 1
    · exact (R₁.read_single h₁ u).symm
    · exact (R₂.read_single h₂ u).symm
    · exact (kμ rfl).symm
  · have := H.isIso hρ hi (v ≫ u) h₂ h₂'
    refine (conj_eqToHom_iff_heq _ _ E₁ E₂).1
      ((cancel_mono (R₂.mapSingle (v ≫ u) H.isHomLift_left h₂ h₂')).1 ?_)
    have E₁' := Functor.congr_obj (R₁.moveBase_read v) ⟨RootTuple.single u, A₁, h₁'⟩
    have E₂' := Functor.congr_obj (R₂.moveBase_read v) ⟨RootTuple.single u, A₂, h₂'⟩
    have r₁ := Functor.hcongr_hom (R₁.moveBase_read v) (⟨𝟙 _, e₁, he₁⟩ :
      (⟨RootTuple.single u, W₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨RootTuple.single u, A₁, h₁'⟩)
    have r₂ := Functor.hcongr_hom (R₂.moveBase_read v) (⟨𝟙 _, e₂, H.isHomLift_left⟩ :
      (⟨RootTuple.single u, W₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨RootTuple.single u, A₂, h₂'⟩)
    refine hν.trans (eq_of_heq ((heq_comp E₁ E₁' E₂' r₁
      (κ.along hρ hσ v (RootTuple.single u) h₁' h₂')).trans ?_))
    refine (heq_of_eq (((pullImaged v).map_comp _ _).symm.trans ((congrArg (pullImaged v).map
      hμ.symm).trans ((pullImaged v).map_comp _ _)))).trans ?_
    exact (heq_comp E₁ E₂ E₂' ((conj_eqToHom_iff_heq _ _ E₁ E₂).1 rfl) r₂).symm

/-- The map at the position that is kept is given by the modules. -/
theorem exists_map_right {W₁ F₁ : 𝒴₁} {W₂ A₂ F₂ : 𝒴₂} {q₁ : W₁ ⟶ F₁} {e₂ : W₂ ⟶ A₂} {q₂ : W₂ ⟶ F₂}
    (H : ReadsPair R₂ Z t m r e₂ q₂) (ht : ∀ i, InfinityCat.positionMap π t i = some r ↔ i = m)
    (d : Comparison R₁ R₂ Z F₁ F₂) {ρ : Operation π} (hρ : Z ρ) {u : ρ ⟶ Operation.identity X m}
    {u' : ρ ⟶ Operation.identity n r} (f : RootTuple.single u ⟶ RootTuple.single u')
    (hf : (RootTuple.operator ρ).map f = t) {h₁ h₂ h₁' h₂'}
    (l₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) q₁)
    (l₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) q₂) :
    ∃ φ : (R₁.read ρ).obj ⟨RootTuple.single u, W₁, h₁⟩ ⟶
        (R₂.read ρ).obj ⟨RootTuple.single u, W₂, h₂⟩,
      (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u))) φ ∧
        (R₁.read ρ).map (⟨f, q₁, l₁⟩ :
            (⟨RootTuple.single u, W₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨RootTuple.single u', F₁, h₁'⟩) ≫
          d.app hρ (RootTuple.single u') h₁' h₂' = φ ≫ (R₂.read ρ).map (⟨f, q₂, l₂⟩ :
            (⟨RootTuple.single u, W₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨RootTuple.single u', F₂, h₂'⟩) := by
  let i := @asIso _ _ _ _ _ (H.isIso_right ht f hf h₂ h₂' l₂)
  let a₁ : (⟨RootTuple.single u, W₁, h₁⟩ : BaseChange (RootTuple.operator ρ) P₁) ⟶
    ⟨RootTuple.single u', F₁, h₁'⟩ := ⟨f, q₁, l₁⟩
  have k₁ : (imagedIndex hlift hfac ρ).IsHomLift ((RootTuple.part ρ).map f) ((R₁.read ρ).map a₁) :=
    isHomLift_of_comp_eq (R₁.read_index ρ) a₁
  have k₂ : (imagedIndex hlift hfac ρ).IsHomLift ((RootTuple.part ρ).map f) i.hom :=
    isHomLift_of_comp_eq (R₂.read_index ρ) (⟨f, q₂, l₂⟩ :
      (⟨RootTuple.single u, W₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨RootTuple.single u', F₂, h₂'⟩)
  have k₃ := d.isHomLift hρ (RootTuple.single u') h₁' h₂'
  refine ⟨((R₁.read ρ).map a₁ ≫ d.app hρ (RootTuple.single u') h₁' h₂') ≫ i.inv, ?_, ?_⟩
  · rw [← IsHomLift.isoOfIsoLift_hom_inv_id (imagedIndex hlift hfac ρ) ((RootTuple.part ρ).map f) i]
    infer_instance
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) i.inv_hom_id).trans
      (Category.comp_id _))).symm

/-- **Comparisons of pairs** are those of the colours and of the modules. -/
theorem existsUnique_comparison [CharZero k] (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections)
    {W₁ A₁ F₁ : 𝒴₁} {W₂ A₂ F₂ : 𝒴₂} {e₁ : W₁ ⟶ A₁} {q₁ : W₁ ⟶ F₁} {e₂ : W₂ ⟶ A₂} {q₂ : W₂ ⟶ F₂}
    (he₁ : P₁.IsHomLift (𝟙 X) e₁) (hq₁ : P₁.IsHomLift t q₁) (H : ReadsPair R₂ Z t m r e₂ q₂)
    (ht : ∀ i, InfinityCat.positionMap π t i = some r ↔ i = m) (hr : ∀ j, j = r)
    (hm : Z (operationAt (𝟙 X) m))
    (hτ : Z (operationAt t r)) (hE : (pullImaged (hlift := hlift) (hfac := hfac)
      (toFirst (Category.id_comp t) ((ht m).2 rfl))).IsEquivalence)
    (κ : Comparison R₁ R₂ Z A₁ A₂) (d : Comparison R₁ R₂ Z F₁ F₂) :
    ∃! b : Comparison R₁ R₂ Z W₁ W₂, b.Commutes κ e₁ e₂ ∧ b.Commutes d q₁ q₂ := by
  have he₂ := H.isHomLift_left
  have hq₂ := H.isHomLift_right
  have h₁ : P₁.obj W₁ = X := IsHomLift.domain_eq P₁ (𝟙 X) e₁
  have h₂ : P₂.obj W₂ = X := IsHomLift.domain_eq P₂ (𝟙 X) e₂
  refine existsUnique_of_exists_of_unique ?_ fun b b' h h' => ?_
  · have h₁' : P₁.obj A₁ = X := IsHomLift.codomain_eq P₁ (𝟙 X) e₁
    have h₂' : P₂.obj A₂ = X := IsHomLift.codomain_eq P₂ (𝟙 X) e₂
    have h₁'' : P₁.obj F₁ = n := IsHomLift.codomain_eq P₁ t q₁
    have h₂'' : P₂.obj F₂ = n := IsHomLift.codomain_eq P₂ t q₂
    let v : operationAt t r ⟶ Operation.identity X m := toFirst (Category.id_comp t) ((ht m).2 rfl)
    let g : RootTuple.single v ⟶ RootTuple.single (toOutput t r) :=
      RootTuple.singleMap t (fun j => (ht j).1) (Category.id_comp t) (Category.comp_id t)
    obtain ⟨φ, hφ, eφ⟩ := H.exists_map_right ht d hτ g rfl (h₁ := h₁) (h₂ := h₂) (h₁' := h₁'')
      (h₂' := h₂'') hq₁ hq₂
    obtain ⟨β, eβ⟩ := (pullImaged v).map_surjective
      (eqToHom (R₁.read_single h₁ v).symm ≫ φ ≫ eqToHom (R₂.read_single h₂ v))
    have hβ : (imagedIndex hlift hfac _).IsHomLift
        (𝟙 ((RootTuple.part _).obj (RootTuple.output (Operation.identity X m)))) β := by
      refine (isHomLift_map_iff (pullImaged_index v)).1 ?_
      rw [eβ]
      have : (imagedIndex hlift hfac (operationAt t r)).IsHomLift
        (𝟙 ((RootTuple.part _).obj (RootTuple.single v)))
          (eqToHom (R₁.read_single h₁ v).symm ≫ φ ≫ eqToHom (R₂.read_single h₂ v)) := inferInstance
      exact this
    choose μ hl hκ hμ using fun (ρ : Operation π) (hρ : Z ρ) (i : Fin (π.obj X).card)
      (u : ρ ⟶ Operation.identity X i) => exists_map he₁ H κ h₁ h₂ h₁' h₂' hβ hρ u
    obtain ⟨b, hb, -⟩ := Comparison.existsUnique_of_single (fun {ρ} hρ {i} u => μ ρ hρ i u)
      (fun {ρ} hρ {i} u => hl ρ hρ i u) (fun {ρ σ} hρ hσ v {i} u => map_along H hρ hσ v u
        (hκ σ hσ i u) (hμ σ hσ i u) (hκ ρ hρ i _) (hμ ρ hρ i _)) hR₁ hR₂
    have hv : b.app hτ (RootTuple.single v) h₁ h₂ = φ := (hb hτ v).trans (eq_of_heq
      ((hμ _ hτ m v rfl).trans ((heq_of_eq eβ).trans ((conj_eqToHom_iff_heq _ _
        (R₁.read_single h₁ v).symm (R₂.read_single h₂ v).symm).1 rfl))))
    refine ⟨b, Comparison.commutes_of_single hR₂ he₁ he₂ h₁' h₂'
      fun {ρ} hρ {i} u {Y} f k₁ k₂ l₁ l₂ => ?_, Comparison.commutes_of_single hR₂ hq₁ hq₂ h₁'' h₂''
        fun {ρ} hρ {i} u {Y} f k₁ k₂ l₁ l₂ => ?_⟩
    · exact Comparison.map_comp_app_of_select hρ (Category.comp_id f) (isHomLift_id_of l₁ he₁)
        (isHomLift_id_of l₂ he₂) (h₁' := h₁) (h₂' := h₂) (j₁ := he₁) (j₂ := he₂)
          ((congrArg (· ≫ _) (hb hρ u)).trans (hκ ρ hρ i u)).symm l₁ l₂
    · obtain rfl : i = r := hr i
      refine Comparison.map_comp_app_of_operation hρ hτ hq₁ hq₂ (h₁ := h₁) (h₂ := h₂) ?_ u f
        k₁ k₂ l₁ l₂
      let s : RootTuple.inputs (operationAt t i) ⟶ RootTuple.single v :=
        { map := PartTuple.homMk (𝟙 _) fun j hj =>
            (congrArg (Option.bind · _) (congrFun (positionMap_id π X) j)).trans
              (PartTuple.select_ofSet.2 fun h => PartTuple.select_ofSet.1 hj ((ht j).2 h))
          pre_map := Category.comp_id _
          map_post := Category.id_comp _ }
      exact Comparison.map_comp_app_of_select hτ (s := s) (g := g) (f := RootTuple.operation _)
        (RootTuple.hom_ext (Category.id_comp t)) (IsHomLift.id h₁) (IsHomLift.id h₂)
          (h₁' := h₁) (h₂' := h₂) (j₁ := hq₁) (j₂ := hq₂)
            (eφ.trans (congrArg (· ≫ _) hv.symm)) hq₁ hq₂
  · clear h₂
    have h₂ : P₂.obj W₂ = X := b.obj_eq.symm.trans h₁
    refine (H.commutes hR₂ he₁ hq₁ ht (Category.id_comp t) hm hτ inferInstance (IsHomLift.id h₁)
      (IsHomLift.id h₂) h'.1 h'.2 ?_ ?_).eq_of_id
    · rw [Category.id_comp, Category.id_comp]
      exact h.1
    · rw [Category.id_comp, Category.id_comp]
      exact h.2

end ReadsPair

end SatakeTheory.MainEquivalence
