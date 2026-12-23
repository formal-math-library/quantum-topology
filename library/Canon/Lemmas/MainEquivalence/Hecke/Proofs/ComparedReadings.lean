import Canon.Lemmas.MainEquivalence.Families.Proofs.ComappedComparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.NamedLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ReadingMaps

/-!
# Comparisons of modules with labels as maps of sheaves

Two families of modules with labels are read on spaces with points.  If their comparisons are maps
of readings at modules with marked labels, natural in these and in the labels, then they are maps of
sheaves.

## Main results

* `SatakeTheory.MainEquivalence.exists_comparisonMaps`: the maps of sheaves, with their readings.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement InfinityCat
  InfinityCat.Operators LanglandsSpectral
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace SatakeTheory.MainEquivalence

section Equal

variable {A₁ A₂ B₁ B₂ C : Type*} [Category* A₁] [Category* A₂] [Category* B₁] [Category* B₂]
  [Category* C] {V₁ : A₁ ⥤ B₁} {V₂ : A₂ ⥤ B₂} {R₁ : B₁ ⥤ C} {R₂ : B₂ ⥤ C} {G₁ : A₁ ⥤ C}
  {G₂ : A₂ ⥤ C} (h₁ : G₁ = V₁ ⋙ R₁) (h₂ : G₂ = V₂ ⋙ R₂) {x₁ y₁ : A₁} {x₂ y₂ : A₂}

/-- A map of values of equal functors. -/
def mapOfEq (c : R₁.obj (V₁.obj x₁) ⟶ R₂.obj (V₂.obj x₂)) : G₁.obj x₁ ⟶ G₂.obj x₂ :=
  eqToHom (Functor.congr_obj h₁ x₁) ≫ c ≫ eqToHom (Functor.congr_obj h₂ x₂).symm

theorem mapOfEq_heq (c : R₁.obj (V₁.obj x₁) ⟶ R₂.obj (V₂.obj x₂)) : mapOfEq h₁ h₂ c ≍ c :=
  (CategoryTheory.eqToHom_comp_heq _ _).trans (CategoryTheory.comp_eqToHom_heq _ _)

theorem isHomLift_mapOfEq {D : Type*} [Category* D] {Z : C ⥤ D} {R S : D} {f : R ⟶ S}
    {c : R₁.obj (V₁.obj x₁) ⟶ R₂.obj (V₂.obj x₂)} (h : Z.IsHomLift f c) :
    Z.IsHomLift f (mapOfEq h₁ h₂ c) :=
  inferInstanceAs (Z.IsHomLift f (eqToHom _ ≫ c ≫ eqToHom _))

theorem map_comp_mapOfEq {p₁ : x₁ ⟶ y₁} {p₂ : x₂ ⟶ y₂} {c : R₁.obj (V₁.obj x₁) ⟶ R₂.obj (V₂.obj x₂)}
    {d : R₁.obj (V₁.obj y₁) ⟶ R₂.obj (V₂.obj y₂)}
    (e : R₁.map (V₁.map p₁) ≫ d = c ≫ R₂.map (V₂.map p₂)) :
    G₁.map p₁ ≫ mapOfEq h₁ h₂ d = mapOfEq h₁ h₂ c ≫ G₂.map p₂ := by
  subst h₁ h₂
  simpa [mapOfEq] using e

theorem existsUnique_mapOfEq {D Δ : Type*} [Category* D] {Z : C ⥤ D} {S : D}
    {c : Δ → (R₁.obj (V₁.obj x₁) ⟶ R₂.obj (V₂.obj x₂))}
    (h : ∀ {g}, Z.IsHomLift (𝟙 S) g → ∃! δ, c δ = g) {g} (hg : Z.IsHomLift (𝟙 S) g) :
    ∃! δ, mapOfEq h₁ h₂ (c δ) = g := by
  subst h₁ h₂
  simpa [mapOfEq] using h hg

private theorem comp_regroup {a b c d e f g h : C} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e)
    (t : e ⟶ f) (u : f ⟶ g) (v : g ⟶ h) :
    (p ≫ q) ≫ (r ≫ s ≫ t) ≫ u ≫ v = (p ≫ q ≫ r) ≫ s ≫ t ≫ u ≫ v := by
  simp

theorem eq_of_mapOfEq {c : R₁.obj (V₁.obj x₁) ⟶ R₂.obj (V₂.obj x₂)} {d d' : C}
    {a : G₁.obj x₁ ⟶ d} {s : d ⟶ d'} {b : d' ⟶ G₂.obj x₂} (h : mapOfEq h₁ h₂ c = a ≫ s ≫ b) :
    c = (eqToHom (Functor.congr_obj h₁ x₁).symm ≫ a) ≫ s ≫
      b ≫ eqToHom (Functor.congr_obj h₂ x₂) := by
  subst h₁ h₂
  simpa [mapOfEq] using h

end Equal

namespace NamedLabels

variable {𝒴 𝒵 𝒲 : Type*} [Category* 𝒴] [Category* 𝒵] [Category* 𝒲]
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {Q : 𝒵 ⥤ HeckeActionOperad.{u + 1}} (n : ℕ)

variable (P) in
/-- Objects over modules with named labels. -/
abbrev Objects := BaseChange (toBase.{u} (Fin n) ⋙ BaseSlots.forget (Fin n)) P

variable {f : 𝒴 ⥤ 𝒵} (hf : ∀ {a b R T} {φ : R ⟶ T} {g : a ⟶ b}, P.IsHomLift φ g →
  Q.IsHomLift φ (f.map g))

/-- Their images over modules without colours. -/
abbrev toBaseObjects : Objects P n ⥤ BaseChange (BaseSlots.forget.{u} (Fin n)) Q :=
  BaseChange.lift _ _ (BaseChange.toBase _ _ ⋙ toBase (Fin n)) (BaseChange.toTotal _ _ ⋙ f)
    fun g => hf g.isHomLift

/-- Their images at the module. -/
abbrev toModuleObjects : Objects P n ⥤ BaseChange (ModuleSlots.forget.{u} (Fin n)) Q :=
  BaseChange.lift _ _ (BaseChange.toBase _ _ ⋙ toModule (Fin n)) (BaseChange.toTotal _ _ ⋙ f)
    fun g => hf g.isHomLift

end NamedLabels

section Maps

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ 𝒵₁ 𝒵₂ 𝒲₁ 𝒲₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] [Category* 𝒵₁] [Category* 𝒵₂]
  [Category* 𝒲₁] [Category* 𝒲₂]
  {P₁ : 𝒴₁ ⥤ PlainOperator.{u + 1}} {P₂ : 𝒴₂ ⥤ PlainOperator.{u + 1}}
  {Q₁ : 𝒵₁ ⥤ HeckeActionOperad.{u + 1}} {Q₂ : 𝒵₂ ⥤ HeckeActionOperad.{u + 1}}
  {W₁ : 𝒲₁ ⥤ HeckeActionOperad.{u + 1}} {W₂ : 𝒲₂ ⥤ HeckeActionOperad.{u + 1}}
  {S₁ S₂ : PointedSpaces X} {ℰ₁ ℳ₁ ℰ₂ ℳ₂ : ℕ → Type*} [∀ n, Category* (ℰ₁ n)]
  [∀ n, Category* (ℰ₂ n)] {Z₁ : ∀ n, ℰ₁ n ⥤ FinPtd.{u + 1}} {Z₂ : ∀ n, ℰ₂ n ⥤ FinPtd.{u + 1}}
  [∀ n, Category* (ℳ₁ n)] [∀ n, Category* (ℳ₂ n)] {I₁ : ∀ n, ℳ₁ n ⥤ sheafColours (S₁.space n)}
  {I₂ : ∀ n, ℳ₂ n ⥤ sheafColours (S₂.space n)}
  {R₁ : ImagedReadings hlift hfac (P₁ ⋙ PlainOperator.toHecke)}
  {R₂ : ImagedReadings hlift hfac (P₂ ⋙ PlainOperator.toHecke)} {f₁ : 𝒴₁ ⥤ 𝒵₁} {f₂ : 𝒴₂ ⥤ 𝒵₂}
  {T₁ : BundleRead S₁ Q₁ Z₁ I₁} {T₂ : BundleRead S₂ Q₂ Z₂ I₂} {U : ∀ n, OperatorMap (Z₂ n) (Z₁ n)}
  {v₁ : 𝒴₁ ⥤ 𝒲₁} {v₂ : 𝒴₂ ⥤ 𝒲₂}
  {hf₁ : ∀ {a b R T} {φ : R ⟶ T} {g : a ⟶ b}, (P₁ ⋙ PlainOperator.toHecke).IsHomLift φ g →
    Q₁.IsHomLift φ (f₁.map g)}
  {hf₂ : ∀ {a b R T} {φ : R ⟶ T} {g : a ⟶ b}, (P₂ ⋙ PlainOperator.toHecke).IsHomLift φ g →
    Q₂.IsHomLift φ (f₂.map g)}
  {hv₁ : ∀ {a b R T} {φ : R ⟶ T} {g : a ⟶ b}, (P₁ ⋙ PlainOperator.toHecke).IsHomLift φ g →
    W₁.IsHomLift φ (v₁.map g)}
  {hv₂ : ∀ {a b R T} {φ : R ⟶ T} {g : a ⟶ b}, (P₂ ⋙ PlainOperator.toHecke).IsHomLift φ g →
    W₂.IsHomLift φ (v₂.map g)}
  {G₁ : ∀ n, BaseChange (ModuleSlots.forget.{u} (Fin n)) W₁ ⥤ ℰ₁ n}
  {G₂ : ∀ n, BaseChange (ModuleSlots.forget.{u} (Fin n)) W₂ ⥤ ℰ₂ n}
  (e₁ : ∀ n, NamedLabels.toBaseObjects n hf₁ ⋙ T₁.read n = NamedLabels.toModuleObjects n hv₁ ⋙ G₁ n)
  (e₂ : ∀ n, NamedLabels.toBaseObjects n hf₂ ⋙ T₂.read n = NamedLabels.toModuleObjects n hv₂ ⋙ G₂ n)
  (D : ∀ n x₁ x₂ (_ : Comparison R₁ R₂ moduleOutputs x₁ x₂) (Y : ModuleSlots.{u} (Fin n))
    (k₁ : W₁.obj (v₁.obj x₁) = Y.operator) (k₂ : W₂.obj (v₂.obj x₂) = Y.operator),
      (G₁ n).obj ⟨Y, v₁.obj x₁, k₁⟩ ⟶ (U n).functor.obj ((G₂ n).obj ⟨Y, v₂.obj x₂, k₂⟩))

/-- The map of readings at a named module. -/
def readAt {n : ℕ} {x₁ x₂} (δ : Comparison R₁ R₂ moduleOutputs x₁ x₂) (b : NamedLabels.{u} (Fin n))
    (k₁ k₂) : (NamedLabels.toBaseObjects n hf₁ ⋙ T₁.read n).obj ⟨b, x₁, k₁⟩ ⟶
      (NamedLabels.toBaseObjects n hf₂ ⋙ T₂.read n ⋙ (U n).functor).obj ⟨b, x₂, k₂⟩ :=
  mapOfEq (e₁ n) (R₂ := G₂ n ⋙ (U n).functor) (congrArg (· ⋙ (U n).functor) (e₂ n))
    (D _ _ _ δ ((NamedLabels.toModule (Fin n)).obj b)
      ((NamedLabels.toModuleObjects n hv₁).obj ⟨b, x₁, k₁⟩).obj_total
      ((NamedLabels.toModuleObjects n hv₂).obj ⟨b, x₂, k₂⟩).obj_total)

variable {n : ℕ} {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂} {δ : Comparison R₁ R₂ moduleOutputs x₁ x₂}
  {δ' : Comparison R₁ R₂ moduleOutputs y₁ y₂}

theorem readAt_heq (b : NamedLabels.{u} (Fin n)) (k₁ k₂ l₁ l₂) :
    readAt e₁ e₂ D δ b k₁ k₂ ≍ D _ _ _ δ ((NamedLabels.toModule (Fin n)).obj b) l₁ l₂ :=
  mapOfEq_heq _ _ _

variable (hD : ∀ {n x₁ x₂ y₁ y₂} {δ : Comparison R₁ R₂ moduleOutputs x₁ x₂}
    {δ' : Comparison R₁ R₂ moduleOutputs y₁ y₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    (_ : δ.Commutes δ' a₁ a₂) {Y Y' : ModuleSlots.{u} (Fin n)} (f : Y ⟶ Y') (k₁ k₂ l₁ l₂)
    (i₁ : W₁.IsHomLift ((ModuleSlots.forget _).map f) (v₁.map a₁))
    (i₂ : W₂.IsHomLift ((ModuleSlots.forget _).map f) (v₂.map a₂)),
      (G₁ n).map (⟨f, v₁.map a₁, i₁⟩ : (⟨Y, v₁.obj x₁, k₁⟩ : BaseChange _ _) ⟶
          ⟨Y', v₁.obj y₁, l₁⟩) ≫ D _ _ _ δ' Y' l₁ l₂ =
        D _ _ _ δ Y k₁ k₂ ≫ (U n).functor.map ((G₂ n).map
          (⟨f, v₂.map a₂, i₂⟩ : (⟨Y, v₂.obj x₂, k₂⟩ : BaseChange _ _) ⟶ ⟨Y', v₂.obj y₂, l₂⟩)))

include hD in
theorem map_comp_readAt {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} (h : δ.Commutes δ' a₁ a₂)
    {b b' : NamedLabels.{u} (Fin n)} (f : b ⟶ b') (k₁ k₂ l₁ l₂)
    (i₁ : (P₁ ⋙ PlainOperator.toHecke).IsHomLift
      ((NamedLabels.toBase.{u} (Fin n) ⋙ BaseSlots.forget (Fin n)).map f) a₁)
    (i₂ : (P₂ ⋙ PlainOperator.toHecke).IsHomLift
      ((NamedLabels.toBase.{u} (Fin n) ⋙ BaseSlots.forget (Fin n)).map f) a₂) :
    (NamedLabels.toBaseObjects n hf₁ ⋙ T₁.read n).map
        (⟨f, a₁, i₁⟩ : (⟨b, x₁, k₁⟩ : NamedLabels.Objects _ n) ⟶ ⟨b', y₁, l₁⟩) ≫
        readAt e₁ e₂ D δ' b' l₁ l₂ =
      readAt e₁ e₂ D δ b k₁ k₂ ≫
        (NamedLabels.toBaseObjects n hf₂ ⋙ T₂.read n ⋙ (U n).functor).map
          (⟨f, a₂, i₂⟩ : (⟨b, x₂, k₂⟩ : NamedLabels.Objects _ n) ⟶ ⟨b', y₂, l₂⟩) :=
  map_comp_mapOfEq _ _ (hD h ((NamedLabels.toModule (Fin n)).map f) _ _ _ _ (hv₁ i₁) (hv₂ i₂))

variable (hD₁ : ∀ {n x₁ x₂} (δ : Comparison R₁ R₂ moduleOutputs x₁ x₂) (Y : ModuleSlots.{u} (Fin n))
    (k₁ k₂), (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (D _ _ _ δ Y k₁ k₂))
  (hD₂ : ∀ {m n x₁ x₂} (r : Fin m → Fin n) (δ : Comparison R₁ R₂ moduleOutputs x₁ x₂)
    (Y : ModuleSlots.{u} (Fin m)) (k₁ k₂), D _ _ _ δ ((ModuleSlots.relabel r).obj Y) k₁ k₂ ≍
      (T₁.pull r).functor.map (D _ _ _ δ Y k₁ k₂))

/-- A module with its own names. -/
abbrev NamedLabels.own (n : ℕ) : NamedLabels.{u} (Fin n) := ⟨⟨n, id⟩⟩

/-- **Maps of readings at the modules** from those at modules with marked labels. -/
def readingMaps : ReadingMaps R₁ R₂ f₁ f₂ T₁ T₂ U where
  map {n x₁ x₂} δ h₁ h₂ := readAt e₁ e₂ D δ (.own n)
    ((Functor.congr_obj (comp_eq_of_isHomLift hf₁) x₁).symm.trans h₁)
    ((Functor.congr_obj (comp_eq_of_isHomLift hf₂) x₂).symm.trans h₂)
  isHomLift_map δ _ _ := isHomLift_mapOfEq _ _ (hD₁ δ _ _ _)
  comp_map {m n r x₁ y₁ x₂ y₂ δ δ' b₁ b₂} h {h₁ h₂ k₁ k₂} hb₁ hb₂ {c} hc := by
    have w₁ := comp_eq_of_isHomLift hf₁
    have w₂ := comp_eq_of_isHomLift hf₂
    let b : NamedLabels.{u} (Fin n) := ⟨⟨m, r⟩⟩
    let f : b ⟶ .own n := InducedCategory.homMk (BaseSlots.changeLabels r)
    have j₁ := (Functor.congr_obj w₁ x₁).symm.trans h₁
    have j₂ := (Functor.congr_obj w₂ x₂).symm.trans h₂
    have h₁' := (Functor.congr_obj w₁ x₁).symm.trans h₁
    have h₂' := (Functor.congr_obj w₂ x₂).symm.trans h₂
    have l₁ := (Functor.congr_obj w₁ y₁).symm.trans k₁
    have l₂ := (Functor.congr_obj w₂ y₂).symm.trans k₂
    have key := map_comp_readAt e₁ e₂ D hD h f j₁ j₂ l₁ l₂ (LanglandsTheory.isHomLift_of_map w₁ hb₁)
      (LanglandsTheory.isHomLift_of_map w₂ hb₂)
    have hc' : c = readAt e₁ e₂ D δ b j₁ j₂ := by
      have i₁ := (Functor.congr_obj (comp_eq_of_isHomLift hv₁) x₁).trans h₁'
      have i₂ := (Functor.congr_obj (comp_eq_of_isHomLift hv₂) x₂).trans h₂'
      refine eq_of_heq (hc.trans (HEq.trans ?_ (readAt_heq e₁ e₂ D b j₁ j₂ i₁ i₂).symm))
      refine (map_heq (T₁.pull r).functor ?_ ?_
        (readAt_heq e₁ e₂ D (.own m) h₁' h₂' i₁ i₂)).trans
          (hD₂ r δ ((NamedLabels.toModule (Fin m)).obj (.own m)) i₁ i₂).symm
      · exact Functor.congr_obj (e₁ m) (⟨.own m, x₁, h₁'⟩ : NamedLabels.Objects _ m)
      · exact congrArg (U m).functor.obj
          (Functor.congr_obj (e₂ m) (⟨.own m, x₂, h₂'⟩ : NamedLabels.Objects _ m))
    subst hc'
    exact key

section Own

variable {h₁ : Q₁.obj (f₁.obj x₁) = moduleObject n} {h₂ : Q₂.obj (f₂.obj x₂) = moduleObject n}
  {k₁ : W₁.obj (v₁.obj x₁) = moduleObject n} {k₂ : W₂.obj (v₂.obj x₂) = moduleObject n}

/-- A module with its own labels. -/
abbrev ModuleSlots.own (n : ℕ) : ModuleSlots.{u} (Fin n) := ⟨moduleObject n, id⟩

/-- All maps of readings at the modules come from one comparison if those at bundles do. -/
theorem existsUnique_readingMaps (h : ∀ {g}, (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) g →
    ∃! δ, D n x₁ x₂ δ (.own n) k₁ k₂ = g) {g} (hg : (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) g) :
    ∃! δ, (readingMaps e₁ e₂ D hD hD₁ hD₂).map δ h₁ h₂ = g :=
  existsUnique_mapOfEq (e₁ n) (R₂ := G₂ n ⋙ (U n).functor) (congrArg (· ⋙ (U n).functor) (e₂ n))
    (x₁ := ⟨.own n, x₁, (Functor.congr_obj (comp_eq_of_isHomLift hf₁) x₁).symm.trans h₁⟩)
    (x₂ := ⟨.own n, x₂, (Functor.congr_obj (comp_eq_of_isHomLift hf₂) x₂).symm.trans h₂⟩)
    (c := fun δ => D n x₁ x₂ δ (.own n) k₁ k₂) h hg

end Own

include e₁ e₂ hD hD₁ hD₂ in
/-- Comparisons of modules as maps of sheaves, from their maps of readings. -/
private theorem exists_comparisonMaps_aux {F : ∀ n, S₁.space n ⟶ S₂.space n}
    (hU : ∀ n, (T₂.sheaf n).functor ⋙ (U n).functor =
      (ofSymMon (isSymmetricMonoidalFunctor_pullback (F n))).functor ⋙ (T₁.sheaf n).functor)
    (hU' : ∀ {m n : ℕ} (r : Fin m → Fin n),
      (T₂.pull r).functor ⋙ (U n).functor = (U m).functor ⋙ (T₁.pull r).functor) :
    ∃ l : ComparisonMaps R₁ R₂ f₁ f₂ T₁ T₂ F, ∀ {n : ℕ} {x₁ x₂} {B : ℳ₁ n} {A : ℳ₂ n}
      (i₁ : T₁.IsoModule f₁ B x₁) (i₂ : T₂.IsoModule f₂ A x₂), ∃ k₁ k₂,
        ((∀ {g}, (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) g →
            ∃! δ, D n x₁ x₂ δ (.own n) k₁ k₂ = g) → Function.Bijective fun δ => l.hom δ i₁ i₂) ∧
          ∃ (a : (G₁ n).obj ⟨.own n, v₁.obj x₁, k₁⟩ ≅ (T₁.sheaf n).functor.obj ((I₁ n).obj B).1)
            (b : (T₁.sheaf n).functor.obj ((colourPullback (F n)).obj ((I₂ n).obj A)).1 ≅
              (U n).functor.obj ((G₂ n).obj ⟨.own n, v₂.obj x₂, k₂⟩)),
            ∀ δ, D n x₁ x₂ δ (.own n) k₁ k₂ =
              a.hom ≫ (T₁.sheaf n).functor.map (l.hom δ i₁ i₂).1 ≫ b.hom := by
  let ρ := readingMaps e₁ e₂ D hD hD₁ hD₂
  refine ⟨ρ.comparisonMaps hU hU', fun {n x₁ x₂ B A} i₁ i₂ => ?_⟩
  have hx₁ := (Functor.congr_obj (comp_eq_of_isHomLift hf₁) x₁).symm.trans i₁.obj_eq
  have hx₂ := (Functor.congr_obj (comp_eq_of_isHomLift hf₂) x₂).symm.trans i₂.obj_eq
  refine ⟨(Functor.congr_obj (comp_eq_of_isHomLift hv₁) x₁).trans hx₁,
    (Functor.congr_obj (comp_eq_of_isHomLift hv₂) x₂).trans hx₂, fun h =>
      ρ.bijective_hom hU i₁ i₂ (existsUnique_readingMaps e₁ e₂ D hD hD₁ hD₂ h),
    eqToIso (Functor.congr_obj (e₁ n) ⟨.own n, x₁, hx₁⟩).symm ≪≫ i₁.readIso ≪≫
      eqToIso (T₁.read_point B), eqToIso (BundleRead.read_point_of_comp hU A).symm ≪≫
        ((U n).functor.mapIso i₂.readIso).symm ≪≫ eqToIso (congrArg (U n).functor.obj
          (Functor.congr_obj (e₂ n) ⟨.own n, x₂, hx₂⟩)), fun δ => ?_⟩
  exact (eq_of_mapOfEq (e₁ n) (R₂ := G₂ n ⋙ (U n).functor) (congrArg (· ⋙ (U n).functor) (e₂ n))
    (x₁ := ⟨.own n, x₁, hx₁⟩) (x₂ := ⟨.own n, x₂, hx₂⟩) ((ρ.hom_eq_iff hU δ i₁ i₂).1 rfl)).trans
      (comp_regroup _ _ _ _ _ _ _)

include e₁ e₂ in
/-- **Comparisons of modules as maps of sheaves**, from their maps of readings at modules with
marked labels. -/
theorem exists_comparisonMaps {V : ∀ n, ℰ₂ n ⥤ ℰ₁ n}
    {N : ∀ {m n : ℕ} (_ : Fin m → Fin n), ℰ₁ m ⥤ ℰ₁ n}
    (D : ∀ n x₁ x₂ (_ : Comparison R₁ R₂ moduleOutputs x₁ x₂) (Y : ModuleSlots.{u} (Fin n))
      (k₁ : W₁.obj (v₁.obj x₁) = Y.operator) (k₂ : W₂.obj (v₂.obj x₂) = Y.operator),
        (G₁ n).obj ⟨Y, v₁.obj x₁, k₁⟩ ⟶ (G₂ n ⋙ V n).obj ⟨Y, v₂.obj x₂, k₂⟩)
    (hD : ∀ {n x₁ x₂ y₁ y₂} {δ : Comparison R₁ R₂ moduleOutputs x₁ x₂}
    {δ' : Comparison R₁ R₂ moduleOutputs y₁ y₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    (_ : δ.Commutes δ' a₁ a₂) {Y Y' : ModuleSlots.{u} (Fin n)} (f : Y ⟶ Y') (k₁ k₂ l₁ l₂)
    (i₁ : W₁.IsHomLift ((ModuleSlots.forget _).map f) (v₁.map a₁))
    (i₂ : W₂.IsHomLift ((ModuleSlots.forget _).map f) (v₂.map a₂)),
      (G₁ n).map (⟨f, v₁.map a₁, i₁⟩ : (⟨Y, v₁.obj x₁, k₁⟩ : BaseChange _ _) ⟶
          ⟨Y', v₁.obj y₁, l₁⟩) ≫ D _ _ _ δ' Y' l₁ l₂ =
        D _ _ _ δ Y k₁ k₂ ≫ (G₂ n ⋙ V n).map
          (⟨f, v₂.map a₂, i₂⟩ : (⟨Y, v₂.obj x₂, k₂⟩ : BaseChange _ _) ⟶ ⟨Y', v₂.obj y₂, l₂⟩))
    (hD₁ : ∀ {n x₁ x₂} (δ : Comparison R₁ R₂ moduleOutputs x₁ x₂) (Y : ModuleSlots.{u} (Fin n))
      (k₁ k₂), (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (D _ _ _ δ Y k₁ k₂))
    (hD₂ : ∀ {m n x₁ x₂} (r : Fin m → Fin n) (δ : Comparison R₁ R₂ moduleOutputs x₁ x₂)
      (Y : ModuleSlots.{u} (Fin m)) (k₁ k₂), D _ _ _ δ ((ModuleSlots.relabel r).obj Y) k₁ k₂ ≍
        (N r).map (D _ _ _ δ Y k₁ k₂))
    (U : ∀ n, OperatorMap (Z₂ n) (Z₁ n)) (hV : ∀ n, (U n).functor = V n)
    (hN : ∀ {m n : ℕ} (r : Fin m → Fin n), (T₁.pull r).functor = N r)
    {F : ∀ n, S₁.space n ⟶ S₂.space n} (hU : ∀ n, (T₂.sheaf n).functor ⋙ (U n).functor =
      (ofSymMon (isSymmetricMonoidalFunctor_pullback (F n))).functor ⋙ (T₁.sheaf n).functor)
    (hU' : ∀ {m n : ℕ} (r : Fin m → Fin n),
      (T₂.pull r).functor ⋙ (U n).functor = (U m).functor ⋙ (T₁.pull r).functor) :
    ∃ l : ComparisonMaps R₁ R₂ f₁ f₂ T₁ T₂ F, ∀ {n : ℕ} {x₁ x₂} {B : ℳ₁ n} {A : ℳ₂ n}
      (i₁ : T₁.IsoModule f₁ B x₁) (i₂ : T₂.IsoModule f₂ A x₂), ∃ k₁ k₂,
        ((∀ {g}, (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) g →
            ∃! δ, D n x₁ x₂ δ (.own n) k₁ k₂ = g) → Function.Bijective fun δ => l.hom δ i₁ i₂) ∧
          ∃ (a : (G₁ n).obj ⟨.own n, v₁.obj x₁, k₁⟩ ≅ (T₁.sheaf n).functor.obj ((I₁ n).obj B).1)
            (b : (T₁.sheaf n).functor.obj ((colourPullback (F n)).obj ((I₂ n).obj A)).1 ≅
              (G₂ n ⋙ V n).obj ⟨.own n, v₂.obj x₂, k₂⟩),
            ∀ δ, D n x₁ x₂ δ (.own n) k₁ k₂ =
              a.hom ≫ (T₁.sheaf n).functor.map (l.hom δ i₁ i₂).1 ≫ b.hom := by
  obtain rfl : (fun n => (U n).functor) = V := funext hV
  obtain rfl : (fun {m n} r => (T₁.pull r).functor) = @N :=
    funext fun _ => funext fun _ => funext fun r => hN r
  exact exists_comparisonMaps_aux e₁ e₂ D hD hD₁ hD₂ hU hU'

end Maps

end SatakeTheory.MainEquivalence

end
