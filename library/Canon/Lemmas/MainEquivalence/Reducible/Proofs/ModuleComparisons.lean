import Canon.Lemmas.MainEquivalence.DegreeParts.TrivialActions
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparisonMaps
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FollowedComparisons
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordModules

/-!
# Natural comparisons of modules from maps of sheaves

Comparisons of modules may be read as maps of sheaves on spaces with points.  Those of maps of
modules are then natural maps of sheaves, and conversely natural isomorphisms of sheaves are natural
comparisons of modules, through which every further comparison factors.

## Main results

* `SatakeTheory.MainEquivalence.ComparisonMaps.map_comp_hom`: maps of modules.
* `SatakeTheory.MainEquivalence.ComparisonMaps.exists_moduleComparisons`: natural comparisons.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSpectral InfinityCat
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ 𝒵₁ 𝒵₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] [Category* 𝒵₁] [Category* 𝒵₂]
  {P₁ : 𝒴₁ ⥤ PlainOperator.{u + 1}} {P₂ : 𝒴₂ ⥤ PlainOperator.{u + 1}}
  {Q₁ : 𝒵₁ ⥤ HeckeActionOperad.{u + 1}} {Q₂ : 𝒵₂ ⥤ HeckeActionOperad.{u + 1}}
  {S₁ S₂ : PointedSpaces X} {ℰ₁ ℳ₁ ℰ₂ ℳ₂ : ℕ → Type*} [∀ n, Category* (ℰ₁ n)]
  [∀ n, Category* (ℰ₂ n)] {Z₁ : ∀ n, ℰ₁ n ⥤ FinPtd.{u + 1}} {Z₂ : ∀ n, ℰ₂ n ⥤ FinPtd.{u + 1}}
  [∀ n, Category* (ℳ₁ n)] [∀ n, Category* (ℳ₂ n)] {I₁ : ∀ n, ℳ₁ n ⥤ sheafColours (S₁.space n)}
  {I₂ : ∀ n, ℳ₂ n ⥤ sheafColours (S₂.space n)}

namespace BundleRead

variable {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {S : PointedSpaces X}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (S.space n)} {T : BundleRead S P Z I} {n : ℕ} {A A' : ℳ n}

/-- Maps of modules keep the labels. -/
theorem isHomLift_changeLabels_id (u : A ⟶ A') :
    P.IsHomLift (CommonSlots.changeLabels (id : Fin n → Fin n)).1 ((T.module n).map u) := by
  have h : (CommonSlots.changeLabels.{u} (id : Fin n → Fin n)).1 = 𝟙 (moduleObject n) :=
    ModuleFibre.relabelModule_id _ _
  exact h ▸ T.isHomLift_module u

theorem isIso_sheafHom_id
    (h : P.IsHomLift (CommonSlots.changeLabels (id : Fin n → Fin n)).1 ((T.module n).map (𝟙 A))) :
    IsIso (sheafHom h) := by
  have hs : P.IsStronglyCocartesian (CommonSlots.changeLabels (id : Fin n → Fin n)).1
      ((T.module n).map (𝟙 A)) := inferInstance
  exact isIso_sheafHom hs

/-- The map of sheaves of a map of modules is its reading. -/
theorem sheafHom_map_id
    (h : P.IsHomLift (CommonSlots.changeLabels (id : Fin n → Fin n)).1 ((T.module n).map (𝟙 A)))
    {u : A ⟶ A'}
    (h' : P.IsHomLift (CommonSlots.changeLabels (id : Fin n → Fin n)).1 ((T.module n).map u)) :
    sheafHom h' = sheafHom h ≫ (I n).map u := by
  rw [sheafHom_square h h' (r := 𝟙 A) (s := u) (by simp), CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The objects of a functor to the modules are those of the modules. -/
def IsoModule.ofEq {𝒳 : Type*} [Category* 𝒳] {f : 𝒳 ⥤ 𝒴} {N : ℳ n ⥤ 𝒳} (h : N ⋙ f = T.module n)
    (A : ℳ n) : T.IsoModule f A (N.obj A) where
  iso := eqToIso (Functor.congr_obj h A)
  isHomLift_iso := have := T.isHomLift_module (𝟙 A)
    IsHomLift.eqToHom_codomain_lift_id (Functor.congr_obj h A)
      (IsHomLift.codomain_eq P (𝟙 _) ((T.module n).map (𝟙 A)))

theorem IsoModule.ofEq_comp {𝒳 : Type*} [Category* 𝒳] {f : 𝒳 ⥤ 𝒴} {N : ℳ n ⥤ 𝒳}
    (h : N ⋙ f = T.module n) (u : A ⟶ A') :
    (IsoModule.ofEq h A).iso.hom ≫ (T.module n).map u =
      f.map (N.map u) ≫ (IsoModule.ofEq h A').iso.hom :=
  ((congrArg (· ≫ eqToHom (Functor.congr_obj h A')) (Functor.congr_hom h u)).trans
    (by simp [ofEq])).symm

/-- Two isomorphisms to a module differ by an isomorphism of modules. -/
theorem IsoModule.exists_iso {𝒳 : Type*} [Category* 𝒳] {f : 𝒳 ⥤ 𝒴} {y : 𝒳}
    (e e' : T.IsoModule f A y) :
    ∃ u : A ≅ A, e.iso.hom ≫ (T.module n).map u.hom = e'.iso.hom := by
  have key (e e' : T.IsoModule f A y) : ∃ u, e.iso.hom ≫ (T.module n).map u = e'.iso.hom := by
    have := e.isHomLift_iso
    have h := IsHomLift.lift_id_inv P (moduleObject.{u + 1} n) e.iso
    obtain ⟨u, hu, -⟩ := T.existsUnique (h.comp_of_eq e'.isHomLift_iso (Category.comp_id _))
    exact ⟨u, by rw [hu, Iso.hom_inv_id_assoc]⟩
  have h {e e' : T.IsoModule f A y} {u v} (hu : e.iso.hom ≫ (T.module n).map u = e'.iso.hom)
      (hv : e'.iso.hom ≫ (T.module n).map v = e.iso.hom) : u ≫ v = 𝟙 A :=
    (T.module n).map_injective (by
      rw [← cancel_epi e.iso.hom, Functor.map_comp, reassoc_of% hu, hv]
      simp)
  obtain ⟨u, hu⟩ := key e e'
  obtain ⟨v, hv⟩ := key e' e
  exact ⟨⟨u, v, h hu hv, h hv hu⟩, hu⟩

end BundleRead

namespace ComparisonMaps

variable {R₁ : ImagedReadings hlift hfac (P₁ ⋙ PlainOperator.toHecke)}
  {R₂ : ImagedReadings hlift hfac (P₂ ⋙ PlainOperator.toHecke)} {f₁ : 𝒴₁ ⥤ 𝒵₁} {f₂ : 𝒴₂ ⥤ 𝒵₂}
  {T₁ : BundleRead S₁ Q₁ Z₁ I₁} {T₂ : BundleRead S₂ Q₂ Z₂ I₂} {F : ∀ n, S₁.space n ⟶ S₂.space n}
  (l : ComparisonMaps R₁ R₂ f₁ f₂ T₁ T₂ F)

section Modules

variable {n : ℕ} {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂} {δ : Comparison R₁ R₂ moduleOutputs x₁ x₂}
  {δ' : Comparison R₁ R₂ moduleOutputs y₁ y₂} {b₁ : x₁ ⟶ y₁} {b₂ : x₂ ⟶ y₂} {B B' : ℳ₁ n}
  {A A' : ℳ₂ n} (e₁ : T₁.IsoModule f₁ B x₁) (e₂ : T₂.IsoModule f₂ A x₂)
  (e₁' : T₁.IsoModule f₁ B' y₁) (e₂' : T₂.IsoModule f₂ A' y₂)
  (hr : colourPullback (F n) ⋙ S₁.pullSheaves (id : Fin n → Fin n) =
    S₂.pullSheaves id ⋙ colourPullback (F n))

include hr

/-- **They commute with maps of modules.** -/
theorem map_comp_hom (h : δ.Commutes δ' b₁ b₂) {u : B ⟶ B'} {v : A ⟶ A'}
    (hu : e₁.iso.hom ≫ (T₁.module n).map u = f₁.map b₁ ≫ e₁'.iso.hom)
    (hv : e₂.iso.hom ≫ (T₂.module n).map v = f₂.map b₂ ≫ e₂'.iso.hom) :
    (I₁ n).map u ≫ l.hom δ' e₁' e₂' =
      l.hom δ e₁ e₂ ≫ (colourPullback (F n)).map ((I₂ n).map v) := by
  have h₁ := BundleRead.isHomLift_changeLabels_id (T := T₁) (𝟙 B)
  have h₂ := BundleRead.isHomLift_changeLabels_id (T := T₂) (𝟙 A)
  have := BundleRead.isIso_sheafHom_id (T := T₁) h₁
  have k₁ := l.comp_hom hr h e₁ e₂ e₁' e₂' (BundleRead.isHomLift_changeLabels_id u)
    (BundleRead.isHomLift_changeLabels_id v) hu hv
  have k₂ := l.comp_hom hr δ.commutes_id e₁ e₂ e₁ e₂ h₁ h₂ (by simp) (by simp)
  rw [BundleRead.sheafHom_map_id h₁, BundleRead.sheafHom_map_id h₂, Functor.map_comp,
    ← reassoc_of% k₂, Category.assoc] at k₁
  exact (cancel_epi _).1 k₁

variable (hl : ∀ {n : ℕ} {x₁ x₂} {B : ℳ₁ n} {A : ℳ₂ n} (e₁ : T₁.IsoModule f₁ B x₁)
    (e₂ : T₂.IsoModule f₂ A x₂), Function.Bijective fun δ => l.hom δ e₁ e₂)

include hl

/-- Comparisons commute with arrows over identities if their maps of sheaves do. -/
theorem commutes_of_map_comp_hom {s₁ s₂ : PlainOperator.{u + 1}} (hb₁ : P₁.IsHomLift (𝟙 s₁) b₁)
    (hb₂ : P₂.IsHomLift (𝟙 s₂) b₂) {u : B ⟶ B'} {v : A ⟶ A'}
    (hu : e₁.iso.hom ≫ (T₁.module n).map u = f₁.map b₁ ≫ e₁'.iso.hom)
    (hv : e₂.iso.hom ≫ (T₂.module n).map v = f₂.map b₂ ≫ e₂'.iso.hom)
    (h : (I₁ n).map u ≫ l.hom δ' e₁' e₂' =
      l.hom δ e₁ e₂ ≫ (colourPullback (F n)).map ((I₂ n).map v)) : δ.Commutes δ' b₁ b₂ := by
  obtain ⟨k₁, hk₁⟩ := exists_map_eq_eqToHom_of_comp (T := P₁ ⋙ PlainOperator.toHecke) rfl
    (SatakeTheory.exists_map_eq_eqToHom hb₁)
  obtain ⟨k₂, hk₂⟩ := exists_map_eq_eqToHom_of_comp (T := P₂ ⋙ PlainOperator.toHecke) rfl
    (SatakeTheory.exists_map_eq_eqToHom hb₂)
  have c₁ := δ.commutes_id.trans_ofHom hk₂
  have c₂ := (Comparison.commutes_ofHom_trans_iff k₁ hk₁).1
    (((Comparison.ofHom b₁ k₁ hk₁).trans δ').commutes_id)
  have t₁ := l.map_comp_hom e₁ e₂ e₁ e₂' hr c₁ (u := 𝟙 B) (v := v) (by simp) (by simpa using hv)
  have t₂ := l.map_comp_hom e₁ e₂' e₁' e₂' hr c₂ (u := u) (v := 𝟙 A') (by simpa using hu) (by simp)
  have t : δ.trans (Comparison.ofHom b₂ k₂ hk₂) = (Comparison.ofHom b₁ k₁ hk₁).trans δ' := by
    refine (hl e₁ e₂').injective ?_
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at t₁ t₂
    exact t₁.trans (h.symm.trans t₂)
  rw [t] at c₁
  simpa using (Comparison.commutes_ofHom_trans_iff k₁ hk₁).1 c₁

/-- **Natural maps of sheaves are natural comparisons**, and maps to the modules of one family are
comparisons with those of the other one. -/
theorem exists_moduleComparisons {𝒞₁ 𝒞₂ : Type*} [Category* 𝒞₁] [Category* 𝒞₂] {N₁ : ℳ₁ n ⥤ 𝒴₁}
    {N₂ : ℳ₂ n ⥤ 𝒴₂} (h₁ : N₁ ⋙ f₁ = T₁.module n) (h₂ : N₂ ⋙ f₂ = T₂.module n)
    (hN₁ : ∀ {B B' : ℳ₁ n} (u : B ⟶ B'),
      P₁.IsHomLift (𝟙 (PlainOperator.moduleObject.{u + 1} n)) (N₁.map u))
    (hN₂ : ∀ {A A' : ℳ₂ n} (v : A ⟶ A'),
      P₂.IsHomLift (𝟙 (PlainOperator.moduleObject.{u + 1} n)) (N₂.map v))
    {E₁ : 𝒞₁ ⥤ ℳ₁ n} [E₁.Full] [E₁.Faithful] {E₂ : 𝒞₂ ⥤ ℳ₂ n} {G : 𝒞₂ ⥤ 𝒞₁}
    (i : G ⋙ E₁ ⋙ I₁ n ≅ E₂ ⋙ I₂ n ⋙ colourPullback (F n)) :
    ∃ ε : ∀ T, Comparison R₁ R₂ moduleOutputs ((E₁ ⋙ N₁).obj (G.obj T)) ((E₂ ⋙ N₂).obj T),
      (∀ {S T : 𝒞₂} (f : S ⟶ T),
        (ε S).Commutes (ε T) ((E₁ ⋙ N₁).map (G.map f)) ((E₂ ⋙ N₂).map f)) ∧
      (∀ {S : 𝒞₁} {T : 𝒞₂} (d : Comparison R₁ R₂ moduleOutputs ((E₁ ⋙ N₁).obj S)
        ((E₂ ⋙ N₂).obj T)), ∃! f : S ⟶ G.obj T, d.Commutes (ε T) ((E₁ ⋙ N₁).map f) (𝟙 _)) ∧
      ∀ T (e₁ : T₁.IsoModule f₁ (E₁.obj (G.obj T)) _) (e₂ : T₂.IsoModule f₂ (E₂.obj T) _),
        IsIso (l.hom (ε T) e₁ e₂) := by
  let n₁ (B : ℳ₁ n) : T₁.IsoModule f₁ B (N₁.obj B) := .ofEq h₁ B
  let n₂ (A : ℳ₂ n) : T₂.IsoModule f₂ A (N₂.obj A) := .ofEq h₂ A
  choose ε hε using fun T => (hl (n₁ (E₁.obj (G.obj T))) (n₂ (E₂.obj T))).surjective (i.hom.app T)
  dsimp only at hε
  have key {S : 𝒞₁} {T T' : 𝒞₂} (d : Comparison R₁ R₂ moduleOutputs ((E₁ ⋙ N₁).obj S)
      ((E₂ ⋙ N₂).obj T)) (f : S ⟶ G.obj T') (g : T ⟶ T') :
      d.Commutes (ε T') ((E₁ ⋙ N₁).map f) ((E₂ ⋙ N₂).map g) ↔
        (I₁ n).map (E₁.map f) ≫ i.hom.app T' = l.hom d (n₁ (E₁.obj S)) (n₂ (E₂.obj T)) ≫
          (colourPullback (F n)).map ((I₂ n).map (E₂.map g)) := by
    rw [← hε]
    exact ⟨fun h => l.map_comp_hom _ _ _ _ hr h (BundleRead.IsoModule.ofEq_comp h₁ _)
      (BundleRead.IsoModule.ofEq_comp h₂ _),
      l.commutes_of_map_comp_hom _ _ _ _ hr hl (hN₁ _) (hN₂ _) (BundleRead.IsoModule.ofEq_comp h₁ _)
      (BundleRead.IsoModule.ofEq_comp h₂ _)⟩
  refine ⟨ε, fun f => (key _ _ _).2 ?_, fun {S T} d => ?_, fun T e₁ e₂ => ?_⟩
  · rw [hε]
    exact i.hom.naturality f
  · have h (f : S ⟶ G.obj T) : d.Commutes (ε T) ((E₁ ⋙ N₁).map f) (𝟙 _) ↔
        (I₁ n).map (E₁.map f) = l.hom d (n₁ (E₁.obj S)) (n₂ (E₂.obj T)) ≫ i.inv.app T := by
      have h := key d f (𝟙 T)
      simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
      exact h.trans (Iso.eq_comp_inv (i.app T)).symm
    obtain ⟨v, hv⟩ := T₁.bijective_map.surjective
      (l.hom d (n₁ (E₁.obj S)) (n₂ (E₂.obj T)) ≫ i.inv.app T)
    obtain ⟨f, rfl⟩ := E₁.map_surjective v
    exact ⟨f, (h f).2 hv, fun f' hf' => E₁.map_injective (T₁.bijective_map.injective
      (((h f').1 hf').trans hv.symm))⟩
  · obtain ⟨a₁, ha₁⟩ := e₁.exists_iso (n₁ _)
    obtain ⟨a₂, ha₂⟩ := e₂.exists_iso (n₂ _)
    have h := l.map_comp_hom e₁ e₂ (n₁ _) (n₂ _) hr (ε T).commutes_id (by simpa using ha₁)
      (by simpa using ha₂)
    rw [hε] at h
    have : IsIso (l.hom (ε T) e₁ e₂ ≫ (colourPullback (F n)).map ((I₂ n).map a₂.hom)) :=
      h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ ((colourPullback (F n)).map ((I₂ n).map a₂.hom))

end Modules

end ComparisonMaps

end SatakeTheory.MainEquivalence
