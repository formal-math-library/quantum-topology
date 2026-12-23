import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SheafReadings

/-!
# Comparisons of modules with labels are maps of sheaves if they are maps of readings

Modules with labels are sheaves on spaces with points and are read there.  Comparisons of two
families of such modules that are maps of these readings, and commute there with arrows over maps of
labels, are maps of sheaves.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ReadingMaps`: comparisons as maps of readings.
* `SatakeTheory.MainEquivalence.ReadingMaps.comparisonMaps`: they are maps of sheaves.
* `SatakeTheory.MainEquivalence.ReadingMaps.bijective_hom`: they are all maps of sheaves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement InfinityCat
  InfinityCat.Operators LanglandsSpectral
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace SatakeTheory.MainEquivalence

open BaseSlots (relabelObjects moduleAlone)
open CommonSlots (changeLabels)
open BundleRead (sheafReading)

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

/-- **Comparisons of modules as maps of their readings** on spaces with points. -/
structure ReadingMaps (R₁ : ImagedReadings hlift hfac (P₁ ⋙ PlainOperator.toHecke))
    (R₂ : ImagedReadings hlift hfac (P₂ ⋙ PlainOperator.toHecke)) (f₁ : 𝒴₁ ⥤ 𝒵₁) (f₂ : 𝒴₂ ⥤ 𝒵₂)
    (T₁ : BundleRead S₁ Q₁ Z₁ I₁) (T₂ : BundleRead S₂ Q₂ Z₂ I₂)
    (U : ∀ n, OperatorMap (Z₂ n) (Z₁ n)) where
  /-- The map of readings. -/
  map {n : ℕ} {x₁ : 𝒴₁} {x₂ : 𝒴₂} (δ : Comparison R₁ R₂ moduleOutputs x₁ x₂)
    (h₁ : Q₁.obj (f₁.obj x₁) = moduleObject n) (h₂ : Q₂.obj (f₂.obj x₂) = moduleObject n) :
    (T₁.read n).obj ⟨moduleAlone n, _, h₁⟩ ⟶
      (U n).functor.obj ((T₂.read n).obj ⟨moduleAlone n, _, h₂⟩)
  isHomLift_map {n : ℕ} {x₁ : 𝒴₁} {x₂ : 𝒴₂} (δ : Comparison R₁ R₂ moduleOutputs x₁ x₂)
    (h₁ : Q₁.obj (f₁.obj x₁) = moduleObject n) (h₂ : Q₂.obj (f₂.obj x₂) = moduleObject n) :
    (Z₁ n).IsHomLift (𝟙 (FinPtd.of 1)) (map δ h₁ h₂)
  /-- It commutes with arrows over maps of labels. -/
  comp_map {m n : ℕ} {r : Fin m → Fin n} {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂}
    {δ : Comparison R₁ R₂ moduleOutputs x₁ x₂} {δ' : Comparison R₁ R₂ moduleOutputs y₁ y₂}
    {b₁ : x₁ ⟶ y₁} {b₂ : x₂ ⟶ y₂} (_ : δ.Commutes δ' b₁ b₂) {h₁ h₂ k₁ k₂}
    (hb₁ : Q₁.IsHomLift (changeLabels r).1 (f₁.map b₁))
    (hb₂ : Q₂.IsHomLift (changeLabels r).1 (f₂.map b₂))
    {c : (T₁.read n).obj ((relabelObjects Q₁ r).obj ⟨moduleAlone m, _, h₁⟩) ⟶
      (U n).functor.obj ((T₂.read n).obj ((relabelObjects Q₂ r).obj ⟨moduleAlone m, _, h₂⟩))}
    (_ : c ≍ (T₁.pull r).functor.map (map δ h₁ h₂)) :
    (T₁.read n).map (⟨BaseSlots.changeLabels r, f₁.map b₁, hb₁⟩ :
        (relabelObjects Q₁ r).obj ⟨moduleAlone m, _, h₁⟩ ⟶ ⟨moduleAlone n, _, k₁⟩) ≫ map δ' k₁ k₂ =
      c ≫ (U n).functor.map ((T₂.read n).map (⟨BaseSlots.changeLabels r, f₂.map b₂, hb₂⟩ :
        (relabelObjects Q₂ r).obj ⟨moduleAlone m, _, h₂⟩ ⟶ ⟨moduleAlone n, _, k₂⟩))

namespace BundleRead.IsoModule

variable {𝒴 𝒵 : Type*} [Category* 𝒴] [Category* 𝒵] {P : 𝒵 ⥤ HeckeActionOperad.{u + 1}}
  {S : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (S.space n)}
  {T : BundleRead S P Z I} {f : 𝒴 ⥤ 𝒵} {n : ℕ} {M : ℳ n} {x : 𝒴} (e : T.IsoModule f M x)

include e in
theorem obj_eq : P.obj (f.obj x) = moduleObject n :=
  have := e.isHomLift_iso
  IsHomLift.domain_eq P (𝟙 (moduleObject.{u + 1} n)) e.iso.hom

/-- The reading of the object is that of the module. -/
def readIso :
    (T.read n).obj ⟨moduleAlone n, f.obj x, e.obj_eq⟩ ≅ (T.read n).obj ((T.point n).obj M) :=
  have := isIso_toPoint e.obj_eq e.iso e.isHomLift_iso
  (T.read n).mapIso (asIso (toPoint e.obj_eq e.iso e.isHomLift_iso))

theorem isHomLift_readIso : (Z n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) e.readIso.hom := by
  have h := T.isHomLift_read (toPoint e.obj_eq e.iso e.isHomLift_iso)
  have h' : HeckeActionOperad.toFinPtd.map ((BaseSlots.forget.{u} (Fin n)).map
    (toPoint e.obj_eq e.iso e.isHomLift_iso).base) = 𝟙 (FinPtd.of.{u + 1} 1) :=
      HeckeActionOperad.toFinPtd.map_id _
  exact h' ▸ h

theorem isHomLift_map {m : ℕ} {N : ℳ m} {y : 𝒴} (e' : T.IsoModule f N y)
    {φ : moduleObject.{u + 1} n ⟶ moduleObject m} {g : (T.module n).obj M ⟶ (T.module m).obj N}
    (hg : P.IsHomLift φ g) {b : x ⟶ y} (w : e.iso.hom ≫ g = f.map b ≫ e'.iso.hom) :
    P.IsHomLift φ (f.map b) := by
  have := e.isHomLift_iso
  have := e'.isHomLift_iso
  rw [← Iso.comp_inv_eq] at w
  rw [← w]
  infer_instance

end BundleRead.IsoModule

namespace ReadingMaps

variable {R₁ : ImagedReadings hlift hfac (P₁ ⋙ PlainOperator.toHecke)}
  {R₂ : ImagedReadings hlift hfac (P₂ ⋙ PlainOperator.toHecke)} {f₁ : 𝒴₁ ⥤ 𝒵₁} {f₂ : 𝒴₂ ⥤ 𝒵₂}
  {T₁ : BundleRead S₁ Q₁ Z₁ I₁} {T₂ : BundleRead S₂ Q₂ Z₂ I₂} {U : ∀ n, OperatorMap (Z₂ n) (Z₁ n)}
  (ρ : ReadingMaps R₁ R₂ f₁ f₂ T₁ T₂ U) {F : ∀ n, S₁.space n ⟶ S₂.space n}
  (hU : ∀ n, (T₂.sheaf n).functor ⋙ (U n).functor =
    (ofSymMon (isSymmetricMonoidalFunctor_pullback (F n))).functor ⋙ (T₁.sheaf n).functor)
  {n : ℕ} {x₁ : 𝒴₁} {x₂ : 𝒴₂} (δ : Comparison R₁ R₂ moduleOutputs x₁ x₂) {B : ℳ₁ n} {A : ℳ₂ n}
  (e₁ : T₁.IsoModule f₁ B x₁) (e₂ : T₂.IsoModule f₂ A x₂)

/-- The map of readings, at the readings of the modules. -/
abbrev atModules : (T₁.read n).obj ((T₁.point n).obj B) ⟶
    (U n).functor.obj ((T₂.read n).obj ((T₂.point n).obj A)) :=
  e₁.readIso.inv ≫ ρ.map δ e₁.obj_eq e₂.obj_eq ≫ (U n).functor.map e₂.readIso.hom

theorem isHomLift_atModules : (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (ρ.atModules δ e₁ e₂) := by
  have h₁ := e₁.isHomLift_readIso
  have h₂ := ρ.isHomLift_map δ e₁.obj_eq e₂.obj_eq
  have h₃ := LanglandsTheory.Hecke.isHomLift_map (U n).over_eq e₂.isHomLift_readIso
  infer_instance

/-- **The map of sheaves** of a comparison. -/
def hom : (I₁ n).obj B ⟶ (colourPullback (F n)).obj ((I₂ n).obj A) :=
  (BundleRead.existsUnique_sheafReading hU (ρ.isHomLift_atModules δ e₁ e₂)).choose

theorem sheafReading_hom : sheafReading hU (ρ.hom hU δ e₁ e₂) = ρ.atModules δ e₁ e₂ :=
  (BundleRead.existsUnique_sheafReading hU (ρ.isHomLift_atModules δ e₁ e₂)).choose_spec.1

theorem readIso_comp_hom : e₁.readIso.hom ≫ sheafReading hU (ρ.hom hU δ e₁ e₂) =
    ρ.map δ e₁.obj_eq e₂.obj_eq ≫ (U n).functor.map e₂.readIso.hom := by
  rw [sheafReading_hom]
  exact e₁.readIso.hom_inv_id_assoc _

variable (hU' : ∀ {m n : ℕ} (r : Fin m → Fin n),
    (T₂.pull r).functor ⋙ (U n).functor = (U m).functor ⋙ (T₁.pull r).functor)

include hU' in
theorem relabel_read_eq {m : ℕ} {r : Fin m → Fin n} (z) :
    (U n).functor.obj ((T₂.read n).obj ((relabelObjects Q₂ r).obj z)) =
      (T₁.pull r).functor.obj ((U m).functor.obj ((T₂.read m).obj z)) :=
  (congrArg (U n).functor.obj (Functor.congr_obj (T₂.relabel_read r) z)).trans
    (Functor.congr_obj (hU' r) _)

/-- **Maps of readings are maps of sheaves.** -/
def comparisonMaps : ComparisonMaps R₁ R₂ f₁ f₂ T₁ T₂ F where
  hom := ρ.hom hU
  comp_hom {m n r} hr {x₁ y₁ x₂ y₂ δ δ' b₁ b₂} hδ {B A B' A'} e₁ e₂ e₁' e₂' {g₁ g₂} hg₁ hg₂
      w₁ w₂ := by
    have hb₁ := e₁.isHomLift_map e₁' hg₁ w₁
    have hb₂ := e₂.isHomLift_map e₂' hg₂ w₂
    let c := eqToHom (Functor.congr_obj (T₁.relabel_read r) ⟨moduleAlone m, _, e₁.obj_eq⟩) ≫
      (T₁.pull r).functor.map (ρ.map δ e₁.obj_eq e₂.obj_eq) ≫
        eqToHom (relabel_read_eq hU' ⟨moduleAlone m, _, e₂.obj_eq⟩).symm
    have hc : c ≍ (T₁.pull r).functor.map (ρ.map δ e₁.obj_eq e₂.obj_eq) :=
      (CategoryTheory.eqToHom_comp_heq _ _).trans (CategoryTheory.comp_eqToHom_heq _ _)
    exact BundleRead.sheafHom_comp_of_square (U := fun n => (U n).functor) hU hr hg₁ hg₂ (hU' r) hc
      hb₁ hb₂ (ρ.comp_map hδ hb₁ hb₂ hc) (ρ.readIso_comp_hom hU δ e₁ e₂)
        (ρ.readIso_comp_hom hU δ' e₁' e₂') w₁ w₂

theorem isHomLift_sheafReading (s : (I₁ n).obj B ⟶ (colourPullback (F n)).obj ((I₂ n).obj A)) :
    (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (sheafReading hU s) := by
  have := LanglandsTheory.Hecke.isHomLift_map (T₁.sheaf n).over_eq s.2
  exact inferInstanceAs ((Z₁ n).IsHomLift _ (eqToHom _ ≫ (T₁.sheaf n).functor.map s.1 ≫ eqToHom _))

theorem hom_eq_iff {s : (I₁ n).obj B ⟶ (colourPullback (F n)).obj ((I₂ n).obj A)} :
    ρ.hom hU δ e₁ e₂ = s ↔ ρ.map δ e₁.obj_eq e₂.obj_eq =
      e₁.readIso.hom ≫ sheafReading hU s ≫ ((U n).functor.mapIso e₂.readIso).inv := by
  have h := ρ.readIso_comp_hom hU δ e₁ e₂
  constructor
  · rintro rfl
    rw [← Category.assoc, h]
    exact (((U n).functor.mapIso e₂.readIso).comp_inv_eq.2 rfl).symm
  · intro e
    refine (BundleRead.existsUnique_sheafReading hU (isHomLift_sheafReading hU s)).unique ?_ rfl
    rw [e, Category.assoc, Category.assoc] at h
    exact (cancel_epi _).1 (h.trans (congrArg _ ((congrArg (_ ≫ ·)
      ((U n).functor.mapIso e₂.readIso).inv_hom_id).trans (Category.comp_id _))))

/-- **All maps of sheaves** come from one comparison when all maps of readings do. -/
theorem bijective_hom (h : ∀ {g}, (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) g →
    ∃! δ, ρ.map δ e₁.obj_eq e₂.obj_eq = g) : Function.Bijective fun δ => ρ.hom hU δ e₁ e₂ := by
  refine (Function.bijective_iff_existsUnique _).2 fun s => ?_
  have h₁ := e₁.isHomLift_readIso
  have h₂ := isHomLift_sheafReading hU s
  have h₃ : (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) ((U n).functor.mapIso e₂.readIso).hom :=
    LanglandsTheory.Hecke.isHomLift_map (U n).over_eq e₂.isHomLift_readIso
  obtain ⟨δ, hδ, hu⟩ := h (g := e₁.readIso.hom ≫ sheafReading hU s ≫
    ((U n).functor.mapIso e₂.readIso).inv) inferInstance
  exact ⟨δ, (ρ.hom_eq_iff hU δ e₁ e₂).2 hδ, fun δ' h' => hu δ' ((ρ.hom_eq_iff hU δ' e₁ e₂).1 h')⟩

end ReadingMaps

end SatakeTheory.MainEquivalence

end
