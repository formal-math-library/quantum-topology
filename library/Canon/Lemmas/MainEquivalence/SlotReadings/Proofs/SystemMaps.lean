import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemLabels

/-!
# Maps of modules with other labels as maps of sheaves

Modules with labels are read as sheaves on local systems with points.  A map to a module with other
labels is read as a map from the pullback of the sheaf.

## Main results

* `SatakeTheory.MainEquivalence.SystemReading.labelHom_comp_eq`: squares of maps.
* `SatakeTheory.MainEquivalence.SystemReading.exists_iso_relabel_comp`: natural maps.
* `SatakeTheory.MainEquivalence.SystemReading.exists_relabelled_hom`: arrows after a change of labels.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence.SystemReading

open CommonSlots SystemOp

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading hm X W P' O} {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z} {m n : ℕ}
  {φ : Fin m → Fin n} {A A' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m)))}
  {B B' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}

/-- Squares of maps of modules give squares of their maps of sheaves. -/
theorem labelHom_comp_eq {f : (T.module m).obj A ⟶ (T.module n).obj B}
    (hf : P.IsHomLift (changeLabels φ).1 f) {f' : (T.module m).obj A' ⟶ (T.module n).obj B'}
    (hf' : P.IsHomLift (changeLabels φ).1 f') {r : A ⟶ A'} {s : B ⟶ B'}
    (h : f ≫ (T.module n).map s = (T.module m).map r ≫ f') :
    labelHom hf ≫ s = (systemRelabel φ).map r ≫ labelHom hf' := by
  have key {A₁ A₂ B₁ B₂} {g : (T.module m).obj A₁ ⟶ (T.module n).obj B₁}
      (hg : P.IsHomLift (changeLabels φ).1 g) {g' : (T.module m).obj A₂ ⟶ (T.module n).obj B₂}
      (hg' : P.IsHomLift (changeLabels φ).1 g') {r s}
      (e : (T.module m).map r ≫ g ≫ (T.module n).map s = g') :
      labelHom hg' = (systemRelabel φ).map r ≫ labelHom hg ≫ s := by
    subst e
    exact labelHom_map_comp_map hg r s hg'
  have hg := hf.comp_right_id (T.isHomLift_module s)
  have e₁ := key hf hg (r := 𝟙 A) (s := s) (by
    rw [CategoryTheory.Functor.map_id, Category.id_comp])
  have e₂ := key hf' hg (r := r) (s := 𝟙 B') (by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, h])
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at e₁
  rw [Category.comp_id] at e₂
  exact e₁.symm.trans e₂

/-- Modules that come from modules with other labels are read as pullbacks. -/
theorem exists_iso_relabel {N : 𝒴} {f : (T.module m).obj A ⟶ N}
    (hf : P.IsStronglyCocartesian (changeLabels φ).1 f) :
    ∃ (j : N ≅ (T.module n).obj ((systemRelabel φ).obj A))
      (_ : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) j.hom)
      (h : P.IsHomLift (changeLabels φ).1 (f ≫ j.hom)), labelHom h = 𝟙 _ := by
  obtain ⟨B, j, hj⟩ := T.exists_iso (@IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ _ _ hf.toIsHomLift)
  have h := hf.comp_right_id (U := moduleObject n) (.of_iso _ _ j)
  have := isIso_labelHom h
  have hj' := hj.comp_right_id (T.isHomLift_module (inv (labelHom h.toIsHomLift)))
  refine ⟨j ≪≫ (T.module n).mapIso (asIso (labelHom h.toIsHomLift)).symm, hj',
    hf.toIsHomLift.comp_right_id hj', ?_⟩
  have e := labelHom_comp_eq h.toIsHomLift (hf.toIsHomLift.comp_right_id hj') (r := 𝟙 A)
    (s := inv (labelHom h.toIsHomLift)) (by
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc])
  rw [IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp] at e
  exact e.symm

/-- **Natural maps of modules** that come from modules with other labels. -/
theorem exists_iso_relabel_comp {𝒦 : Type*} [Category* 𝒦]
    {D : 𝒦 ⥤ ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m)))}
    {D' : 𝒦 ⥤ ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    (σ : D ⋙ T.module m ⟶ D' ⋙ T.module n)
    (hσ : ∀ x, P.IsStronglyCocartesian (changeLabels φ).1 (σ.app x)) :
    ∃ γ : D ⋙ systemRelabel φ ≅ D', ∀ x, γ.hom.app x = labelHom (hσ x).toIsHomLift := by
  have (x : 𝒦) := isIso_labelHom (hσ x)
  exact ⟨NatIso.ofComponents (fun x => asIso (labelHom (hσ x).toIsHomLift)) fun f =>
    (labelHom_comp_eq _ _ (σ.naturality f).symm).symm, fun _ => rfl⟩

variable {𝒲 𝒵 : Type*} [Category* 𝒲] [Category* 𝒵] {P₁ : 𝒲 ⥤ PlainOperator.{u + 1}}
  {P₂ : 𝒵 ⥤ PlainOperator.{u + 1}} {S : 𝒲 ⥤ 𝒵} {F : 𝒵 ⥤ 𝒴}

/-- **Arrows of modules after a change of labels**, with their maps of sheaves. -/
theorem exists_relabelled_hom (hS : KeepsLifts P₁ P₂ (𝟭 _) S)
    (hF : KeepsLifts P₂ P PlainOperator.toHecke F)
    {f : PlainOperator.moduleObject.{u + 1} m ⟶ PlainOperator.moduleObject n}
    (hf : PlainOperator.toHecke.map f = (changeLabels φ).1) {N₀ N₁ : 𝒲} {a : N₀ ⟶ N₁}
    (ha : P₁.IsStronglyCocartesian f a) {N₀' : 𝒵}
    (hN : ∃ (N₁' : 𝒵) (b : N₀' ⟶ N₁'), P₂.IsStronglyCocartesian f b) {ν₀ : S.obj N₀ ⟶ N₀'}
    (hν₀ : P₂.IsHomLift (𝟙 (PlainOperator.moduleObject m)) ν₀)
    {D₀ D₀' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m)))}
    {D₁ : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    {i₀ : (S ⋙ F).obj N₀ ≅ (T.module m).obj D₀} {j₀ : F.obj N₀' ≅ (T.module m).obj D₀'}
    (hj₀ : P.IsHomLift (𝟙 (moduleObject.{u + 1} m)) j₀.hom)
    {i₁ : (S ⋙ F).obj N₁ ≅ (T.module n).obj D₁}
    (hi₁ : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) i₁.hom) {κ : D₀ ⟶ D₀'}
    (hκ : i₀.hom ≫ (T.module m).map κ = F.map ν₀ ≫ j₀.hom)
    (h : P.IsHomLift (changeLabels φ).1 (i₀.inv ≫ (S ⋙ F).map a ≫ i₁.hom)) :
    ∃ (N₁' : 𝒵) (b : N₀' ⟶ N₁') (ν₁ : S.obj N₁ ⟶ N₁') (β : D₁ ⟶ (systemRelabel φ).obj D₀')
      (j₁ : F.obj N₁' ≅ (T.module n).obj ((systemRelabel φ).obj D₀')),
      P₂.IsStronglyCocartesian f b ∧ P₂.IsHomLift (𝟙 (PlainOperator.moduleObject n)) ν₁ ∧
      P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) j₁.hom ∧ S.map a ≫ ν₁ = ν₀ ≫ b ∧
      i₁.hom ≫ (T.module n).map β = F.map ν₁ ≫ j₁.hom ∧
      labelHom h ≫ β = (systemRelabel φ).map κ := by
  obtain ⟨N₁', b, hb⟩ := hN
  have hj₀' := @IsHomLift.lift_id_inv _ _ _ _ _ _ _ _ j₀ hj₀
  have hi₁' := @IsHomLift.lift_id_inv _ _ _ _ _ _ _ _ i₁ hi₁
  have hb' := hF.isStronglyCocartesian hb
  rw [hf] at hb'
  obtain ⟨j₁, hj₁, hb₂, hb₃⟩ := T.exists_iso_relabel (f := j₀.inv ≫ F.map b)
    (hb'.comp_left_id (@Functor.IsStronglyCocartesian.of_iso _ _ _ _ _ _ _ _ _ (𝟙 _) j₀.symm hj₀'))
  obtain ⟨ν₁, ⟨hν₁, hν₂⟩, -⟩ := (hS.isStronglyCocartesian ha).existsUnique_comp
    (Category.comp_id _) (hb.toIsHomLift.comp_left_id hν₀)
  obtain ⟨β, hβ, -⟩ := T.existsUnique (φ := i₁.inv ≫ F.map ν₁ ≫ j₁.hom)
    ((hj₁.comp_left_id (hF.isHomLift hν₁)).comp_left_id hi₁')
  refine ⟨N₁', b, ν₁, β, j₁, hb, hν₁, hj₁, hν₂, by rw [hβ, i₁.hom_inv_id_assoc], ?_⟩
  have e : i₀.inv ≫ F.map (S.map a) ≫ F.map ν₁ = (T.module m).map κ ≫ j₀.inv ≫ F.map b := by
    rw [← F.map_comp, hν₂, F.map_comp, Iso.inv_comp_eq, reassoc_of% hκ, j₀.hom_inv_id_assoc]
  have h₁ := labelHom_comp_eq h hb₂ (r := κ) (s := β) (by
    rw [hβ]
    simp only [Category.assoc, i₁.hom_inv_id_assoc, Functor.comp_map, reassoc_of% e])
  rwa [hb₃, Category.comp_id] at h₁

end SatakeTheory.MainEquivalence.SystemReading

end
