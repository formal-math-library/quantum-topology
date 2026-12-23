import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedEquivalences
import Canon.Lemmas.MainEquivalence.Families.Proofs.PairedIsomorphisms
import Canon.Lemmas.MainEquivalence.Families.Proofs.RestrictedTuples
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.StrictParts

/-!
# Inverse images of isomorphisms on a part

A map of tuples of sheaves that is an isomorphism on a part of the objects with their images has an
inverse image that is one on each part that goes there.  Where the objects correspond along the map
of operations the converse holds.  So it is with comparisons of readings at an operation and at a
part of it.

## Main results

* `SatakeTheory.MainEquivalence.isIso_restrict_pullImaged`,
  `SatakeTheory.MainEquivalence.isIso_restrict_of_pullImaged`: inverse images of maps.
* `SatakeTheory.MainEquivalence.Comparison.isIso_restrict_along`,
  `SatakeTheory.MainEquivalence.Comparison.isIso_restrict_of_along`: comparisons of readings.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry LanglandsSpectral _root_.MainEquivalence
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPoints restrictPointsι
  isWeakEquivalence_fibre_deRhamMap)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

/-- **Points of a prestack with a property** correspond along an equivalence. -/
theorem SatakeTheory.IsPointEquivalence.restrictedMap {k : Type u} [CommRing k]
    {Z Q : ClassicalPrestack k} {F : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (hF : IsPointEquivalence F) {A : ObjectProperty Z.obj}
    {hA : ∀ {x y : Z.obj}, (x ⟶ y) → A x → A y} {B : ObjectProperty Q.obj}
    {hB : ∀ {x y : Q.obj}, (x ⟶ y) → B x → B y} (h : ∀ z, A z ↔ B (F.obj z)) :
    IsPointEquivalence (restrictedMap (hS := hA) (hT := hB) (q := F) fun z => (h z).1) := by
  refine ⟨fun x y => ⟨fun f g e => A.hom_ext ((hF.1 _ _).1 (congrArg (·.hom) e)), fun f => ?_⟩,
    fun y => ?_⟩
  · obtain ⟨g, hg⟩ := (hF.1 _ _).2 f.hom
    exact ⟨A.homMk g, B.hom_ext hg⟩
  · obtain ⟨x, f, hf⟩ := hF.2 y.obj
    have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ f (R := Q.p.obj y.obj)
    exact ⟨⟨x, (h x).2 (hB (inv f) y.property)⟩, B.homMk f, IsHomLift.of_fac' (B.ι ⋙ Q.p) _ _
      (@IsHomLift.domain_eq _ _ _ _ Q.p _ _ _ _ (𝟙 (Q.p.obj y.obj)) f hf) rfl
        (@IsHomLift.fac' _ _ _ _ Q.p _ _ _ _ (𝟙 (Q.p.obj y.obj)) f hf)⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {ρ σ : Operation π} {o : ρ ⟶ σ}
  {A : ObjectProperty (imagedPrestack q hlift hfac ρ).obj}
  {hA : ∀ {x y : (imagedPrestack q hlift hfac ρ).obj}, (x ⟶ y) → A x → A y}
  {B : ObjectProperty (imagedPrestack q hlift hfac σ).obj}
  {hB : ∀ {x y : (imagedPrestack q hlift hfac σ).obj}, (x ⟶ y) → B x → B y}
  {x y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory} {f : x ⟶ y}

/-- **Maps that are isomorphisms on a part** are isomorphisms on each smaller one. -/
theorem isIso_restrict_of_le {S T : ObjectProperty (imagedPrestack q hlift hfac σ).obj}
    {hS : ∀ {x y : (imagedPrestack q hlift hfac σ).obj}, (x ⟶ y) → S x → S y}
    {hT : ∀ {x y : (imagedPrestack q hlift hfac σ).obj}, (x ⟶ y) → T x → T y} (h : S ≤ T)
    (hf : IsIso ((restrictImaged (restrictPointsι _ T hT)).map f)) :
    IsIso ((restrictImaged (restrictPointsι _ S hS)).map f) :=
  let r := restrictedMap (hS := hS) (hT := hT) (q := BasedFunctor.id _) h
  have e : restrictImaged (restrictPointsι _ T hT) ⋙ mapHo (pullValues (deRhamMap r)) =
      restrictImaged (restrictPointsι _ S hS) :=
    pullValues_comp (deRhamMap_comp' r (restrictPointsι _ T hT)).symm
  (isIso_iff_of_heq (Functor.congr_obj e x) (Functor.congr_obj e y) (Functor.hcongr_hom e f)).1
    (@Functor.map_isIso _ _ _ _ _ _ (mapHo (pullValues (deRhamMap r))) _ hf)

/-- Inverse images of maps, on a part. -/
theorem isIso_restrict_pullImaged_iff (h : ∀ z, A z → B ((imagedAlong o).obj z)) :
    IsIso ((restrictImaged (restrictPointsι _ A hA)).map ((pullImaged o).map f)) ↔
      IsIso ((mapHo (pullValues (deRhamMap (restrictedMap (hS := hA) (hT := hB)
        (q := imagedAlong o) h)))).map ((restrictImaged (restrictPointsι _ B hB)).map f)) :=
  have e := pullImaged_restrictImaged (j := restrictPointsι _ A hA) (t := restrictPointsι _ B hB)
    (r := restrictedMap (q := imagedAlong o) h) (o := o) rfl
  isIso_iff_of_heq (Functor.congr_obj e x) (Functor.congr_obj e y) (Functor.hcongr_hom e f)

/-- **Inverse images of maps that are isomorphisms on a part** are isomorphisms on each part that
goes there. -/
theorem isIso_restrict_pullImaged (h : ∀ z, A z → B ((imagedAlong o).obj z))
    (hf : IsIso ((restrictImaged (restrictPointsι _ B hB)).map f)) :
    IsIso ((restrictImaged (restrictPointsι _ A hA)).map ((pullImaged o).map f)) :=
  (isIso_restrict_pullImaged_iff h).2 (Functor.map_isIso _ _)

/-- **Maps are isomorphisms on a part** if their inverse images are, where the objects
correspond. -/
theorem isIso_restrict_of_pullImaged
    (ho : IsPointEquivalence (imagedAlong (hlift := hlift) (hfac := hfac) o))
    (h : ∀ z, A z ↔ B ((imagedAlong o).obj z))
    (hf : IsIso ((restrictImaged (restrictPointsι _ A hA)).map ((pullImaged o).map f))) :
    IsIso ((restrictImaged (restrictPointsι _ B hB)).map f) := by
  have : (mapHo (pullValues (deRhamMap (restrictedMap (hS := hA) (hT := hB) (q := imagedAlong o)
      fun z => (h z).1)))).IsEquivalence := isEquivalence_hoFunctor_map (isEquivalence_pullValues
    (isWeakEquivalence_fibre_deRhamMap _ fun R _ => (ho.restrictedMap h).isEquivalence_fibre R))
  have := (isIso_restrict_pullImaged_iff (hB := hB) fun z => (h z).1).1 hf
  exact isIso_of_reflects_iso _ (mapHo (pullValues (deRhamMap (restrictedMap (hS := hA) (hT := hB)
    (q := imagedAlong o) fun z => (h z).1))))

section Comparisons

variable {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂} {c : Comparison R₁ R₂ Z x₁ x₂}
  {d : Comparison R₁ R₂ Z y₁ y₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} (hρ : Z ρ) (hσ : Z σ)

omit [CharZero k] in
/-- Comparisons that commute with arrows that are read as isomorphisms are isomorphisms in the same
places. -/
theorem Comparison.Commutes.isIso_map_app_iff (h : c.Commutes d a₁ a₂) {Y Y' : RootTuple ρ}
    {g : Y ⟶ Y'} {h₁ h₂ h₁' h₂' e₁ e₂}
    (i₁ : IsIso ((R₁.read ρ).map (⟨g, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h₁'⟩)))
    (i₂ : IsIso ((R₂.read ρ).map (⟨g, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', y₂, h₂'⟩)))
    {D : Type*} [Category* D] (F : _ ⥤ D) :
    IsIso (F.map (c.app hρ Y h₁ h₂)) ↔ IsIso (F.map (d.app hρ Y' h₁' h₂')) := by
  have e := congrArg F.map (h.map_comp_app hρ g h₁ h₂ h₁' h₂' e₁ e₂)
  rw [F.map_comp, F.map_comp] at e
  have := @Functor.map_isIso _ _ _ _ _ _ F _ i₁
  have := @Functor.map_isIso _ _ _ _ _ _ F _ i₂
  exact ⟨fun _ => IsIso.of_isIso_fac_left e, fun _ => IsIso.of_isIso_fac_right e.symm⟩

variable {Y : RootTuple σ} {h₁ : P₁.obj x₁ = Y.tuple.whole} {h₂ : P₂.obj x₂ = Y.tuple.whole}

omit [CharZero k] in
/-- Comparisons at tuples for a part are inverse images. -/
theorem Comparison.isIso_map_along_iff {D : Type*} [Category* D] (F : _ ⥤ D) :
    IsIso (F.map (c.app hρ ((RootTuple.along o).obj Y) h₁ h₂)) ↔
      IsIso (F.map ((pullImaged o).map (c.app hσ Y h₁ h₂))) :=
  have m₁ := Functor.congr_obj (R₁.moveBase_read o) ⟨Y, x₁, h₁⟩
  have m₂ := Functor.congr_obj (R₂.moveBase_read o) ⟨Y, x₂, h₂⟩
  Iff.of_eq (congrArg (fun a : Arrow _ => IsIso (F.map a.hom)) ((Arrow.mk_eq_mk_iff _ _).2
    ⟨m₁, m₂, (conj_eqToHom_iff_heq _ _ m₁ m₂).2 (c.along hρ hσ o Y h₁ h₂)⟩))

/-- **Comparisons at tuples for a part** are isomorphisms where those at this part are. -/
theorem Comparison.isIso_restrict_along (h : ∀ z, A z → B ((imagedAlong o).obj z))
    (hc : IsIso ((restrictImaged (restrictPointsι _ B hB)).map (c.app hσ Y h₁ h₂))) :
    IsIso ((restrictImaged (restrictPointsι _ A hA)).map
      (c.app hρ ((RootTuple.along o).obj Y) h₁ h₂)) :=
  (isIso_map_along_iff hρ hσ _).2 (isIso_restrict_pullImaged h hc)

/-- **Comparisons at a part** are isomorphisms where those at the whole are, if the objects
correspond. -/
theorem Comparison.isIso_restrict_of_along
    (ho : IsPointEquivalence (imagedAlong (hlift := hlift) (hfac := hfac) o))
    (h : ∀ z, A z ↔ B ((imagedAlong o).obj z))
    (hc : IsIso ((restrictImaged (restrictPointsι _ A hA)).map
      (c.app hρ ((RootTuple.along o).obj Y) h₁ h₂))) :
    IsIso ((restrictImaged (restrictPointsι _ B hB)).map (c.app hσ Y h₁ h₂)) :=
  isIso_restrict_of_pullImaged ho h ((isIso_map_along_iff hρ hσ _).1 hc)

end Comparisons

end SatakeTheory.MainEquivalence

end
