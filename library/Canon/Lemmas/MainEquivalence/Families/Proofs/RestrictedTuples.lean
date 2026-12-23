import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedTuples
import Canon.Lemmas.MainEquivalence.Families.Proofs.OutputReadings

/-!
# Tuples of sheaves on a part

Tuples of sheaves on objects over an operation with their images restrict to a part of these.  Along
a map of operations an arrow to an inverse image restricts to a square of parts, and may be
universal there.  Maps between the ends of two such arrows are isomorphisms on the part if those of
their sources are.

## Main definitions and results

* `SatakeTheory.MainEquivalence.restrictImaged`: tuples of sheaves on a part.
* `SatakeTheory.MainEquivalence.restrictAlong`: arrows to inverse images, on a part, with
  `SatakeTheory.MainEquivalence.IsUniversalOn`.
* `SatakeTheory.MainEquivalence.IsUniversalOn.isIso_restrict`: maps between the ends of universal
  arrows.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.Operators (ofSymMon)

noncomputable section

/-- Values of equal functors at a map. -/
theorem CategoryTheory.Functor.map_comp_eqToHom_of_eq {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) {X Y : C} (f : X ⟶ Y) : F.map f ≫ eqToHom (Functor.congr_obj h Y) =
      eqToHom (Functor.congr_obj h X) ≫ G.map f := by
  subst h
  simp

/-- **The ends of two universal arrows** are isomorphic if their sources are. -/
theorem LanglandsSpectral.IsUniversalOver.isIso {C C' D : Type*} [Category* C] [Category* C']
    [Category* D] {P : C ⥤ D} {P' : C' ⥤ D} {R : C' ⥤ C} {a b : D} {φ : a ⟶ b} {x₁ x₂ : C}
    {y₁ y₂ : C'} {θ₁ : x₁ ⟶ R.obj y₁} {θ₂ : x₂ ⟶ R.obj y₂} (h₁ : IsUniversalOver P P' R φ (𝟙 b) θ₁)
    (h₂ : IsUniversalOver P P' R φ (𝟙 b) θ₂) (hθ₁ : P.IsHomLift φ θ₁) (hθ₂ : P.IsHomLift φ θ₂)
    {c : x₁ ⟶ x₂} (hc : P.IsHomLift (𝟙 a) c) (hc' : IsIso c) {d : y₁ ⟶ y₂}
    (hd : P'.IsHomLift (𝟙 b) d) (e : θ₁ ≫ R.map d = c ≫ θ₂) : IsIso d := by
  have hc₁ : P.IsHomLift (𝟙 a) (inv c) := inferInstance
  have h₃ : P.IsHomLift (φ ≫ 𝟙 b) θ₁ := (Category.comp_id φ).symm ▸ hθ₁
  have h₄ : P.IsHomLift (φ ≫ 𝟙 b) θ₂ := (Category.comp_id φ).symm ▸ hθ₂
  have h₅ : P.IsHomLift (φ ≫ 𝟙 b) (inv c ≫ θ₁) := inferInstance
  obtain ⟨f, ⟨hf, e'⟩, -⟩ := h₂ (inv c ≫ θ₁) h₅
  have hy₁ : P'.obj y₁ = b := IsHomLift.domain_eq P' (𝟙 b) d
  have hy₂ : P'.obj y₂ = b := IsHomLift.domain_eq P' (𝟙 b) f
  refine ⟨f, ?_, ?_⟩
  · refine (h₁ θ₁ h₃).unique ⟨inferInstance, ?_⟩ ⟨IsHomLift.id hy₁, by simp⟩
    rw [R.map_comp, reassoc_of% e, e', IsIso.hom_inv_id_assoc]
  · refine (h₂ θ₂ h₄).unique ⟨inferInstance, ?_⟩ ⟨IsHomLift.id hy₂, by simp⟩
    rw [R.map_comp, reassoc_of% e', e, IsIso.inv_hom_id_assoc]

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {ρ σ : Operation π} {S T : ClassicalPrestack k}

/-- **Tuples of sheaves on objects with their images, on a part** of these. -/
@[reducible] def restrictImaged
    (j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory) :
    ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (valueTensor S.deRham).total).HomotopyCategory :=
  mapHo (pullValues (deRhamMap j))

/-- Restrictions keep the positions. -/
theorem isHomLift_restrictImaged
    {j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
    {a b : FinPtd.{u + 1}} {f : a ⟶ b}
    {x y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory} {φ : x ⟶ y}
    (h : (imagedIndex hlift hfac ρ).IsHomLift f φ) :
    (valuePositions S.deRham).IsHomLift f ((restrictImaged j).map φ) := by
  have hj : restrictImaged j ⋙ valuePositions S.deRham = imagedIndex hlift hfac ρ :=
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap j))).over_eq
  have h' : (restrictImaged j ⋙ valuePositions S.deRham).IsHomLift f φ := hj ▸ h
  exact isHomLift_map_of_comp _ _ f φ

variable {o : ρ ⟶ σ} {j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
  {t : T.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac σ).toBasedCategory}
  {r : S.toBasedCategory ⥤ᵇ T.toBasedCategory} (w : j.comp (imagedAlong o) = r.comp t)

include w in
/-- Restrictions of inverse images along a square that commutes. -/
theorem pullImaged_restrictImaged : pullImaged o ⋙ restrictImaged j =
    restrictImaged t ⋙ mapHo (pullValues (deRhamMap r)) := by
  have h₁ := pullValues_comp (f := deRhamMap j) (g := deRhamMap (imagedAlong o))
    (h := deRhamMap (j.comp (imagedAlong o))) (deRhamMap_comp' j _).symm
  have h₂ := pullValues_comp (f := deRhamMap r) (g := deRhamMap t)
    (h := deRhamMap (r.comp t)) (deRhamMap_comp' r t).symm
  exact h₁.trans ((congrArg (fun f => mapHo (pullValues (deRhamMap f))) w).trans h₂.symm)

/-- **Arrows to inverse images, on a part.** -/
def restrictAlong {X : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}
    {Y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory}
    (θ : X ⟶ (pullImaged o).obj Y) : (restrictImaged j).obj X ⟶
      (mapHo (pullValues (deRhamMap r))).obj ((restrictImaged t).obj Y) :=
  (restrictImaged j).map θ ≫ eqToHom (Functor.congr_obj (pullImaged_restrictImaged w) Y)

/-- **An arrow to an inverse image is universal on a part.** -/
def IsUniversalOn {a b : FinPtd.{u + 1}} (φ : a ⟶ b)
    {X : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}
    {Y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory}
    (θ : X ⟶ (pullImaged o).obj Y) : Prop :=
  IsUniversalOver (valuePositions S.deRham) (valuePositions T.deRham)
    (mapHo (pullValues (deRhamMap r))) φ (𝟙 b) (restrictAlong w θ)

variable {w} in
/-- **Maps between the ends of two universal arrows** are isomorphisms on the part if those of their
sources are. -/
theorem IsUniversalOn.isIso_restrict {a b : FinPtd.{u + 1}} {φ : a ⟶ b}
    {X₁ X₂ : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}
    {Y₁ Y₂ : ((SSet.truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory}
    {θ₁ : X₁ ⟶ (pullImaged o).obj Y₁} {θ₂ : X₂ ⟶ (pullImaged o).obj Y₂}
    (h₁ : IsUniversalOn w φ θ₁) (h₂ : IsUniversalOn w φ θ₂)
    (hθ₁ : (imagedIndex hlift hfac ρ).IsHomLift φ θ₁)
    (hθ₂ : (imagedIndex hlift hfac ρ).IsHomLift φ θ₂) {c : X₁ ⟶ X₂}
    (hc : (imagedIndex hlift hfac ρ).IsHomLift (𝟙 a) c) (hc' : IsIso ((restrictImaged j).map c))
    {d : Y₁ ⟶ Y₂} (hd : (imagedIndex hlift hfac σ).IsHomLift (𝟙 b) d)
    (e : θ₁ ≫ (pullImaged o).map d = c ≫ θ₂) : IsIso ((restrictImaged t).map d) := by
  have key {X : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}
      {Y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory}
      {θ : X ⟶ (pullImaged o).obj Y} (h : (imagedIndex hlift hfac ρ).IsHomLift φ θ) :
      (valuePositions S.deRham).IsHomLift φ (restrictAlong w θ) :=
    @IsHomLift.eqToHom_comp_lift _ _ _ _ _ _ _ _ _ _ _ (isHomLift_restrictImaged (j := j) h) _ _
  refine IsUniversalOver.isIso h₁ h₂ (key hθ₁) (key hθ₂) (isHomLift_restrictImaged hc) hc'
    (isHomLift_restrictImaged hd) ?_
  have h := congrArg (restrictImaged j).map e
  rw [Functor.map_comp, Functor.map_comp] at h
  have h' := Functor.map_comp_eqToHom_of_eq (pullImaged_restrictImaged w) d
  exact (Category.assoc _ _ _).trans ((_ ≫= h'.symm).trans ((Category.assoc _ _ _).symm.trans
    ((h =≫ _).trans (Category.assoc _ _ _))))

end SatakeTheory.MainEquivalence

end
