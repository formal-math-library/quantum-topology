/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Image
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FibreCup
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FibreDegrees
import Canon.Lemmas.SatakeTheory.LoopCoproduct.GysinTransfer
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseConstant

/-!
# Classes on the image of a closed immersion

Let `g : Y ⟶ X` be a closed immersion of smooth varieties, of any codimensions, with a fundamental
family `Γ`. A class `y` on the image of a closed subset of `Y` is given by classes `w l` on the
subset: when `y` annihilates the Gysin classes of a class `z`, every `w l` annihilates `z`, and when
all `w l` restrict to zero on a smaller closed subset, `y` restricts to zero on its image.

## Main results

* `SatakeTheory.gysinBijective_of_holonomicOn`
* `SatakeTheory.exists_classes_of_image`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace
open ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsSeparated X.hom]
  [IsSeparated Y.hom] {g : Y ⟶ X} [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] [IsClosedImmersion g.left]

/-- The direct image of a holonomic complex on a closed subset is one on its image. -/
theorem holonomicOn_image {W : Closeds Y.left} {Z : Closeds X.left} (h : ∀ y ∈ W, g.left y ∈ Z)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hK : holonomicOn Y W K) :
    holonomicOn X Z ((pushforwardDModule g).mapDerivedCategory.obj K) := by
  refine ⟨boundedHomologyIn_mapDerivedCategory (pushforwardDModule g) (fun M hM => ?_) hK.1,
    supportOutside_map (U := W.compl) (fun x hx hxW => hx (h x hxW)) hK.2⟩
  let Y' : SmoothVariety k := ⟨Y, ‹_›, inferInstance, inferInstance⟩
  let X' : SmoothVariety k := ⟨X, ‹_›, inferInstance, inferInstance⟩
  let g' : Y' ⟶ X' := ObjectProperty.homMk g
  have : IsClosedImmersion (toSchemeHom g') := ‹IsClosedImmersion g.left›
  exact LanglandsSatake.isHolonomicDModule_pushforward g' hM

omit [IsAlgClosed k] [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- Maps from the constant sheaf on a closed subset to the shifts of a holonomic complex on it are
those from the structure sheaf. -/
theorem IsConstantComplex.bijective_shiftedHom {Z : Closeds X.left}
    {K N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {t : (singleFunctor _ 0).obj (structureModule X) ⟶ K} (ht : IsConstantComplex Z t)
    (hN : holonomicOn X Z N) (i : ℤ) : Function.Bijective fun g : ShiftedHom K N i => t ≫ g := by
  obtain ⟨_, _⟩ := isTriangulated_holonomicOn X Z
  exact (Function.bijective_iff_existsUnique _).2 (ht.2 _ ((holonomicOn X Z).le_shift i _ hN))

omit [IsAlgClosed k] [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsSeparated X.hom]
  [IsSeparated Y.hom] in
/-- A holonomic complex on the image of a closed subset is the image of one on the subset. -/
theorem exists_iso_of_holonomicOn_image {W : Closeds Y.left} {Z : Closeds X.left}
    (hZ : (Z : Set X.left) = g.left '' W)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : holonomicOn X Z N) : ∃ L, holonomicOn Y W L ∧
      Nonempty ((pushforwardDModule g).mapDerivedCategory.obj L ≅ N) :=
  exists_iso_image_on W.isClosed Z.isClosed hZ hN

variable {Γ : ∀ c, Ext (structureModule X) ((pushforwardDModule g).obj (structureModule Y)) c}
  (hΓ : ∀ M, Function.Bijective fun x : ∀ l, Ext (structureModule Y) M l =>
    gradedComp Γ (gradedMap (pushforwardDModule g) x)) {s : Finset ℕ} (hs : ∀ c ∉ s, Γ c = 0)

omit [IsAlgClosed k] [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsSeparated X.hom]
  [IsSeparated Y.hom] [IsClosedImmersion g.left] in
include hΓ hs in
/-- The Gysin map of a fundamental family is bijective on holonomic complexes. -/
theorem gysinBijective_of_holonomicOn {W : Closeds Y.left}
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicOn Y W N) :
    gysinBijective (pushforwardDModule g).mapDerivedCategory s
      (fun c => derivedClass (pushforwardDModule g) (Γ c)) N :=
  prop_of_holonomicOn _ (fun M _ _ => gysinBijective_single _ hs (hΓ M)) hN

variable {W W' : Closeds Y.left} {Z Z' : Closeds X.left} (hZ : ∀ y ∈ W, g.left y ∈ Z)
  (hZ' : (Z' : Set X.left) = g.left '' W') (hW : W' ≤ W)
  {K₀ K₀' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
  {t₀ : (singleFunctor _ 0).obj (structureModule Y) ⟶ K₀}
  {t₀' : (singleFunctor _ 0).obj (structureModule Y) ⟶ K₀'} (ht₀ : IsConstantComplex W t₀)
  (ht₀' : IsConstantComplex W' t₀') {ρ₀ : K₀ ⟶ K₀'} (h₀ : t₀ ≫ ρ₀ = t₀')
  {K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
  {t : (singleFunctor _ 0).obj (structureModule X) ⟶ K}
  {t' : (singleFunctor _ 0).obj (structureModule X) ⟶ K'} (ht : IsConstantComplex Z t)
  (ht' : IsConstantComplex Z' t') {r : K ⟶ K'} (h : t ≫ r = t')

include hΓ hs hZ hZ' hW ht₀ ht₀' h₀ ht ht' h in
/-- **Classes on the image of a closed subset** are given by classes on the subset, which annihilate
the classes whose Gysin classes they annihilate and restrict to zero only if they do. -/
theorem exists_classes_of_image {a : ℕ}
    (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule X)) K (a : ℤ)) :
    ∃ w : ∀ l : ℤ, ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) K₀ l,
      (∀ M, holonomicOn Y W ((singleFunctor _ 0).obj M) →
        ∀ (i : ℕ) (z : Ext (structureModule Y) M i),
        Annihilates t y (gradedComp Γ (gradedMap (pushforwardDModule g) (gradedSingle z))) →
          ∀ l, IsClassCup t₀ (w l) z.hom 0 rfl) ∧
      ((∀ l, w l ≫ ρ₀⟦l⟧' = 0) → y ≫ r⟦(a : ℤ)⟧' = 0) := by
  have hZ₁ : ∀ y ∈ W', g.left y ∈ Z' := fun y hy => by
    rw [← SetLike.mem_coe, hZ']
    exact ⟨y, hy, rfl⟩
  refine (exists_iso_of_holonomicOn_image hZ' ht'.1).elim fun L h₁ => h₁.2.elim fun e => ?_
  refine (exists_classes_of_gysinFamily (pushforwardDModule g).mapDerivedCategory s
    (fun c => derivedClass (pushforwardDModule g) (Γ c)) h₀ h
    (gysinBijective_of_holonomicOn hΓ hs ht₀.1).2
    (fun n => (ht.bijective_shiftedHom (holonomicOn_image hZ ht₀.1) n).2)
    (fun n => (ht.bijective_shiftedHom (holonomicOn_image (fun y hy => hZ y (hW hy)) ht₀'.1) n).1)
    (fun n => (ht'.bijective_shiftedHom (holonomicOn_image hZ₁ ht₀'.1) n).2) e.symm
    (gysinBijective_of_holonomicOn hΓ hs h₁.1).2 (fun n => (ht₀'.bijective_shiftedHom h₁.1 n).2)
    (ht'.bijective_shiftedHom (holonomicOn_image hZ₁ h₁.1) 0).1 y).imp fun w hw => ⟨?_, hw.2⟩
  exact fun M hM i z hz => hw.1 _ _ z.hom (gysinBijective_of_holonomicOn hΓ hs hM).1
    ((ht₀.bijective_shiftedHom hM i).2 z.hom)
    (fun n => (ht.bijective_shiftedHom (holonomicOn_image hZ hM) n).1) fun c _ =>
      hz.isClassCup_gysin c

end SatakeTheory

end
