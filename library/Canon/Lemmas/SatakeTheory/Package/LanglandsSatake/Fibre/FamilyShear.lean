import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyCharts

/-!
# Invariance along the automorphism of a chart

An object with isomorphic inverse images along two maps, such as the action and the projection of
the jets, is fixed by the automorphism of a chart which carries one to the other: this is the
hypothesis on the module in the charts of a family.

## Main results

* `LanglandsSatake.nonempty_pull_inv_iso`
* `LanglandsSatake.FamilyChart.nonempty_pull_invariance`
-/

universe w v u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

section

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {S X W : SmoothVariety k} {M : H X}

/-- An automorphism exchanging two maps with isomorphic inverse images of an object fixes its
inverse image. -/
theorem nonempty_pull_inv_iso (τ : S ≅ S) (f : S ⟶ X) (g : S ⟶ W) {f₁ f₂ : W ⟶ X}
    (h₁ : τ.hom ≫ f = g ≫ f₁) (h₂ : f = g ≫ f₂)
    (e : Nonempty ((O.pull f₁).obj M ≅ (O.pull f₂).obj M)) :
    Nonempty ((O.pull (τ.inv ≫ f)).obj M ≅ (O.pull f).obj M) := by
  obtain ⟨e⟩ := e
  obtain ⟨c₁⟩ := O.pullComp g f₁
  obtain ⟨c₂⟩ := O.pullComp g f₂
  obtain ⟨c₃⟩ := O.pullComp τ.inv f
  obtain ⟨c₄⟩ := O.pullComp τ.inv (τ.hom ≫ f)
  let i : (O.pull (τ.hom ≫ f)).obj M ≅ (O.pull f).obj M :=
    (eqToIso (congrArg O.pull h₁)).app M ≪≫ (c₁.app M).symm ≪≫ (O.pull g).mapIso e ≪≫ c₂.app M ≪≫
      (eqToIso (congrArg O.pull h₂.symm)).app M
  exact ⟨(c₃.app M).symm ≪≫ (O.pull τ.inv).mapIso i.symm ≪≫ c₄.app M ≪≫
    (eqToIso (congrArg O.pull (τ.inv_hom_id_assoc f))).app M⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {X₀ X₁ Y O T S B B₀ V W : SmoothVariety k} {pr : X₁ ⟶ X₀} {e : X₁ ⟶ Y} {q : O ⟶ Y}
  {D : O.obj.left.Opens} {off : X₀.obj.left.Opens} {π : O ⟶ T} {base : T ⟶ S} {p : T ⟶ B}
  {c : B₀ ⟶ B} [IsClosedImmersion (toSchemeHom c)] {l : B₀ ⟶ V} {U : V.obj.left.Opens}
  (F : FamilyChart pr e q D off π base p c l U) {M : Hol.{w} X₀}

include I in
/-- **Invariance on a chart**: if the automorphism of the chart carries `f₂` to `f₁`, an object
with isomorphic inverse images along them satisfies the hypothesis of the local form. -/
theorem FamilyChart.nonempty_pull_invariance (g : F.source ⟶ W) {f₁ f₂ : W ⟶ X₀}
    (h₁ : F.τ.hom ≫ F.forget ≫ F.point₀ = g ≫ f₁) (h₂ : F.forget ≫ F.point₀ = g ≫ f₂)
    (hM : Nonempty ((P.holPull f₁).obj M ≅ (P.holPull f₂).obj M)) :
    Nonempty ((P.holPull (F.τ.inv ≫ F.forget ≫ F.point₀)).obj M ≅
      (P.holPull (F.forget ≫ F.point₀)).obj M) :=
  nonempty_pull_inv_iso I.operations F.τ (F.forget ≫ F.point₀) g h₁ h₂ hM

end SatakePackage.LanglandsSatake

end
