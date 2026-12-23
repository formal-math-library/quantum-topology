import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LowestLocalForm

/-!
# The lowest part of a family with charts has constant direct image

If a family of twisted products has charts over a finite cover of its support, the lowest
truncation of a shift of its direct image to the pairs has constant direct image to the base, as it
is on each chart a product with the base.

## Main results

* `LanglandsSatake.constant_push_lowest_of_familyCharts`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {X₀ X₁ Y O T S B B₀ V : SmoothVariety k}
  {pr : X₁ ⟶ X₀} {e : X₁ ⟶ Y} [IsClosedImmersion (toSchemeHom e)] {q : O ⟶ Y}
  {D : O.obj.left.Opens} {off : X₀.obj.left.Opens} {π : O ⟶ T} {base : T ⟶ S} {p : T ⟶ B}
  {c : B₀ ⟶ B} [IsClosedImmersion (toSchemeHom c)] {l : B₀ ⟶ V}
  {X : Hol.{w} X₀} (hX : I.operations.vanishesOn X₀ off X) {A : Hol.{w} O}
  (a : A ⟶ (P.holPull q).obj ((P.holPush e).obj ((P.holPull pr).obj X)))
  (hA : I.operations.vanishesOn O D A)
  (ha : ∀ x : point (k := k) ⟶ O, pointImage x ∉ D → IsIso ((P.holPull x).map a))
  (U₀ : V.obj.left.Opens) (hsupp : ∀ o, toSchemeHom π o ∈ familyOpen p c l U₀ → o ∈ D)
  {κ : Type*} [Finite κ] (U : κ → V.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
  (F : ∀ i, FamilyChart pr e q D off π base p c l (U i))
  (hτ : ∀ i, Nonempty ((P.holPull ((F i).τ.inv ≫ (F i).forget ≫ (F i).point₀)).obj X ≅
    (P.holPull ((F i).forget ≫ (F i).point₀)).obj X))
  [∀ i, IsClosedImmersion (toSchemeHom (F i).ι)] (e₀ : ℕ)
  [SmoothOfRelativeDimension e₀ (toSchemeHom (toPoint S))] [(I.operations.pull (toPoint S)).Full]
  (s : point ⟶ S)

include I hX a hA ha hsupp hcover F hτ e₀ s in
/-- **The lowest part has constant direct image to the base.** -/
theorem constant_push_lowest_of_familyCharts (n m : ℤ) {L K G : Hol.{w} T}
    (eK : K ≅ ((P.holPush π).obj A)⟦n⟧) (hK : K.obj.IsGE m) {b : L ⟶ K} {b' : K ⟶ G}
    {d : G ⟶ L⟦(1 : ℤ)⟧} (hd : Triangle.mk b b' d ∈ distTriang _) (hL : L.obj.IsLE m)
    (hG : G.obj.IsGE (m + 1)) :
    constantObjects I.operations S ((P.holPush base).obj L) := by
  have hM : I.operations.vanishesOn T (familyOpen p c l U₀) K :=
    ((shiftFunctor _ n).map_isZero
      (I.operations.vanishesOn_push π (I.operations.vanishesOn_mono (fun o => hsupp o) hA))).of_iso
      ((P.holPull _).mapIso eK ≪≫ ((P.holPull _).commShiftIso n).app _)
  have h : ∀ i, ∃ Z : Hol.{w} (F i).target',
      Nonempty ((P.holPull (openInclusion T (familyOpen p c l (U i)))).obj L ≅
        (P.holPush (F i).ι).obj ((P.holPull (F i).forgetTarget).obj Z)) := fun i => by
    obtain ⟨e₁⟩ := (F i).nonempty_restrict_iso P I hX a hA ha (hτ i)
    obtain ⟨Z, -, hZ⟩ := exists_chart_lowest P I base (c := e₀) s hK hd hL hG (F i).ι
      (F i).forgetTarget (F i).isPullback_base
      (((P.holPush (F i).proj').obj ((P.holPull (F i).point₀).obj X))⟦n⟧)
      ((P.holPull _).mapIso eK ≪≫ ((P.holPull _).commShiftIso n).app _ ≪≫
        (shiftFunctor _ n).mapIso e₁ ≪≫ (((P.holPush (F i).ι).commShiftIso n).app _).symm ≪≫
        (P.holPush (F i).ι).mapIso (((P.holPull (F i).forgetTarget).commShiftIso n).app _).symm)
    exact ⟨Z, hZ⟩
  obtain ⟨Z, hZ⟩ := Classical.axiom_of_choice h
  exact constant_push_of_familyChart_forms I.operations
    (isZero_pull_lowest P hd hL hG hM) hcover F Z hZ

end SatakePackage.LanglandsSatake

end
