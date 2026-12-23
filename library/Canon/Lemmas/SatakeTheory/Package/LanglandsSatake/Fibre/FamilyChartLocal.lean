import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyCharts

/-!
# A family with charts is locally a product with the base

If a family has charts over a cover of its support, then near every rational point of the pairs its
direct image, or a shift of it, is zero or the direct image along a closed immersion of the inverse
image along a projection which forgets the base.  This is the hypothesis of the statements on the
fibres of a family.

## Main results

* `LanglandsSatake.exists_local_product_of_familyCharts`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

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
  {κ : Type*} (U : κ → V.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
  (F : ∀ i, FamilyChart pr e q D off π base p c l (U i))
  (hτ : ∀ i, Nonempty ((P.holPull ((F i).τ.inv ≫ (F i).forget ≫ (F i).point₀)).obj X ≅
    (P.holPull ((F i).forget ≫ (F i).point₀)).obj X))
  (hι : ∀ i, IsClosedImmersion (toSchemeHom (F i).ι))

include I hX a hA ha hsupp hcover F hτ hι in
/-- **Products with the base near every point.** -/
theorem exists_local_product_of_familyCharts (n : ℤ) (K : Hol.{w} T)
    (eK : K ≅ ((P.holPush π).obj A)⟦n⟧) (t : point ⟶ T) :
    ∃ W : T.obj.left.Opens, pointImage t ∈ W ∧
      (IsZero ((P.holPull (openInclusion T W)).obj K) ∨
        ∃ (T₁ V₁ : SmoothVariety k) (ι : T₁ ⟶ restrictOpen T W) (f : T₁ ⟶ V₁) (K₁ : Hol.{w} V₁),
          IsClosedImmersion (toSchemeHom ι) ∧
          IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T W ≫ base))
            (toSchemeHom (toPoint V₁)) (toSchemeHom (toPoint S)) ∧
          Nonempty ((P.holPull (openInclusion T W)).obj K ≅
            (P.holPush ι).obj ((P.holPull f).obj K₁))) := by
  let O' := I.operations
  by_cases ht : pointImage t ∈ familyOpen p c l U₀
  · refine ⟨familyOpen p c l U₀, ht, Or.inl ?_⟩
    exact ((shiftFunctor _ n).map_isZero
      (O'.vanishesOn_push π (O'.vanishesOn_mono (fun o => hsupp o) hA))).of_iso
      ((P.holPull _).mapIso eK ≪≫ ((P.holPull _).commShiftIso n).app _)
  · obtain ⟨b, hb, hb₀⟩ : ∃ b, toSchemeHom c b = toSchemeHom p (pointImage t) ∧
        toSchemeHom l b ∉ U₀ := by
      simpa [mem_familyOpen] using ht
    obtain ⟨i, hi⟩ := (hcover (toSchemeHom l b)).resolve_left hb₀
    refine ⟨familyOpen p c l (U i), (mem_familyOpen p c l).2 fun b' hb' =>
      (toSchemeHom c).isClosedEmbedding.injective (hb'.trans hb.symm) ▸ hi, Or.inr ?_⟩
    obtain ⟨e₁⟩ := (F i).nonempty_restrict_iso P I hX a hA ha (hτ i)
    have : IsClosedImmersion (toSchemeHom (F i).γ) := (F i).isClosedImmersion_γ
    let K₀ := (P.holPush (F i).proj').obj ((P.holPull (F i).point₀).obj X)
    exact ⟨(F i).target, (F i).target', (F i).ι, (F i).forgetTarget, K₀⟦n⟧,
      hι i, (F i).isPullback_base,
      ⟨(P.holPull _).mapIso eK ≪≫ ((P.holPull _).commShiftIso n).app _ ≪≫
        (shiftFunctor _ n).mapIso e₁ ≪≫ (((P.holPush (F i).ι).commShiftIso n).app _).symm ≪≫
        (P.holPush (F i).ι).mapIso (((P.holPull (F i).forgetTarget).commShiftIso n).app K₀).symm⟩⟩

end SatakePackage.LanglandsSatake

end
