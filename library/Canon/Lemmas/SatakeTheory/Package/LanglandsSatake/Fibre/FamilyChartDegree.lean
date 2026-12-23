import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.DirectImageSmoothLowest
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DegreeBounds
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyCharts

/-!
# Lower bounds on a family with charts

If the maps of the charts are smooth, of dimension `d₁` to the source and `d₂` to the target, the
direct image of a family to the pairs is in degrees at least `n - e - d₁ - d₂` when the modules on
the source are in degrees at least `n`, `e` the dimension of the base.

## Main results

* `LanglandsSatake.isGE_push_of_smooth_of_smooth`
* `LanglandsSatake.isGE_of_familyCharts`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

/-- Pulling along a smooth map and pushing along another lowers degrees by the dimensions. -/
theorem isGE_push_of_smooth_of_smooth {X Y Z : SmoothVariety k} (g : Y ⟶ X) (d₁ : ℕ)
    [SmoothOfRelativeDimension d₁ (toSchemeHom g)] (p : Y ⟶ Z) (d₂ : ℕ)
    [SmoothOfRelativeDimension d₂ (toSchemeHom p)] (M : Hol.{w} X) (n : ℤ) (h : M.obj.IsGE n) :
    ((P.holPush p).obj ((P.holPull g).obj M)).obj.IsGE (n + -(d₁ : ℤ) + -(d₂ : ℤ)) := by
  have := Y.property.1
  have := Z.property.1
  have : SmoothOfRelativeDimension d₁ g.hom.left := ‹SmoothOfRelativeDimension d₁ (toSchemeHom g)›
  have : SmoothOfRelativeDimension d₂ p.hom.left := ‹SmoothOfRelativeDimension d₂ (toSchemeHom p)›
  have hge := isGE_holPull_of_smooth P g d₁ M n h
  obtain ⟨⟨-, b, hb⟩, hH⟩ := ((P.holPull g).obj M).property
  exact isGE_obj_of_single (directImage p.hom) IsHolonomicDModule
    (fun Y _ => isGE_directImage_single p.hom d₂ Y) hge hb hH

variable (I : HolonomicInputs P) {X₀ X₁ Y O T S B B₀ V : SmoothVariety k}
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
  (e₀ d₁ d₂ : ℕ) [SmoothOfRelativeDimension e₀ (toSchemeHom (toPoint S))]
  (hd₁ : ∀ i, SmoothOfRelativeDimension d₁ (toSchemeHom (F i).point₀))
  (hd₂ : ∀ i, SmoothOfRelativeDimension d₂ (toSchemeHom (F i).proj'))

include I hX a hA ha hsupp hcover F hτ hι hd₁ hd₂ e₀ in
/-- **The lower bound of a family with charts.** -/
theorem isGE_of_familyCharts (n n' : ℤ) (hn : n + -(d₁ : ℤ) + -(d₂ : ℤ) + -(e₀ : ℤ) = n')
    (hXn : X.obj.IsGE n) (m : ℤ) (K : Hol.{w} T) (eK : K ≅ ((P.holPush π).obj A)⟦m⟧) :
    K.obj.IsGE (n' - m) := by
  refine isGE_of_cover P I (fun o : Option κ => o.elim (familyOpen p c l U₀)
    fun i => familyOpen p c l (U i)) (fun t => ?_) K _ fun o => ?_
  · by_cases ht : t ∈ familyOpen p c l U₀
    · exact ⟨none, ht⟩
    · obtain ⟨b₀, hb, hb₀⟩ : ∃ b, toSchemeHom c b = toSchemeHom p t ∧ toSchemeHom l b ∉ U₀ := by
        simpa [mem_familyOpen] using ht
      obtain ⟨i, hi⟩ := (hcover (toSchemeHom l b₀)).resolve_left hb₀
      exact ⟨some i, (mem_familyOpen p c l).2 fun b' hb' =>
        (toSchemeHom c).isClosedEmbedding.injective (hb'.trans hb.symm) ▸ hi⟩
  · obtain - | i := o
    · refine TStructure.t.isGE_of_isZero ?_ _
      exact (holonomicComplexes _).ι.map_isZero
        (((shiftFunctor _ m).map_isZero
          (I.operations.vanishesOn_push π
              (I.operations.vanishesOn_mono (fun o => hsupp o) hA))).of_iso
          ((P.holPull _).mapIso eK ≪≫ ((P.holPull _).commShiftIso m).app _))
    · obtain ⟨e₁⟩ := (F i).nonempty_restrict_iso P I hX a hA ha (hτ i)
      have := hd₁ i
      have := hd₂ i
      have := hι i
      have : SmoothOfRelativeDimension e₀ (toSchemeHom (F i).forgetTarget) :=
        (smoothOfRelativeDimension_isStableUnderBaseChange (n := e₀)).of_isPullback
          (F i).isPullback_base.flip ‹_›
      have : SmoothOfRelativeDimension e₀ (F i).forgetTarget.hom.left := this
      have h₁ := isGE_push_of_smooth_of_smooth P (F i).point₀ d₁ (F i).proj' d₂ X n hXn
      have h₂ := isGE_holPull_of_smooth P (F i).forgetTarget e₀ _ _ h₁
      have h₃ := isGE_holPush_of_closedImmersion P (F i).ι _ _ h₂
      rw [add_zero, hn] at h₃
      exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
        (((holonomicComplexes _).ι.mapIso
        ((P.holPull _).mapIso eK ≪≫ ((P.holPull _).commShiftIso m).app _ ≪≫
          (shiftFunctor _ m).mapIso e₁) ≪≫ ((holonomicComplexes _).ι.commShiftIso m).app _).symm) _
        (@Triangulated.TStructure.isGE_shift _ _ _ _ _ _ _ TStructure.t _ n' m (n' - m) (by omega)
            h₃)

end SatakePackage.LanglandsSatake

end
