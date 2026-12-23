import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.DualDegrees
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineDirectImages
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Sections of negative degree

Let the direct image of the structure sheaf along an affine family have a dual.  Then the sections
of the pullback of a sheaf `A` to the family are part of the maps from this dual to `A`.  So there
are none of negative degree if `A` receives no maps from direct images of low degree.

## Main results

* `CategoryTheory.Adjunction.subsingleton_unit_hom`: monoidal categories.
* `SatakeTheory.MainEquivalence.AffineFamily.subsingleton_of_hasDualLE`: families.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalCategory D] {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] (adj : F ⊣ G)

/-- Maps from the unit to a value of a monoidal functor, if the direct image of the unit has a dual
and the projection formula holds. -/
theorem subsingleton_unit_hom {P A : C} [ExactPairing (G.obj (𝟙_ D)) P]
    [IsIso (adj.projectionMap A (𝟙_ D))] [Subsingleton (G.obj (F.obj P) ⟶ A)] :
    Subsingleton (𝟙_ D ⟶ F.obj A) := by
  let _ := BraidedCategory.exactPairing_swap (G.obj (𝟙_ D)) P
  have := adj.isIso_projectionMap P (G.obj (𝟙_ D)) (𝟙_ D)
  let e : A ⊗ G.obj (𝟙_ D) ≅ G.obj (F.obj A) :=
    asIso (adj.projectionMap A (𝟙_ D)) ≪≫ G.mapIso (ρ_ _)
  let e' : G.obj (𝟙_ D) ⊗ P ≅ G.obj (F.obj P) :=
    β_ _ _ ≪≫ asIso (adj.projectionMap P (𝟙_ D)) ≪≫ G.mapIso (ρ_ _)
  have h : Subsingleton (G.obj (𝟙_ D) ⟶ G.obj (F.obj A)) :=
    ((Iso.refl _).homCongr e.symm |>.trans ((tensorRightHomEquiv _ P _ A).symm.trans
      (e'.homCongr (Iso.refl A)))).subsingleton
  refine ⟨fun ψ ψ' => (cancel_epi (Functor.Monoidal.εIso F).inv).1
    ((adj.homEquiv _ _).injective ?_)⟩
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right, h.elim (G.map ψ) (G.map ψ')]

end CategoryTheory.Adjunction

namespace SatakeTheory.MainEquivalence.AffineFamily

attribute [local instance] preadditiveColours hasShiftColours additiveShiftColours commShiftPullback

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : Prestack k} {R : Type u} [CommRing R]
  [Algebra k R] (F : AffineFamily Y R)

/-- **Sections of the pullback** of `A` to a family are maps to `A` from the dual of the direct
image, in low degrees. -/
theorem subsingleton_of_hasDualLE (hY : IsPerfectArtinStack Y) {n : ℤ} (hF : HasDualLE hm n F.image)
    {A : StableHomotopy (isStableCategory_qcoh Y)}
    (hA : ∀ N, connectiveHo F.base N → ∀ i < n, Subsingleton (F.push.obj N ⟶ A⟦i⟧)) {i : ℤ}
    (hi : i < 0) : Subsingleton (unitObject F.base ⟶ ((hoPull F.map).obj A)⟦i⟧) := by
  have ⟨_, hc⟩ := exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated k)
    ⟨_, F.isStronglyInitial_point⟩
  have hX := isPerfectArtinStack_of_isStronglyInitial hc
  obtain ⟨P, hP, ⟨_⟩⟩ := hF
  let T := toColours hm F.base
  let L := toColours hm Y
  let S := T.inv ⋙ F.push ⋙ L
  let a : pullbackColourMap hm F.map ⊣ S := colourAdjunction hm F.adj
  have := isIso_projectionMap_of_isPerfectArtinStack hm hX hY a
  obtain ⟨E⟩ := nonempty_toColours_unitObject_iso hm F.base
  let j : S.obj (𝟙_ _) ≅ L.obj F.image := L.mapIso (F.push.mapIso
    (T.inv.mapIso E.symm ≪≫ (T.asEquivalence.unitIso.app (unitObject F.base)).symm))
  let _ : ExactPairing (S.obj (𝟙_ _)) (L.obj P) := exactPairingCongrLeft j
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh F.base) (preservesSmallColimits_underlyingPullback_field F.map)
  let := F.adj.rightAdjointCommShift ℤ
  have h : Subsingleton (F.push.obj ((hoPull F.map).obj P) ⟶ A⟦i⟧) := by
    have : Subsingleton (F.push.obj ((hoPull F.map).obj (P⟦n⟧)) ⟶ A⟦i + n⟧) :=
      hA _ (connectiveHo_pullback F.map hP) (i + n) (by omega)
    let e : F.push.obj ((hoPull F.map).obj (P⟦n⟧)) ≅ (F.push.obj ((hoPull F.map).obj P))⟦n⟧ :=
      F.push.mapIso (((hoPull F.map).commShiftIso n).app P) ≪≫
        (F.push.commShiftIso n).app ((hoPull F.map).obj P)
    exact ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ n)).homEquiv.trans
      (e.symm.homCongr ((shiftFunctorAdd _ i n).symm.app A))).subsingleton
  have h' : Subsingleton (S.obj ((pullbackColourMap hm F.map).obj (L.obj P)) ⟶ L.obj (A⟦i⟧)) := by
    let e : T.inv.obj ((pullbackColourMap hm F.map).obj (L.obj P)) ≅ (hoPull F.map).obj P :=
      T.inv.mapIso ((toColoursPull hm F.map).symm.app P) ≪≫
        (T.asEquivalence.unitIso.app ((hoPull F.map).obj P)).symm
    exact (((L.mapIso (F.push.mapIso e)).homCongr (Iso.refl _)).trans
      (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.symm).subsingleton
  have : Subsingleton (𝟙_ _ ⟶ (L ⋙ pullbackColourMap hm F.map).obj (A⟦i⟧)) :=
    a.subsingleton_unit_hom (P := L.obj P)
  exact ((((Iso.refl _).homCongr (((hoPull F.map).commShiftIso i).symm.app A)).trans
    (Functor.FullyFaithful.ofFullyFaithful T).homEquiv).trans
      (E.homCongr ((toColoursPull hm F.map).app (A⟦i⟧)))).subsingleton

end SatakeTheory.MainEquivalence.AffineFamily
