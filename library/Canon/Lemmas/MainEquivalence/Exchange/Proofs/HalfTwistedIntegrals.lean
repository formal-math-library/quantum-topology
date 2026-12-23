import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral

/-!
# Integrals of half-twisted crystals over a curve

The integral over a power of a proper curve of a half-twisted crystal, among half-twisted crystals,
is its integral among all crystals.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.of_fullyFaithful`: universal arrows of full
  subcategories.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_bundlePart`: integrals of crystals.
-/

noncomputable section

universe u

namespace CategoryTheory.Functor.IsUniversalArrowTo

variable {P Q C D : Type*} [Category* P] [Category* Q] [Category* C] [Category* D] {G : D ⥤ C}
  {g : Q ⥤ P} {J : P ⥤ C} {J' : Q ⥤ D} [J.Full] [J.Faithful] [J'.Full] [J'.Faithful]

/-- **Universal arrows of full subcategories** are universal, if there is a universal arrow to an
object of the subcategory. -/
theorem of_fullyFaithful (e : g ⋙ J ≅ J' ⋙ G) {M : P} {N₀ : Q} {θ : J.obj M ⟶ G.obj (J'.obj N₀)}
    (hθ : G.IsUniversalArrowTo θ) {N : Q} {η : M ⟶ g.obj N} (hη : g.IsUniversalArrowTo η) :
    G.IsUniversalArrowTo (J.map η ≫ e.hom.app N) := by
  obtain ⟨ν, hν⟩ := J.map_surjective (θ ≫ e.inv.app N₀)
  obtain ⟨a, rfl : η ≫ g.map a = ν⟩ := (hη N₀).2 ν
  obtain ⟨b, hb⟩ := (hθ (J'.obj N)).2 (J.map η ≫ e.hom.app N)
  obtain ⟨b, rfl⟩ := J'.map_surjective b
  dsimp only at hb
  have ha := e.hom.naturality a
  have hb' := e.inv.naturality b
  dsimp only [Functor.comp_map] at ha hb'
  have : IsIso b := by
    refine ⟨a, J'.map_injective ((hθ _).1 ?_), (hη _).1 (J.map_injective ?_)⟩
    · dsimp only
      rw [J'.map_comp, G.map_comp, reassoc_of% hb, ← ha, ← J.map_comp_assoc, hν]
      simp
    · dsimp only
      rw [g.map_comp, ← Category.assoc, J.map_comp, hν, Category.assoc, ← hb', reassoc_of% hb]
      simp
  rw [← hb]
  exact (postcomp_iff (J'.map b) θ).2 hθ

end CategoryTheory.Functor.IsUniversalArrowTo

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (sheafPullback isStableCategory_qcoh underlyingPullback)

namespace SatakeTheory.MainEquivalence

/-- **Universal arrows of full subcategories** to which a left adjoint restricts are universal. -/
theorem exists_isUniversalArrowTo_of_leftAdjointRestricts {C D : SSet.{u}} {P : Set (C _⦋0⦌)}
    {Q : Set (D _⦋0⦌)} {G : D ⟶ C}
    (h : LeftAdjointRestricts G (InfinityCat.fullSubcomplex C P) (InfinityCat.fullSubcomplex D Q))
    {g : (InfinityCat.fullSubcomplex D Q : SSet.{u}) ⟶ InfinityCat.fullSubcomplex C P}
    (hg : g ≫ (InfinityCat.fullSubcomplex C P).ι = (InfinityCat.fullSubcomplex D Q).ι ≫ G)
    {M : hoFunctor.obj (InfinityCat.fullSubcomplex C P : SSet.{u})}
    {N : hoFunctor.obj (InfinityCat.fullSubcomplex D Q : SSet.{u})}
    {ζ : M ⟶ (hoFunctor.map g).toFunctor.obj N}
    (hζ : (hoFunctor.map g).toFunctor.IsUniversalArrowTo ζ) :
    ∃ ζ' : (hoFunctor.map (InfinityCat.fullSubcomplex C P).ι).toFunctor.obj M ⟶
        (hoFunctor.map G).toFunctor.obj
          ((hoFunctor.map (InfinityCat.fullSubcomplex D Q).ι).toFunctor.obj N),
      (hoFunctor.map G).toFunctor.IsUniversalArrowTo ζ' := by
  obtain ⟨_, _, ⟨l, ⟨adj⟩⟩, h⟩ := h
  let m := Subcomplex.lift ((InfinityCat.fullSubcomplex C P).ι ≫ l.hom) (h l adj)
  have hm : m ≫ (InfinityCat.fullSubcomplex D Q).ι = (InfinityCat.fullSubcomplex C P).ι ≫ l.hom :=
    Subcomplex.lift_ι _ _
  obtain ⟨_, _⟩ := OneLabel.full_faithful_fullSubcomplex_ι P
  obtain ⟨_, _⟩ := OneLabel.full_faithful_fullSubcomplex_ι Q
  let e := eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
    ((congrArg hoFunctor.map hm.symm).trans (hoFunctor.map_comp _ _))))
  let e' := eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
    ((congrArg hoFunctor.map hg).trans (hoFunctor.map_comp _ _))))
  have hi := (Functor.IsUniversalArrowTo.postcomp_iff (e.hom.app M) _).2
    (adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit
      ((hoFunctor.map (InfinityCat.fullSubcomplex C P).ι).toFunctor.obj M))
  exact ⟨_, hi.of_fullyFaithful e' hζ⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ι : Type u} [Finite ι] {W : ClassicalPrestack k} {L : StackLine W}

/-- The crystals of half-twisted crystals with a parameter. -/
abbrev ofHalfTwistedProd (L : StackLine W) (T : ClassicalPrestack k) :
    HoHalfTwistedProd L T ⥤
      StableHomotopy (isStableCategory_qcoh ((squareRootGerbe L).prod T).deRham) :=
  StableHomotopy.map _ _ (halfTwistedProd L T).ι

/-- **Integrals of half-twisted crystals are integrals of crystals.** -/
theorem exists_isUniversalArrowTo_bundlePart {F : HoHalfTwistedProd L (pointsStack X ι)}
    {R : HoHalfTwisted L} {ζ : F ⟶ (hoHalfTwistedFst L _).obj R}
    (hζ : (hoHalfTwistedFst L _).IsUniversalArrowTo ζ) :
    ∃ ζ' : (ofHalfTwistedProd L _).obj F ⟶
        (sheafPullback (Tori.bundlePart X (squareRootGerbe L) ι)).obj ((ofHalfTwisted L).obj R),
      (sheafPullback (Tori.bundlePart X (squareRootGerbe L) ι)).IsUniversalArrowTo ζ' :=
  exists_isUniversalArrowTo_of_leftAdjointRestricts (leftAdjointRestricts_bundlePart X ι L)
    (Subcomplex.lift_ι _ _) hζ

end SatakeTheory.MainEquivalence

end
