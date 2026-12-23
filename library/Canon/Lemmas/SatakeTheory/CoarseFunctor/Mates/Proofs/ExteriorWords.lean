import Canon.Lemmas.CategoryTheory.RepresentableSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CoverCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.PointSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActingProducts

/-!
# Words that act by exterior products

Let `Z` be the product of a prestack `W` with a prestack `T` that has a perfect cover, for example
the de Rham prestack of a power of a proper curve.  Let words of sheaves on `T` act on colours, and
on modules which are sheaves on `Z`, by exterior products with sheaves on `W`.  Then the words keep
couniversal arrows from colours to the modules that are pulled back from `W`, as soon as the image
of the unit colour is compact on `W`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.keepsCouniversal_of_exterior`: the statement.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne CategoryTheory.Triangulated.CompactThick SegalAction
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftRightColours isTriangulatedRightColours
  commShiftPullback isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  preservesCoproducts_tensorRight Tori.preservesCoproducts_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W Y T Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T}
  {q : Y ⟶ T}
  -- words of sheaves on `T`, which act on colours and on modules
  {𝒟 𝒜 𝒳 𝒩 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒩]
  {a : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {R : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  (F : LinearHom a r r') (hr : IsTensored a r o R) (hr' : IsTensored a r' o R)
  (v : ColoursQCoh hm T ⥤ Word a o R) {x : (r ⋙ a).Fiber o}

/-- Tensoring with a shifted constant sheaf is an equivalence. -/
theorem isEquivalence_tensorRight_shift (i : ℤ) :
    (tensorRight ((pullbackColourMap hm (toPoint T)).obj
      ((𝟙_ (ColoursQCoh hm (point k)))⟦i⟧))).IsEquivalence := by
  have h (i j : ℤ) (hij : j + i = 0) :
      Nonempty ((𝟙_ (ColoursQCoh hm (point k)))⟦i⟧ ⊗ (𝟙_ (ColoursQCoh hm (point k)))⟦j⟧ ≅ 𝟙_ _) :=
    ⟨((MonoidalCategory.tensorRight _).commShiftIso i).app _ ≪≫
      (shiftFunctor _ i).mapIso (λ_ _) ≪≫ (shiftFunctorCompIsoId _ j i hij).app _⟩
  obtain ⟨a⟩ := h i (-i) (by simp)
  obtain ⟨b⟩ := h (-i) i (by simp)
  let P := pullbackColourMap hm (toPoint T)
  exact Functor.RepresentableBy.isEquivalence_tensorRight_of_iso
    (Functor.Monoidal.μIso P _ _ ≪≫ P.mapIso a ≪≫ (Functor.Monoidal.εIso P).symm)
    (Functor.Monoidal.μIso P _ _ ≪≫ P.mapIso b ≪≫ (Functor.Monoidal.εIso P).symm)

/-- **Words that act by exterior products keep couniversal arrows.** -/
theorem keepsCouniversal_of_exterior
    (hq : IsPerfectCover q) (hT : IsUniversallyLeftAdjointable (toPoint T))
    (hZ : IsIso (prod.lift w p))
    (heart : ∀ {c : ColoursQCoh hm (point k)}
      (z : tensorRight ((pullbackColourMap hm (toPoint T)).obj c) ⟶
        tensorRight ((pullbackColourMap hm (toPoint T)).obj c)),
      (∀ i : ℤ, ∃ b : tensorRight ((pullbackColourMap hm (toPoint T)).obj c) ≅
          tensorRight ((pullbackColourMap hm (toPoint T)).obj c),
        ∀ (t : (𝟙_ (ColoursQCoh hm (point k)))⟦i⟧ ⟶ c) (N : ColoursQCoh hm T),
          N ◁ (pullbackColourMap hm (toPoint T)).map t ≫ z.app N =
            N ◁ (pullbackColourMap hm (toPoint T)).map t ≫ b.hom.app N) → IsIso z)
    -- the colours: values of words at `x`
    [(wordValues hr v x).Full] [(wordValues hr v x).Faithful]
    (hcol : ∀ (N : ColoursQCoh hm T) {V V' : (r ⋙ a).Fiber o} {g : V ⟶ V'},
      IsColocal (wordValues hr v x) g → IsColocal (wordValues hr v x) (valueMap hr (𝟙 (v.obj N)) g))
    (α : wordAction hr v (wordValues hr v x) ≅ tensor _ ⋙ wordValues hr v x)
    -- the modules: exterior products of sheaves on `T` with some sheaves on `W`
    {𝒦 : Type*} [Category* 𝒦] {I : 𝒦 ⥤ ColoursQCoh hm W} [I.Full] [I.Faithful]
    {J : 𝒦 ⥤ (r' ⋙ a).Fiber o} {Ψ : (r' ⋙ a).Fiber o ⥤ ColoursQCoh hm Z} [Ψ.Full] [Ψ.Faithful]
    (β : wordAction hr' v J ⋙ Ψ ≅
      (pullbackColourMap hm p).prod (I ⋙ pullbackColourMap hm w) ⋙ tensor _)
    (γ : J ⋙ Ψ ≅ I ⋙ pullbackColourMap hm w)
    -- the compact object
    {y : 𝒦} (hy : factorsFiniteSums.{u} (ColoursQCoh hm W) (I.obj y))
    (j : F.fibreFunctor.obj x ≅ J.obj y)
    (hI : ∀ c : ColoursQCoh hm (point k), ∃ y' : 𝒦,
      Nonempty (I.obj y' ≅ (pullbackColourMap hm (toPoint W)).obj c ⊗ I.obj y))
    -- its coefficient
    {A : 𝒦} {c : ColoursQCoh hm (point k)}
    {θ : (pullbackColourMap hm (toPoint W)).obj c ⊗ I.obj y ⟶ I.obj A}
    (hθ : ∀ U, Function.Bijective fun φ : U ⟶ c =>
      (pullbackColourMap hm (toPoint W)).map φ ▷ I.obj y ≫ θ) (N : ColoursQCoh hm T) :
    KeepsCouniversal F hr hr' (wordValues hr v x) (v.obj N) (J.obj A) := by
  let D : ColoursQCoh hm (point k) ⥤ ColoursQCoh hm W :=
    pullbackColourMap hm (toPoint W) ⋙ tensorRight (I.obj y)
  have hD (c) : I.essImage (D.obj c) := hI c
  let τ := Functor.essImage.liftFunctorCompIso D I hD
  obtain ⟨i, hi⟩ := exists_couniversalSquare_point hT hZ (I.obj y)
  let e : (Functor.essImage.liftFunctor D I hD).obj c ⟶ A := I.preimage (τ.hom.app c ≫ θ)
  let i' := i ≪≫ Functor.isoWhiskerRight τ.symm (pullbackColourMap hm w)
  have he : i'.hom.app c ≫ (I ⋙ pullbackColourMap hm w).map e =
      i.hom.app c ≫ (pullbackColourMap hm w).map θ := by
    simp [i', e, ← Functor.map_comp]
  refine keepsCouniversal_of_bijective_tensorArrow β j α γ i' (e := e) (fun U => ?_)
    (fun N U => ?_) (𝒮 := fun S => ∃ i : ℤ, S = (𝟙_ _)⟦i⟧) ?_ ?_ (hcol N)
  · rw [he]
    exact hi hθ U
  · rw [he]
    exact bijective_tensorArrow_of_isPerfectCover hq hZ hy (hi hθ) N U
  · rintro _ ⟨i, rfl⟩
    exact isEquivalence_tensorRight_shift i
  · exact fun z hz => heart z fun i => hz _ ⟨i, rfl⟩

end SatakeTheory.CoarseFunctor
