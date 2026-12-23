import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantPullback
import Canon.Lemmas.SatakeTheory.Tori.Mates.FieldCopies

/-!
# Sheaves with global sections in degree zero

The global sections of a sheaf without arrows from other shifts of the structure sheaf are a
coproduct of copies of the ground field, given by arrows from the structure sheaf.

## Main results

* `SatakeTheory.exists_isColimit_sections`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations LanglandsSpectral.RankOne

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {W : Prestack k}

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh hasShiftColours
  commShiftPullback

/-- **Global sections in degree zero** are a copower of the ground field. -/
theorem exists_isColimit_sections {R : ColoursQCoh hq W ⥤ ColoursQCoh hq (point k)}
    (adj : pullbackColourMap hq (toPoint W) ⊣ R) {F : ColoursQCoh hq W}
    (hF : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hq W))⟦n⟧ ⟶ F)) :
    ∃ (B : Type u) (v : B → (𝟙_ (ColoursQCoh hq W) ⟶ F)),
      Nonempty (IsColimit (Cofan.mk (R.obj F) fun b => adj.homEquiv _ _
        (η (pullbackColourMap hq (toPoint W)) ≫ v b))) := by
  obtain ⟨O, hO, _, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ := exists_scalars_structureSheaf_point hq
  let P := pullbackColourMap hq (toPoint W)
  let E := hoToColours hq (point k)
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hq (point k))
  let : E.CommShift ℤ := (chosenColours hq (point k)).commShift
  obtain ⟨e⟩ : Nonempty (E.obj O ≅ 𝟙_ _) := hO ▸ nonempty_objColour_iso_unit
    (C := qcohMonoidal hq (point k)) ((isUnitVertex_structureSheaf (point k)).isUnitObject
      (isSymmetricMonoidal_qcohProj hq (point k)))
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k)))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh (point k))
  obtain ⟨B, i, hi⟩ := exists_isColimit_copies_of_equivalence hρ hc hgen hsh E e (V := R.obj F)
    fun n hn => by
      have := hF n hn
      have : Subsingleton (P.obj ((𝟙_ _)⟦n⟧) ⟶ F) := (((P.commShiftIso n).app _ ≪≫
        (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso P).symm).homCongr
          (Iso.refl F)).subsingleton_congr.2 this
      exact (adj.homEquiv _ _).symm.subsingleton
  refine ⟨B, fun b => ε P ≫ (adj.homEquiv _ _).symm (i b), ?_⟩
  have h (b) : adj.homEquiv _ _ (η P ≫ ε P ≫ (adj.homEquiv _ _).symm (i b)) = i b := by
    rw [Functor.Monoidal.η_ε_assoc, Equiv.apply_symm_apply]
  exact (congrArg (fun i => Nonempty (IsColimit (Cofan.mk (R.obj F) i))) (funext h)).mpr hi

end SatakeTheory

end
