import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ExteriorInvariants
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantSections

/-!
# Maps to exterior products of given classes

Let `E` be a sheaf on a perfect stack `W` whose global sections vanish. There is only one map from a
sheaf pulled back from the other factor to the exterior product of `E` with a sheaf. The statements
are for sheaves of given classes, on a product and on a prestack isomorphic to a product.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.Operators SSet InfinityFoundations
  LanglandsSpectral.RankOne
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {W D M : Prestack k}
  {R₀ : ColoursQCoh hq W ⥤ ColoursQCoh hq (point k)}
  (adj₀ : pullbackColourMap hq (toPoint W) ⊣ R₀)

omit [Quasicategory (DGAlgebra k)] in
/-- Pullback of exterior products of classes along an inverse. -/
theorem pullbackClass_inv_mul (e : M ≅ prod W D) (a : SheafClasses W) (b : SheafClasses D) :
    pullbackClass e.inv (pullbackClass (e.hom ≫ prod.fst W D) a *
        pullbackClass (e.hom ≫ prod.snd W D) b) =
      pullbackClass (prod.fst W D) a * pullbackClass (prod.snd W D) b := by
  rw [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, e.inv_hom_id_assoc,
    e.inv_hom_id_assoc]

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours

include adj₀ in
/-- **Maps to the exterior product with a sheaf without global sections** from sheaves pulled back
from the other factor, for sheaves of given classes. -/
theorem subsingleton_hom_prod (hW : IsPerfectArtinStack W) {E : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hE : IsZero (R₀.obj (objColour (C := qcohMonoidal hq W) E)))
    (x y : (QCoh D : SSet.{u + 1}) _⦋0⦌) {t : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌}
    (ht : sheafClass t = pullbackClass (prod.fst W D) (sheafClass E) *
      pullbackClass (prod.snd W D) (sheafClass y)) :
    Subsingleton (HomotopyCategory.mk (V := (truncation 2).obj (QCoh (prod W D) : SSet.{u + 1}))
      ((underlyingPullback (prod.snd W D)).app _ x) ⟶ HomotopyCategory.mk t) := by
  let L := underlyingToColours (qcohMonoidal hq (prod W D))
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  have key := subsingleton_hom_exterior adj₀ hW hE (D := D)
    (objColour (C := qcohMonoidal hq D) y) (objColour (C := qcohMonoidal hq D) x)
  rw [mul_comm, pullbackClass_sheafClass, pullbackClass_sheafClass,
    ← Skeleton.toSkeleton_tensorObj] at ht
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ht
  refine ⟨fun f g => L.map_injective ((cancel_mono (show L.obj (HomotopyCategory.mk t) ≅
    (pullbackColourMap hq (prod.snd W D)).obj (objColour (C := qcohMonoidal hq D) y) ⊗
      (pullbackColourMap hq (prod.fst W D)).obj (objColour (C := qcohMonoidal hq W) E) from
        j).hom).1 (key.allEq _ _))⟩

include adj₀ in
/-- **Maps to the exterior product with a sheaf without global sections** from sheaves pulled back
from the other factor, for sheaves of given classes. -/
theorem subsingleton_hom_of_class (hW : IsPerfectArtinStack W) {E : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hE : IsZero (R₀.obj (objColour (C := qcohMonoidal hq W) E))) (e : M ≅ prod W D)
    (x y : (QCoh D : SSet.{u + 1}) _⦋0⦌) {t : (QCoh M : SSet.{u + 1}) _⦋0⦌}
    (ht : sheafClass t = pullbackClass (e.hom ≫ prod.fst W D) (sheafClass E) *
      pullbackClass (e.hom ≫ prod.snd W D) (sheafClass y)) :
    Subsingleton (HomotopyCategory.mk (V := (truncation 2).obj (QCoh M : SSet.{u + 1}))
      ((underlyingPullback (e.hom ≫ prod.snd W D)).app _ x) ⟶ HomotopyCategory.mk t) := by
  let G := mapHomotopyCategory ((truncation 2).map (underlyingPullback e.inv))
  have hG : G ⋙ mapHomotopyCategory ((truncation 2).map (underlyingPullback e.hom)) = 𝟭 _ := by
    rw [← mapHomotopyCategory_comp, ← underlyingPullback_comp, e.hom_inv_id, underlyingPullback_id]
    exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)
  have : G.Faithful := Functor.Faithful.of_comp_eq (H := 𝟭 _) hG
  have hx : (underlyingPullback e.inv).app _ ((underlyingPullback (e.hom ≫ prod.snd W D)).app _ x) =
      (underlyingPullback (prod.snd W D)).app _ x := by
    rw [underlyingPullback_underlyingPullback, e.inv_hom_id_assoc]
  have ht' : sheafClass ((underlyingPullback e.inv).app _ t) =
      pullbackClass (prod.fst W D) (sheafClass E) * pullbackClass (prod.snd W D) (sheafClass y) :=
    (pullbackClass_sheafClass e.inv t).symm.trans ((congrArg (pullbackClass e.inv) ht).trans
      (pullbackClass_inv_mul e _ _))
  have h := (congrArg (fun v => Subsingleton (HomotopyCategory.mk
    (V := (truncation 2).obj (QCoh (prod W D) : SSet.{u + 1})) v ⟶ HomotopyCategory.mk _)) hx).mpr
      (subsingleton_hom_prod adj₀ hW hE x y ht')
  exact ⟨fun f g => G.map_injective (h.allEq _ _)⟩

end SatakeTheory

end
