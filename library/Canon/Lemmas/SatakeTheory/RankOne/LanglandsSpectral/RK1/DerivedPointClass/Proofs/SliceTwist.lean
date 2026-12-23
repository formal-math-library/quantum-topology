import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.BasePoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductBundle

/-!
# Twists of the bundle of a class on a slice

On the product of a derived point `O` with a prestack `Y` having a point, the bundle of a non-zero
class times line bundles of the two factors is not pulled back from `Y`: the bundle is trivial
along the point, so the factor of `O` comes from the ground field.

## Main results

* `LanglandsSpectral.RankOne.DerivedPoint.IsBundleOfClass.twist_ne`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat InfinityFoundations
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours RK1.preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} {D : DerivedPoint hm O}
  {Y : Prestack k} {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
  {d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree}
  {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L} {cB : SheafClasses (Prestack.prod O Y)}

/-- **Twists of the bundle of a non-zero class on `O × Y` are not pulled back from `Y`.** -/
theorem IsBundleOfClass.twist_ne
    (i : letI := RK1.hasShift_hoSheaves (Prestack.point k);
      L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (h : D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y) e cB) (he : e ≠ 0)
    (y : Prestack.point k ⟶ Y) {v : SheafClasses O} (hv : IsUnit v) {u : SheafClasses Y}
    (hu : IsUnit u) (c : SheafClasses Y) :
    cB * pullbackClass (Prestack.prod.fst O Y) v * pullbackClass (Prestack.prod.snd O Y) u ≠
      pullbackClass (Prestack.prod.snd O Y) c := fun heq => by
  have hid : ∀ {Z : Prestack k} (a : SheafClasses Z), pullbackClass (𝟙 Z) a = a := fun a => by
    obtain ⟨x, rfl⟩ := exists_sheafClass_eq a
    rw [pullbackClass_sheafClass, underlyingPullback_id]
    rfl
  obtain ⟨s, -⟩ := D.exists_point_base
  let σ : Prestack.point k ⟶ O := s ≫ D.baseIncl
  let m : O ⟶ Prestack.prod O Y := Prestack.prod.lift (𝟙 O) (toPoint O ≫ y)
  have hm' : m = Prestack.prod.lift (𝟙 O) (toPoint O) ≫ Prestack.prod.map (𝟙 O) y :=
    Prestack.prod.hom_ext
      (by rw [Category.assoc, Prestack.prod.map_fst, Category.comp_id, Prestack.prod.lift_fst,
        Prestack.prod.lift_fst])
      (by rw [Category.assoc, Prestack.prod.map_snd, Prestack.prod.lift_snd, ← Category.assoc,
        Prestack.prod.lift_snd])
  have hB : pullbackClass m cB = 1 := by
    rw [hm', ← pullbackClass_pullbackClass, h.pullback_point i y, map_one]
  have h₁ := congrArg (pullbackClass m) heq
  rw [map_mul, map_mul, hB, one_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, Prestack.prod.lift_fst, Prestack.prod.lift_snd, hid,
    ← pullbackClass_pullbackClass (toPoint O) y, ← pullbackClass_pullbackClass (toPoint O) y] at h₁
  have h₂ := congrArg (pullbackClass σ) h₁
  rw [map_mul, pullbackClass_pullbackClass σ (toPoint O), pullbackClass_pullbackClass σ (toPoint O),
    toPoint_ext (σ ≫ toPoint O) (𝟙 _), hid, hid] at h₂
  rw [← h₂, map_mul] at h₁
  have hv' : v = pullbackClass (toPoint O) (pullbackClass σ v) :=
    ((hu.map (pullbackClass y)).map (pullbackClass (toPoint O))).mul_right_cancel h₁
  rw [hv', pullbackClass_pullbackClass,
    toPoint_ext (Prestack.prod.fst O Y ≫ toPoint O) (Prestack.prod.snd O Y ≫ toPoint Y),
    ← pullbackClass_pullbackClass, mul_assoc, ← map_mul] at heq
  exact he (h.eq_zero_of_mul_eq (((hv.map _).map _).mul hu) heq)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
