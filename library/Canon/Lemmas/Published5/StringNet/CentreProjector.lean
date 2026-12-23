import Canon.Lemmas.Published5.StringNet.CircleRetract
import Canon.Lemmas.TensorCat.CentreProjector

/-!
# The Drinfeld centre as the completed category of boundary values on the circle

The completion of the category of boundary values on the circle is equivalent to the Drinfeld centre
(Kirillov, *String-net model of Turaev–Viro invariants*, Theorem 6.4). An object of the centre goes
to the image of a projector on the boundary value with the object of the category under it: the
weighted loops around the annulus that cross the radial strand by the half-braiding (Figure 16).

## Main definitions and results

* `Published5.StringNet.centreLoop`, `Published5.StringNet.centreProjector`: the loop in one colour,
  and the projector.
* `Published5.StringNet.exists_centreEquivalence`: the equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Autonomous TensorCat Idempotents

noncomputable section

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The string net on the annulus with one loop coloured `Z` around the annulus, which crosses the
radial strand, an object `Y` of the Drinfeld centre, by its half-braiding. -/
def centreLoop {V : CircleValue C} {Y : DrinfeldCenter C}
    (v : listObj (fun X => X) V.colours ≅ (DrinfeldCenter.forget C).obj Y) (Z : C) :
    CircleCat.obj k V ⟶ CircleCat.obj k V :=
  (cutAnnulus k (isUnitCentral_of_isFusion k C) V V).symm (Tube.crossLoop k v Z)

/-- The string net on the annulus that projects to an object of the Drinfeld centre: the loops in
all simple colours, weighted by their dimensions and divided by the dimension of the category. -/
def centreProjector {V : CircleValue C} {Y : DrinfeldCenter C}
    (v : listObj (fun X => X) V.colours ≅ (DrinfeldCenter.forget C).obj Y) :
    CircleCat.obj k V ⟶ CircleCat.obj k V :=
  (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ •
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • centreLoop k v i.out

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
theorem cutAnnulus_centreProjector {V : CircleValue C} {Y : DrinfeldCenter C}
    (v : listObj (fun X => X) V.colours ≅ (DrinfeldCenter.forget C).obj Y) :
    cutAnnulus k (isUnitCentral_of_isFusion k C) V V (centreProjector k v) =
      Tube.loopProjector k v := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine (LinearEquiv.map_smul _ _ _).trans (congrArg (_ • ·) ?_)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (map_sum (cutAnnulus k (isUnitCentral_of_isFusion k C) V V) _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact (LinearEquiv.map_smul _ _ _).trans (congrArg (_ • ·) (LinearEquiv.apply_symm_apply _ _))

variable (C) in
/-- **The completed category of boundary values on the circle is the Drinfeld centre**, and an
object of the centre is the image of its projector. -/
theorem exists_centreEquivalence : ∃ E : DrinfeldCenter C ≌ Karoubi (Mat_ (CircleCat k C)),
    ∀ (Y : DrinfeldCenter C) (V : CircleValue C)
      (v : listObj (fun X => X) V.colours ≅ (DrinfeldCenter.forget C).obj Y),
      ∃ (s : E.functor.obj Y ⟶ (circleEmbedding k C).obj (CircleCat.obj k V))
        (r : (circleEmbedding k C).obj (CircleCat.obj k V) ⟶ E.functor.obj Y),
        s ≫ r = 𝟙 _ ∧ r ≫ s = (circleEmbedding k C).map (centreProjector k v) := by
  have hC : IsFusion k C := inferInstance
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hic : IsIdempotentComplete C := by
    let := IsLocallyFinite.toAbelian k C
    infer_instance
  let _ : Preadditive (DrinfeldCenter C) := centerPreadditive
  have : HasFiniteBiproducts (DrinfeldCenter C) := CenterBiproduct.hasFiniteBiproducts
  have : IsIdempotentComplete (DrinfeldCenter C) := CenterRetract.isIdempotentComplete
  have h := isSplitSemisimple_out k hC
  let F : TubeCat k C ⥤ DrinfeldCenter C := CutNetCat.toCenter k h
  have : F.Additive := CutNetCat.toCenter_additive k h
  have : F.Full := CutNetCat.toCenter_full k h
  have : F.Faithful := CutNetCat.toCenter_faithful k h
  have key : ∀ (Y : DrinfeldCenter C) (V : CircleValue C)
      (v : listObj (fun X => X) V.colours ≅ (DrinfeldCenter.forget C).obj Y),
      ∃ (s : Y ⟶ (cutCircle k C ⋙ F).obj (CircleCat.obj k V))
        (r : (cutCircle k C ⋙ F).obj (CircleCat.obj k V) ⟶ Y),
        s ≫ r = 𝟙 Y ∧ r ≫ s = (cutCircle k C ⋙ F).map (centreProjector k v) := by
    intro Y V v
    obtain ⟨s, r, h1, h2⟩ := Tube.exists_toCenter_loopProjector k h v
    refine ⟨s, r, h1, h2.trans ?_⟩
    exact congrArg (Tube.toCenter k h _ _) (cutAnnulus_centreProjector k v).symm
  obtain ⟨E, hE⟩ := exists_karoubi_mat_equivalence_retract (cutCircle k C ⋙ F) fun Y => by
    let V : CircleValue C := ⟨[(0, (DrinfeldCenter.forget C).obj Y)], List.pairwise_singleton _ _,
      by norm_num⟩
    obtain ⟨s, r, h1, -⟩ := key Y V (ρ_ _)
    exact ⟨_, s, r, h1⟩
  refine ⟨E, fun Y V v => ?_⟩
  obtain ⟨s, r, h1, h2⟩ := key Y V v
  exact hE Y _ s r _ h1 h2

end Published5.StringNet
