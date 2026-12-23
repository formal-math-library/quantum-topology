/-
The pointed category: scalars of a change of orientation and first sides, and of filling in a
puncture.
-/
import Canon.Lemmas.StringNet.PointedSkelRebase
import Canon.Lemmas.StringNet.VertexLoops
import Canon.Lemmas.StringNet.VertexNet

/-!
# Filling in a puncture in the pointed category of a group

In the pointed category of a group a coloured graph is a labelling with a scalar at every face.
When all pivotal isomorphisms have scalar `1`, another orientation or other first sides change
neither the product of the scalars nor the label of the strand that leaves a face across a given
dart. So filling in a puncture keeps the product of the scalars, and the strand across the new
edge carries the product of the labels of the two strands that leave the face on its left.

## Main results

* `StringNet.pointedCoeff_eraseVertexNet_mk`: filling in a puncture.
-/

universe w u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Fill

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {D V E F D' V' E' F' : Type t} [Fintype D] [Fintype D'] [Fintype F] [Fintype F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

open Classical in
/-- **Filling in a puncture in the pointed category.** The product of the scalars is kept. The
strand across an edge `e` of the new map, seen from its positive dart `x`, has the label of the
leg across `ι x`, times the label of the leg across the next side when `e` is the edge made of
the two edges at the erased vertex. -/
theorem pointedCoeff_eraseVertexNet_mk
    (hp : ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1)
    (h : M.IsVertexErasure M' ι d) (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → PointedSkel k A)
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    pointedCoeff k M' o' base' hbase' (eraseVertexNet k h hbase hbase' (mk k M o base X ψ)) =
      Finsupp.single
        (fun e =>
          if ι (posDart M' o' e) = M.flip d ∨ ι (posDart M' o' e) = M.flip (M.rot d) then
            (leg M o X (ι (posDart M' o' e))).as *
              (leg M o X ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))).as
          else (leg M o X (ι (posDart M' o' e))).as)
        (∏ f, (ψ f).1) := by
  have hX := pointedCoeff_reorientRebase_mk hp (o₁ := liftOrientation h o')
    (fun f => (hbase f).trans (face_liftBase h hbase' f).symm) (face_liftBase h hbase') X ψ
  have hu : ∏ f, (ψ f).1 ≠ 0 → ∏ f, (unitVertex M (liftOrientation h o') (liftBase h hbase')
      (reverseColour M o (liftOrientation h o') X) f).1 = 1 := by
    refine fun h0 => Finset.prod_eq_one fun f _ => unitVertex_val ?_
    have h2 : (boundaryWord M o base X f).as = 1 := by
      by_contra hne
      exact Finset.prod_ne_zero_iff.1 h0 f (Finset.mem_univ f)
        (PointedSkel.val_eq_zero _ (Ne.symm hne))
    have hF : M.face (base f) = M.face (liftBase h hbase' f) :=
      (hbase f).trans (face_liftBase h hbase' f).symm
    rw [boundaryWord, listObj_as] at h2 ⊢
    rw [walk_eq_append hF, List.map_append, List.prod_append] at h2
    rw [List.map_congr_left fun y _ => leg_reverseColour_as X y, walk_eq_append' hF,
      List.map_append, List.prod_append]
    exact mul_eq_one_comm.1 h2
  have h1 : reorientRebase k o (liftOrientation h o')
      (fun f => (hbase f).trans (face_liftBase h hbase' f).symm) (mk k M o base X ψ) =
      (∏ f, (ψ f).1) • mk k M (liftOrientation h o') (liftBase h hbase')
        (reverseColour M o (liftOrientation h o') X) (unitVertex M _ _ _) := by
    apply pointedCoeff_injective (face_liftBase h hbase')
    rw [hX, map_smul, pointedCoeff_mk, Finsupp.smul_single, smul_eq_mul]
    by_cases h0 : ∏ f, (ψ f).1 = 0
    · rw [h0, zero_mul]
    · rw [hu h0, mul_one]
  rw [eraseVertexNet, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, map_smul, map_smul,
    pointedCoeff_eraseVertexNetOfCompatible_mk, Finsupp.smul_single, smul_eq_mul]
  by_cases h0 : ∏ f, (ψ f).1 = 0
  · rw [h0, zero_mul, Finsupp.single_zero, Finsupp.single_zero]
  · rw [hu h0, mul_one]
    congr 1
    funext e
    have hpos : o'.1 (posDart M' o' e) = true := apply_posDart M' o' e
    by_cases hm : ι (posDart M' o' e) = M.flip d ∨ ι (posDart M' o' e) = M.flip (M.rot d)
    · have hmm := (isMerged_eq_true_iff (posDart M' o' e)).2 hm
      have ho1 : (liftOrientation h o').1 (ι (posDart M' o' e)) = true :=
        (liftOrientation_apply h o' _).symm.trans hpos
      have ho2 := (apply_faceStep_of_isMerged h (liftOrientation_apply h o') hmm).trans hpos
      rw [if_pos hm, ← leg_reverseColour_as (o₁ := liftOrientation h o') X,
        ← leg_reverseColour_as (o₁ := liftOrientation h o') X, eraseVertexColour, hmm, signed_as,
        signed_as, ho1, ho2]
      rfl
    · have hmm : isMerged M ι d (posDart M' o' e) = false := by
        rw [← Bool.not_eq_true, isMerged_eq_true_iff]
        exact hm
      have ho1 : (liftOrientation h o').1 (ι (posDart M' o' e)) = true :=
        (liftOrientation_apply h o' _).symm.trans hpos
      rw [if_neg hm, ← leg_reverseColour_as (o₁ := liftOrientation h o') X, eraseVertexColour,
        hmm, signed_as, ho1]
      rfl

end Fill

end StringNet
