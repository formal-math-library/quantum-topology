/-
The erased empty graph in the pointed category of a group.
-/
import Canon.Lemmas.StringNet.PointedSkelRebase
import Canon.Lemmas.StringNet.PointedSkelVertexMove
import Canon.Lemmas.StringNet.VertexErasureLift

/-!
# Erasing a vertex from the empty graph in the pointed category of a group

This file records that the formula which erases a vertex on graphs with compatible data, after
writing a graph with these data, sends the empty graph, all labels `1` and all scalars `1`, to
the empty graph.

## Main results

* `StringNet.coeff_erasedVertexGraph_reorientRebase_eq_one`: the number of the empty graph
  stays `1`.
-/

universe w u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable {k : Type w} [Field k] {A : Type u} [Group A]
  [PivotalCategoryB (PointedSkel k A)]
  {D V E F D' V' E' F' : Type t} [Fintype D] [Fintype D'] [Fintype F] [Fintype F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- A linear map that agrees with the erased graph on graphs with compatible data sends the empty
graph, written with these data, to the empty graph. -/
theorem coeff_erasedVertexGraph_reorientRebase_eq_one
    (hp : ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1)
    (h : M.IsVertexErasure M' ι d) (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f)
    (τ : space k (PointedSkel k A) M (liftOrientation h o') (liftBase h hbase') →ₗ[k]
      space k (PointedSkel k A) M' o' base')
    (hτ : ∀ X ψ, τ (mk k M (liftOrientation h o') (liftBase h hbase') X ψ) =
      mk k M' o' base'
        (erasedVertexGraph _ h (liftOrientation_apply h o') (liftBase_face h hbase') ⟨X, ψ⟩).1
        (erasedVertexGraph _ h (liftOrientation_apply h o') (liftBase_face h hbase') ⟨X, ψ⟩).2)
    (X : E → PointedSkel k A) (hX : ∀ e, (X e).as = 1) :
    pointedCoeff k M' o' base' hbase' (τ (reorientRebase k o (liftOrientation h o')
        (fun f => (hbase f).trans (face_liftBase h hbase' f).symm)
        (mk k M o base X (unitVertex M o base X)))) (fun _ => 1) = 1 := by
  have hrev : ∀ e, (reverseColour M o (liftOrientation h o') X e).as = 1 := fun e => by
    unfold reverseColour
    cases agree M o (liftOrientation h o') e
    · exact (congrArg (·⁻¹) (hX e)).trans inv_one
    · exact hX e
  have hone : ∀ (o₁ : Orientation M) (base₁ : F → D) (Y : E → PointedSkel k A),
      (∀ e, (Y e).as = 1) → ∏ f, (unitVertex M o₁ base₁ Y f).1 = 1 := fun o₁ base₁ Y hY =>
    Finset.prod_eq_one fun f _ => unitVertex_val (by
      rw [boundaryWord, listObj_as]
      refine List.prod_eq_one fun a ha => ?_
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
      simp [leg, signed_as, hY])
  have h1 : reorientRebase k o (liftOrientation h o')
      (fun f => (hbase f).trans (face_liftBase h hbase' f).symm)
      (mk k M o base X (unitVertex M o base X)) =
      mk k M (liftOrientation h o') (liftBase h hbase')
        (reverseColour M o (liftOrientation h o') X) (unitVertex M _ _ _) := by
    apply pointedCoeff_injective (face_liftBase h hbase')
    rw [pointedCoeff_reorientRebase_mk hp (hbase₁ := face_liftBase h hbase'), pointedCoeff_mk,
      hone _ _ X hX, hone _ _ _ hrev]
  rw [h1, hτ, pointedCoeff_mk]
  have hlab : (fun e => (eraseVertexColour M ι d o'
      (reverseColour M o (liftOrientation h o') X) e).as) = fun _ => (1 : A) := funext fun e => by
    unfold eraseVertexColour
    cases isMerged M ι d (posDart M' o' e)
    · exact hrev _
    · exact (congrArg₂ (· * ·) (hrev _) (hrev _)).trans (one_mul 1)
  rw [Finset.prod_eq_one fun f _ => ?_]
  · change Finsupp.single (fun e => (eraseVertexColour M ι d o'
      (reverseColour M o (liftOrientation h o') X) e).as) (1 : k) (fun _ => 1) = 1
    rw [hlab, Finsupp.single_eq_same]
  change (unitVertex M _ _ _ (M.face (ι (base' f))) ≫ (wordIso h _ _ _ f).hom).1 = 1
  rw [PointedSkel.comp_val, wordIso_hom_val, unitVertex_val ?_, mul_one]
  rw [boundaryWord, listObj_as]
  refine List.prod_eq_one fun a ha => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
  simp [leg, signed_as, hrev]

end StringNet
