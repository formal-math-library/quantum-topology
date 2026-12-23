/-
Every cell decomposition of the sphere has a sphere value.
-/
import Canon.Lemmas.CombinatorialMap.Components
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereBase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereChoices
import Canon.Lemmas.StringNet.TransitionConnect

/-!
# Sphere values on every decomposition of the sphere

Two decompositions of the sphere are joined by erasures of edges and vertices and their
inverses, and a sphere value passes through each of them.

## Main results

* `hasSphereValue_iff_of_joined`: joined maps.
* `hasSphereValue_of_componentEulerChar`: a connected map of Euler characteristic two.
-/

universe w v u

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat CombinatorialMapB

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
  {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}

include hdim

/-- **Sphere values pass between joined maps**, for any choices on either. -/
theorem hasSphereValue_iff_of_joined {D' V' E' F' : Type} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} (h : M.Joined M') (o : Orientation M)
    (o' : Orientation M') {base : F → D} (hbase : ∀ f, M.face (base f) = f) {base' : F' → D'}
    (hbase' : ∀ f, M'.face (base' f) = f) :
    HasSphereValue k C M o base ↔ HasSphereValue k C M' o' base' :=
  h.rel (P := fun A B => ∀ (oA : Orientation A.map) (oB : Orientation B.map)
      (bA : A.Face → A.Dart) (_ : ∀ f, A.map.face (bA f) = f)
      (bB : B.Face → B.Dart) (_ : ∀ f, B.map.face (bB f) = f),
      HasSphereValue k C A.map oA bA ↔ HasSphereValue k C B.map oB bB)
    (fun _ oA oB bA hA bB hB =>
      hasSphereValue_choices_iff k oB fun f => (hA f).trans (hB f).symm)
    (fun _ _ h oB oA bB hB bA hA => (h oA oB bA hA bB hB).symm)
    (fun _ B _ h h' oA oC bA hA bC hC => by
      obtain ⟨⟨oB⟩, ⟨bB⟩⟩ := nonempty_orientation_and_firstSides B.map
      exact (h oA oB bA hA bB.1 bB.2).trans (h' oB oC bB.1 bB.2 bC hC))
    (fun A _ _ _ h oA oB bA hA bB hB => by
      have hc := eraseCompatible_split_merged h hB oA
      exact (hasSphereValue_choices_iff k oA
        (fun f => (hA f).trans (face_splitFirstSide h hB f).symm)).trans
        ((hasSphereValue_eraseEdge_iff hc).trans (hasSphereValue_choices_iff k oB
          fun f => (face_mergedFirstSide h hB f).trans (hB f).symm)))
    (fun A _ _ _ h oA oB bA hA bB hB =>
      (hasSphereValue_choices_iff k (liftOrientation h oB)
        (fun f => (hA f).trans (face_liftBase h hB f).symm)).trans
        (hasSphereValue_eraseVertex_iff h (liftOrientation_apply h oB) (liftBase_face h hB) hB
          hdim IsFusion.unit_end))
    o o' base hbase base' hbase'

/-- **Every cell decomposition of the sphere has a sphere value.** -/
theorem hasSphereValue_of_componentEulerChar (d : D)
    (hconn : ∀ d', M.component d' = M.component d)
    (hχ : M.componentEulerChar (M.component d) = 2) (o : Orientation M) {base : F → D}
    (hbase : ∀ f, M.face (base f) = f) : HasSphereValue k C M o base :=
  (hasSphereValue_iff_of_joined hdim
    (joined_of_haveHomeomorphicSurfaces d (haveHomeomorphicSurfaces_loopSphere d hconn hχ))
    o loopSphereOrientation hbase (by decide)).2 hasSphereValue_loopSphere

end ShortProofs.TuraevViroExtended
