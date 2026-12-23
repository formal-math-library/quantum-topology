/-
Framed manifolds over the link as manifolds with a map from their tangent bundle.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.Edges
import Canon.Lemmas.Supplements.OverLink.StructuredManifold.Category
import Canon.Lemmas.Supplements.OverLink.StructuredManifold.Deformation
import Canon.Lemmas.Supplements.OverLink.StructuredManifold.Homotopy
import Canon.Lemmas.Supplements.OverLink.StructuredManifold.Retract

/-!
# Framed manifolds over the link as manifolds with a map from their tangent bundle

Let `V` be the part of `ℝ^n` off `ℝ^d`, with the tangent bundle `V × ℝ^n`.  The ∞-operad of framed
manifolds over the link of `ℝ^d` is that of all `n`-manifolds with a map of bundles from their
tangent bundle to that of `V` which is an isomorphism on every fibre.

## Main definitions and results

* `Supplements.OverLink.toComplement`: the functor that gives the equivalence.
* `Supplements.OverLink.exists_isEquivalence_operad`: the equivalence of ∞-operads.
-/

open CategoryTheory Topology Simplicial InfinityCat FactorizationHomology
open FurtherTheory FurtherTheory.OverLink FurtherTheory.LinkManifold
open ChainFactorization SliceExtension Supplements.TangentLift
open scoped NNReal unitInterval

noncomputable section

namespace Supplements.OverLink

variable {d n : ℕ}

/-- The part of `ℝ^n` off `ℝ^d`. -/
abbrev Complement (d n : ℕ) : Type := {x : Fin n → ℝ // rest d n x ≠ 0}

/-- The framed manifolds over the link as manifolds with a map of bundles from their tangent bundle:
on points it is the map to the link, on fibres the framing. -/
def toComplement (d n : ℕ) : LinkManifold d n ⥤ Lift n (Complement d n) where
  obj M := ⟨M.piece, (linkIncl d n).comp M.toLink, 1⟩
  map f := ⟨(⟨((LinkManifold.Hom.emb f).map, LinkManifold.Hom.length f,
    (linkIncl d n).comp (LinkManifold.Hom.path f)),
      fun p => congrArg (linkIncl d n) (LinkManifold.Hom.path_zero f p),
        fun t p h => congrArg (linkIncl d n) (LinkManifold.Hom.path_of_le f t p h)⟩,
          (homOf f).2), (isTangentMap_iff (homOf f)).2 (LinkManifold.Hom.emb f).2⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (Prod.ext (LCOver.Hom.ext rfl rfl (ContinuousMap.ext fun _ =>
    apply_ite (linkIncl d n) _ _ _)) rfl)

variable {M N : LinkManifold d n}

/-- The direction from `ℝ^d` makes a morphism between the values of two framed manifolds over the
link a morphism over the link. -/
def ofComplement (f : (toComplement d n).obj M ⟶ (toComplement d n).obj N) : M ⟶ N :=
  ofLift ⟨(⟨(f.1.1.1.1, f.1.1.1.2.1, (direction d n).comp f.1.1.1.2.2), fun p =>
    (congrArg (direction d n) (f.1.1.2.1 p)).trans (direction_linkIncl _),
      fun t p h => (congrArg (direction d n) (f.1.1.2.2 t p h)).trans (direction_linkIncl _)⟩,
        f.1.2), f.2⟩

/-- A deformation of the space of morphisms between two values: the homotopy moves to the link. -/
def retract (M N : LinkManifold d n) :
    C(I × ((toComplement d n).obj M ⟶ (toComplement d n).obj N),
      (toComplement d n).obj M ⟶ (toComplement d n).obj N) where
  toFun q := ⟨(⟨(q.2.1.1.1.1, q.2.1.1.1.2.1,
    (linkRetraction d n).comp ((ContinuousMap.const _ q.1).prodMk q.2.1.1.1.2.2)),
      fun p => (congrArg (fun x => linkRetraction d n (q.1, x)) (q.2.1.1.2.1 p)).trans
        (linkRetraction_linkIncl _ _), fun t p h =>
          (congrArg (fun x => linkRetraction d n (q.1, x)) (q.2.1.1.2.2 t p h)).trans
            (linkRetraction_linkIncl _ _)⟩, q.2.1.2), q.2.2⟩
  continuous_toFun := by
    have hf : Continuous fun q : I × ((toComplement d n).obj M ⟶ (toComplement d n).obj N) =>
      q.2.1 := continuous_subtype_val.comp continuous_snd
    have h := continuous_subtype_val.comp hf.fst
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
      (h.fst.prodMk (h.snd.fst.prodMk ?_)) _) hf.snd) _
    exact ContinuousMap.continuous_of_continuous_uncurry _ ((linkRetraction d n).continuous.comp
      (continuous_fst.fst.prodMk (continuous_eval.comp
        ((h.snd.snd.comp continuous_fst).prodMk continuous_snd))))

/-- The functor is continuous on spaces of morphisms. -/
theorem continuous_toComplement : Continuous fun f : M ⟶ N => (toComplement d n).map f := by
  have h : Continuous fun f : M ⟶ N => f.1 := continuous_subtype_val
  exact Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
    (((Emb1.continuous_map _ _).comp h.fst).prodMk (h.snd.fst.prodMk
      ((linkIncl d n).continuous_postcomp.comp h.snd.snd))) _)
        (((Emb1.continuous_path _ _).comp h.fst).subtype_mk _)) _

/-- The morphism over the link depends continuously on the morphism. -/
theorem continuous_ofComplement : Continuous (ofComplement (M := M) (N := N)) := by
  have hf : Continuous fun f : (toComplement d n).obj M ⟶ (toComplement d n).obj N => f.1 :=
    continuous_subtype_val
  have h := continuous_subtype_val.comp hf.fst
  exact (continuous_ofLift M N).comp (Continuous.subtype_mk (Continuous.prodMk
    (Continuous.subtype_mk (h.fst.prodMk (h.snd.fst.prodMk
      ((direction d n).continuous_postcomp.comp h.snd.snd))) _) hf.snd) _)

/-- Morphisms over the link are recovered from their values. -/
theorem ofComplement_toComplement (f : M ⟶ N) : ofComplement ((toComplement d n).map f) = f :=
  LinkManifold.Hom.ext rfl rfl (ContinuousMap.ext fun _ => direction_linkIncl _)

/-- At the end of the deformation every morphism is a value of the functor. -/
theorem toComplement_ofComplement (f : (toComplement d n).obj M ⟶ (toComplement d n).obj N) :
    (toComplement d n).map (ofComplement f) = retract M N (1, f) :=
  Subtype.ext (Prod.ext (LCOver.Hom.ext rfl rfl (ContinuousMap.ext fun _ =>
    (linkRetraction_one _).symm)) rfl)

/-- Every map to the part of `ℝ^n` off `ℝ^d` moves to its direction from `ℝ^d`. -/
def toDirection {X : LCSpace} (g : C(X.carrier, Complement d n)) :
    (⟨X, g⟩ : LCOver (Complement d n)) ⟶ ⟨X, (linkIncl d n).comp ((direction d n).comp g)⟩ :=
  ⟨(.id _, 1, (linkRetraction d n).comp ⟨fun q => (Set.projIcc 0 1 zero_le_one (q.1 : ℝ), g q.2),
    (continuous_projIcc.comp (NNReal.continuous_coe.comp continuous_fst)).prodMk
      (g.continuous.comp continuous_snd)⟩), fun p => by
        change linkRetraction d n (Set.projIcc 0 1 zero_le_one 0, g p) = g p
        rw [Set.projIcc_left]
        exact linkRetraction_zero _, fun t p h => by
        change linkRetraction d n (Set.projIcc 0 1 zero_le_one (t : ℝ), g p) = _
        rw [Set.projIcc_of_right_le _ (NNReal.one_le_coe.2 h)]
        exact linkRetraction_one _⟩

/-- The functor is an embedding on spaces of morphisms. -/
theorem isEmbedding_toComplement_map (M N : LinkManifold d n) :
    IsEmbedding fun f : M ⟶ N => (toComplement d n).map f :=
  Function.LeftInverse.isEmbedding ofComplement_toComplement continuous_ofComplement
    continuous_toComplement

/-- The functor keeps embeddings disjoint. -/
theorem keepsDisjoint_toComplement (d n : ℕ) : KeepsDisjoint (LinkManifold.points d n)
    (Lift.points n (Complement d n)) (toComplement d n) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

/-- The map of ∞-operads given by the functor. -/
def toOperad (d n : ℕ) : (overLink d n).left ⟶ Lift.operad n (Complement d n) :=
  operadicNerveMap (keepsDisjoint_toComplement d n) fun M N =>
    (isEmbedding_toComplement_map M N).continuous

/-- The map of ∞-operads is an equivalence. -/
theorem isEquivalence_toOperad (d n : ℕ) : IsEquivalence (toOperad d n) := by
  refine isEquivalence_operadicNerveMap (keepsDisjoint_toComplement d n) rfl
    (fun f => f.2.1.injective) isEmbedding_toComplement_map retract (fun _ _ _ => rfl)
      (fun M N f => ?_) (fun M N f => ⟨ofComplement f, toComplement_ofComplement f⟩)
        (fun M N f => ?_) fun Y => ?_
  · exact Subtype.ext (Prod.ext (LCOver.Hom.ext rfl rfl (ContinuousMap.ext fun _ =>
      linkRetraction_zero _)) rfl)
  · exact Subtype.ext (Prod.ext (LCOver.Hom.ext rfl rfl (ContinuousMap.ext fun _ =>
      linkRetraction_linkIncl _ _)) rfl)
  · obtain ⟨M, g, ⟨i⟩⟩ := Y.exists_iso
    exact ⟨LinkManifold.of (Sum.inr M) ((direction d n).comp g), Lift.exists_joined i
      (toDirection (X := ⟨Piece.pts (Sum.inr M : Piece n)⟩) g) rfl⟩

/-- **Framed manifolds over the link are the manifolds with a map from their tangent bundle** to
that of the part of `ℝ^n` off `ℝ^d`, by an isomorphism on every fibre.  This is an equivalence of
∞-operads; the morphisms are all smooth open embeddings. -/
theorem exists_isEquivalence_operad (d n : ℕ) :
    ∃ T : (overLink d n).left ⟶ Lift.operad n (Complement d n),
      IsEquivalence T ∧ T ≫ Lift.operad.proj n (Complement d n) = overLink.proj d n :=
  ⟨toOperad d n, isEquivalence_toOperad d n,
    LinkManifold.proj_eq.symm ▸ operadicNerveMap_comp_proj (keepsDisjoint_toComplement d n) _⟩

end Supplements.OverLink
