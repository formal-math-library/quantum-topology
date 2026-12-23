import Canon.CobordismSingularities.Reduction.Proofs.Inclusion
import Canon.Lemmas.Supplements.CobordismAction.Proofs.StrataUpTo
import Canon.Lemmas.Supplements.CobordismAction.StrandDatum

/-!
# Bordisms of the shorter datum without singular points of high codimension

The bordisms of a datum whose strata of codimension greater than `j` are empty are equivalent to
those of the shorter datum with the same property.  So the bordisms with strands and beads that have
neither are equivalent to the framed bordisms.

## Main definitions

* `CobordismSingularities.SingularityDatum.strataInclusion X j`: the inclusion of these bordisms.
* `CobordismSingularities.strandBase s t`: the framed bordisms as bordisms without strands and
  beads.

## Main results

* `CobordismSingularities.SingularityDatum.isWeakEquivalence_strataInclusion`
* `CobordismSingularities.isLocal_strandBase`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat CobordismLow.Local
open CobordismSingularities.Reduction
open CobordismSingularities.Collar (bulkBody bulkCoord)

noncomputable section

namespace CobordismSingularities

namespace SingularityDatum

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) {j : ℕ}

/-- The inclusion of the shorter datum on the bordisms whose strata of codimension greater than `j`
are empty. -/
def strataInclusion (j : ℕ) : (X.below.strataUpTo j).toDiagram ⟶ (X.strataUpTo j).toDiagram :=
  Sub.lift ((X.below.strataUpTo j).ι ≫ Functor.uncurry.map X.inclusion) _ fun z =>
    X.mem_strataUpTo_inclusion z.2

/-- The greatest codimension is one of those with empty strata. -/
theorem topEmpty_of_mem (hj : j ≤ k) {d : Index n} {l : SimplexCategoryᵒᵖ}
    (p : ((X.strataUpTo j).toDiagram.obj d).obj l) : TopEmpty (X := X.toShape) p.1 :=
  p.2 (Fin.last (k + 1)) (Nat.lt_succ_of_le hj)

/-- Bordisms of the shorter datum in which the strata of codimension greater than `j` are empty are
equivalent to those of the whole datum. -/
theorem isWeakEquivalence_strataInclusion (hj : j ≤ k) (d : Index n) :
    IsWeakEquivalence ((X.strataInclusion j).app d) := by
  have hI : ∀ {A B : Type} (f : A → B) {S : Set A}, S = ∅ → f '' S = ∅ := fun f _ h =>
    h ▸ Set.image_empty f
  have hG : ∀ {L} (q : ((X.below.strataUpTo j).toDiagram.obj d).obj L) i β,
      (((X.strataInclusion j).app d).app L q).1.1.2 (upIndex i) β =
        GraphInf.shift 1 '' q.1.1.2 i β :=
    fun q i β => congrFun (Fin.lastCases_castSucc (motive := fun j : Fin (k + 2) =>
      Fin _ → Set (X.toShape.Graph j _)) i) β
  let g : (X.strataUpTo j).toDiagram.obj d ⟶ (X.below.strataUpTo j).toDiagram.obj d :=
    { app L := TypeCat.ofHom fun p =>
        ⟨⟨(p.1.1.1, fun i β => topRetract k '' p.1.1.2 (upIndex i) β),
          isTuple_retract (X.topEmpty_of_mem hj p)⟩, fun i hi β => hI _ (p.2 (upIndex i) hi β)⟩
      naturality L L' f := by
        ext p : 3
        exact Subtype.ext (level_ext rfl fun i β =>
          (preimage_map_topRetract f.unop.toOrderHom (p.1.1.2 (upIndex i) β)).symm) }
  refine isWeakEquivalence_of_timed _ g
    (fun L w q => ⟨⟨(q.1.1.1, fun i β => enumTriple (bulkBody k) w 1 '' q.1.1.2 i β),
      isTuple_pathBody q.1 w⟩, fun i hi β => hI _ (q.2 i hi β)⟩)
    (fun f w q => Subtype.ext (level_ext rfl fun i β =>
      preimage_map_enumTriple f.unop.toOrderHom w 1 (q.1.1.2 i β)))
    (fun L q => Subtype.ext (level_ext rfl fun i β => ?_))
    (fun L q => Subtype.ext (level_ext rfl fun i β => ?_))
    (fun L w p => ⟨⟨(p.1.1.1, fun i β => enumTriple (bulkCoord k) w 1 '' p.1.1.2 i β),
      isTuple_pathTop (X.topEmpty_of_mem hj p) w⟩, fun i hi β => hI _ (p.2 i hi β)⟩)
    (fun f w p => Subtype.ext (level_ext rfl fun i β =>
      preimage_map_enumTriple f.unop.toOrderHom w 1 (p.1.1.2 i β)))
    (fun L p => Subtype.ext (level_ext rfl fun i β => ?_))
    (fun L p => Subtype.ext (level_ext rfl (forall_fin_top (fun β => ?_) fun i β => ?_)))
  · exact (congrArg (· '' q.1.1.2 i β) (funext (enumTriple_zero 1))).trans (Set.image_id _)
  · refine Eq.trans ?_ (congrArg (topRetract k '' ·) (hG q i β)).symm
    exact ((Set.image_image _ _ _).trans (Set.image_congr fun z _ => topRetract_shift z)).symm
  · exact (congrArg (· '' p.1.1.2 i β) (funext (enumTriple_zero 1))).trans (Set.image_id _)
  · exact (hI _ (X.topEmpty_of_mem hj p β)).trans
      (X.topEmpty_of_mem hj (((X.strataInclusion j).app d).app L (g.app L p)) β).symm
  · exact ((hG (g.app L p) i β).trans (image_shift_topRetract _)).symm

/-- All codimensions of a datum are at most its length. -/
theorem mem_strataUpTo_length (X : SingularityDatum n k) {d : Index n} {l : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj X.bord).obj d).obj l) : (X.strataUpTo k).Mem p :=
  fun i hi => absurd i.isLt (by omega)

/-- Larger codimensions give more bordisms. -/
theorem strataUpTo_mono (X : SingularityDatum n k) {i j : ℕ} (h : i ≤ j) :
    X.strataUpTo i ≤ X.strataUpTo j :=
  fun _ _ _ hp a ha => hp a (h.trans_lt ha)

/-- The bordisms of the shorter datum, as bordisms without points of the greatest codimension. -/
def toStrataUpTo : Functor.uncurry.obj X.below.bord ⟶ (X.strataUpTo k).toDiagram :=
  Sub.lift (𝟙 _) _ X.below.mem_strataUpTo_length ≫ X.strataInclusion k

/-- Up to equivalence there are no other bordisms without points of the greatest codimension. -/
theorem isLocal_toStrataUpTo : IsLocal X.toStrataUpTo :=
  have := Sub.isIso_lift (𝟙 (Functor.uncurry.obj X.below.bord)) (X.below.strataUpTo k)
    X.below.mem_strataUpTo_length (fun h => h) fun p _ => ⟨p, rfl⟩
  (isLocal_of_isIso _).comp (isLocal_of_levelwise (X.isWeakEquivalence_strataInclusion le_rfl))

end SingularityDatum

section Strands

variable {V E : Type} (s t : E → V)

/-- The framed bordisms as the bordisms without strands and beads. -/
def strandBase : Functor.uncurry.obj (PBordFrGamma 3 3) ⟶
    ((strandDatum s t).strataUpTo 1).toDiagram :=
  Functor.uncurry.map ((strandDatum s t).below.below.baseInclusion PUnit.unit) ≫
    (strandDatum s t).below.toStrataUpTo ≫ (strandDatum s t).strataInclusion 1

/-- **Up to equivalence the framed bordisms are the bordisms without strands and beads.** -/
theorem isLocal_strandBase : IsLocal (strandBase s t) := by
  have : Subsingleton ((strandDatum s t).below.below.Label 0) :=
    inferInstanceAs (Subsingleton PUnit)
  refine (isLocal_of_levelwise fun d =>
    (strandDatum s t).below.below.isWeakEquivalence_baseInclusion (fun i => ?_) PUnit.unit d.1
      d.2).comp ((strandDatum s t).below.isLocal_toStrataUpTo.comp
      (isLocal_of_levelwise ((strandDatum s t).isWeakEquivalence_strataInclusion one_le_two)))
  obtain rfl := Fin.eq_zero i
  exact inferInstanceAs (IsEmpty PEmpty)

end Strands

end CobordismSingularities

end
