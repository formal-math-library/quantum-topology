import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TupleCharts

/-!
# The tuples of a colour as the points of a scheme

The tuples of points of a curve with the labels of a colour, disjoint for different clusters, are
the points of an open part of a power of the curve.

## Main definitions and results

* `SatakeTheory.clusterScheme`: the open part;
* `SatakeTheory.clusterTuple`, `SatakeTheory.isIso_clusterTuple`: its points are the tuples.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.BeilinsonDrinfeld (power coord tuple)
open SatakeTheory.IsTupleChart (clusterOpen isClusterDisjoint_iff)

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
  (c : FactorisationColour.{u + 1})

/-- The open part of the power of a scheme where points of different clusters are disjoint. -/
@[reducible] def clusterScheme : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((clusterOpen X c).ι ≫ (power X (ULift.{u} c.Label)).hom)

/-- Its inclusion. -/
@[reducible] def clusterInclusion : clusterScheme X c ⟶ power X (ULift.{u} c.Label) :=
  Over.homMk (clusterOpen X c).ι

/-- The coordinates of a point of the open part. -/
def clusterTuple :
    (Scheme.schemePoints (CommRingCat.of k)).obj (clusterScheme X c) ⟶ colourTuples X c where
  app A := ↾fun y : testScheme A ⟶ clusterScheme X c =>
    ⟨fun i => coord (y ≫ clusterInclusion X c) ⟨i⟩, isClusterDisjoint_iff.2 (by
      have h : (tuple fun i : ULift.{u} c.Label => coord (y ≫ clusterInclusion X c) i) =
          y ≫ clusterInclusion X c :=
        BeilinsonDrinfeld.power_hom_ext fun i => BeilinsonDrinfeld.coord_tuple _ i
      rw [h]
      exact (Set.range_comp_subset_range y.left (clusterOpen X c).ι).trans
        (clusterOpen X c).range_ι.le)⟩
  naturality A B f := ConcreteCategory.hom_ext _ _ fun (y : testScheme A ⟶ clusterScheme X c) =>
    Subtype.ext (funext fun i => (congrArg (coord · (⟨i⟩ : ULift.{u} c.Label))
      (Category.assoc (testHom f) y (clusterInclusion X c))).trans
        (BeilinsonDrinfeld.coord_comp (testHom f) (y ≫ clusterInclusion X c) ⟨i⟩))

/-- **The tuples of a colour are the points of a scheme.** -/
theorem isIso_clusterTuple : IsIso (clusterTuple X c) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun A => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro (y : testScheme A ⟶ clusterScheme X c) (y' : testScheme A ⟶ clusterScheme X c) h
    have h' : y ≫ clusterInclusion X c = y' ≫ clusterInclusion X c :=
      BeilinsonDrinfeld.power_hom_ext fun i => congrFun (congrArg Subtype.val h) i.down
    exact Over.OverMorphism.ext ((cancel_mono (clusterOpen X c).ι).1
      (congrArg CommaMorphism.left h'))
  · intro x
    let t := tuple fun i : ULift.{u} c.Label => x.1 i.down
    have ht : Set.range t.left ⊆ Set.range (clusterOpen X c).ι :=
      (isClusterDisjoint_iff.1 x.2).trans (clusterOpen X c).range_ι.ge
    let y : testScheme A ⟶ clusterScheme X c :=
      Over.homMk (IsOpenImmersion.lift (clusterOpen X c).ι t.left ht) (by
        change _ ≫ (clusterOpen X c).ι ≫ _ = _
        rw [IsOpenImmersion.lift_fac_assoc, Over.w])
    have hy : y ≫ clusterInclusion X c = t :=
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    refine ⟨y, Subtype.ext (funext fun i => ?_)⟩
    exact (congrArg (coord · (⟨i⟩ : ULift.{u} c.Label)) hy).trans
      (BeilinsonDrinfeld.coord_tuple _ _)

variable {X c} in
/-- The open part has a point when there is a tuple. -/
theorem nonempty_clusterOpen {A : CommAlgCat.{u} k} [Nontrivial A] (x : (colourTuples X c).obj A) :
    Nonempty (clusterOpen X c) :=
  ⟨⟨_, isClusterDisjoint_iff.1 x.2 ⟨(Classical.arbitrary (PrimeSpectrum A) :), rfl⟩⟩⟩

end SatakeTheory

end
