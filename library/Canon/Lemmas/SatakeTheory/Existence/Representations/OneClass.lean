import Canon.DerivedGeometry.QCoh
import Canon.LanglandsStatement.SatakeFunctor.CrystalFamily
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Space

/-!
# The point of a space at the only class of labels

Over the tuples all of whose labels form one class, a point of the spectral space is a tuple with
one point of `W`.

## Main definitions

* `SatakeTheory.onePreimage g`: the simplices whose vertices have one preimage under `g`.
* `SatakeTheory.oneClassPoints X W`: the points over the tuples with one class of labels.
* `SatakeTheory.oneClassValue X W`: their points of `W`, with `SatakeTheory.dgValue` on dg points.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

section OnePreimage

variable {N S : SSet.{u}} (g : N ⟶ S)

/-- The simplices all of whose vertices have exactly one preimage. -/
def onePreimage : S.Subcomplex where
  obj d := Set.ofPred fun s : S.obj d => ∀ θ : d ⟶ op ⦋0⦌, ∃! y : N _⦋0⦌, g.app _ y = S.map θ s
  map φ s hs θ := by
    rw [← Functor.map_comp_apply]
    exact hs _

variable {g} (hg : IsDiscreteRightFibration g)
include hg

/-- Under a discrete right fibration such simplices have exactly one preimage. -/
theorem existsUnique_preimage {d : SimplexCategoryᵒᵖ} {s : S.obj d}
    (hs : s ∈ (onePreimage g).obj d) : ∃! y : N.obj d, g.app d y = s := by
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ n =>
  obtain ⟨x, hx, hu⟩ := hs (⦋0⦌.const ⦋n⦌ (Fin.last n)).op
  obtain ⟨y, ⟨hy, hyx⟩, hyu⟩ := hg n s x hx
  exact ⟨y, hy, fun y' hy' => hyu y' ⟨hy', hu _ ((vertexOf_app g y' _).symm.trans
    (congrArg (vertexOf · _) hy'))⟩⟩

/-- The preimages of the simplices whose vertices have exactly one preimage. -/
def preimageSection : (onePreimage g : SSet.{u}) ⟶ N where
  app d := ↾fun s => (existsUnique_preimage hg s.2).choose
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine (existsUnique_preimage hg ((onePreimage g : SSet.{u}).map θ s).2).unique
      (existsUnique_preimage hg ((onePreimage g : SSet.{u}).map θ s).2).choose_spec.1 ?_
    exact (NatTrans.naturality_apply g θ _).trans
      (congrArg (S.map θ) (existsUnique_preimage hg s.2).choose_spec.1)

theorem preimageSection_comp : preimageSection hg ≫ g = (onePreimage g).ι := by
  ext d s
  exact (existsUnique_preimage hg s.2).choose_spec.1

end OnePreimage

section Value

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The points over the tuples whose labels form one class. -/
abbrev oneClassPoints : (spectralSpace X W).left.Subcomplex :=
  (onePreimage (classesOver X).hom).preimage (spectralSpace X W).hom

/-- The point of `W` at the only class. -/
def oneClassValue : (oneClassPoints X W : SSet.{u + 1}) ⟶ W.points :=
  pullback.lift (oneClassPoints X W).ι (Subcomplex.fromPreimage _ _ ≫
    preimageSection (isDiscreteRightFibration_classesOver X)) (by
      rw [Category.assoc, preimageSection_comp]
      rfl) ≫ spectralSpace.value X W

/-- The point is over the algebra. -/
theorem oneClassValue_proj : oneClassValue X W ≫ W.proj =
    (oneClassPoints X W).ι ≫ spectralSpace.toAlgebras X W := by
  rw [oneClassValue, Category.assoc, spectralSpace.value_proj, pullback.lift_fst_assoc]

end Value

section DGPoints

variable {k : Type u} [CommRing k] {T : SSet.{u + 1}} {a : T ⟶ animatedAlgebras k}
  {V : T.Subcomplex} {W : Prestack k} (v : (V : SSet.{u + 1}) ⟶ W.points)
  (hv : v ≫ W.proj = V.ι ≫ a)

/-- The dg points of a part of a space. -/
abbrev dgPart (a : T ⟶ animatedAlgebras k) (V : T.Subcomplex) : (dgPointsOver a).Subcomplex :=
  V.preimage (pullback.fst _ _)

include hv in
/-- The pairs of a point of `W` and a dg algebra are dg points. -/
theorem range_dgValue_le : Subcomplex.range (lift (Subcomplex.fromPreimage _ _ ≫ v)
    ((dgPart a V).ι ≫ pullback.snd _ _)) ≤ Prestack.dgPoints W := by
  rintro d _ ⟨x, rfl⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hv d)
    ((Subcomplex.fromPreimage _ _).app d x)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := a) (g := toAnimated k)) d) x.1

/-- The dg point of `W` at a dg point of a part that maps to `W`. -/
def dgValue : (dgPart a V : SSet.{u + 1}) ⟶ Prestack.dgPoints W :=
  Subcomplex.lift (lift (Subcomplex.fromPreimage _ _ ≫ v) ((dgPart a V).ι ≫ pullback.snd _ _))
    (range_dgValue_le v hv)

/-- Its algebra is that of the dg point of the part. -/
theorem dgValue_algebra : dgValue v hv ≫ Prestack.dgPoints.algebra W =
    (dgPart a V).ι ≫ pullback.snd _ _ := by
  rw [dgValue, Prestack.dgPoints.algebra, Subcomplex.lift_ι_assoc, lift_snd]

end DGPoints

end SatakeTheory
