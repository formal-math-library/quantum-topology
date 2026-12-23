import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedIndex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.IsolatedPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AdjointableFamilies
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelLoci

/-!
# Sheaves are detected near subsets in which a point is isolated

A sheaf on the framed prestack of all finite subsets that contain a point `x` vanishes as soon as
its restriction to the subsets in which `x` is isolated does.

## Main results

* `DerivedGeometry.Prestack.exists_dgPointsMap_of_isPullback`: lifts of dg points along strict
  pullbacks.
* `SatakeTheory.CoarseFunctor.FramedFamily.exists_dgPoint_of_index`: a point of a framed prestack
  lifts along a map of families that keeps the subsets if its index does.
* `SatakeTheory.CoarseFunctor.FramedFamily.isZero_of_isolated`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral SSet
open Opposite ClassicalLanglands LanglandsTheory LanglandsStatement Simplicial FurtherNotions
open DerivedGeometry.Prestack (algebraPoints sheafPullback qcohHo dgPoints dgPointsMap)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {U V W Z : Prestack k} {f : U ⟶ V} {a : U ⟶ W} {b : V ⟶ Z}
  {g : W ⟶ Z}

/-- **A dg point lifts along a strict pullback** of prestacks if its image does. -/
theorem exists_dgPointsMap_of_isPullback
    (sq : IsPullback (Hom.points f) (Hom.points a) (Hom.points b) (Hom.points g))
    (y : (dgPoints V : SSet.{u + 1}) _⦋0⦌) (q : (dgPoints W : SSet.{u + 1}) _⦋0⦌)
    (h : (dgPointsMap g).app _ q = (dgPointsMap b).app _ y) :
    ∃ z, (dgPointsMap f).app _ z = y ∧ (dgPointsMap a).app _ z = q := by
  obtain ⟨u, hu, hu'⟩ := Types.exists_of_isPullback
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) y.1.1 q.1.1
    (congrArg (fun w => w.1.1) h.symm)
  have hp : U.proj.app _ u = V.proj.app _ y.1.1 := by
    rw [← hu]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj f) _) u).symm
  exact ⟨⟨(u, y.1.2), hp.trans y.2⟩, Subtype.ext (Prod.ext hu rfl),
    Subtype.ext (Prod.ext hu' (congrArg (fun w => w.1.2) h.symm))⟩

/-- The images of a dg point in a commutative square. -/
theorem dgPointsMap_square (h : f ≫ b = a ≫ g) (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌) :
    (dgPointsMap b).app _ ((dgPointsMap f).app _ y) =
      (dgPointsMap g).app _ ((dgPointsMap a).app _ y) := by
  have h' := congrArg dgPointsMap h
  rw [dgPointsMap_comp, dgPointsMap_comp] at h'
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) y

/-- A dg point lies over a set of points of a prestack in groupoids if its classical image does. -/
theorem mem_dgPointsIn_deRhamSet {W : ClassicalPrestack k} (t : U ⟶ W.deRham) (S : Set W.obj)
    (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌) :
    y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' Kashiwara.deRhamSet W S) ↔
      ClassicalPrestack.classicalPointAt ((dgPointsMap t).app _ y) ∈ S :=
  Iff.rfl

end DerivedGeometry.Prestack

namespace SatakeTheory.CoarseFunctor.FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : (algebraPoints X).sections} {W E : Prestack k} (e : E ⟶ W)
  (he : leftFibrations (Prestack.Hom.points e)) {A B : FramedFamily x}

/-- **A point of a framed prestack lifts along a map of families** that keeps the subsets if its
index does. -/
theorem exists_dgPoint_of_index (f : A ⟶ B) (hf : f.hom.index ≫ B.obj.subset = A.obj.subset)
    (y : (dgPoints ((framedSpreads x e he).obj B) : SSet.{u + 1}) _⦋0⦌)
    {a : A.obj.index.Elements} (ha : (CategoryOfElements.map f.hom.index).obj a =
      ClassicalPrestack.classicalPointAt ((dgPointsMap (toIndex e he B)).app _ y)) :
    ∃ z, (dgPointsMap ((framedSpreads x e he).map f)).app _ z = y := by
  obtain ⟨q, hq, -⟩ := exists_dgPoint_lift (ClassicalPrestack.ofFunctorMap f.hom.index) _ ha
  have sq := (isPullback_forgetFrame (pointValue x W) e he f).paste_vert
    (spreadOver.isPullback_shrink_toBase W f.hom.index hf f.hom.subset_le)
  obtain ⟨z, hz, -⟩ := Prestack.exists_dgPointsMap_of_isPullback (f := (framedSpreads x e he).map f)
    (a := toIndex e he A) (b := toIndex e he B) (g := (functorDeRham k).map f.hom.index) sq y q hq
  exact ⟨z, hz⟩

/-- The index of an image. -/
theorem classicalPointAt_toIndex (f : A ⟶ B)
    (y : (dgPoints ((framedSpreads x e he).obj A) : SSet.{u + 1}) _⦋0⦌) :
    ClassicalPrestack.classicalPointAt ((dgPointsMap (toIndex e he B)).app _
        ((dgPointsMap ((framedSpreads x e he).map f)).app _ y)) =
      (CategoryOfElements.map f.hom.index).obj
        (ClassicalPrestack.classicalPointAt ((dgPointsMap (toIndex e he A)).app _ y)) := by
  have h : (dgPointsMap (toIndex e he B)).app _
        ((dgPointsMap ((framedSpreads x e he).map f)).app _ y) =
      (dgPointsMap ((functorDeRham k).map f.hom.index)).app _
        ((dgPointsMap (toIndex e he A)).app _ y) :=
    Prestack.dgPointsMap_square (map_toIndex e he f) y
  rw [h]
  exact classicalPointAt_dgPointsMap (ClassicalPrestack.ofFunctorMap f.hom.index) _

/-- The index of a subset that contains `x` comes from a tuple. -/
theorem exists_tuple (b : (all x).obj.index.Elements) : ∃ (n : ULift.{u} ℕ)
    (a : ((point x).extend (.tuples X (ULift.{u} (Fin (n.down + 1))))).obj.index.Elements),
    (CategoryOfElements.map
      ((point x).extend (.tuples X (ULift.{u} (Fin (n.down + 1))))).toAll.hom.index).obj a = b := by
  obtain ⟨R, S⟩ := b
  obtain ⟨n, t, ht⟩ := SubsetFamily.exists_tuples_subset X R S.1
  refine ⟨n, ⟨R, (PUnit.unit, t)⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext ?_)))⟩
  exact (congrArg (fun T : (finiteSubsets (algebraPoints X)).obj R => {x.1 R} ∪ T.1) ht).trans
    (Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.2 S.2))

variable [IsProper X.hom]

variable (x) in
/-- The loci where a point agrees with `x` and where it is disjoint from `x` are cut out. -/
theorem cutOut_point {N : CommAlgCat.{u} k ⥤ Type u} (q : N ⟶ algebraPoints X) :
    Kashiwara.CutOut (ClassicalPrestack.ofFunctor N)
      (Set.ofPred fun a : N.Elements => q.app a.1 a.2 = x.1 a.1)
      (Set.ofPred fun a : N.Elements => LiesOffGraphs (fun _ : PUnit.{1} => (q.app a.1 a.2).left)
        (𝟙 _) (x.1 a.1).left) :=
  cutOut_agree (W := ClassicalPrestack.ofFunctor N) (x := fun a : N.Elements => q.app a.1 a.2)
    (y := fun a : N.Elements => x.1 a.1)
    (fun {a b : N.Elements} φ => (NatTrans.naturality_apply q φ.1 a.2).symm.trans
      (congrArg (q.app b.1) φ.2)) (fun φ => x.2 φ.1)

/-- A point disjoint from `x` differs from `x` over all non-zero algebras. -/
theorem map_ne_of_liesOffGraphs {R : CommAlgCat.{u} k} (hR : _root_.IsReduced R)
    {q : (algebraPoints X).obj R}
    (h : LiesOffGraphs (fun _ : PUnit.{1} => q.left) (𝟙 _) (x.1 R).left)
    {R' : CommAlgCat.{u} k} (f : R ⟶ R') [Nontrivial R'] : (algebraPoints X).map f q ≠ x.1 R' := by
  let y : testScheme R ⟶ X := q
  let z : testScheme R ⟶ X := x.1 R
  obtain ⟨t, ht⟩ := exists_finset_agree y z
  intro e
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R'
  let π : R' ⟶ CommAlgCat.of k (R' ⧸ m) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
  have hK : _root_.IsReduced (R' ⧸ m) := inferInstance
  have h₁ : (algebraPoints X).map (f ≫ π) q = (algebraPoints X).map (f ≫ π) (x.1 R) := by
    rw [Functor.map_comp_apply, e, x.2, x.2]
  have h₂ := (ht _ (f ≫ π) hK).1.1 h₁
  have h₃ : testHom (𝟙 R) = 𝟙 (testScheme R) := (algSpec (CommRingCat.of k)).map_id _
  have h₄ := (ht R (𝟙 R) hR).2
  rw [h₃, Category.id_comp y, Category.id_comp z] at h₄
  have h₅ : Ideal.span ((𝟙 R : R ⟶ R).hom '' (t : Set R)) ≤
      RingHom.ker (f ≫ π).hom.toRingHom :=
    Ideal.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact h₂ a ha)
  rw [h₄.1 h, top_le_iff] at h₅
  exact RingHom.ker_ne_top _ h₅

/-- The point `x` is isolated among points that are equal to `x` or disjoint from `x`. -/
theorem mem_isolatedSubsets {R : CommAlgCat.{u} k} (hR : _root_.IsReduced R) {ι : Type*}
    {t : ι → (algebraPoints X).obj R} (h : ∀ i, t i = x.1 R ∨
      LiesOffGraphs (fun _ : PUnit.{1} => (t i).left) (𝟙 _) (x.1 R).left)
    {S : (finiteSubsets (algebraPoints X)).obj R} (hS : S.1 = {x.1 R} ∪ Set.range t) :
    S ∈ (isolatedSubsets x).obj R := by
  refine ⟨hS ▸ .inl rfl, fun p hp => ?_⟩
  rw [hS] at hp
  rcases hp with rfl | ⟨i, rfl⟩
  · exact .inl rfl
  · exact (h i).imp id fun h R' f _ => map_ne_of_liesOffGraphs hR h f

/-- A point lifts to the subsets in which `x` is isolated if its index consists of points that are
equal to `x` or disjoint from `x`. -/
theorem exists_dgPoint_isolated {ι : Type u} [Finite ι] [Nonempty ι]
    (y : (dgPoints ((framedSpreads x e he).obj ((point x).extend (.tuples X ι))) :
      SSet.{u + 1}) _⦋0⦌)
    {b : ((point x).extend (.tuples X ι)).obj.index.Elements}
    (hb : b = ClassicalPrestack.classicalPointAt ((dgPointsMap (toIndex e he _)).app _ y))
    (hR : _root_.IsReduced b.1) (h : ∀ i, b.2.2 i = x.1 b.1 ∨
      LiesOffGraphs (fun _ : PUnit.{1} => (b.2.2 i).left) (𝟙 _) (x.1 b.1).left) :
    ∃ w, (dgPointsMap ((framedSpreads x e he).map (isolated x).toAll)).app _ w =
      (dgPointsMap ((framedSpreads x e he).map ((point x).extend (.tuples X ι)).toAll)).app _ y :=
  exists_dgPoint_of_index e he (isolated x).toAll rfl _
    (a := ⟨b.1, ⟨_, mem_isolatedSubsets hR h
      (S := ((point x).extend (.tuples X ι)).obj.subset.app _ b.2) rfl⟩⟩)
    (hb ▸ (classicalPointAt_toIndex e he ((point x).extend (.tuples X ι)).toAll y).symm)

variable [CharZero k]

/-- **A sheaf vanishes if it does near the subsets in which the point is isolated.** -/
theorem isZero_of_isolated {K : qcohHo.obj (op ((framedSpreads x e he).obj (all x)))}
    (h : IsZero ((sheafPullback ((framedSpreads x e he).map (isolated x).toAll)).obj K)) :
    IsZero K := by
  have hv {U V : Prestack k} (f : U ⟶ V) (F : (Prestack.QCoh V : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
      {w : (dgPoints U : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints V : SSet.{u + 1}) _⦋0⦌}
      (h : (dgPointsMap f).app _ w = y) :
      (∀ a, ((Prestack.valueTuple U ((Prestack.underlyingPullback f).app _ F) w).obj
        a).toDGModule.HomologyVanishes n) ↔
          ∀ a, ((Prestack.valueTuple V F y).obj a).toDGModule.HomologyVanishes n := by
    subst h
    rw [Prestack.valueTuple_pullback]
  refine (Tori.isZero_iff_forall_homologyVanishes K).2 fun y m => ?_
  obtain ⟨n, a, ha⟩ := exists_tuple
    (ClassicalPrestack.classicalPointAt ((dgPointsMap (toIndex e he (all x))).app _ y))
  let A : FramedFamily x := (point x).extend (.tuples X (ULift.{u} (Fin (n.down + 1))))
  obtain ⟨z, hz⟩ := exists_dgPoint_of_index e he A.toAll rfl y ha
  let q (i : ULift.{u} (Fin (n.down + 1))) : A.obj.index ⟶ algebraPoints X :=
    { app R := ↾fun r => r.2 i }
  refine (hv _ K.as.as m hz).1 (homologyVanishes_of_forall_decided (toIndex e he A) Finset.univ
    (fun i _ => cutOut_point x (q i)) _ (fun y hy m => (hv _ K.as.as m rfl).2 ?_) z m)
  obtain ⟨w, hw⟩ := exists_dgPoint_isolated e he y rfl
    (Kashiwara.isReduced_obj_classicalPointAt (W := ClassicalPrestack.ofFunctor A.obj.index) _)
    fun i => (hy i (Finset.mem_univ i)).imp (Prestack.mem_dgPointsIn_deRhamSet _ _ y).1
      (Prestack.mem_dgPointsIn_deRhamSet _ _ y).1
  exact (hv _ K.as.as m hw).1 ((Tori.isZero_iff_forall_homologyVanishes _).1 h w m)

end SatakeTheory.CoarseFunctor.FramedFamily

end
