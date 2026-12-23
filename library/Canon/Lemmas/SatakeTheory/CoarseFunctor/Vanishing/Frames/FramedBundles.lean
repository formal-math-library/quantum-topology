import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.ForgetPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleLabels

/-!
# Maps that forget frames

Let all subsets of a family contain a point `x` of a curve.  A map from this family to another one
gives a map from the framed prestack to the spread prestack of the other family, by forgetting the
frame.  In particular a product with the sets of `x` and the members of a family `Q` maps to unions
with `Q`.  For a classifying stack the frames are those of bundles.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.forgetTo`: the maps.
* `SatakeTheory.CoarseFunctor.FramedFamily.unionMap`: maps to unions, with the pullback square
  `SatakeTheory.CoarseFunctor.FramedFamily.isPullback_unionMap`.
* `SatakeTheory.CoarseFunctor.framedBundles`: framed bundles near finite subsets.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral
open CategoryTheory.CartesianMonoidalCategory (fst snd lift tensorProductIsBinaryProduct)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

namespace SubsetFamily

variable {T T' : SubsetFamily X}

/-- Isomorphisms of families keep the subsets. -/
theorem subset_of_iso (e : T ≅ T') : e.hom.index ≫ T'.subset = T.subset := by
  ext R n
  refine Subtype.ext ((e.hom.subset_le R n).antisymm ?_)
  have h := e.inv.subset_le R (e.hom.index.app R n)
  rwa [show e.inv.index.app R (e.hom.index.app R n) = n from
    congrArg (fun f : T ⟶ T => f.index.app R n) e.hom_inv_id] at h

/-- Maps to a union are determined by their components. -/
theorem union.hom_ext {A : SubsetFamily X} {f g : A ⟶ T.union T'} (h : f ≫ fst = g ≫ fst)
    (h' : f ≫ snd = g ≫ snd) : f = g := by
  refine SubsetFamily.Hom.ext ?_
  ext R n
  exact Prod.ext (congrArg (fun j : A ⟶ T => j.index.app R n) h)
    (congrArg (fun j : A ⟶ T' => j.index.app R n) h')

end SubsetFamily

namespace FramedFamily

variable {x : (algebraPoints X).sections} {A V V' : FramedFamily x} {T T' : SubsetFamily X}

section

variable {W E : Prestack k} (e : E ⟶ W) (he : SSet.leftFibrations (Hom.points e))

/-- Forgetting the frame, after a map to another family. -/
def forgetTo (i : A.obj ⟶ T) : (framedSpreads x e he).obj A ⟶ (spreads X W).obj T :=
  (forgetFrame _ (pointValue x W) e he).app A ≫ (spreads X W).map i

theorem map_forgetTo (f : V ⟶ A) (i : A.obj ⟶ T) :
    (framedSpreads x e he).map f ≫ forgetTo e he i = forgetTo e he (f.hom ≫ i) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((forgetFrame _ (pointValue x W) e he).naturality f)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((spreads X W).map_comp _ _).symm)))

theorem forgetTo_map (i : A.obj ⟶ T) (g : T ⟶ T') :
    forgetTo e he i ≫ (spreads X W).map g = forgetTo e he (i ≫ g) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((spreads X W).map_comp _ _).symm)

theorem forgetTo_toSubsets {i : A.obj ⟶ T} (hi : i.index ≫ T.subset = A.obj.subset) :
    forgetTo e he i ≫ (spreads X W).map (toSubsets T) =
      (framedSpreads x e he).map (toAll A) ≫ forgetAll x e he :=
  (forgetTo_map e he i _).trans ((congrArg (forgetTo e he) (SubsetFamily.comp_toSubsets hi)).trans
    (map_toAll_forgetAll x e he A).symm)

end

variable {Q : SubsetFamily X} (t : V ⟶ withPoint x Q) (t₁ : V ⟶ A) (i : A.obj ⟶ T)

/-- Maps to a family and to the sets of the point and the members of another one give a map to the
union. -/
def unionMap : V.obj ⟶ T.union Q :=
  SubsetFamily.union.lift (t₁.hom ≫ i) (t.hom ≫ SubsetFamily.union.snd)

variable {t t₁} (hV : IsLimit (BinaryFan.mk t t₁))

include hV

theorem exists_iso_of_isLimit : ∃ e : V ≅ withPoint x Q ⊗ A, e.hom ≫ fst _ _ = t ∧
    e.hom ≫ snd _ _ = t₁ :=
  let h := tensorProductIsBinaryProduct (withPoint x Q) A
  ⟨hV.conePointUniqueUpToIso h, hV.conePointUniqueUpToIso_hom_comp h ⟨.left⟩,
    hV.conePointUniqueUpToIso_hom_comp h ⟨.right⟩⟩

/-- For a product the map to unions is a base change of the given map. -/
theorem isPullback_unionMap : IsPullback (unionMap t t₁ i).index t₁.hom.index
    (SubsetFamily.union.fst : T.union Q ⟶ T).index i.index := by
  obtain ⟨e, rfl, rfl⟩ := exists_iso_of_isLimit hV
  let e' : V.obj.index ≅ (withPoint x Q ⊗ A).obj.index :=
    ⟨e.hom.hom.index, e.inv.hom.index, congrArg (·.hom.index) e.hom_inv_id,
      congrArg (·.hom.index) e.inv_hom_id⟩
  refine IsPullback.of_iso (fst := (unionMap (fst (withPoint x Q) A) (snd _ _) i).index)
    (snd := (snd (withPoint x Q) A).hom.index) (f := SubsetFamily.union.fst.index) (g := i.index)
    (.of_forall_isPullback_app fun R => ?_) e'.symm (.refl _) (.refl _) (.refl _) ?_ ?_ rfl rfl
  · rw [Types.isPullback_iff]
    refine ⟨rfl, fun p q ⟨h₁, h₂⟩ => ?_, fun p q h => ?_⟩
    · exact Prod.ext (Prod.ext rfl (congrArg (fun r : (T.union Q).index.obj R => r.2) h₁)) h₂
    · exact ⟨((PUnit.unit, p.2), q), Prod.ext h.symm rfl, rfl⟩
  · exact (e'.inv_hom_id_assoc _).symm
  · exact (e'.inv_hom_id_assoc _).symm

variable {i}

/-- For a product the map to unions keeps the subsets if the given map does. -/
theorem unionMap_subset (hi : i.index ≫ T.subset = A.obj.subset) :
    (unionMap t t₁ i).index ≫ (T.union Q).subset = V.obj.subset := by
  obtain ⟨e, rfl, rfl⟩ := exists_iso_of_isLimit hV
  have h : (unionMap (fst (withPoint x Q) A) (snd _ _) i).index ≫ (T.union Q).subset =
      (withPoint x Q ⊗ A).obj.subset := by
    ext R p
    have h : T.subset.app R (i.index.app R p.2) = A.obj.subset.app R p.2 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hi R) p.2
    have h' : x.1 R ∈ (A.obj.subset.app R p.2).1 := A.property R p.2
    refine Subtype.ext ?_
    change (T.subset.app R (i.index.app R p.2)).1 ∪ (Q.subset.app R p.1.2).1 =
      ({x.1 R} ∪ (Q.subset.app R p.1.2).1) ∪ (A.obj.subset.app R p.2).1
    rw [h, Set.union_assoc, Set.union_comm (Q.subset.app R p.1.2).1, ← Set.union_assoc,
      Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.2 h')]
  exact (congrArg (e.hom.hom.index ≫ ·) h).trans
    (SubsetFamily.subset_of_iso ((ContainsPoint x).ι.mapIso e))

omit hV

variable (t t₁ i) {W E : Prestack k} (e : E ⟶ W) (he : SSet.leftFibrations (Hom.points e))

theorem forgetTo_unionMap_fst :
    forgetTo e he (unionMap t t₁ i) ≫ (spreads X W).map SubsetFamily.union.fst =
      (framedSpreads x e he).map t₁ ≫ forgetTo e he i :=
  (forgetTo_map e he _ _).trans (map_forgetTo e he t₁ i).symm

theorem forgetTo_unionMap_snd :
    forgetTo e he (unionMap t t₁ i) ≫ (spreads X W).map SubsetFamily.union.snd =
      (framedSpreads x e he).map t ≫ forgetPoint x e he Q :=
  (forgetTo_map e he _ _).trans (map_forgetTo e he t SubsetFamily.union.snd).symm

variable {t t₁ i} in
theorem map_forgetTo_unionMap {V' A' : FramedFamily x} {T' Q' : SubsetFamily X}
    {t' : V' ⟶ withPoint x Q'} {t₁' : V' ⟶ A'} {i' : A'.obj ⟶ T'} {v : V ⟶ V'}
    {m : withPoint x Q ⟶ withPoint x Q'} {m₁ : A ⟶ A'} (k : v ≫ t' = t ≫ m)
    (k₁ : v ≫ t₁' = t₁ ≫ m₁) {n : Q ⟶ Q'} {n₁ : T ⟶ T'} {u : T.union Q ⟶ T'.union Q'}
    (l : u ≫ SubsetFamily.union.snd = SubsetFamily.union.snd ≫ n)
    (l₁ : u ≫ SubsetFamily.union.fst = SubsetFamily.union.fst ≫ n₁)
    (h : m.hom ≫ SubsetFamily.union.snd = SubsetFamily.union.snd ≫ n)
    (h₁ : m₁.hom ≫ i' = i ≫ n₁) :
    (framedSpreads x e he).map v ≫ forgetTo e he (unionMap t' t₁' i') =
      forgetTo e he (unionMap t t₁ i) ≫ (spreads X W).map u := by
  rw [map_forgetTo, forgetTo_map]
  have e₁ : v.hom ≫ t₁'.hom = t₁.hom ≫ m₁.hom := congrArg (·.hom) k₁
  have e₂ : v.hom ≫ t'.hom = t.hom ≫ m.hom := congrArg (·.hom) k
  refine congrArg (forgetTo e he) (SubsetFamily.union.hom_ext ?_ ?_)
  · exact (congrArg (· ≫ i') e₁).trans ((congrArg (t₁.hom ≫ ·) h₁).trans
      (congrArg (unionMap t t₁ i ≫ ·) l₁).symm)
  · exact (congrArg (· ≫ SubsetFamily.union.snd) e₂).trans ((congrArg (t.hom ≫ ·) h).trans
      (congrArg (unionMap t t₁ i ≫ ·) l).symm)

variable (W) in
theorem map_unionMap_snd : (spreads X W).map t.hom ≫
    (spreads X W).map (SubsetFamily.union.snd : (withPoint x Q).obj ⟶ Q) =
      (spreads X W).map (unionMap t t₁ i) ≫ (spreads X W).map SubsetFamily.union.snd :=
  ((spreads X W).map_comp t.hom SubsetFamily.union.snd).symm.trans
    ((spreads X W).map_comp (unionMap t t₁ i) SubsetFamily.union.snd)

end FramedFamily

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {B : Prestack k}

/-- Bundles near the finite subsets of a family, with a frame at a point. -/
abbrev framedBundles (x : (algebraPoints X).sections) (η : classifyingPoints k H ⟶ B.obj) :
    FramedFamily x ⥤ Prestack k :=
  framedSpreads x _ (pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H)))

end SatakeTheory.CoarseFunctor

end
