import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.ForgetPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Tuples

/-!
# Tuples of points with a common point as products

Among the families of finite subsets of a curve that contain a point `x`, the sets of entries of
tuples together with `x` are the product of the families with one entry.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.entry`: one entry of a tuple.
* `SatakeTheory.CoarseFunctor.FramedFamily.bijective_comp_entry`: the product.
* `SatakeTheory.CoarseFunctor.FramedFamily.prod_entry_comp_toAll`: the set of entries is the union.
* `SatakeTheory.CoarseFunctor.FramedFamily.constantTuple`: the tuple with all entries equal to `x`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (Prestack.algebraPoints X).sections) (J : Type u) [Finite J] [Nonempty J]

/-- One entry of a tuple, with the point `x`. -/
def entry (j : J) : withPoint x (.tuples X J) ⟶ withPoint x (.tuples X PUnit) :=
  withPointMap x
    { index := { app _ := ↾fun y _ => y j }
      subset_le _ _ := by
        rintro _ ⟨_, rfl⟩
        exact ⟨j, rfl⟩ }

/-- **Tuples are products** of their entries. -/
theorem bijective_comp_entry (T : FramedFamily x) :
    Function.Bijective fun (f : T ⟶ withPoint x (.tuples X J)) j => f ≫ entry x J j := by
  refine ⟨fun f g h => ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_), fun a => ?_⟩
  · ext R n
    refine Prod.ext rfl (funext fun j => ?_)
    exact congrArg (fun b : T ⟶ withPoint x (.tuples X PUnit) => (b.hom.index.app R n).2 PUnit.unit)
      (congrFun h j)
  · refine ⟨ObjectProperty.homMk
      { index :=
          { app R := ↾fun n => (PUnit.unit, fun j => ((a j).hom.index.app R n).2 PUnit.unit)
            naturality R R' f := by
              ext n
              refine Prod.ext rfl (funext fun j => ?_)
              exact congrArg (fun b : (withPoint x (.tuples X PUnit)).obj.index.obj R' =>
                b.2 PUnit.unit) (NatTrans.naturality_apply (a j).hom.index f n) }
        subset_le R n := ?_ }, funext fun j => ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)⟩
    · rintro _ (rfl | ⟨j, rfl⟩)
      · exact T.property R n
      · exact (a j).hom.subset_le R n (Or.inr ⟨PUnit.unit, rfl⟩)
    · ext R n
      exact Prod.ext rfl (funext fun _ => rfl)

attribute [local instance] Hom.monoid Hom.commMonoid

/-- **The set of entries** of a tuple is the union of its entries. -/
theorem prod_entry_comp_toAll {l : List J} (hl : ∀ j, j ∈ l) :
    (l.map fun j => entry x J j ≫ toAll _).prod = toAll (withPoint x (.tuples X J)) := by
  have key (l : List J) (R) (p : (withPoint x (.tuples X J)).obj.index.obj R) :
      (((l.map fun j => entry x J j ≫ toAll _).prod).hom.index.app R p).1.1 =
        {x.1 R} ∪ {y | ∃ j ∈ l, p.2 j = y} := by
    induction l with
    | nil =>
      refine Eq.trans (b := {x.1 R}) rfl ?_
      simp
    | cons j l ih =>
      have h : (((entry x J j ≫ toAll _) *
          (l.map fun j => entry x J j ≫ toAll _).prod).hom.index.app R p).1.1 =
          ({x.1 R} ∪ Set.range fun _ : PUnit => p.2 j) ∪
            (((l.map fun j => entry x J j ≫ toAll _).prod).hom.index.app R p).1.1 := rfl
      refine h.trans ?_
      rw [ih]
      ext y
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.range_const, Set.mem_ofPred_eq,
        List.mem_cons, exists_eq_or_imp, eq_comm (a := p.2 _)]
      tauto
  refine ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)
  ext R p
  refine Subtype.ext (Subtype.ext ((key l R p).trans ?_))
  refine Eq.trans ?_ (b := {x.1 R} ∪ Set.range p.2) rfl
  simp [hl, Set.range]

/-- The tuple with all entries equal to `x`. -/
def constantTuple : 𝟙_ (FramedFamily x) ⟶ withPoint x (.tuples X J) :=
  ObjectProperty.homMk
    { index :=
        { app R := ↾fun _ => (PUnit.unit, fun _ => x.1 R)
          naturality R R' f := by
            ext
            exact Prod.ext rfl (funext fun _ => (x.2 f).symm) }
      subset_le R _ := by
        rintro _ (rfl | ⟨_, rfl⟩)
        exacts [rfl, rfl] }

theorem constantTuple_comp_toAll : constantTuple x J ≫ toAll _ = 1 := by
  refine ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)
  ext R p
  refine Subtype.ext (Subtype.ext ?_)
  exact (congrArg ({x.1 R} ∪ ·) Set.range_const).trans (Set.union_self _)

end SatakeTheory.CoarseFunctor.FramedFamily

end
