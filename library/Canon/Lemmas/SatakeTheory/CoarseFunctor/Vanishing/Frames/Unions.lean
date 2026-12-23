import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.SubsetFamily

/-!
# Unions of families of finite subsets

The union of two families of finite subsets of the points of a curve has the pairs of indices as
indices and is their product among families.  Forgetting one of the two families commutes with
change of the other.  The finite subsets of a kind form a family, to which every family of subsets
of this kind maps.  So subsets with additional points have two maps to the subsets of a kind that is
closed under larger subsets: one forgets the additional points and the other adds them.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.SubsetFamily.union A B`: the union, with `union.fst`, `union.snd`,
  `union.lift` and `union.map`.
* `SatakeTheory.CoarseFunctor.SubsetFamily.isPullback_union_map`: forgetting the second family
  commutes with change of the first.
* `SatakeTheory.CoarseFunctor.SubsetFamily.ofKind U`: the subsets of a kind, with
  `SatakeTheory.CoarseFunctor.SubsetFamily.toKind`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

namespace SubsetFamily

/-- The union of two families. -/
def union (A B : SubsetFamily X) : SubsetFamily X where
  index := FunctorToTypes.prod A.index B.index
  subset := FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ A.subset)
    (FunctorToTypes.prod.snd ≫ B.subset) ≫ subsetUnion _

variable {A A' B B' C : SubsetFamily X}

/-- Forgetting the second family. -/
def union.fst : union A B ⟶ A :=
  ⟨FunctorToTypes.prod.fst, fun _ _ => Set.subset_union_left⟩

/-- Forgetting the first family. -/
def union.snd : union A B ⟶ B :=
  ⟨FunctorToTypes.prod.snd, fun _ _ => Set.subset_union_right⟩

/-- A map to a union from two maps. -/
def union.lift (f : C ⟶ A) (g : C ⟶ B) : C ⟶ union A B :=
  ⟨FunctorToTypes.prod.lift f.index g.index, fun R n =>
    Set.union_subset (f.subset_le R n) (g.subset_le R n)⟩

/-- Unions are functorial in the first family. -/
def union.map (f : A ⟶ A') (B : SubsetFamily X) : union A B ⟶ union A' B :=
  union.lift (union.fst ≫ f) union.snd

/-- **Forgetting the second family commutes with change of the first.** -/
theorem isPullback_union_map (f : A ⟶ A') (B : SubsetFamily X) :
    IsPullback (union.map f B).index (union.fst : union A B ⟶ A).index
      (union.fst : union A' B ⟶ A').index f.index := by
  refine IsPullback.of_forall_isPullback_app fun R => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun p q ⟨h₁, h₂⟩ => ?_, fun p q h => ?_⟩
  · exact Prod.ext h₂ (congrArg (fun r : (union A' B).index.obj R => r.2) h₁)
  · exact ⟨(q, p.2), Prod.ext h.symm rfl, rfl⟩

/-- The map on unions keeps the subsets if the given map does. -/
theorem union.map_subset {f : A ⟶ A'} (hf : f.index ≫ A'.subset = A.subset) (B : SubsetFamily X) :
    (union.map f B).index ≫ (union A' B).subset = (union A B).subset := by
  ext R p
  have h : A'.subset.app R (f.index.app R p.1) = A.subset.app R p.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf R) p.1
  exact Subtype.ext (congrArg (fun S : (finiteSubsets (Prestack.algebraPoints X)).obj R =>
    S.1 ∪ (B.subset.app R p.2).1) h)

variable (U : Subfunctor (finiteSubsets (Prestack.algebraPoints X)))

/-- The finite subsets of a kind. -/
def ofKind : SubsetFamily X :=
  ⟨U.toFunctor, U.ι⟩

variable {U}

/-- A family of subsets of a kind maps to the family of all subsets of this kind. -/
def toKind (h : ∀ R n, A.subset.app R n ∈ U.obj R) : A ⟶ ofKind U where
  index :=
    { app R := ↾fun n => ⟨A.subset.app R n, h R n⟩
      naturality R R' f := by
        ext n
        refine Subtype.ext ?_
        exact NatTrans.naturality_apply A.subset f n }
  subset_le _ _ := subset_rfl

/-- This map keeps the subsets. -/
theorem toKind_subset (h : ∀ R n, A.subset.app R n ∈ U.obj R) :
    (toKind h).index ≫ (ofKind U).subset = A.subset :=
  rfl

end SubsetFamily

end SatakeTheory.CoarseFunctor

end
