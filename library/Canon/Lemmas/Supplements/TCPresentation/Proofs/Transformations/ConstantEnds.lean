/-
Families of points of multi-simplicial spaces with constant ends.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomFamilies

/-!
# Families of points with constant ends

A family of points of a multi-simplicial space has constant ends in a direction if its restrictions
to the multi-indices that vanish there are constant.  The cells of all dimensions of a space of
morphisms have constant ends in the directions that lie before them.

## Main definitions and results

* `Supplements.HasConstantEnds`: families with constant ends.
* `Supplements.hasConstantEnds_homι`, `HasConstantEnds.succ`: families of morphisms.
-/

universe w

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace

namespace Supplements

variable {n : ℕ}

/-- A family of points of a multi-simplicial space has constant ends in a direction if its
restrictions to the multi-indices that vanish there are constant. -/
def HasConstantEnds (X : MultiSimplicialSpace.{w} n) (i : Fin n) {k : MultiSimplex n} {L : SSet.{w}}
    (z : L ⟶ X.obj (op k)) : Prop :=
  ∀ ⦃k' : MultiSimplex n⦄ (f : k' ⟶ k), k' i = ⦋0⦌ → ∃ v, z ≫ X.map f.op = SSet.const v

/-- A map from a point to an edge picks one of its ends. -/
theorem exists_comp_δ_eq {a : SimplexCategory} (h : a = ⦋0⦌) (u : a ⟶ ⦋1⦌) :
    ∃ (i : Fin 2) (t : a ⟶ ⦋0⦌), t ≫ SimplexCategory.δ i = u := by
  subst h
  obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero u
  fin_cases j
  · exact ⟨1, 𝟙 _, SimplexCategory.δ_one_eq_const⟩
  · exact ⟨0, 𝟙 _, SimplexCategory.δ_zero_eq_const⟩

/-- A map of multi-indices is a map of the first entries and one of the others. -/
theorem exists_cons_map_eq {a : SimplexCategory} {k : MultiSimplex n} {k' : MultiSimplex (n + 1)}
    (f : k' ⟶ (MultiSimplex.cons n).obj (a, k)) :
    ∃ (u : k' 0 ⟶ a) (v : (fun i => k' i.succ) ⟶ k)
      (s : k' ⟶ (MultiSimplex.cons n).obj (k' 0, fun i => k' i.succ)),
        f = s ≫ (MultiSimplex.cons n).map (u, v) := by
  obtain ⟨a', l, rfl⟩ : ∃ (a' : SimplexCategory) (l : MultiSimplex n),
      k' = (MultiSimplex.cons n).obj (a', l) :=
    ⟨k' 0, fun i => k' i.succ, funext fun i => by cases i using Fin.cases <;> rfl⟩
  refine ⟨f 0, fun i => f i.succ, 𝟙 _, ?_⟩
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact funext fun i => by cases i using Fin.cases <;> rfl

/-- Restrictions of families with constant restrictions are constant. -/
theorem exists_comp_map_eq_const {X : MultiSimplicialSpace.{w} n} {k k' k'' : MultiSimplex n}
    {L : SSet.{w}} {z : L ⟶ X.obj (op k)} {f : k' ⟶ k} (h : ∃ v, z ≫ X.map f.op = SSet.const v)
    (g : k'' ⟶ k') : ∃ v, z ≫ X.map (g ≫ f).op = SSet.const v := by
  obtain ⟨v, h⟩ := h
  rw [op_comp, X.map_comp, ← Category.assoc, h]
  exact ⟨_, SSet.const_comp _ _⟩

/-- The image of a family with constant ends has constant ends. -/
theorem HasConstantEnds.map {X X' : MultiSimplicialSpace.{w} n} {i : Fin n} {k : MultiSimplex n}
    {L : SSet.{w}} {z : L ⟶ X.obj (op k)} (hz : HasConstantEnds X i z) (j : X ⟶ X') :
    HasConstantEnds X' i (z ≫ j.app (op k)) := fun k' f h => by
  obtain ⟨v, hv⟩ := hz f h
  refine ⟨(j.app (op k')).app _ v, ?_⟩
  rw [Category.assoc, ← j.naturality, ← Category.assoc, hv, SSet.const_comp]

/-- The members of a family with constant ends form families with constant ends. -/
theorem HasConstantEnds.comp {X : MultiSimplicialSpace.{w} n} {i : Fin n} {k : MultiSimplex n}
    {L L' : SSet.{w}} {z : L ⟶ X.obj (op k)} (hz : HasConstantEnds X i z) (g : L' ⟶ L) :
    HasConstantEnds X i (g ≫ z) := fun _ f h => by
  obtain ⟨v, hv⟩ := hz f h
  exact ⟨v, (Category.assoc _ _ _).trans (congrArg (g ≫ ·) hv)⟩

variable {X : MultiSimplicialSpace.{w} (n + 1)} {x y : X.Object} {k : MultiSimplex n} {L : SSet.{w}}

variable (x y k) in
/-- The morphisms have constant ends in their direction. -/
theorem hasConstantEnds_homι : HasConstantEnds X 0 (k := (MultiSimplex.cons n).obj (⦋1⦌, k))
    ((homι x y).app (op k)) := by
  intro k' f h
  obtain ⟨u, v, s, rfl⟩ := exists_cons_map_eq f
  refine exists_comp_map_eq_const ?_ s
  obtain ⟨i, t, ht⟩ := exists_comp_δ_eq h u
  have e : (MultiSimplex.cons n).map (X := (k' 0, fun i => k' i.succ)) (Y := (⦋0⦌, k)) (t, v) ≫
      (MultiSimplex.cons n).map (SimplexCategory.δ i, 𝟙 k) =
        (MultiSimplex.cons n).map (Y := (⦋1⦌, k)) (u, v) :=
    ((MultiSimplex.cons n).map_comp _ _).symm.trans
      (congrArg (MultiSimplex.cons n).map (Prod.ext ht (Category.comp_id v)))
  have h := ComparisonTheorems.TCPresentation.hom_family_comp (𝟙 ((Hom x y).obj (op k))) i
  rw [Category.id_comp] at h
  exact e ▸ exists_comp_map_eq_const ⟨_, h⟩ _

/-- A family of morphisms has constant ends in the directions in which it has them as a family of
points of the space of morphisms. -/
theorem HasConstantEnds.succ {i : Fin n} {z : L ⟶ (Hom x y).obj (op k)}
    (hz : HasConstantEnds (Hom x y) i z) :
    HasConstantEnds X i.succ (k := (MultiSimplex.cons n).obj (⦋1⦌, k))
      (z ≫ (homι x y).app (op k)) := by
  intro k' f h
  obtain ⟨u, v, s, rfl⟩ := exists_cons_map_eq f
  refine exists_comp_map_eq_const ?_ s
  have e : (MultiSimplex.cons n).map (X := (k' 0, fun i => k' i.succ))
      (Y := (⦋1⦌, fun i => k' i.succ)) (u, 𝟙 _) ≫ (MultiSimplex.cons n).map (𝟙 ⦋1⦌, v) =
        (MultiSimplex.cons n).map (Y := (⦋1⦌, k)) (u, v) :=
    ((MultiSimplex.cons n).map_comp _ _).symm.trans
      (congrArg (MultiSimplex.cons n).map (Prod.ext (Category.comp_id u) (Category.id_comp v)))
  refine e ▸ exists_comp_map_eq_const ?_ _
  obtain ⟨p, hp⟩ := hz v h
  refine ⟨((homι x y).app _).app _ p, (Category.assoc _ _ _).trans ?_⟩
  refine (congrArg (z ≫ ·) ((homι x y).naturality v.op).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans (SSet.const_comp _ _))

/-- The members of a family with constant ends have the same restrictions to the ends. -/
theorem HasConstantEnds.map_eq {X : MultiSimplicialSpace.{w} n} {i : Fin n} {k k' : MultiSimplex n}
    {L : SSet.{w}} {z : L ⟶ X.obj (op k)} (hz : HasConstantEnds X i z) (f : k' ⟶ k)
    (h : k' i = ⦋0⦌) (l l' : L _⦋0⦌) :
    (X.map f.op).app _ (z.app _ l) = (X.map f.op).app _ (z.app _ l') := by
  obtain ⟨v, hv⟩ := hz f h
  exact (congrArg (fun φ : L ⟶ X.obj (op k') => φ.app _ l) hv).trans
    (congrArg (fun φ : L ⟶ X.obj (op k') => φ.app _ l') hv).symm

end Supplements
