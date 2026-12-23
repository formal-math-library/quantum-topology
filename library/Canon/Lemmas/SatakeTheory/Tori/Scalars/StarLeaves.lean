import Canon.Lemmas.InfinityCat.Segal.StarSegal

/-!
# Maps out of the leaves of a star

The leaves of a star are finitely many points.  So a map out of their product with a simplicial set
is a tuple of maps.

## Main definitions and results

* `SatakeTheory.atLeaves`: the map given at each leaf.
* `SatakeTheory.eq_atLeaves`: all maps are of this form.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory

variable {n : ℕ} {T X : SSet.{u}} {d : SimplexCategoryᵒᵖ}

/-- The leaves of a star. -/
abbrev leaves (n : ℕ) : (Star.{u} n).Subcomplex :=
  Star.points Star.leaf

/-- A simplex of the leaves is constant at one of them. -/
lemma exists_vertexAt_eq (x : (leaves.{u} n : SSet.{u}).obj d) :
    ∃ i, ∀ k, Star.vertexAt x.1 k = some ⟨i⟩ := by
  obtain ⟨i, hi⟩ : ∃ i, x.1 ∈ (Subcomplex.ofSimplex (Star.leaf.{u} i)).obj d := by
    simpa [Star.points, Subfunctor.iSup_obj] using x.2
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hi
  exact ⟨i, fun k => hθ ▸ rfl⟩

/-- The leaf at which a simplex is constant. -/
def leafOf (x : (leaves.{u} n : SSet.{u}).obj d) : Fin n :=
  (exists_vertexAt_eq x).choose

lemma leafOf_eq {x : (leaves.{u} n : SSet.{u}).obj d} {i : Fin n} {k}
    (h : Star.vertexAt x.1 k = some ⟨i⟩) : leafOf x = i :=
  ULift.up.inj (Option.some_injective _ (((exists_vertexAt_eq x).choose_spec k).symm.trans h))

/-- The map out of the leaves with given values at each of them. -/
def atLeaves (e : Fin n → (T ⟶ X)) : (leaves.{u} n : SSet.{u}) ⊗ T ⟶ X where
  app d := ↾fun p => (e (leafOf p.1)).app d p.2
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    have h : leafOf ((leaves.{u} n : SSet.{u}).map θ x) = leafOf x :=
      leafOf_eq (k := 0) ((exists_vertexAt_eq x).choose_spec _)
    refine (congrArg (fun i => (e i).app d' (T.map θ t)) h).trans ?_
    exact NatTrans.naturality_apply (e (leafOf x)) θ t

/-- A leaf, with parameters. -/
def atLeaf (T : SSet.{u}) (i : Fin n) : T ⟶ (leaves.{u} n : SSet.{u}) ⊗ T :=
  lift (SSet.const ⟨Star.leaf i, le_iSup (fun j => Subcomplex.ofSimplex (Star.leaf.{u} j)) i _
    (Subcomplex.mem_ofSimplex_obj _)⟩) (𝟙 T)

lemma atLeaf_atLeaves (e : Fin n → (T ⟶ X)) (i : Fin n) : atLeaf T i ≫ atLeaves e = e i := by
  ext d t
  exact congrArg (fun j => (e j).app d t) (leafOf_eq (k := 0) rfl)

lemma atLeaf_ι (i : Fin n) :
    atLeaf T i ≫ (leaves n).ι ▷ T = lift (SSet.const (Star.leaf i)) (𝟙 T) :=
  rfl

/-- **A map out of the leaves is given at each of them.** -/
theorem eq_atLeaves (a : (leaves.{u} n : SSet.{u}) ⊗ T ⟶ X) :
    a = atLeaves fun i => atLeaf T i ≫ a := by
  ext d ⟨x, t⟩
  refine congrArg (fun y => a.app d (y, t)) (Subtype.ext (Star.simplex_ext fun k => ?_))
  exact (exists_vertexAt_eq x).choose_spec k

/-- Maps out of the leaves that agree at each of them are equal. -/
theorem leaves_hom_ext {a b : (leaves.{u} n : SSet.{u}) ⊗ T ⟶ X}
    (h : ∀ i, atLeaf T i ≫ a = atLeaf T i ≫ b) : a = b := by
  rw [eq_atLeaves a, eq_atLeaves b, funext h]

/-- The edges at the leaves are degenerate. -/
theorem isCoCartesianEdge_atLeaves {S : SSet.{u}} {q : X ⟶ S} (hq : InnerFibration q)
    [Quasicategory S] (a : (leaves.{u} n : SSet.{u}) ⊗ T ⟶ X) (x : (leaves.{u} n : SSet.{u}) _⦋1⦌)
    (y : T _⦋0⦌) : IsCoCartesianEdge q (a.app _ (x, T.σ 0 y)) := by
  obtain ⟨i, hi⟩ := exists_vertexAt_eq x
  have e : (x, T.σ 0 y) =
      ((leaves.{u} n : SSet.{u}) ⊗ T).σ 0 ((leaves.{u} n : SSet.{u}).δ 0 x, y) :=
    Prod.ext (Subtype.ext (Star.simplex_ext fun k => (hi k).trans (hi _).symm)) rfl
  rw [e]
  exact isCoCartesianEdge_app_σ hq a _

end SatakeTheory
