import Canon.Other.Proofs.HigherCategory.FactorizationHomology.RectilinearFamily
import Canon.Other.Proofs.HigherCategory.Quasicategory.CoherentNerveMaps
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The operad of little discs

The category of operators of the operad of little `n`-discs is a simplicial category over Segal's
category of finite pointed sets: an `l`-simplex of maps from `k` to `k'` discs is a map of pointed
sets together with, for each disc not sent to the base point, a continuous family over the
`l`-simplex of rectilinear embeddings into its target disc, with disjoint images.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace Canon

namespace RectilinearFamily

variable {n : ℕ} {X Y Z W : SegalGamma} {l l' : ℕ}

theorem id_comp (f : RectilinearFamily n X Y l) : (id n X l).comp f = f := by
  refine RectilinearFamily.ext (Category.id_comp _) (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rcases h : f.map.toFun i with - | j
    · rw [f.centre_of_none i h]; simp [comp, compCentre, id, h, CategoryStruct.id]
    · ext1 s; simp [comp, compCentre, id, h, CategoryStruct.id]
  · rcases h : f.map.toFun i with - | j
    · rw [f.radius_of_none i h]; simp [comp, compRadius, id, h, CategoryStruct.id]
    · ext1 s; simp [comp, compRadius, id, h, CategoryStruct.id]

theorem comp_id (f : RectilinearFamily n X Y l) : f.comp (id n Y l) = f := by
  refine RectilinearFamily.ext (Category.comp_id _) (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rcases h : f.map.toFun i with - | j
    · rw [f.centre_of_none i h]; simp [comp, compCentre, h]
    · ext1 s; simp [comp, compCentre, id, h, CategoryStruct.id]
  · rcases h : f.map.toFun i with - | j
    · rw [f.radius_of_none i h]; simp [comp, compRadius, h]
    · ext1 s; simp [comp, compRadius, id, h, CategoryStruct.id]

theorem comp_assoc (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l)
    (h : RectilinearFamily n Z W l) : (f.comp g).comp h = f.comp (g.comp h) := by
  have hb : ∀ i, (f.map ≫ g.map).toFun i = (f.map.toFun i).bind g.map.toFun := fun _ ↦ rfl
  have hb' : ∀ i, (g.map ≫ h.map).toFun i = (g.map.toFun i).bind h.map.toFun := fun _ ↦ rfl
  refine RectilinearFamily.ext (Category.assoc _ _ _) (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rcases hi : f.map.toFun i with - | j
    · simp [comp, compCentre, hb, hi]
    rcases hj : g.map.toFun j with - | c
    · simp [comp, compCentre, hb, hb', hi, hj]
    rcases hc : h.map.toFun c with - | d
    · simp [comp, compCentre, hb, hb', hi, hj, hc]
    · ext1 s
      simp [comp, compCentre, compRadius, hb, hb', hi, hj, hc, smul_add, smul_smul, add_assoc]
  · rcases hi : f.map.toFun i with - | j
    · simp [comp, compRadius, hb, hi]
    rcases hj : g.map.toFun j with - | c
    · simp [comp, compRadius, hb, hb', hi, hj]
    rcases hc : h.map.toFun c with - | d
    · simp [comp, compRadius, hb, hb', hi, hj, hc]
    · ext1 s
      simp [comp, compRadius, hb, hb', hi, hj, hc, mul_assoc]

theorem comap_comp (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (f.comp g).comap u = (f.comap u).comp (g.comap u) := by
  refine RectilinearFamily.ext rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> ext1 s <;>
    simp only [comp, comap, compCentre, compRadius, ContinuousMap.comp_apply] <;>
    rcases f.map.toFun i with - | j
  all_goals try rfl
  all_goals simp only [Option.elim_some]
  all_goals rcases g.map.toFun j with - | c <;> rfl

end RectilinearFamily

/-- The objects of the category of operators of little `n`-discs: finite pointed sets. -/
def LittleDiscs (_n : ℕ) : Type := SegalGamma

/-- A finite pointed set as an object of little discs. -/
def LittleDiscs.of {n : ℕ} (X : SegalGamma) : LittleDiscs n := X

/-- The finite pointed set underlying an object of little discs. -/
def LittleDiscs.index {n : ℕ} (X : LittleDiscs n) : SegalGamma := X

namespace LittleDiscs

variable {n : ℕ}

/-- The simplicial set of maps between finite pointed sets of little discs. -/
noncomputable def homSpace (n : ℕ) (X Y : SegalGamma) : SSet.{0} where
  obj L := RectilinearFamily n X Y L.unop.len
  map u := ↾fun f ↦ f.comap (TopologicalSimplex.map u.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change f.comap _ = f
    rw [unop_id, TopologicalSimplex.map_id]
    rfl
  map_comp u v := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change f.comap _ = (f.comap _).comap _
    rw [unop_comp, TopologicalSimplex.map_comp]
    rfl

noncomputable instance : EnrichedCategory SSet.{0} (LittleDiscs n) where
  Hom X Y := homSpace n X.index Y.index
  id X :=
    { app := fun L ↦ ↾fun _ ↦ RectilinearFamily.id n X.index L.unop.len
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  comp X Y Z :=
    { app := fun L ↦ ↾fun p ↦ RectilinearFamily.comp p.1 p.2
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        (RectilinearFamily.comap_comp p.1 p.2 (TopologicalSimplex.map u.unop)).symm }
  id_comp X Y := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    RectilinearFamily.id_comp f)
  comp_id X Y := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    RectilinearFamily.comp_id f)
  assoc W X Y Z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    RectilinearFamily.comp_assoc p.1 p.2.1 p.2.2)

/-- The simplicial set `Disc^⊗_n` of the little `n`-discs operad: the homotopy coherent nerve of
its category of operators, whose mapping spaces are the singular complexes of the spaces of
rectilinear embeddings.

-/
noncomputable def nerve (n : ℕ) : SSet.{0} :=
  SimplicialNerve (ForgetEnrichment SSet.{0} (LittleDiscs n))

/-- The finite pointed set at a vertex of a simplex of the nerve. -/
noncomputable def vertexIndex {m : SimplexCategoryᵒᵖ} (σ : (nerve n).obj m)
    (i : Fin (m.unop.len + 1)) : SegalGamma :=
  (ForgetEnrichment.to SSet.{0} (σ.obj ⟨⟨i⟩⟩)).index

/-- The forgetful functor to finite pointed sets, given on the simplices of the mapping spaces. -/
def projection (n : ℕ) : CoherentProjection (LittleDiscs n) SegalGamma where
  obj X := X.index
  map f := RectilinearFamily.map f
  map_restrict _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ := rfl

/-- The map of nerves induced by forgetting the embeddings: vertices go to their finite pointed
sets, edges to the maps saying into which disc each disc goes.

-/
noncomputable def toGamma (n : ℕ) : nerve n ⟶ CategoryTheory.nerve SegalGamma :=
  (projection n).toNerve

end LittleDiscs

end Canon
