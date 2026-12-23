import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Equivalences, cores and colimits in quasicategories

An edge of a quasicategory is an equivalence when it has an inverse up to triangles; the core is
spanned by these edges. An equivalence of quasicategories has an inverse up to pointwise invertible
natural transformations. A colimit of a diagram is an initial vertex of the simplicial set of
cocones under it, in the alternative (fat) model of that slice.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- An edge `e : x → y` is an equivalence if there is an edge `y → x` composing with it, in both
orders, to the identities.


-/
def IsEquivalenceEdge_o {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
  Nonempty e.InvStruct

/-- The core of a simplicial set: the simplices all of whose edges are equivalences.


-/
def core (X : SSet.{u}) : X.Subcomplex where
  obj a := {s | ∀ f : ⦋1⦌ ⟶ a.unop, IsEquivalenceEdge_o (Edge.mk' (X.map f.op s))}
  map {a b} g s hs f := by
    rw [← Functor.map_comp_apply]
    exact hs (f ≫ g.unop)

namespace Homotopy

/-- The edge traced by a vertex under a homotopy. -/
noncomputable def track {f g : X ⟶ Y} (H : Homotopy f g) (x : X _⦋0⦌) :
    Edge (f.app _ x) (g.app _ x) :=
  Edge.mk (H.h.app _ ((Edge.id x).edge, stdSimplex.objMk₁ 1))
    ((NatTrans.naturality_apply H.h _ _).symm.trans
      ((congrArg (H.h.app _) (Prod.ext (Edge.id x).src_eq (by ext k : 1; fin_cases k; rfl))).trans
        (ConcreteCategory.congr_hom (congrArg (fun F ↦ NatTrans.app F _) H.h₀) x)))
    ((NatTrans.naturality_apply H.h _ _).symm.trans
      ((congrArg (H.h.app _) (Prod.ext (Edge.id x).tgt_eq (by ext k : 1; fin_cases k; rfl))).trans
        (ConcreteCategory.congr_hom (congrArg (fun F ↦ NatTrans.app F _) H.h₁) x)))

/-- A natural transformation, that is a homotopy, is invertible if the edge traced by every
vertex is an equivalence.


-/
def IsInvertible {f g : X ⟶ Y} (H : Homotopy f g) : Prop :=
  ∀ x, IsEquivalenceEdge_o (H.track x)

end Homotopy

/-- `f` is a categorical equivalence if some `g` is inverse to it up to invertible natural
transformations `𝟙 → f ≫ g` and `g ≫ f → 𝟙`.


-/
def IsCategoricalEquivalence_o (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, (∃ η : Homotopy (𝟙 X) (f ≫ g), η.IsInvertible) ∧
    ∃ ε : Homotopy (g ≫ f) (𝟙 Y), ε.IsInvertible

/-- The vertex `0` of the boundary of a positive-dimensional simplex. -/
def boundaryVertexZero (m : ℕ) : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by rw [boundary_obj_eq_univ 0 (m + 1)]; trivial⟩

/-- A vertex `a` is initial if every boundary of a simplex of positive dimension whose vertex `0`
is `a` can be filled.


-/
def IsInitialVertex_o (a : X _⦋0⦌) : Prop :=
  ∀ (m : ℕ) (φ : (∂Δ[m + 1] : SSet) ⟶ X), φ.app _ (boundaryVertexZero m) = a →
    ∃ σ : Δ[m + 1] ⟶ X, ∂Δ[m + 1].ι ≫ σ = φ

variable {K : SSet.{u}}

/-- An `m`-simplex of the simplicial set of cocones under `F`: an `m`-simplex `apex` and a map
`K × Δ^m × Δ^1 ⟶ X` which is `F` at `0` and `apex` at `1`.


-/
@[ext]
structure CoconeSimplex (F : K ⟶ X) (m : SimplexCategoryᵒᵖ) where
  /-- The simplex at the cone point. -/
  apex : X.obj m
  /-- The map from the cylinder. -/
  hom : (K ⊗ stdSimplex.obj m.unop) ⊗ Δ[1] ⟶ X
  hom_zero : ι₀ ≫ hom = fst _ _ ≫ F
  hom_one : ι₁ ≫ hom = snd _ _ ≫ yonedaEquiv.symm apex

namespace CoconeSimplex

variable {F : K ⟶ X} {m m' : SimplexCategoryᵒᵖ} (s : CoconeSimplex F m)

/-- Reindexing a cocone leaves its end `0` unchanged. -/
theorem ι₀_map_hom (a : m ⟶ m') :
    ι₀ ≫ (K ◁ stdSimplex.map a.unop) ▷ Δ[1] ≫ s.hom = fst _ _ ≫ F := by
  rw [ι₀_comp_assoc, s.hom_zero, whiskerLeft_fst_assoc]

/-- Reindexing a cocone reindexes its apex at the end `1`. -/
theorem ι₁_map_hom (a : m ⟶ m') :
    ι₁ ≫ (K ◁ stdSimplex.map a.unop) ▷ Δ[1] ≫ s.hom =
      snd _ _ ≫ yonedaEquiv.symm (X.map a s.apex) := by
  rw [ι₁_comp_assoc, s.hom_one, whiskerLeft_snd_assoc]
  exact congrArg (snd _ _ ≫ ·) (yonedaEquiv_symm_naturality_left a.unop _)

/-- The end `0` of a cocone postcomposed with a map. -/
theorem ι₀_comp_hom (G : X ⟶ Y) : ι₀ ≫ s.hom ≫ G = fst _ _ ≫ F ≫ G := by
  rw [← Category.assoc, s.hom_zero, Category.assoc]

/-- The end `1` of a cocone postcomposed with a map. -/
theorem ι₁_comp_hom (G : X ⟶ Y) :
    ι₁ ≫ s.hom ≫ G = snd _ _ ≫ yonedaEquiv.symm (G.app m s.apex) := by
  rw [← Category.assoc, s.hom_one, Category.assoc, yonedaEquiv_symm_comp]

/-- The composite of a cocone with a map. -/
def postcomp (G : X ⟶ Y) : CoconeSimplex (F ≫ G) m where
  apex := G.app m s.apex
  hom := s.hom ≫ G
  hom_zero := s.ι₀_comp_hom G
  hom_one := s.ι₁_comp_hom G

/-- The end `0` of the cylinder of a homotopy to a constant diagram. -/
theorem ι₀_homotopy {x : X _⦋0⦌} (H : Homotopy F (const x)) :
    ι₀ ≫ fst K Δ[0] ▷ Δ[1] ≫ H.h = fst _ _ ≫ F := by
  rw [ι₀_comp_assoc, H.h₀]

/-- The end `1` of the cylinder of a homotopy to a constant diagram. -/
theorem ι₁_homotopy {x : X _⦋0⦌} (H : Homotopy F (const x)) :
    ι₁ ≫ fst K Δ[0] ▷ Δ[1] ≫ H.h = snd _ _ ≫ yonedaEquiv.symm x := by
  simp [ι₁_comp_assoc]

end CoconeSimplex

/-- The simplicial set `X^{F/}` of cocones under a diagram `F : K ⟶ X`, the alternative slice.


-/
noncomputable def coconeSpace_o (F : K ⟶ X) : SSet.{u} where
  obj m := CoconeSimplex F m
  map {m m'} a := ↾fun s ↦
    { apex := X.map a s.apex
      hom := (K ◁ stdSimplex.map a.unop) ▷ Δ[1] ≫ s.hom
      hom_zero := s.ι₀_map_hom a
      hom_one := s.ι₁_map_hom a }
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ CoconeSimplex.ext (by simp) ?_
    exact (congrArg (fun t ↦ (K ◁ t) ▷ Δ[1] ≫ s.hom) (stdSimplex.map_id _)).trans (by simp)
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ CoconeSimplex.ext (by simp) ?_
    exact (congrArg (fun t ↦ (K ◁ t) ▷ Δ[1] ≫ s.hom) (stdSimplex.map_comp b.unop a.unop)).trans
      (by simp)

namespace coconeSpace_o

/-- The cone point of a cocone. -/
noncomputable def apex (F : K ⟶ X) : coconeSpace_o F ⟶ X where
  app _ := ↾fun s ↦ s.apex

/-- The vertex given by a natural transformation from `F` to a constant diagram. -/
noncomputable def ofHomotopy {F : K ⟶ X} {x : X _⦋0⦌} (H : Homotopy F (const x)) :
    (coconeSpace_o F) _⦋0⦌ where
  apex := x
  hom := fst _ _ ▷ Δ[1] ≫ H.h
  hom_zero := CoconeSimplex.ι₀_homotopy H
  hom_one := CoconeSimplex.ι₁_homotopy H

/-- Postcomposition commutes with reindexing. -/
theorem postcomp_map {F : K ⟶ X} (G : X ⟶ Y) {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m')
    (s : CoconeSimplex F m) :
    CoconeSimplex.postcomp ((coconeSpace_o F).map a s) G =
      (coconeSpace_o (F ≫ G)).map a (s.postcomp G) :=
  CoconeSimplex.ext (by exact NatTrans.naturality_apply G a s.apex) (Category.assoc _ _ _)

/-- Postcomposition of cocones with a map. -/
noncomputable def map (F : K ⟶ X) (G : X ⟶ Y) : coconeSpace_o F ⟶ coconeSpace_o (F ≫ G) where
  app _ := ↾fun s ↦ CoconeSimplex.postcomp s G
  naturality _ _ a := ConcreteCategory.hom_ext _ _ fun s ↦ postcomp_map G a s

end coconeSpace_o

/-- A cocone, as a vertex of the simplicial set of cocones, is a colimit cocone if it is
initial there.


-/
def IsColimitCocone_o {F : K ⟶ X} (η : (coconeSpace_o F) _⦋0⦌) : Prop :=
  IsInitialVertex_o η

end SSet
