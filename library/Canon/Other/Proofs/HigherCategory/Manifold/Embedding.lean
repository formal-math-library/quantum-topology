import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Canon.Other.Proofs.Manifold.Finitary
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Manifolds and their spaces of open embeddings

The topological category of finitary `n`-manifolds and open embeddings, with disjoint union, is
presented by a strict diagram over finite pointed sets: over `⟨m⟩` a manifold is divided into `m`
labelled parts and a part at the base point, which embeddings ignore.
-/

open CategoryTheory MonoidalCategory Opposite TopologicalSpace

namespace Canon

/-- A finitary `n`-manifold divided into open parts labelled by the points of a finite pointed set,
the part at the base point `none` being disregarded by maps.


-/
structure LabelledManifold (n : ℕ) (X : SegalGamma) where
  /-- The underlying space. -/
  space : Type
  [topology : TopologicalSpace space]
  finitary : IsFinitaryManifold n space
  /-- The labelling of the parts. -/
  label : space → Option (Fin X.card)
  label_locallyConstant : IsLocallyConstant label

namespace LabelledManifold

variable {n : ℕ} {X Y Z : SegalGamma}

instance (A : LabelledManifold n X) : TopologicalSpace A.space := A.topology

/-- The union of the parts away from the base point. -/
abbrev support (A : LabelledManifold n X) : Set A.space := {x | A.label x ≠ none}

/-- A manifold as the one part over `⟨1⟩`. -/
abbrev single (M : Type) [TopologicalSpace M] (hM : IsFinitaryManifold n M) :
    LabelledManifold n ⟨1⟩ where
  space := M
  finitary := hM
  label _ := some 0
  label_locallyConstant := IsLocallyConstant.const _

/-- Disjoint union along a map of finite pointed sets: the labels are pushed forward. -/
def push (f : X ⟶ Y) (A : LabelledManifold n X) : LabelledManifold n Y where
  space := A.space
  finitary := A.finitary
  label x := (A.label x).bind f.toFun
  label_locallyConstant := A.label_locallyConstant.comp fun a ↦ a.bind f.toFun

theorem push_id (A : LabelledManifold n X) : A.push (𝟙 X) = A := by
  obtain ⟨space, hfin, label, hlc⟩ := A
  simp only [push, CategoryStruct.id]
  congr 1
  funext x
  exact Option.bind_fun_some _

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (A : LabelledManifold n X) :
    A.push (f ≫ g) = (A.push f).push g := by
  obtain ⟨space, hfin, label, hlc⟩ := A
  simp only [push, CategoryStruct.comp, Option.bind_assoc]

end LabelledManifold

/-- An `l`-simplex of the space of embeddings between labelled manifolds: a continuous family over
the topological `l`-simplex of open embeddings of the union of the labelled parts which preserve
the labels.


-/
@[ext]
structure EmbeddingFamily {n : ℕ} {X : SegalGamma} (A B : LabelledManifold n X) (l : ℕ) where
  /-- The family of embeddings. -/
  toFun : C(TopologicalSimplex l × A.support, B.support)
  isOpenEmbedding : ∀ s, Topology.IsOpenEmbedding fun x : A.support ↦ toFun (s, x)
  label_eq : ∀ s x, B.label (toFun (s, x)).1 = A.label x.1

namespace EmbeddingFamily

variable {n : ℕ} {X Y : SegalGamma} {A B C D : LabelledManifold n X} {l l' l'' : ℕ}

/-- The constant family at the identity. -/
def id (A : LabelledManifold n X) (l : ℕ) : EmbeddingFamily A A l where
  toFun := ⟨Prod.snd, continuous_snd⟩
  isOpenEmbedding _ := .id
  label_eq _ _ := rfl

/-- The fibrewise composite of two families. -/
def comp (f : EmbeddingFamily A B l) (g : EmbeddingFamily B C l) : EmbeddingFamily A C l where
  toFun := g.toFun.comp ⟨fun p ↦ (p.1, f.toFun p), continuous_fst.prodMk f.toFun.continuous⟩
  isOpenEmbedding s := (g.isOpenEmbedding s).comp (f.isOpenEmbedding s)
  label_eq s x := (g.label_eq s (f.toFun (s, x))).trans (f.label_eq s x)

/-- The family pulled back along a continuous map of simplices. -/
def comap (u : C(TopologicalSimplex l', TopologicalSimplex l)) (f : EmbeddingFamily A B l) :
    EmbeddingFamily A B l' where
  toFun := f.toFun.comp ⟨fun p ↦ (u p.1, p.2), (u.continuous.comp continuous_fst).prodMk continuous_snd⟩
  isOpenEmbedding s := f.isOpenEmbedding (u s)
  label_eq s x := f.label_eq (u s) x

@[simp] theorem comp_apply (f : EmbeddingFamily A B l) (g : EmbeddingFamily B C l)
    (p : TopologicalSimplex l × A.support) : (f.comp g).toFun p = g.toFun (p.1, f.toFun p) :=
  rfl

theorem id_comp (f : EmbeddingFamily A B l) : (id A l).comp f = f :=
  EmbeddingFamily.ext (ContinuousMap.ext fun _ ↦ rfl)

theorem comp_id (f : EmbeddingFamily A B l) : f.comp (id B l) = f :=
  EmbeddingFamily.ext (ContinuousMap.ext fun _ ↦ rfl)

theorem comp_assoc (f : EmbeddingFamily A B l) (g : EmbeddingFamily B C l)
    (h : EmbeddingFamily C D l) : (f.comp g).comp h = f.comp (g.comp h) :=
  EmbeddingFamily.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- Disjoint union of families along a map of finite pointed sets: the restriction to the parts
whose new label is not the base point. -/
def push (f : X ⟶ Y) (φ : EmbeddingFamily A B l) :
    EmbeddingFamily (A.push f) (B.push f) l :=
  have hsub : ∀ {E : LabelledManifold n X} (x : (E.push f).support), E.label x.1 ≠ none := by
    intro E x h
    refine x.2 ?_
    show (E.label x.1).bind f.toFun = none
    rw [h]
    rfl
  have hlab : ∀ s (x : (A.push f).support),
      (B.push f).label (φ.toFun (s, ⟨x.1, hsub x⟩)).1 = (A.push f).label x.1 := fun s x ↦
    congrArg (fun a ↦ Option.bind a f.toFun) (φ.label_eq s ⟨x.1, hsub x⟩)
  let incl : C((A.push f).support, A.support) :=
    ⟨fun x ↦ ⟨x.1, hsub x⟩, continuous_subtype_val.subtype_mk _⟩
  let F : C(TopologicalSimplex l × (A.push f).support, B.support) :=
    φ.toFun.comp ⟨fun p ↦ (p.1, incl p.2), continuous_fst.prodMk (incl.continuous.comp continuous_snd)⟩
  { toFun := ⟨fun p ↦ ⟨(F p).1, fun h ↦ p.2.2 ((hlab p.1 p.2).symm.trans h)⟩,
      (continuous_subtype_val.comp F.continuous).subtype_mk _⟩
    isOpenEmbedding := fun s ↦ by
      have hopen : ∀ E : LabelledManifold n Y, IsOpen E.support := fun E ↦
        E.label_locallyConstant {none}ᶜ
      have hB : IsOpen B.support := B.label_locallyConstant {none}ᶜ
      have h₁ : Topology.IsOpenEmbedding incl :=
        .of_comp _ (A.label_locallyConstant {none}ᶜ).isOpenEmbedding_subtypeVal
          (hopen (A.push f)).isOpenEmbedding_subtypeVal
      have h₂ : Topology.IsOpenEmbedding fun x ↦ (φ.toFun (s, incl x)).1 :=
        hB.isOpenEmbedding_subtypeVal.comp ((φ.isOpenEmbedding s).comp h₁)
      exact .of_comp _ (hopen (B.push f)).isOpenEmbedding_subtypeVal h₂
    label_eq := hlab }

end EmbeddingFamily

/-- The space of embeddings between two labelled manifolds, as the simplicial set of continuous
families.

-/
noncomputable def embeddingSpace {n : ℕ} {X : SegalGamma} (A B : LabelledManifold n X) :
    SSet.{0} where
  obj L := EmbeddingFamily A B L.unop.len
  map u := ↾fun f ↦ f.comap (TopologicalSimplex.map u.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change f.comap _ = f
    rw [unop_id, TopologicalSimplex.map_id]
    rfl
  map_comp u v := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change f.comap _ = (f.comap _).comap _
    rw [unop_comp, TopologicalSimplex.map_comp]
    rfl

noncomputable instance {n : ℕ} {X : SegalGamma} :
    EnrichedCategory SSet.{0} (LabelledManifold n X) where
  Hom := embeddingSpace
  id A :=
    { app := fun L ↦ ↾fun _ ↦ EmbeddingFamily.id A L.unop.len
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  comp _ _ _ :=
    { app := fun _ ↦ ↾fun p ↦ EmbeddingFamily.comp p.1 p.2
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  id_comp _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    EmbeddingFamily.id_comp f)
  comp_id _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    EmbeddingFamily.comp_id f)
  assoc _ _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    EmbeddingFamily.comp_assoc p.1 p.2.1 p.2.2)

end Canon
