import Canon.Other.Proofs.HigherCategory.Manifold.Disk

/-!
# Edges of manifolds and embeddings

An open embedding of the labelled parts gives an edge between labelled manifolds, and an embedded
disk union a vertex of the disks over a manifold.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.manifoldDiagram

variable {n : ℕ} {X : SegalGamma} {A B : LabelledManifold n X}

/-- The source and the target. -/
def ends (A B : LabelledManifold n X) : Fin 2 → LabelledManifold n X := ![A, B]

/-- The families of a given degree between the ends. -/
def endsFamily {l : ℕ} (φ : EmbeddingFamily A B l) :
    ∀ (i j : Fin 2), i ≤ j → EmbeddingFamily (ends A B i) (ends A B j) l :=
  Fin.cons (Fin.cons (fun _ ↦ EmbeddingFamily.id A l) (Fin.cons (fun _ ↦ φ) finZeroElim))
    (Fin.cons (Fin.cons (fun h ↦ absurd h (by decide))
      (Fin.cons (fun _ ↦ EmbeddingFamily.id B l) finZeroElim)) finZeroElim)

theorem endsFamily_comp {l : ℕ} (φ : EmbeddingFamily A B l) (i j k : Fin 2) (h : i ≤ j)
    (h' : j ≤ k) :
    (endsFamily φ i j h).comp (endsFamily φ j k h') = endsFamily φ i k (h.trans h') := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h h' <;>
    first | (exact EmbeddingFamily.id_comp _) | (exact EmbeddingFamily.comp_id _)

theorem endsFamily_self {l : ℕ} (φ : EmbeddingFamily A B l) (i : Fin 2) (h : i ≤ i) :
    endsFamily φ i i h = EmbeddingFamily.id (ends A B i) l := by
  fin_cases i <;> rfl

theorem endsFamily_comap {l l' : ℕ} (φ : EmbeddingFamily A B l) (i j : Fin 2) (h : i ≤ j)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (endsFamily φ i j h).comap u = endsFamily (φ.comap u) i j h := by
  fin_cases i <;> fin_cases j <;> first | (exact absurd h (by decide)) | rfl

/-- The constant family at an open embedding preserving the labels. -/
def constFamily (g : C(A.support, B.support)) (hg : Topology.IsOpenEmbedding g)
    (hl : ∀ x, B.label (g x).1 = A.label x.1) (l : ℕ) : EmbeddingFamily A B l where
  toFun := g.comp ⟨Prod.snd, continuous_snd⟩
  isOpenEmbedding _ := hg
  label_eq _ x := hl x

/-- The edge given by an open embedding preserving the labels. -/
noncomputable def edgeOfEmbedding (g : C(A.support, B.support)) (hg : Topology.IsOpenEmbedding g)
    (hl : ∀ x, B.label (g x).1 = A.label x.1) : ((manifoldDiagram n).obj X) _⦋1⦌ where
  obj x := ForgetEnrichment.of SSet.{0} (ends A B x.as.down)
  map x y :=
    { app := fun L ↦ ↾fun p ↦ endsFamily (constFamily g hg hl L.unop.len) x.as.down y.as.down
        (ULift.down_le.2 (SimplicialThickening.Path.le (i := x.as) (j := y.as) (p.obj 0)))
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        (endsFamily_comap (constFamily g hg hl L.unop.len) x.as.down y.as.down
          (ULift.down_le.2 (SimplicialThickening.Path.le (i := x.as) (j := y.as) (p.obj 0)))
          (TopologicalSimplex.map u.unop)).symm }
  map_id x := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    endsFamily_self _ x.as.down _)
  map_comp _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (endsFamily_comp _ _ _ _ _ _).symm)

/-- The edge ends at the target. -/
theorem edgeOfEmbedding_last (g : C(A.support, B.support)) (hg : Topology.IsOpenEmbedding g)
    (hl : ∀ x, B.label (g x).1 = A.label x.1) :
    ((manifoldDiagram n).obj X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _)).op
      (edgeOfEmbedding g hg hl) = vertex B := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
  simp only [eqToHom_refl, Category.comp_id]
  exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The edge starts at the source. -/
theorem edgeOfEmbedding_zero (g : C(A.support, B.support)) (hg : Topology.IsOpenEmbedding g)
    (hl : ∀ x, B.label (g x).1 = A.label x.1) :
    ((manifoldDiagram n).obj X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
      (edgeOfEmbedding g hg hl) = vertex A := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
  simp only [eqToHom_refl, Category.comp_id]
  exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- An embedded disk union as a vertex of the disks over a manifold. -/
noncomputable def diskVertex {A : LabelledManifold n ⟨1⟩} {M : Type} [TopologicalSpace M]
    {hM : IsFinitaryManifold n M} (hA : A.IsDisk)
    (g : C(A.support, (LabelledManifold.single M hM).support))
    (hg : Topology.IsOpenEmbedding g)
    (hl : ∀ x, (LabelledManifold.single M hM).label (g x).1 = A.label x.1) :
    (diskUnionsOver M hM : SSet.{1}) _⦋0⦌ :=
  ⟨⟨edgeOfEmbedding g hg hl, edgeOfEmbedding_last g hg hl⟩, fun i ↦ by
    fin_cases i
    exact hA⟩

end Canon.manifoldDiagram
