import Canon.Other.Proofs.HigherCategory.Surface.Embedding

/-!
# Composition of embeddings of surfaces

Embeddings of tuples of surfaces compose fibrewise and homotopies of framings multiply, so the
tuples over a finite pointed set form a simplicially enriched category.
-/

open CategoryTheory MonoidalCategory Opposite Module Set TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Canon

namespace EmbeddingChange

variable {X : SegalGamma} {l : ℕ}

/-- The change of the identity. -/
noncomputable def id : ∀ {k : SurfaceStructureKind} (A : LabelledSurface k X),
    EmbeddingChange k A A l ⟨Prod.snd, continuous_snd⟩
  | .framed, A => ⟨ContinuousMap.const _ 1, fun _ ↦ by simp, fun _ ↦ rfl, fun p a ↦ by
      show opensDifferential (fun x : A.support ↦ x) p.2 _ = _
      rw [show opensDifferential (fun x : A.support ↦ x) p.2 = ContinuousLinearMap.id ℝ _ from
        mfderiv_id]
      simp [Matrix.one_apply]⟩
  | .oriented, A => ⟨fun p ↦ by
      show PreservesOrientation (opensDifferential (fun x : A.support ↦ x) p.2).toLinearMap
        (A.orientation p.2.1) (A.orientation p.2.1)
      rw [show opensDifferential (fun x : A.support ↦ x) p.2 = ContinuousLinearMap.id ℝ _ from
        mfderiv_id]
      exact preservesOrientation_id _⟩

/-- The change of a composite: homotopies multiply pointwise. -/
noncomputable def comp : ∀ {k : SurfaceStructureKind} {A B C : LabelledSurface k X}
    {f : C(TopologicalSimplex l × A.support, B.support)}
    {g : C(TopologicalSimplex l × B.support, C.support)}
    (_ : ∀ s, MDifferentiable surfaceModel surfaceModel fun x : A.support ↦ f (s, x))
    (_ : ∀ s, MDifferentiable surfaceModel surfaceModel fun x : B.support ↦ g (s, x)),
    EmbeddingChange k A B l f → EmbeddingChange k B C l g →
      EmbeddingChange k A C l (g.comp ⟨fun p ↦ (p.1, f p), continuous_fst.prodMk f.continuous⟩)
  | .framed, A, B, C, f, g, hf, hg, u, v =>
    ⟨⟨fun q ↦ v.1 ((q.1.1, f q.1), q.2) * u.1 q,
      (v.1.continuous.comp (((continuous_fst.comp continuous_fst).prodMk
        (f.continuous.comp continuous_fst)).prodMk continuous_snd)).mul u.1.continuous⟩,
    fun _ ↦ (Matrix.det_mul _ _).trans_ne (mul_ne_zero (v.2.1 _) (u.2.1 _)),
    fun p ↦ by simp [u.2.2.1 p, v.2.2.1 (p.1, f p)],
    fun p a ↦ by
      show opensDifferential ((fun y ↦ g (p.1, y)) ∘ fun x ↦ f (p.1, x)) p.2 _ = _
      rw [show opensDifferential ((fun y ↦ g (p.1, y)) ∘ fun x ↦ f (p.1, x)) p.2 =
        (opensDifferential (fun y ↦ g (p.1, y)) (f p)).comp
          (opensDifferential (fun x ↦ f (p.1, x)) p.2) from mfderiv_comp _ (hg _ _) (hf _ _)]
      simp only [ContinuousLinearMap.comp_apply, u.2.2.2 p a, map_sum, map_smul,
        v.2.2.2 (p.1, f p), Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [← Finset.sum_smul, ContinuousMap.coe_mk, Matrix.mul_apply]
      exact congrArg (· • _) (Finset.sum_congr rfl fun b _ ↦ mul_comm _ _)⟩
  | .oriented, A, B, C, f, g, hf, hg, u, v => ⟨fun p ↦ by
      show PreservesOrientation
        (opensDifferential ((fun y ↦ g (p.1, y)) ∘ fun x ↦ f (p.1, x)) p.2).toLinearMap _ _
      rw [show opensDifferential ((fun y ↦ g (p.1, y)) ∘ fun x ↦ f (p.1, x)) p.2 =
        (opensDifferential (fun y ↦ g (p.1, y)) (f p)).comp
          (opensDifferential (fun x ↦ f (p.1, x)) p.2) from mfderiv_comp _ (hg _ _) (hf _ _)]
      exact (u.down p).comp (v.down (p.1, f p))⟩

end EmbeddingChange

namespace SurfaceEmbeddingFamily

variable {k : SurfaceStructureKind} {X : SegalGamma} {A B C D : LabelledSurface k X} {l l' : ℕ}

/-- The constant family at the identity. -/
noncomputable def id (A : LabelledSurface k X) (l : ℕ) : SurfaceEmbeddingFamily A A l where
  toFun := ⟨Prod.snd, continuous_snd⟩
  isOpenEmbedding _ := .id
  smooth _ := contMDiff_id
  bijective_differential p := by
    show Function.Bijective (opensDifferential (fun x : A.support ↦ x) p.2)
    rw [show opensDifferential (fun x : A.support ↦ x) p.2 = ContinuousLinearMap.id ℝ _ from
      mfderiv_id]
    exact Function.bijective_id
  part_mem _ _ _ h := h
  change := .id A

/-- The fibrewise composite of two families. -/
noncomputable def comp (f : SurfaceEmbeddingFamily A B l) (g : SurfaceEmbeddingFamily B C l) :
    SurfaceEmbeddingFamily A C l where
  toFun := g.toFun.comp ⟨fun p ↦ (p.1, f.toFun p), continuous_fst.prodMk f.toFun.continuous⟩
  isOpenEmbedding s := (g.isOpenEmbedding s).comp (f.isOpenEmbedding s)
  smooth s := (g.smooth s).comp (f.smooth s)
  bijective_differential p := by
    show Function.Bijective
      (opensDifferential ((fun y ↦ g.toFun (p.1, y)) ∘ fun x ↦ f.toFun (p.1, x)) p.2)
    rw [show opensDifferential ((fun y ↦ g.toFun (p.1, y)) ∘ fun x ↦ f.toFun (p.1, x)) p.2 =
      (opensDifferential (fun y ↦ g.toFun (p.1, y)) (f.toFun p)).comp
        (opensDifferential (fun x ↦ f.toFun (p.1, x)) p.2) from
      mfderiv_comp _ (g.mdifferentiable _ _) (f.mdifferentiable _ _)]
    exact (g.bijective_differential (p.1, f.toFun p)).comp (f.bijective_differential p)
  part_mem s x i h := g.part_mem s _ i (f.part_mem s x i h)
  change := .comp f.mdifferentiable g.mdifferentiable f.change g.change

theorem id_comp (f : SurfaceEmbeddingFamily A B l) : (id A l).comp f = f := by
  cases k with
  | framed => exact ext_framed rfl fun q ↦ mul_one (f.homotopy q)
  | oriented => exact ext_oriented rfl

theorem comp_id (f : SurfaceEmbeddingFamily A B l) : f.comp (id B l) = f := by
  cases k with
  | framed => exact ext_framed rfl fun q ↦ one_mul (f.homotopy q)
  | oriented => exact ext_oriented rfl

theorem comp_assoc (f : SurfaceEmbeddingFamily A B l) (g : SurfaceEmbeddingFamily B C l)
    (h : SurfaceEmbeddingFamily C D l) : (f.comp g).comp h = f.comp (g.comp h) := by
  cases k with
  | framed => exact ext_framed rfl fun q ↦ (mul_assoc _ _ _).symm
  | oriented => exact ext_oriented rfl

theorem comap_id_family (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (id A l).comap u = id A l' := by
  cases k with
  | framed => exact ext_framed rfl fun _ ↦ rfl
  | oriented => exact ext_oriented rfl

theorem comap_comp (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (f : SurfaceEmbeddingFamily A B l) (g : SurfaceEmbeddingFamily B C l) :
    (f.comp g).comap u = (f.comap u).comp (g.comap u) := by
  cases k with
  | framed => exact ext_framed rfl fun _ ↦ rfl
  | oriented => exact ext_oriented rfl

end SurfaceEmbeddingFamily

noncomputable instance {k : SurfaceStructureKind} {X : SegalGamma} :
    EnrichedCategory SSet.{0} (LabelledSurface k X) where
  Hom := surfaceEmbeddingSpace
  id A :=
    { app := fun L ↦ ↾fun _ ↦ SurfaceEmbeddingFamily.id A L.unop.len
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        (SurfaceEmbeddingFamily.comap_id_family (TopologicalSimplex.map u.unop)).symm }
  comp _ _ _ :=
    { app := fun _ ↦ ↾fun p ↦ SurfaceEmbeddingFamily.comp p.1 p.2
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        (SurfaceEmbeddingFamily.comap_comp (TopologicalSimplex.map u.unop) p.1 p.2).symm }
  id_comp _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    SurfaceEmbeddingFamily.id_comp f)
  comp_id _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    SurfaceEmbeddingFamily.comp_id f)
  assoc _ _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    SurfaceEmbeddingFamily.comp_assoc p.1 p.2.1 p.2.2)

end Canon
