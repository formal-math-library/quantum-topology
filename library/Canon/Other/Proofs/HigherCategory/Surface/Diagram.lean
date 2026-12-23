import Canon.Other.Proofs.HigherCategory.Surface.EmbeddingCategory
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The symmetric monoidal `∞`-category of framed or oriented surfaces

The coherent nerves of the categories of tuples of surfaces form a diagram over finite pointed
sets, whose maps take disjoint unions.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {k : SurfaceStructureKind} {X Y Z : SegalGamma}

/-- The differential of an inclusion of open subsets is the identity in the preferred charts. -/
theorem opensDifferential_inclusion {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant 2) M] [IsManifold surfaceModel ∞ M] {U V : Opens M}
    (h : U ≤ V) (x : U) :
    opensDifferential (Opens.inclusion h) x = ContinuousLinearMap.id ℝ _ := by
  have h' := mfderiv_comp (I := surfaceModel) (I' := surfaceModel) (I'' := surfaceModel) x
    (g := (Subtype.val : V → M))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
    ((contMDiff_inclusion (n := ∞) h).mdifferentiable (by simp) x)
  have hval : mfderiv surfaceModel surfaceModel
      ((Subtype.val : V → M) ∘ Opens.inclusion h) x =
      ContinuousLinearMap.id ℝ _ := mfderiv_subtypeVal_opens U x
  rw [mfderiv_subtypeVal_opens, hval] at h'
  exact (ContinuousLinearMap.id_comp _).symm.trans h'.symm

namespace LabelledSurface

/-- The inclusion of the union of the parts left by a map of pointed sets. -/
def pushInclusion (f : X ⟶ Y) (A : LabelledSurface k X) : C((A.push f).support, A.support) :=
  ⟨fun x ↦ ⟨x.1, A.support_push_le f x.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem contMDiff_pushInclusion (f : X ⟶ Y) (A : LabelledSurface k X) :
    ContMDiff surfaceModel surfaceModel ∞ (A.pushInclusion f) :=
  contMDiff_inclusion (A.support_push_le f)

theorem opensDifferential_pushInclusion (f : X ⟶ Y) (A : LabelledSurface k X)
    (x : (A.push f).support) :
    opensDifferential (A.pushInclusion f) x = ContinuousLinearMap.id ℝ _ :=
  opensDifferential_inclusion (A.support_push_le f) x

end LabelledSurface

namespace SurfaceEmbeddingFamily

variable {A B : LabelledSurface k X} {l : ℕ}

theorem mem_support_push (f : X ⟶ Y) (φ : SurfaceEmbeddingFamily A B l)
    (s : TopologicalSimplex l) (x : (A.push f).support) :
    (φ.toFun (s, A.pushInclusion f x)).1 ∈ (B.push f).support := by
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 x.2
  obtain ⟨⟨i, hi⟩, hxi⟩ := Opens.mem_iSup.1 hj
  exact Opens.mem_iSup.2 ⟨j, Opens.mem_iSup.2 ⟨⟨i, hi⟩, φ.part_mem s _ i hxi⟩⟩

/-- The maps of the disjoint union of a family along a map of pointed sets. -/
def pushFun (f : X ⟶ Y) (φ : SurfaceEmbeddingFamily A B l) :
    C(TopologicalSimplex l × (A.push f).support, (B.push f).support) :=
  ⟨fun p ↦ ⟨(φ.toFun (p.1, A.pushInclusion f p.2)).1, φ.mem_support_push f p.1 p.2⟩,
    (continuous_subtype_val.comp (φ.toFun.continuous.comp (continuous_fst.prodMk
      ((A.pushInclusion f).continuous.comp continuous_snd)))).subtype_mk _⟩

theorem contMDiff_pushFun (f : X ⟶ Y) (φ : SurfaceEmbeddingFamily A B l)
    (s : TopologicalSimplex l) :
    ContMDiff surfaceModel surfaceModel ∞ fun x ↦ φ.pushFun f (s, x) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1
    ((contMDiff_subtype_val.comp (φ.smooth s)).comp (A.contMDiff_pushInclusion f))

theorem opensDifferential_pushFun (f : X ⟶ Y) (φ : SurfaceEmbeddingFamily A B l)
    (p : TopologicalSimplex l × (A.push f).support) :
    opensDifferential (fun x ↦ φ.pushFun f (p.1, x)) p.2 =
      opensDifferential (fun x ↦ φ.toFun (p.1, x)) (A.pushInclusion f p.2) := by
  have key : ((B.pushInclusion f) ∘ fun x ↦ φ.pushFun f (p.1, x)) =
      (fun x ↦ φ.toFun (p.1, x)) ∘ A.pushInclusion f :=
    funext fun x ↦ Subtype.ext rfl
  have h₁ := mfderiv_comp (I := surfaceModel) (I' := surfaceModel) (I'' := surfaceModel) p.2
    ((B.contMDiff_pushInclusion f).mdifferentiable (by simp) _)
    ((φ.contMDiff_pushFun f p.1).mdifferentiable (by simp) p.2)
  have h₂ := mfderiv_comp (I := surfaceModel) (I' := surfaceModel) (I'' := surfaceModel) p.2
    (φ.mdifferentiable p.1 _)
    ((A.contMDiff_pushInclusion f).mdifferentiable (by simp) p.2)
  rw [key, h₂] at h₁
  have hA := A.opensDifferential_pushInclusion f p.2
  have hB := B.opensDifferential_pushInclusion f (φ.pushFun f p)
  simp only [opensDifferential] at hA hB ⊢
  rw [hA, hB] at h₁
  exact (h₁.trans (ContinuousLinearMap.id_comp _)).symm.trans (ContinuousLinearMap.comp_id _)

/-- Disjoint union of framing homotopies, or of preservations of orientation. -/
noncomputable def pushChange (f : X ⟶ Y) (φ : SurfaceEmbeddingFamily A B l) :
    EmbeddingChange k (A.push f) (B.push f) l (φ.pushFun f) :=
  match k, A, B, φ with
  | .framed, A, _, φ =>
    ⟨φ.change.1.comp ⟨fun q ↦ ((q.1.1, A.pushInclusion f q.1.2), q.2),
      ((continuous_fst.comp continuous_fst).prodMk ((A.pushInclusion f).continuous.comp
        (continuous_snd.comp continuous_fst))).prodMk continuous_snd⟩,
    fun _ ↦ φ.change.2.1 _, fun _ ↦ φ.change.2.2.1 _, fun p a ↦ by
      rw [φ.opensDifferential_pushFun f p]
      exact φ.change.2.2.2 (p.1, A.pushInclusion f p.2) a⟩
  | .oriented, A, _, φ => ⟨fun p ↦ by
      rw [φ.opensDifferential_pushFun f p]
      exact φ.change.down (p.1, A.pushInclusion f p.2)⟩

/-- Disjoint union of families along a map of finite pointed sets: the restriction to the parts
which are not sent to the base point. -/
noncomputable def push (f : X ⟶ Y) (φ : SurfaceEmbeddingFamily A B l) :
    SurfaceEmbeddingFamily (A.push f) (B.push f) l where
  toFun := φ.pushFun f
  isOpenEmbedding s := by
    refine .of_comp _ (B.push f).support.isOpen.isOpenEmbedding_subtypeVal ?_
    exact (B.support.isOpen.isOpenEmbedding_subtypeVal.comp (φ.isOpenEmbedding s)).comp
      (.of_comp _ A.support.isOpen.isOpenEmbedding_subtypeVal
        (A.push f).support.isOpen.isOpenEmbedding_subtypeVal)
  smooth := φ.contMDiff_pushFun f
  bijective_differential p := by
    rw [φ.opensDifferential_pushFun f p]
    exact φ.bijective_differential (p.1, A.pushInclusion f p.2)
  part_mem s x j hj := by
    obtain ⟨⟨i, hi⟩, hxi⟩ := Opens.mem_iSup.1 hj
    exact Opens.mem_iSup.2 ⟨⟨i, hi⟩, φ.part_mem s _ i hxi⟩
  change := pushChange f φ

theorem push_id_family (f : X ⟶ Y) :
    (SurfaceEmbeddingFamily.id A l).push f = SurfaceEmbeddingFamily.id (A.push f) l := by
  cases k with
  | framed => exact ext_framed rfl fun _ ↦ rfl
  | oriented => exact ext_oriented rfl

theorem push_comp_family {C : LabelledSurface k X} (f : X ⟶ Y)
    (φ : SurfaceEmbeddingFamily A B l) (ψ : SurfaceEmbeddingFamily B C l) :
    (φ.comp ψ).push f = (φ.push f).comp (ψ.push f) := by
  cases k with
  | framed => exact ext_framed rfl fun _ ↦ rfl
  | oriented => exact ext_oriented rfl

theorem push_comap {l' : ℕ} (f : X ⟶ Y)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) (φ : SurfaceEmbeddingFamily A B l) :
    (φ.comap u).push f = (φ.push f).comap u := by
  cases k with
  | framed => exact ext_framed rfl fun _ ↦ rfl
  | oriented => exact ext_oriented rfl

/-- Disjoint union along a composite and in two steps agree at equal points. -/
theorem push_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (φ : SurfaceEmbeddingFamily A B l)
    (s : TopologicalSimplex l) (x : (A.push (f ≫ g)).support) (x' : ((A.push f).push g).support)
    (hx : x.1 = x'.1) :
    ((φ.push (f ≫ g)).toFun (s, x)).1 = (((φ.push f).push g).toFun (s, x')).1 :=
  congrArg (fun y ↦ (φ.toFun (s, y)).1)
    (show A.pushInclusion (f ≫ g) x = A.pushInclusion f ((A.push f).pushInclusion g x') from
      Subtype.ext hx)

/-- Disjoint union along a composite and in two steps have the same framing homotopies at equal
points. -/
theorem homotopy_push_comp {A B : LabelledSurface .framed X} (f : X ⟶ Y) (g : Y ⟶ Z)
    (φ : SurfaceEmbeddingFamily A B l) (s : TopologicalSimplex l)
    (x : (A.push (f ≫ g)).support) (x' : ((A.push f).push g).support) (hx : x.1 = x'.1)
    (τ : unitInterval) :
    (φ.push (f ≫ g)).homotopy ((s, x), τ) = ((φ.push f).push g).homotopy ((s, x'), τ) :=
  congrArg (fun y ↦ φ.homotopy ((s, y), τ))
    (show A.pushInclusion (f ≫ g) x = A.pushInclusion f ((A.push f).pushInclusion g x') from
      Subtype.ext hx)

end SurfaceEmbeddingFamily

namespace LabelledSurface

/-- Families between equal tuples which agree at equal points, with equal homotopies, are equal. -/
theorem framed_heq {A A' B B' : LabelledSurface .framed X} {l : ℕ} (hA : A = A') (hB : B = B')
    {φ : SurfaceEmbeddingFamily A B l} {φ' : SurfaceEmbeddingFamily A' B' l}
    (h : ∀ s (x : A.support) (x' : A'.support), x.1 ≍ x'.1 →
      (φ.toFun (s, x)).1 ≍ (φ'.toFun (s, x')).1 ∧
        ∀ τ, φ.homotopy ((s, x), τ) = φ'.homotopy ((s, x'), τ)) : φ ≍ φ' := by
  subst hA hB
  exact heq_of_eq (SurfaceEmbeddingFamily.ext_framed
    (ContinuousMap.ext fun p ↦ Subtype.ext (eq_of_heq (h p.1 p.2 p.2 HEq.rfl).1))
    fun q ↦ (h q.1.1 q.1.2 q.1.2 HEq.rfl).2 q.2)

/-- Oriented families between equal tuples which agree at equal points are equal. -/
theorem oriented_heq {A A' B B' : LabelledSurface .oriented X} {l : ℕ} (hA : A = A')
    (hB : B = B') {φ : SurfaceEmbeddingFamily A B l} {φ' : SurfaceEmbeddingFamily A' B' l}
    (h : ∀ s (x : A.support) (x' : A'.support), x.1 ≍ x'.1 →
      (φ.toFun (s, x)).1 ≍ (φ'.toFun (s, x')).1) : φ ≍ φ' := by
  subst hA hB
  exact heq_of_eq (SurfaceEmbeddingFamily.ext_oriented
    (ContinuousMap.ext fun p ↦ Subtype.ext (eq_of_heq (h p.1 p.2 p.2 HEq.rfl))))

theorem eqToHom_app_heq {A A' B B' : LabelledSurface k X} (hA : A = A') (hB : B = B')
    (h : surfaceEmbeddingSpace A B = surfaceEmbeddingSpace A' B') (L : SimplexCategoryᵒᵖ)
    (φ : (surfaceEmbeddingSpace A B).obj L) : (eqToHom h).app L φ ≍ φ := by
  subst hA hB
  rfl

/-- Pushing forward along a map of finite pointed sets, as a simplicial functor. -/
noncomputable def pushFunctor (k : SurfaceStructureKind) (f : X ⟶ Y) :
    EnrichedFunctor SSet.{0} (ForgetEnrichment SSet.{0} (LabelledSurface k X))
      (ForgetEnrichment SSet.{0} (LabelledSurface k Y)) where
  obj A := ForgetEnrichment.of SSet.{0} ((ForgetEnrichment.to SSet.{0} A).push f)
  map A B :=
    { app := fun L ↦ ↾fun φ ↦ SurfaceEmbeddingFamily.push f φ
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
        SurfaceEmbeddingFamily.push_comap f _ φ }
  map_id A := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    SurfaceEmbeddingFamily.push_id_family f)
  map_comp A B C := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    SurfaceEmbeddingFamily.push_comp_family f p.1 p.2)

theorem pushFunctor_id : pushFunctor k (𝟙 X) = EnrichedFunctor.id SSet.{0} _ := by
  refine EnrichedFunctor.ext _ (fun A ↦ push_id _) fun A B ↦ ?_
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ eq_of_heq ?_)
  refine (eqToHom_app_heq (push_id _) (push_id _) _ _ (SurfaceEmbeddingFamily.push (𝟙 X) φ)).trans
    ?_
  cases k with
  | framed =>
    refine framed_heq (push_id _) (push_id _) fun s x x' hx ↦ ?_
    obtain ⟨a, ha⟩ := x
    obtain ⟨a', ha'⟩ := x'
    obtain rfl : a = a' := eq_of_heq hx
    exact ⟨HEq.rfl, fun _ ↦ rfl⟩
  | oriented =>
    refine oriented_heq (push_id _) (push_id _) fun s x x' hx ↦ ?_
    obtain ⟨a, ha⟩ := x
    obtain ⟨a', ha'⟩ := x'
    obtain rfl : a = a' := eq_of_heq hx
    rfl

theorem pushFunctor_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushFunctor k (f ≫ g) = (pushFunctor k f).comp SSet.{0} (pushFunctor k g) := by
  refine EnrichedFunctor.ext _ (fun A ↦ push_comp f g _) fun A B ↦ ?_
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ eq_of_heq ?_)
  refine (eqToHom_app_heq (push_comp f g _) (push_comp f g _) _ _
    (SurfaceEmbeddingFamily.push (f ≫ g) φ)).trans ?_
  cases k with
  | framed =>
    exact framed_heq (push_comp f g _) (push_comp f g _) fun s x x' hx ↦
      ⟨heq_of_eq (SurfaceEmbeddingFamily.push_comp_apply f g φ s x x' (eq_of_heq hx)),
        SurfaceEmbeddingFamily.homotopy_push_comp f g φ s x x' (eq_of_heq hx)⟩
  | oriented =>
    exact oriented_heq (push_comp f g _) (push_comp f g _) fun s x x' hx ↦
      heq_of_eq (SurfaceEmbeddingFamily.push_comp_apply f g φ s x x' (eq_of_heq hx))

end LabelledSurface

/-- Framed or oriented finitary surfaces with corners, their spaces of embeddings and their
disjoint unions: the diagram over finite pointed sets which sends a set to the coherent nerve of
the simplicial category of tuples of surfaces indexed by it and a map to disjoint unions.


-/
noncomputable def surfaceDiagram (k : SurfaceStructureKind) : SegalGamma ⥤ SSet.{1} where
  obj X := SimplicialNerve (ForgetEnrichment SSet.{0} (LabelledSurface k X))
  map f :=
    { app := fun m ↦ ↾fun σ ↦ σ.comp SSet.{0} (LabelledSurface.pushFunctor k f)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ rfl }
  map_id X := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    change σ.comp SSet.{0} (LabelledSurface.pushFunctor k (𝟙 X)) = σ
    rw [LabelledSurface.pushFunctor_id]
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
    simp [EnrichedFunctor.comp, EnrichedFunctor.id]
  map_comp f g := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    change σ.comp SSet.{0} (LabelledSurface.pushFunctor k (f ≫ g)) =
      (σ.comp SSet.{0} (LabelledSurface.pushFunctor k f)).comp SSet.{0}
        (LabelledSurface.pushFunctor k g)
    rw [LabelledSurface.pushFunctor_comp]
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
    simp [EnrichedFunctor.comp]

end Canon
