import Canon.Other.Proofs.HigherCategory.Manifold.EmbeddingDiagram
import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex

/-!
# Disks in manifolds

The disjoint unions of finitely many copies of `ℝⁿ` span a full subdiagram of manifolds and
embeddings over finite pointed sets, closed under disjoint union; for a manifold there is the
category of such disk unions over it, with its tautological cocone. The finitary open subsets of
a manifold and their inclusions map into the category of manifolds.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace Simplicial

namespace Canon

/-- A disk union: a space homeomorphic to a disjoint union of finitely many copies of `ℝⁿ`.

-/
def IsDiskUnion (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ k : ℕ, Nonempty (M ≃ₜ Fin k × EuclideanSpace ℝ (Fin n))

/-- A clopen subset of a disk union is a disk union. -/
theorem IsDiskUnion.of_isClopen {n : ℕ} {M : Type*} [TopologicalSpace M] (h : IsDiskUnion n M)
    {C : Set M} (hC : IsClopen C) : IsDiskUnion n C := by
  obtain ⟨k, ⟨e⟩⟩ := h
  classical
  let S : Finset (Fin k) := {j | e.symm (j, 0) ∈ C}
  have key : ∀ x, x ∈ C ↔ (e x).1 ∈ S := fun x ↦ by
    have hline : IsClopen ((fun y ↦ e.symm ((e x).1, y)) ⁻¹' C) :=
      hC.preimage (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
    have hx : e.symm ((e x).1, (e x).2) = x := e.symm_apply_apply x
    have hS : (e x).1 ∈ S ↔ e.symm ((e x).1, 0) ∈ C := by simp [S]
    rw [hS]
    rcases isClopen_iff.1 hline with h' | h'
    · exact iff_of_false (fun hc ↦ Set.eq_empty_iff_forall_notMem.1 h' (e x).2 (hx.symm ▸ hc :))
        (Set.eq_empty_iff_forall_notMem.1 h' 0)
    · have h₁ := Set.eq_univ_iff_forall.1 h' (e x).2
      rw [Set.mem_preimage, hx] at h₁
      exact iff_of_true h₁ (Set.eq_univ_iff_forall.1 h' 0)
  refine ⟨S.card, ⟨(e.subtype (p := (· ∈ C)) (q := fun p ↦ p.1 ∈ S) key).trans ?_⟩⟩
  exact
    { toFun := fun p ↦ (S.equivFin ⟨p.1.1, p.2⟩, p.1.2)
      invFun := fun p ↦ ⟨((S.equivFin.symm p.1).1, p.2), (S.equivFin.symm p.1).2⟩
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      continuous_toFun :=
        (continuous_of_discreteTopology.comp
          ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p ↦ p.2)).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun :=
        ((continuous_subtype_val.comp (continuous_of_discreteTopology.comp continuous_fst)).prodMk
          continuous_snd).subtype_mk _ }

namespace LabelledManifold

variable {n : ℕ} {X Y : SegalGamma}

/-- The part away from the base point is a disk union. -/
def IsDisk (A : LabelledManifold n X) : Prop := IsDiskUnion n A.support

theorem IsDisk.push {A : LabelledManifold n X} (h : A.IsDisk) (f : X ⟶ Y) :
    (A.push f).IsDisk := by
  have hsub : ∀ x : (A.push f).support, A.label x.1 ≠ none := fun x hx ↦ x.2 (by
    show (A.label x.1).bind f.toFun = none
    rw [hx]
    rfl)
  have hC : IsClopen ((fun x : A.support ↦ (A.push f).label x.1) ⁻¹' {none}ᶜ) :=
    (((A.push f).label_locallyConstant.comp_continuous
      continuous_subtype_val).isClopen_fiber none).compl
  obtain ⟨k, ⟨e⟩⟩ := IsDiskUnion.of_isClopen h hC
  have E : (A.push f).support ≃ₜ ↥((fun x : A.support ↦ (A.push f).label x.1) ⁻¹' {none}ᶜ) :=
    { toFun := fun x ↦ ⟨⟨x.1, hsub x⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk (p := fun a : A.space ↦ a ∈ A.support)
          (f := fun x : (A.push f).support ↦ (x.1 : A.space)) continuous_subtype_val hsub) _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨k, ⟨E.trans e⟩⟩

end LabelledManifold

namespace manifoldDiagram

variable {n : ℕ} {X : SegalGamma}

/-- The labelled manifold at a vertex. -/
noncomputable def objectOf (v : ((manifoldDiagram n).obj X) _⦋0⦌) : LabelledManifold n X :=
  ForgetEnrichment.to SSet.{0} (v.obj ⟨⟨0⟩⟩)

/-- The vertex given by a labelled manifold. -/
noncomputable def vertex (A : LabelledManifold n X) : ((manifoldDiagram n).obj X) _⦋0⦌ where
  obj _ := ForgetEnrichment.of SSet.{0} A
  map _ _ :=
    { app := fun L ↦ ↾fun _ ↦ EmbeddingFamily.id A L.unop.len
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  map_comp _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The simplices all of whose vertices are disk unions. -/
noncomputable def disks (n : ℕ) (X : SegalGamma) : ((manifoldDiagram n).obj X).Subcomplex :=
  ((manifoldDiagram n).obj X).fullSubcomplex_o fun v ↦ (objectOf v).IsDisk

theorem map_mem_disks {X Y : SegalGamma} (f : X ⟶ Y) {a : SimplexCategoryᵒᵖ}
    {σ : ((manifoldDiagram n).obj X).obj a} (hσ : σ ∈ (disks n X).obj a) :
    ((manifoldDiagram n).map f).app a σ ∈ (disks n Y).obj a := fun i ↦
  (hσ i).push f

end manifoldDiagram

/-- The `∞`-category of disk unions and embeddings with disjoint union: the full subdiagram of
manifolds on the tuples of disjoint unions of finitely many copies of `ℝⁿ`, whose maps take
disjoint unions.


-/
noncomputable def diskDiagram (n : ℕ) : SegalGamma ⥤ SSet.{1} where
  obj X := manifoldDiagram.disks n X
  map f := Subfunctor.lift ((manifoldDiagram.disks n _).ι ≫ (manifoldDiagram n).map f) (by
    rintro a - ⟨σ, rfl⟩
    exact manifoldDiagram.map_mem_disks f σ.2)
  map_id X := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((manifoldDiagram n).map_id X) a) σ.1))
  map_comp f g := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((manifoldDiagram n).map_comp f g) a) σ.1))

/-- The inclusion of disk unions into manifolds. -/
noncomputable def diskIncl (n : ℕ) : diskDiagram n ⟶ manifoldDiagram n where
  app X := (manifoldDiagram.disks n X).ι
  naturality _ _ _ := rfl

/-- The `∞`-category of disk unions over a manifold: simplices of the slice over it whose vertices
are disk unions.


-/
noncomputable def diskUnionsOver {n : ℕ} (M : Type) [TopologicalSpace M]
    (hM : IsFinitaryManifold n M) :
    (SSet.overVertex (manifoldDiagram.vertex (LabelledManifold.single M hM))).Subcomplex :=
  (SSet.overVertex (manifoldDiagram.vertex (LabelledManifold.single M hM))).fullSubcomplex_o fun v ↦
    (manifoldDiagram.objectOf ((SSet.overVertex.forget _).app _ v)).IsDisk

namespace diskUnionsOver

variable {n : ℕ} (M : Type) [TopologicalSpace M] (hM : IsFinitaryManifold n M)

/-- The projection of disks over a manifold to manifolds. -/
noncomputable def forget :
    (diskUnionsOver M hM : SSet.{1}) ⟶ (manifoldDiagram n).obj ⟨1⟩ :=
  (diskUnionsOver M hM).ι ≫ SSet.overVertex.forget _

/-- The tautological cocone on the disks over a manifold, with the manifold at the cone point. -/
noncomputable def cocone : (SSet.coconeSpace_o (forget M hM)) _⦋0⦌ :=
  SSet.coconeSpace_o.ofHomotopy (x := manifoldDiagram.vertex (LabelledManifold.single M hM))
    { h := (diskUnionsOver M hM).ι ▷ _ ≫ (SSet.overVertex.toConst _).h
      h₀ := by
        rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]
        rfl
      h₁ := by
        rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]
        rfl
      rel := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun p ↦ p.1.2.elim) }

end diskUnionsOver

/-- The open subsets of a space which are finitary `n`-manifolds, ordered by inclusion. -/
def FinitaryOpens (n : ℕ) (M : Type) [TopologicalSpace M] : Type :=
  {U : Opens M // IsFinitaryManifold n U}

namespace FinitaryOpens

variable {n : ℕ} {M : Type} [TopologicalSpace M]

instance : PartialOrder (FinitaryOpens n M) :=
  Subtype.partialOrder _

/-- A finitary open subset as a manifold. -/
abbrev toManifold (U : FinitaryOpens n M) : LabelledManifold n ⟨1⟩ :=
  LabelledManifold.single (U.1 : Set M) U.2

/-- An inclusion, as a constant family of embeddings. -/
def inclusion {U V : FinitaryOpens n M} (h : U ≤ V) (l : ℕ) :
    EmbeddingFamily U.toManifold V.toManifold l where
  toFun := ⟨fun p ↦ ⟨⟨p.2.1.1, h p.2.1.2⟩, Option.some_ne_none _⟩,
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
      fun p ↦ h p.2.1.2).subtype_mk _⟩
  isOpenEmbedding _ := by
    have hU : Topology.IsOpenEmbedding
        fun x : U.toManifold.support ↦ ((x.1 : (U.1 : Set M)) : M) :=
      U.1.isOpen.isOpenEmbedding_subtypeVal.comp
        ((U.toManifold.label_locallyConstant {none}ᶜ).isOpenEmbedding_subtypeVal)
    exact .of_comp _ (V.1.isOpen.isOpenEmbedding_subtypeVal.comp
      ((V.toManifold.label_locallyConstant {none}ᶜ).isOpenEmbedding_subtypeVal)) hU
  label_eq _ _ := rfl

/-- The map from the nerve of the finitary open subsets to manifolds and embeddings. -/
noncomputable def toManifolds (n : ℕ) (M : Type) [TopologicalSpace M] :
    SSet.uliftFunctor.{1, 0}.obj (nerve (FinitaryOpens n M)) ⟶ (manifoldDiagram n).obj ⟨1⟩ where
  app m := ↾fun σ ↦
    { obj := fun i ↦ ForgetEnrichment.of SSet.{0} (σ.down.obj i.as.down).toManifold
      map := fun i j ↦
        { app := fun L ↦ ↾fun p ↦ inclusion (leOfHom (σ.down.map
            (homOfLE (ULift.down_le.2 (SimplicialThickening.Path.le (p.obj 0)))))) L.unop.len
          naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
      map_id := fun _ ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
      map_comp := fun _ _ _ ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        rfl) }
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

end FinitaryOpens

end Canon
