import Canon.Other.Proofs.HigherCategory.Manifold.Disk
import Canon.Other.Proofs.HigherCategory.Surface.Diagram

/-!
# Discs in framed or oriented surfaces

The disjoint unions of finitely many open discs span a full subdiagram of surfaces, closed
under disjoint union; over every surface there is the category of such unions with its
tautological cocone.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TopologicalSpace

namespace Canon

variable {k : SurfaceStructureKind} {X Y : SegalGamma}

namespace LabelledSurface

/-- The parts together form a disjoint union of finitely many open discs. -/
def IsDisk (A : LabelledSurface k X) : Prop :=
  IsDiskUnion 2 (A.support : Set A.space)

theorem IsDisk.push {A : LabelledSurface k X} (h : A.IsDisk) (f : X ⟶ Y) :
    (A.push f).IsDisk := by
  let U : Opens A.space := (A.push f).support
  let C : Set (A.support : Set A.space) := Subtype.val ⁻¹' (U : Set A.space)
  have hC : IsClopen C := by
    refine ⟨⟨?_⟩, U.isOpen.preimage continuous_subtype_val⟩
    have : Cᶜ = Subtype.val ⁻¹'
        ((⨆ i : {i // f.toFun i = none}, A.part i : Opens A.space) : Set A.space) := by
      ext x
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
      constructor
      · intro hx
        refine Opens.mem_iSup.2 ⟨⟨i, ?_⟩, hi⟩
        by_contra hne
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
        exact hx (Opens.mem_iSup.2 ⟨j, Opens.mem_iSup.2 ⟨⟨i, hj⟩, hi⟩⟩)
      · intro hx hxC
        obtain ⟨⟨a, ha⟩, hxa⟩ := Opens.mem_iSup.1 hx
        obtain ⟨j, hj⟩ := Opens.mem_iSup.1 hxC
        obtain ⟨⟨b, hb⟩, hxb⟩ := Opens.mem_iSup.1 hj
        refine (Opens.coe_disjoint.2 (A.disjoint fun hab ↦ ?_)).le_bot ⟨hxa, hxb⟩
        exact Option.some_ne_none j (hb.symm.trans ((congrArg f.toFun hab).symm.trans ha))
    rw [this]
    exact (Opens.isOpen _).preimage continuous_subtype_val
  obtain ⟨n, ⟨e⟩⟩ := IsDiskUnion.of_isClopen h hC
  exact ⟨n, ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage C |>.trans
    (Homeomorph.setCongr (Subtype.image_preimage_coe _ _ |>.trans
      (Set.inter_eq_right.2 (A.support_push_le f : U ≤ A.support))))).symm.trans e⟩⟩

end LabelledSurface

namespace surfaceDiagram

/-- The tuple of surfaces at a vertex. -/
noncomputable def objectOf (v : ((surfaceDiagram k).obj X) _⦋0⦌) : LabelledSurface k X :=
  ForgetEnrichment.to SSet.{0} (v.obj ⟨⟨0⟩⟩)

/-- The vertex given by a tuple of surfaces. -/
noncomputable def vertex (A : LabelledSurface k X) : ((surfaceDiagram k).obj X) _⦋0⦌ where
  obj _ := ForgetEnrichment.of SSet.{0} A
  map _ _ :=
    { app := fun L ↦ ↾fun _ ↦ SurfaceEmbeddingFamily.id A L.unop.len
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        (SurfaceEmbeddingFamily.comap_id_family (TopologicalSimplex.map u.unop)).symm }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  map_comp _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (SurfaceEmbeddingFamily.id_comp _).symm)

/-- The simplices all of whose vertices are unions of discs. -/
noncomputable def disks (k : SurfaceStructureKind) (X : SegalGamma) :
    ((surfaceDiagram k).obj X).Subcomplex :=
  ((surfaceDiagram k).obj X).fullSubcomplex_o fun v ↦ (objectOf v).IsDisk

theorem map_mem_disks {X Y : SegalGamma} (f : X ⟶ Y) {a : SimplexCategoryᵒᵖ}
    {σ : ((surfaceDiagram k).obj X).obj a} (hσ : σ ∈ (disks k X).obj a) :
    ((surfaceDiagram k).map f).app a σ ∈ (disks k Y).obj a := fun i ↦
  (hσ i).push f

end surfaceDiagram

/-- The `∞`-category of framed or oriented disjoint unions of finitely many open discs and their
embeddings, with disjoint union: the full subdiagram of surfaces on the tuples of such unions,
whose maps take disjoint unions.


-/
noncomputable def surfaceDiskDiagram (k : SurfaceStructureKind) : SegalGamma ⥤ SSet.{1} where
  obj X := surfaceDiagram.disks k X
  map f := Subfunctor.lift ((surfaceDiagram.disks k _).ι ≫ (surfaceDiagram k).map f) (by
    rintro a - ⟨σ, rfl⟩
    exact surfaceDiagram.map_mem_disks f σ.2)
  map_id X := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((surfaceDiagram k).map_id X) a) σ.1))
  map_comp f g := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((surfaceDiagram k).map_comp f g) a) σ.1))

/-- The inclusion of unions of discs into surfaces. -/
noncomputable def surfaceDiskIncl (k : SurfaceStructureKind) :
    surfaceDiskDiagram k ⟶ surfaceDiagram k where
  app X := (surfaceDiagram.disks k X).ι
  naturality _ _ _ := rfl

/-- The `∞`-category of unions of discs over a surface, the pullback of the slice over it to unions
of discs: simplices of the slice whose vertices are unions of discs, so embeddings of unions of
discs into it.


-/
noncomputable def surfaceDisksOver (A : LabelledSurface k X) :
    (SSet.overVertex (surfaceDiagram.vertex A)).Subcomplex :=
  (SSet.overVertex (surfaceDiagram.vertex A)).fullSubcomplex_o fun v ↦
    (surfaceDiagram.objectOf ((SSet.overVertex.forget _).app _ v)).IsDisk

namespace surfaceDisksOver

variable (A : LabelledSurface k X)

/-- The projection of discs over a surface to surfaces. -/
noncomputable def forget :
    (surfaceDisksOver A : SSet.{1}) ⟶ (surfaceDiagram k).obj X :=
  (surfaceDisksOver A).ι ≫ SSet.overVertex.forget _

/-- The tautological cocone on the discs over a surface, with the surface at the cone point and
at each disc over the surface its embedding. -/
noncomputable def cocone : (SSet.coconeSpace_o (forget A)) _⦋0⦌ :=
  SSet.coconeSpace_o.ofHomotopy (x := surfaceDiagram.vertex A)
    { h := (surfaceDisksOver A).ι ▷ _ ≫ (SSet.overVertex.toConst _).h
      h₀ := by
        rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]
        rfl
      h₁ := by
        rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]
        rfl
      rel := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun p ↦ p.1.2.elim) }

end surfaceDisksOver

end Canon
