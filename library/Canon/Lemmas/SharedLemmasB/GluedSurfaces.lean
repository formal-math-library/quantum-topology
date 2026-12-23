/-
The surfaces glued from discs, with and without their smooth structure.
-/
import Canon.FactorizationHomology.GluedManifold
import Canon.FactorizationHomology.SurfaceDisks
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates
import Canon.Lemmas.FurtherTheory.GluedHomology.Inclusion
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.Topology.OpenCopies

/-!
# Surfaces glued from discs, as topological manifolds

`FactorizationHomology.Mfld2Op s` is the symmetric monoidal ∞-category of framed or oriented smooth
surfaces with corners, `FurtherTheory.GluedMfldOp 2` that of the topological surfaces that are
glued from discs.  Forgetting the smooth and the tangential structure is a map from the part of the
first on the surfaces glued from discs to the second.

## Main definitions and results

* `SharedLemmasB.GluedSurfaces.gluedPart s`: the full simplicial subset of `Mfld2Op s` on the
  families of surfaces whose spaces are glued from discs; the plane belongs to it
  (`SharedLemmasB.GluedSurfaces.pt_plane_mem_gluedPart`).
* `SharedLemmasB.GluedSurfaces.toPart s`: this part is the ∞-category made from the topological
  category of these surfaces.
* `SharedLemmasB.GluedSurfaces.existsUnique_forget`: the forgetful map.
* `SharedLemmasB.GluedSurfaces.exists_homeomorph_of_isDiskUnion`: the space of a disjoint union of
  planes.
-/

universe u

open CategoryTheory Simplicial Opposite Topology InfinityCat FactorizationHomology FurtherTheory
open ChainFactorization MonoidalCategory

noncomputable section

namespace SharedLemmasB.GluedSurfaces

/-- The framed or oriented surfaces whose spaces are glued from discs. -/
def GluedSurface (s : Bool) : Type (u + 1) :=
  {M : Surface.{u} s // IsGluedManifold 2 M}

variable {s : Bool}

namespace GluedSurface

/-- Surfaces glued from discs, with the morphisms of surfaces. -/
instance instCategory : Category.{u} (GluedSurface.{u} s) where
  Hom M N := M.1 ⟶ N.1
  id M := 𝟙 M.1
  comp f g := CategoryStruct.comp (obj := Surface.{u} s) f g
  id_comp f := Category.id_comp (obj := Surface.{u} s) f
  comp_id f := Category.comp_id (obj := Surface.{u} s) f
  assoc f g h := Category.assoc (obj := Surface.{u} s) f g h

instance instTopologicalSpaceHom (M N : GluedSurface.{u} s) : TopologicalSpace (M ⟶ N) :=
  Surface.instTopologicalSpaceHom s M.1 N.1

variable (s) in
/-- The inclusion in all surfaces. -/
def incl : GluedSurface.{u} s ⥤ Surface.{u} s where
  obj M := M.1
  map f := f

/-- Composition is continuous. -/
theorem continuous_comp (M N P : GluedSurface.{u} s) :
    Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1 ≫ p.2 :=
  Surface.continuous_comp s M.1 N.1 P.1

/-- A morphism of surfaces determines its underlying map continuously. -/
theorem continuous_toContinuousMap (M N : Surface.{u} s) :
    Continuous fun f : M ⟶ N => Surface.Hom.toContinuousMap f := by
  cases s
  · exact continuous_subtype_val
  · exact Surface.FramedEmbedding.continuous_toContinuousMap M N

variable (s) in
/-- The topological surface under a surface glued from discs. -/
def forget : GluedSurface.{u} s ⥤ GluedMfld.{u} 2 where
  obj M := ⟨TopCat.of M.1, M.2⟩
  map f := ⟨Surface.Hom.toContinuousMap f, (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Surface.Hom.toContinuousMap f).continuous (Surface.Hom.isEmbedding f).1
      (Surface.Hom.isEmbedding f).2.isOpenMap).isEmbedding⟩
  map_id M := Subtype.ext (Surface.Hom.toContinuousMap_id M.1)
  map_comp f g := Subtype.ext (Surface.Hom.toContinuousMap_comp f g)

variable (s) in
/-- The set of points of a surface glued from discs. -/
def points : GluedSurface.{u} s ⥤ Type u :=
  incl s ⋙ Surface.forget s

/-- Forgetting the structure of a surface keeps embeddings injective and disjoint. -/
theorem keepsDisjoint_forget :
    KeepsDisjoint (points s) (GluedMfld.forget.{u} 2) (forget s) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

/-- The embedding of topological surfaces depends continuously on that of surfaces. -/
theorem continuous_forget_map (M N : GluedSurface.{u} s) :
    Continuous fun f : M ⟶ N => (forget s).map f :=
  continuous_induced_rng.2 (continuous_toContinuousMap M.1 N.1)

end GluedSurface

variable (s) in
/-- The symmetric monoidal ∞-category of the framed or oriented surfaces glued from discs. -/
abbrev GluedOp : SSet.{u + 1} :=
  OperadicNerve (GluedSurface.points.{u} s) GluedSurface.continuous_comp

variable (s) in
/-- Families of surfaces glued from discs, as families of surfaces. -/
def familyIncl : OperadicNerve.Fam (GluedSurface.points.{u} s) GluedSurface.continuous_comp ⥤
    OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp s) where
  obj X := ⟨X.1, fun i => (X.2 i).1⟩
  map f := f

variable (s) in
/-- The inclusion of families of surfaces glued from discs, as a simplicial functor. -/
def enrichedIncl : EnrichedFunctor SSet.{u}
    (OperadicNerve.Fam (GluedSurface.points.{u} s) GluedSurface.continuous_comp)
    (OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp s)) where
  obj := (familyIncl s).obj
  map X Y := 𝟙 (TopCat.toSSet.obj (TopCat.of (X ⟶ Y)))
  map_id _ := Category.comp_id _
  map_comp _ Y _ := (Category.comp_id _).trans ((congrArg (· ≫ eComp SSet _ Y _)
    (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm

variable (s) in
/-- The functor underlying the inclusion of families is the inclusion of families. -/
theorem underlying_enrichedIncl :
    CoherentNerve.underlying (enrichedIncl.{u} s) = familyIncl s :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq (by
    rw [CoherentNerve.underlying_map, OperadicNerve.Fam.homEquiv'_eq]
    exact OperadicNerve.Fam.homEquiv'_symm_eq _)

variable (s) in
/-- The inclusion of the surfaces glued from discs in all surfaces. -/
def inclusion : GluedOp.{u} s ⟶ (Mfld2Op.{u} s).1 :=
  CoherentNerve.mapOfEnriched (enrichedIncl s)

variable (s) in
/-- The inclusion lies over the nerve of pointed finite sets. -/
theorem inclusion_comp_proj :
    inclusion.{u} s ≫ (Mfld2Op s).2 =
      OperadicNerve.proj (GluedSurface.points s) GluedSurface.continuous_comp := by
  ext d S
  refine GluedHomology.toNerveApp_comp_enriched (enrichedIncl s)
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _)
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) ?_ d.unop.len S
  rw [underlying_enrichedIncl]
  rfl

/-- A family of surfaces glued from discs is determined by its family of surfaces. -/
theorem familyIncl_obj_injective : Function.Injective (familyIncl.{u} s).obj := by
  rintro ⟨k, X⟩ ⟨k', X'⟩ hX
  obtain ⟨rfl, hX⟩ := Sigma.mk.inj hX
  exact congrArg (Sigma.mk k) (funext fun i => Subtype.ext (congrFun (eq_of_heq hX) i))

/-- The inclusion is injective on simplices. -/
instance mono_inclusion : Mono (inclusion.{u} s) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun _ => (mono_iff_injective _).2
    (CoherentNerve.comp_injective familyIncl_obj_injective fun _ _ _ _ _ => id)

variable (s) in
/-- The full simplicial subset of the ∞-category of surfaces on the families of surfaces glued from
discs. -/
def gluedPart : (Mfld2Op.{u} s).1.Subcomplex :=
  fullSubcomplex (Mfld2Op s).1 {S | ∀ i, IsGluedManifold 2 ((OperadicNerve.family S).2 i)}

variable (s) in
/-- The inclusion has the families of surfaces glued from discs as its image. -/
theorem range_inclusion : SSet.Subcomplex.range (inclusion.{u} s) = gluedPart s := by
  refine le_antisymm (range_le_fullSubcomplex _ fun S i => ((OperadicNerve.family S).2 i).2) ?_
  intro d τ hτ
  exact CoherentNerve.exists_comp_eq (G := enrichedIncl s) (fun _ _ _ _ _ => id) τ
    (fun a => ⟨(τ.obj ⟨a⟩).1, fun i => ⟨(τ.obj ⟨a⟩).2 i,
      hτ (SimplexCategory.const ⦋0⦌ d.unop a.down) i⟩⟩) (fun _ => rfl) fun _ _ _ _ => ⟨_, rfl⟩

variable (s) in
/-- The ∞-category of the surfaces glued from discs is the full part of that of all surfaces. -/
def toPart : GluedOp.{u} s ⟶ (gluedPart.{u} s : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (inclusion s) (range_inclusion s).le

instance isIso_toPart : IsIso (toPart.{u} s) := by
  have : Mono (toPart.{u} s) :=
    mono_of_mono_fac (SSet.Subcomplex.lift_ι (inclusion s) (range_inclusion s).le)
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  refine (isIso_iff_bijective _).2 ⟨(mono_iff_injective _).1 inferInstance, fun τ => ?_⟩
  obtain ⟨x, hx⟩ := (range_inclusion s).ge d τ.2
  exact ⟨x, Subtype.ext hx⟩

variable (s) in
/-- Forgetting the smooth and the tangential structure, on all surfaces glued from discs. -/
def forgetMap : GluedOp.{u} s ⟶ (GluedMfldOp.{u} 2).1 :=
  operadicNerveMap GluedSurface.keepsDisjoint_forget GluedSurface.continuous_forget_map

variable (s) in
/-- The forgetful map lies over the nerve of pointed finite sets. -/
theorem forgetMap_comp_proj : forgetMap.{u} s ≫ (GluedMfldOp 2).2 = inclusion s ≫ (Mfld2Op s).2 :=
  (operadicNerveMap_comp_proj _ _).trans (inclusion_comp_proj s).symm

/-- **The topological surfaces under framed or oriented surfaces.**  There is exactly one map `φ`
from the ∞-category of the framed or oriented surfaces glued from discs to that of the topological
ones that forgets the smooth and the tangential structure.  It lies over the nerve of pointed finite
sets, and a family of surfaces goes to the family of their spaces. -/
theorem existsUnique_forget (s : Bool) :
    ∃! φ : (gluedPart.{u} s : SSet.{u + 1}) ⟶ (GluedMfldOp.{u} 2).1,
      φ ≫ (GluedMfldOp 2).2 = (gluedPart s).ι ≫ (Mfld2Op s).2 ∧
        (∀ v, OperadicNerve.family (φ.app _ v) = ⟨(OperadicNerve.family v.1).1, fun i =>
          ⟨TopCat.of ((OperadicNerve.family v.1).2 i),
            (vertex_mem_fullSubcomplex_iff _).1 v.2 i⟩⟩) ∧
        toPart s ≫ φ = forgetMap s := by
  have h : toPart.{u} s ≫ (gluedPart s).ι = inclusion s := SSet.Subcomplex.lift_ι _ _
  refine ⟨inv (toPart s) ≫ forgetMap s, ⟨?_, fun v => ?_, IsIso.hom_inv_id_assoc _ _⟩,
    fun φ hφ => (IsIso.eq_inv_comp _).2 hφ.2.2⟩
  · rw [Category.assoc, IsIso.inv_comp_eq, forgetMap_comp_proj, ← h, Category.assoc]
  · obtain ⟨x, rfl⟩ : ∃ x, (toPart s).app _ x = v :=
      ((isIso_iff_bijective ((toPart.{u} s).app _)).1 inferInstance).2 v
    have hx : (inv (toPart s) ≫ forgetMap s).app _ ((toPart s).app _ x) = (forgetMap s).app _ x :=
      ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id_assoc (toPart s) (forgetMap s)) _) x
    exact congrArg OperadicNerve.family hx

/-- The framed or oriented plane is homeomorphic to `ℝ²`. -/
theorem nonempty_plane_homeomorph (s : Bool) :
    Nonempty (Surface.plane.{u} s ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  ⟨(Surface.planeHomeo s).trans ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
    (Homeomorph.piFinTwo fun _ => ℝ)).symm⟩

/-- The framed or oriented plane is glued from discs. -/
theorem pt_plane_mem_gluedPart (s : Bool) :
    Mfld2Op.pt (Surface.plane.{u} s) ∈ (gluedPart s).obj (op ⦋0⦌) :=
  let ⟨e⟩ := nonempty_plane_homeomorph s
  (vertex_mem_fullSubcomplex_iff _).2 fun _ =>
    .disks 1 (e.trans (Homeomorph.uniqueProd (Fin 1) _).symm)

/-- A disjoint union of finitely many planes is, as a space, a disjoint union of copies of `ℝ²`. -/
theorem exists_homeomorph_of_isDiskUnion {M : Surface.{u} s} (h : M.IsDiskUnion false) :
    ∃ k : ℕ, Nonempty (M ≃ₜ Fin k × EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨k, σ, j, hσ, -, hj, hc⟩ := h
  obtain rfl : σ = fun _ => ∅ := funext fun a => Finset.mem_singleton.1 (hσ a)
  obtain ⟨e⟩ := nonempty_homeomorph_fin_prod (fun a => .of_continuous_injective_isOpenMap
    (Surface.Hom.toContinuousMap (j a)).continuous (Surface.Hom.isEmbedding (j a)).1
      (Surface.Hom.isEmbedding (j a)).2.isOpenMap) hj hc
  obtain ⟨f⟩ := nonempty_plane_homeomorph.{u} s
  exact ⟨k, ⟨e.trans ((Homeomorph.refl _).prodCongr f)⟩⟩

end SharedLemmasB.GluedSurfaces

end
