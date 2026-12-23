import Canon.LanglandsStatement.SatakeFunctor.DiscSections

/-!
# Sections of the bundle of a representation on a punctured disc

A torsor on the affine scheme of functions on a punctured disc and a representation of the group
give a module of sections over these functions.  For the adjoint representation they are the adjoint
sections.  Cartesian maps of torsors restrict sections and maps of representations act on them.

## Main definitions

* `MainEquivalence.BundleSections V D P`: the sections.
* `MainEquivalence.BundleSections.pullback`: their restriction.
* `MainEquivalence.BundleSections.map`: the map of a map of representations.
* `MainEquivalence.BundleSections.ofAdjoint`: adjoint sections as such sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The sections of the bundle of a representation on the functions on a punctured disc. -/
def BundleSections (V : FDComod.{u, u} k H) (D : PuncturedDiscData X)
    (P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))) : Type u :=
  ↥(equivariantSections (testScheme (functionsFunctor.obj D)).hom P.proj.left P.schemeAct
    P.schemeAct_proj V ⊤)

namespace BundleSections

variable {V W U : FDComod.{u, u} k H} {D D' D'' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D'))}
  {P'' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D''))}

instance : AddCommGroup (BundleSections V D P) := by
  delta BundleSections
  infer_instance

/-- The sections over the global functions of the affine scheme. -/
instance moduleGlobal :
    Module Γ((testScheme (functionsFunctor.obj D)).left, ⊤) (BundleSections V D P) := by
  delta BundleSections
  infer_instance

instance moduleFunctions : Module (functionsFunctor.obj D) (BundleSections V D P) :=
  Module.compHom _ (DiscSections.globalHom D)

instance moduleAlgebra : Module D.algebra (BundleSections V D P) :=
  Module.compHom _ D.baseHom

theorem smul_eq (r : D.algebra) (s : BundleSections V D P) : r • s = D.baseHom r • s :=
  rfl

instance instIsScalarTower : letI := DiscSections.baseAlgebra D
    IsScalarTower D.algebra (functionsFunctor.obj D) (BundleSections V D P) :=
  letI := DiscSections.baseAlgebra D
  ⟨fun r c s => (congrArg (· • s) (Algebra.smul_def r c)).trans (mul_smul _ c s)⟩

/-- The underlying function on the torsor of a section. -/
def val (s : BundleSections V D P) :
    totalSections (testScheme (functionsFunctor.obj D)).hom P.proj.left ⊤ ⊗[k] V :=
  Subtype.val s

@[ext]
theorem ext {s t : BundleSections V D P} (h : s.val = t.val) : s = t :=
  Subtype.ext h

theorem val_add (s t : BundleSections V D P) : (s + t).val = s.val + t.val :=
  rfl

theorem val_smul (c : functionsFunctor.obj D) (s : BundleSections V D P) :
    (c • s).val = (show totalSections (testScheme (functionsFunctor.obj D)).hom P.proj.left ⊤ from
      (P.proj.left.app ⊤).hom (DiscSections.globalHom D c)) • s.val :=
  rfl

/-- The restriction of sections along a cartesian map of torsors. -/
def pullback (f : D ⟶ D') (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P) :
    BundleSections V D P →ₛₗ[(functionsFunctor.map f).hom.toRingHom] BundleSections V D' P' where
  toFun s := equivariantPullback (testScheme (functionsFunctor.obj D)).hom
    (testScheme (functionsFunctor.obj D')).hom P.proj.left P'.proj.left
    P.schemeAct P.schemeAct_proj P'.schemeAct P'.schemeAct_proj
    (testHom (functionsFunctor.map f)).left (Over.w _) e.hom.left
    (congrArg CommaMorphism.left e.isPullback.w) (DiscSections.schemeAct_comp e) V ⊤ s
  map_add' := map_add _
  map_smul' c s := by
    refine Subtype.ext ((totalPullback_smul _ _ _ _ _ _ _ _ V ⊤ _ s.1).trans
      (congrArg (· • _) ((totalPullback_app _ _ _ _ _ _ _ _ ⊤ _).trans ?_)))
    refine congrArg (P'.proj.left.app ⊤).hom ?_
    exact (congrArg (fun φ => φ.hom c) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (functionsFunctor.map f).hom.toRingHom))).symm

/-- The restriction of sections, semilinear over the map of algebras. -/
def pullbackₛₗ (f : D ⟶ D') (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P) :
    BundleSections V D P →ₛₗ[f.map.hom.toRingHom] BundleSections V D' P' where
  toFun := pullback f e
  map_add' := map_add _
  map_smul' r s := by
    rw [smul_eq, map_smulₛₗ, smul_eq]
    exact congrArg (· • _) (PuncturedDiscData.functionsFunctor_baseHom f r)

/-- The underlying function of a restricted section. -/
theorem val_pullback {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P) (s : BundleSections V D P) :
    (pullback f e s).val = (DiscSections.totalMap e).toLinearMap.rTensor V s.val :=
  rfl

/-- The restriction of a restriction is the restriction along the composite. -/
theorem pullback_pullback {f : D ⟶ D'} {g : D' ⟶ D''} {h : D ⟶ D''}
    (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P)
    (e' : SchemeTorsor.MapOver (testHom (functionsFunctor.map g)) P'' P')
    (e'' : SchemeTorsor.MapOver (testHom (functionsFunctor.map h)) P'' P)
    (he : e'.hom ≫ e.hom = e''.hom) (s : BundleSections V D P) :
    pullback g e' (pullback f e s) = pullback h e'' s := by
  refine ext ?_
  rw [val_pullback, val_pullback, val_pullback, ← DiscSections.totalMap_comp e e' e'' he,
    AlgHom.comp_toLinearMap, LinearMap.rTensor_comp]
  rfl

/-- The restriction along the identity changes nothing. -/
theorem pullback_id {f : D ⟶ D}
    (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P P) (he : e.hom = 𝟙 P.tot)
    (s : BundleSections V D P) : pullback f e s = s := by
  refine ext ?_
  rw [val_pullback, DiscSections.totalMap_id e he, AlgHom.toLinearMap_id, LinearMap.rTensor_id]
  rfl

/-- The map of sections of a map of representations. -/
def map (φ : V ⟶ W) : BundleSections V D P →ₗ[functionsFunctor.obj D] BundleSections W D P where
  toFun := equivariantMap _ _ _ P.schemeAct_proj φ ⊤
  map_add' := map_add _
  map_smul' _ s := (equivariantMap _ _ _ P.schemeAct_proj φ ⊤).map_smul _ s

/-- The underlying function of the image of a section. -/
theorem val_map (φ : V ⟶ W) (s : BundleSections V D P) :
    (map φ s).val = (FDComod.Hom.toLinearMap φ).lTensor _ s.val :=
  rfl

theorem map_map (φ : V ⟶ W) (ψ : W ⟶ U) (s : BundleSections V D P) :
    map ψ (map φ s) = map (φ ≫ ψ) s :=
  ext (LinearMap.lTensor_comp_apply _ _ _ s.val).symm

theorem map_id (s : BundleSections V D P) : map (𝟙 V) s = s :=
  ext (LinearMap.lTensor_id_apply _ _ s.val)

theorem map_add_apply (φ ψ : V ⟶ W) (s : BundleSections V D P) :
    map (φ + ψ) s = map φ s + map ψ s :=
  ext (LinearMap.congr_fun (LinearMap.lTensor_add _ _ _) s.val)

/-- Restriction commutes with maps of representations. -/
theorem pullback_map (φ : V ⟶ W) {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P) (s : BundleSections V D P) :
    pullback f e (map φ s) = map φ (pullback f e s) := by
  refine ext ?_
  rw [val_pullback, val_map, val_map, val_pullback, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

variable [Algebra.FiniteType k H]

/-- Adjoint sections are the sections of the bundle of the adjoint representation. -/
def ofAdjoint : DiscSections D P ≃ₗ[functionsFunctor.obj D]
    BundleSections (HopfAlgebra.adjointComodule k H) D P where
  toFun s := s
  invFun s := s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullback_ofAdjoint {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P) (s : DiscSections D P) :
    pullback f e (ofAdjoint s) = ofAdjoint (DiscSections.pullback f e s) :=
  rfl

end BundleSections

end MainEquivalence
