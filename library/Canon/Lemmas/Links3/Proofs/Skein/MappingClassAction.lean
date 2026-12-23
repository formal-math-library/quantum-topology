import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Lemmas.Links.Proofs.Skein.BoundaryAlgebra
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SkeinAction
import Canon.Published2.SkeinAlgebraMap

/-!
# The action of mapping classes on the skein algebra

The skein algebra `Canon.SkeinAlgebra` of links of curves with vector fields in `F × (0, 1)` is
isomorphic to the official one of links of annuli in `F × ℝ`.  The isomorphism carries the action
`Canon.QuantumRep.skeinAction` of the mapping class group of the surface `F` to the official action.
If `F` has a boundary, then the official group consists of the diffeomorphisms that fix it, and the
others act by the isomorphisms that they induce.

## Main results

* `Published3.Links.SkeinAction.skeinAlgebraEquiv_inducedMap`: the maps induced by embeddings.
* `Published3.Links.SkeinAction.skeinAlgebraEquiv_skeinAction`: the action of a diffeomorphism.
* `Published3.Links.SkeinAction.skeinAlgebraEquiv_skeinAction_modEquivOther`: the action of the
  mapping class group of a closed surface.
* `Published3.Links.SkeinAction.skeinAlgebraEquiv_skeinAction_boundary`,
  `Published3.Links.SkeinAction.skeinAlgebraEquiv_skeinAction_mappingClassAction`: the same for
  surfaces with boundary.
-/

open Skein Skein.OtherBridge
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.SkeinAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] [BoundarylessManifold I F]
  (o : Manifold.Orientation I F) (hE : Module.finrank ℝ E = 2) (R : Type*) [CommRing R] (A : Rˣ)

section InducedMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
  [SecondCountableTopology F'] [BoundarylessManifold I' F']
  (o' : Manifold.Orientation I' F') (hE' : Module.finrank ℝ E' = 2)

/-- **Maps of skein algebras.**  For an orientation-preserving embedding `f` of surfaces without
boundary, the isomorphisms of the skein algebras carry the map `Canon.SkeinAlgebra.inducedMap`
to the official map induced by `f × id`. -/
theorem skeinAlgebraEquiv_inducedMap {f : F → F'} (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (ho : Canon.IsOrientationPreserving o.toOther o'.toOther f)
    (x : Canon.SkeinAlgebra o.toOther R A) :
    skeinAlgebraEquiv R A o' hE' (Canon.SkeinAlgebra.inducedMap R A hf hinj ho x) =
      SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id)
        (skeinAlgebraEquiv R A o hE x) := by
  have ho' : o.Preserves o' f := (o.preserves_toOther_iff o' f).1 ho
  induction x using Canon.SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r K =>
    obtain ⟨U, hU⟩ := Quotient.mk_surjective (thickeningClass K)
    have hg : ContMDiff (I.prod 𝓘(ℝ)) (I'.prod 𝓘(ℝ)) ∞ (Prod.map f (id : ℝ → ℝ)) :=
      hf.prodMap contMDiff_id
    have hgi : Function.Injective (Prod.map f (id : ℝ → ℝ)) := hinj.prodMap Function.injective_id
    have hgo := preserves_prodMap_id_of_contMDiff hf ho'
    have key : thickeningClass (K.map (Canon.Skein.contMDiff_thicken hf)
        (hinj.prodMap Function.injective_id)
        (Canon.Skein.isOrientationPreserving_thicken hf ho).injective_mfderiv) =
          Quotient.mk _ (U.map (Prod.map f id)) := by
      refine Eq.trans (linkClass_eq_of_isIsotopic (Canon.FramedLink.isIsotopic_of_support_eq ?_))
        (linkClass_map hg hgi hgo
          (((thickenedOrientation o).preserves_toOther_iff _ _).2 hgo).injective_mfderiv
            (fun _ _ => BoundarylessManifold.isInteriorPoint) hU.symm)
      simp only [Canon.FramedLink.support_map, Set.image_image]
      refine Set.image_congr fun v _ => ?_
      rw [← tangentMap_comp_at v (contMDiff_fromThickening.mdifferentiableAt (by simp))
          ((Canon.Skein.contMDiff_thicken hf).mdifferentiableAt (by simp)),
        ← tangentMap_comp_at v (hg.mdifferentiableAt (by simp))
          (contMDiff_fromThickening.mdifferentiableAt (by simp))]
      rfl
    rw [map_smul, map_smul, map_smul, map_smul, Canon.SkeinAlgebra.inducedMap_mk,
      skeinAlgebraEquiv_mk R A o hE K U hU.symm, skeinAlgebraEquiv_mk R A o' hE' _ _ key]
    exact congrArg (r • ·) (SkeinModule.map_mk hg hgi hgo U).symm

end InducedMap

/-- **The action of a diffeomorphism.**  On a surface without boundary, the isomorphism of the skein
algebras carries the action of the class of a diffeomorphism `f` to the official one. -/
theorem skeinAlgebraEquiv_skeinAction (f : Surface.diffeoGroup o (∅ : Set F))
    (x : Canon.SkeinAlgebra o.toOther R A) :
    skeinAlgebraEquiv R A o hE (Canon.QuantumRep.skeinAction o.toOther R A
        (Canon.MappingClassGroup.mk o.toOther ∅ (Surface.diffeoGroupEquivOther o ∅ f)) x) =
      Published2.SkeinAlgebra.mappingClassAction o R A (QuotientGroup.mk f)
        (skeinAlgebraEquiv R A o hE x) :=
  skeinAlgebraEquiv_inducedMap o hE R A o hE (Surface.contMDiff_of_mem_diffeoGroup f.2)
    (f : F ≃ₜ F).injective ((o.preserves_toOther_iff o f).2 f.2.1.1.2.2) x

/-- **The action of the mapping class group.**  For a closed surface the isomorphisms of the mapping
class groups and of the skein algebras carry the action to the official one. -/
theorem skeinAlgebraEquiv_skeinAction_modEquivOther [CompactSpace F]
    (φ : Surface.Mod o (∅ : Set F)) (x : Canon.SkeinAlgebra o.toOther R A) :
    skeinAlgebraEquiv R A o hE
        (Canon.QuantumRep.skeinAction o.toOther R A (Surface.modEquivOther o φ) x) =
      Published2.SkeinAlgebra.mappingClassAction o R A φ (skeinAlgebraEquiv R A o hE x) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact skeinAlgebraEquiv_skeinAction o hE R A f x

section Boundary

open Published.Links.BoundarySkein

universe u

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F F' : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] [TopologicalSpace F'] [ChartedSpace H F'] [IsManifold I ∞ F']
  [T2Space F'] [SecondCountableTopology F']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I F'} (hE : Module.finrank ℝ E = 2)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **Maps of skein algebras of surfaces with boundary.**  For an orientation-preserving embedding
`f` of surfaces with or without boundary, the isomorphisms of the skein algebras carry the map
`Canon.SkeinAlgebra.inducedMap` to the official one. -/
theorem skeinAlgebraEquiv_inducedMap_boundary {f : F → F'} (hf : ContMDiff I I ∞ f)
    (hinj : Function.Injective f) (ho : o.Preserves o' f) (x : Canon.SkeinAlgebra o.toOther R A) :
    skeinAlgebraEquiv o' R A hE
        (Canon.SkeinAlgebra.inducedMap R A hf hinj ((o.preserves_toOther_iff o' f).2 ho) x) =
      Published2.SkeinAlgebra.map hf hinj ho R A (skeinAlgebraEquiv o R A hE x) := by
  have : BoundarylessManifold I (interiorSubset I F) := boundarylessManifold_interiorSubset
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_thickens (thickenedOrientation o') R A
  have hE' : ∀ z, skeinAlgebraEquiv o' R A hE z = algebraLinearMap o' Φ z := fun z => by
    obtain ⟨w, rfl⟩ := surjective_interiorMap o' R A z
    rw [skeinAlgebraEquiv_interiorMap, algebraLinearMap_interiorMap hE hΦ]
  obtain ⟨y, rfl⟩ := surjective_interiorMap o R A x
  have hs := contMDiff_subtype_val (I := I) (n := ∞) (U := interiorSubset I F)
  have hso := o.restrictOpens_preserves (interiorSubset I F)
  have hg : (o.restrictOpens (interiorSubset I F)).Preserves o' (f ∘ Subtype.val) :=
    ho.comp hso (hf.mdifferentiable (by simp)) (hs.mdifferentiable (by simp))
  have hcomp : ∀ y, Canon.SkeinAlgebra.inducedMap R A hf hinj ((o.preserves_toOther_iff o' f).2 ho)
      (interiorMap o R A y) = Canon.SkeinAlgebra.inducedMap R A (hf.comp hs)
        (hinj.comp Subtype.val_injective)
        ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hg) y := fun y => by
    refine (Canon.SkeinAlgebra.map_map_eq hf hinj _ hs Subtype.val_injective _ (hf.comp hs)
      (hinj.comp Subtype.val_injective) ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hg)
      contMDiff_id Function.injective_id (Canon.isOrientationPreserving_id _) rfl y).trans ?_
    rw [Canon.SkeinAlgebra.map_id_apply]
  rw [hE', hcomp, skeinAlgebraEquiv_interiorMap]
  induction y using Canon.SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r K =>
    obtain ⟨V, hV⟩ := Quotient.mk_surjective (thickeningClass K)
    rw [map_smul, map_smul, map_smul, map_smul, map_smul,
      algebraLinearMap_inducedMap _ _ hg hΦ hV.symm, skeinAlgebraEquiv_mk R A _ hE K V hV.symm]
    exact congrArg (r • ·) (LinearMap.congr_fun (SkeinModule.map_prodMap_id_comp hf hinj ho hs
      Subtype.val_injective hso) _)

/-- **The action of diffeomorphisms of a surface with boundary.**  The isomorphism of the skein
algebras carries the action of the class of a diffeomorphism `φ`, which may move the boundary, to
the official isomorphism that `φ` induces. -/
theorem skeinAlgebraEquiv_skeinAction_boundary
    (φ : Canon.markedDiffeomorphismGroup o.toOther (∅ : Set F))
    (x : Canon.SkeinAlgebra o.toOther R A) :
    skeinAlgebraEquiv o R A hE
        (Canon.QuantumRep.skeinAction o.toOther R A (Canon.MappingClassGroup.mk o.toOther ∅ φ) x) =
      Published2.SkeinAlgebra.mapEquiv ⟨(φ : F ≃ₜ F).toEquiv, φ.2.1.1, φ.2.1.2⟩
        ((o.preserves_toOther_iff o φ).1 φ.2.2.1) R A (skeinAlgebraEquiv o R A hE x) :=
  skeinAlgebraEquiv_inducedMap_boundary hE R A φ.2.1.1 (φ : F ≃ₜ F).injective
    ((o.preserves_toOther_iff o φ).1 φ.2.2.1) x

/-- **The action of the mapping class group of a surface with boundary.**  A diffeomorphism that
fixes the points of the boundary acts by its official mapping class. -/
theorem skeinAlgebraEquiv_skeinAction_mappingClassAction (f : Surface.diffeoGroup o (∅ : Set F))
    (x : Canon.SkeinAlgebra o.toOther R A) :
    skeinAlgebraEquiv o R A hE
        (Canon.QuantumRep.skeinAction o.toOther R A (Canon.MappingClassGroup.mk o.toOther ∅
          ⟨f, ⟨f.2.1.1.1, f.2.1.1.2.1⟩, (o.preserves_toOther_iff o f).2 f.2.1.1.2.2, f.2.2⟩) x) =
      Published2.SkeinAlgebra.mappingClassAction o R A (QuotientGroup.mk f)
        (skeinAlgebraEquiv o R A hE x) :=
  skeinAlgebraEquiv_skeinAction_boundary hE R A _ x

end Boundary

end Published3.Links.SkeinAction
