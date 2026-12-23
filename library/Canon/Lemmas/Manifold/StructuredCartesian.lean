import Canon.Geometry.Manifold.StructuredManifold.EnrichedFamilySite

/-!
# Structured cartesian spaces

A structured cartesian space is an object whose reduction is isomorphic, in the category of
manifolds, to a cartesian space, an open subset of some `ℝⁿ` diffeomorphic to `ℝⁿ`.

See more: Grady–Pavlov, *Extended field theories are local and have classifying spaces*, 2.2.

## Main results

* `SmallSmoothManifoldCat.isCartesian_iff_nonempty_iso`
-/

open CategoryTheory
open scoped Manifold ContDiff

namespace SmallSmoothManifoldCat

/-- A diffeomorphism is an isomorphism of manifolds. -/
theorem nonempty_iso_of_diffeomorph {M N : SmallSmoothManifoldCat}
    (e : Diffeomorph (𝓡 M.dim) (𝓡 N.dim) M N ∞) : Nonempty (M ≅ N) :=
  ⟨{ hom := ⟨e, e.contMDiff⟩
     inv := ⟨e.symm, e.symm.contMDiff⟩
     hom_inv_id := ContMDiffMap.ext e.symm_apply_apply
     inv_hom_id := ContMDiffMap.ext e.apply_symm_apply }⟩

/-- **Structured cartesian spaces** are the objects whose reduction is isomorphic to a cartesian
space. -/
theorem isCartesian_iff_nonempty_iso {C : Type*} [Category C] (ℜ : C ⥤ SmallSmoothManifoldCat)
    (X : C) : IsCartesian ℜ X ↔
      ∃ A : CartesianSpace, Nonempty (ℜ.obj X ≅ CartesianSpace.toManifolds.obj A) := by
  refine ⟨fun ⟨n, ⟨e⟩⟩ => ?_, fun ⟨A, ⟨i⟩⟩ => ?_⟩
  · let d : Diffeomorph (𝓡 n) (𝓡 n) (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace ℝ (Fin n)) ∞ :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        contMDiff_toFun := contMDiff_subtype_val
        contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (⊤ : TopologicalSpace.Opens
          (EuclideanSpace ℝ (Fin n))) _).1 contMDiff_id }
    exact ⟨⟨n, ⊤, ⟨d⟩⟩, nonempty_iso_of_diffeomorph
      (e.trans (d.symm.trans (CartesianSpace.toManifoldDiffeo ⟨n, ⊤, ⟨d⟩⟩).symm))⟩
  · obtain ⟨e⟩ := A.diffeomorphic
    let f : Diffeomorph (𝓡 (ℜ.obj X).dim) (𝓡 A.dim) (ℜ.obj X) A.toManifold ∞ :=
      { toFun := i.hom
        invFun := i.inv
        left_inv := fun x => DFunLike.congr_fun i.hom_inv_id x
        right_inv := fun x => DFunLike.congr_fun i.inv_hom_id x
        contMDiff_toFun := i.hom.contMDiff
        contMDiff_invFun := i.inv.contMDiff }
    exact ⟨A.dim, ⟨f.trans (A.toManifoldDiffeo.trans e)⟩⟩

end SmallSmoothManifoldCat
