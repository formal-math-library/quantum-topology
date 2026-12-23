/-
The lattice of second classes of a closed four-manifold and the isometries of diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyForms
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SimplyConnectedFour.Isometry.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The lattice of a closed four-manifold

The second homology of a closed four-manifold, regarded only as an abelian group, with its
intersection form, and the isometries induced by positive diffeomorphisms.

## Main definitions

* `IntegralForm.Classes`: the second classes as an abelian group.
* `IntegralForm.classesForm`: a form on second homology as one on the classes.
* `IntegralForm.diffeoIsometries`: the group of the maps induced by positive diffeomorphisms.

## Main results

* `IntegralForm.classesForm_bijective`: the form is unimodular.
* `IntegralForm.finite_classes`, `IntegralForm.free_classes`: the classes form a lattice.
* `IntegralForm.diffeoIsometries_le`: these maps are isometries.
-/

open Set Function Manifold HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace IntegralForm

/-- The second classes of a closed four-manifold, as an abelian group. -/
def Classes (N : ClosedFour) : Type := H₂ N.carrier

instance (N : ClosedFour) : AddCommGroup (Classes N) :=
  inferInstanceAs (AddCommGroup (H₂ N.carrier))

/-- Second homology read in the classes. -/
def classesEquiv (N : ClosedFour) : H₂ N.carrier ≃+ Classes N :=
  AddEquiv.refl _

/-- A form on second homology as a form on the classes. -/
def classesForm {N : ClosedFour} (Q : LinearMap.BilinForm ℤ (H₂ N.carrier)) :
    LinearMap.BilinForm ℤ (Classes N) :=
  (AddMonoidHom.mk' (fun x => ((Q ((classesEquiv N).symm x)).toAddMonoidHom.comp
    (classesEquiv N).symm.toAddMonoidHom).toIntLinearMap)
      fun x y => by ext z; simp).toIntLinearMap

variable {N : ClosedFour} {Q : LinearMap.BilinForm ℤ (H₂ N.carrier)}

/-- The value of the form on classes. -/
@[simp] theorem classesForm_apply (x y : H₂ N.carrier) :
    classesForm Q (classesEquiv N x) (classesEquiv N y) = Q x y := by
  simp [classesForm]

/-- The form on classes is symmetric. -/
theorem classesForm_isSymm (hQ : IsHomologyIntersectionForm N.orientation Q) :
    (classesForm Q).IsSymm := ⟨fun x y => by
  obtain ⟨a, rfl⟩ := (classesEquiv N).surjective x
  obtain ⟨b, rfl⟩ := (classesEquiv N).surjective y
  simpa using form_symm hQ a b⟩

/-- **The form on classes is unimodular.** -/
theorem classesForm_bijective [SimplyConnectedSpace N.carrier]
    (hQ : IsHomologyIntersectionForm N.orientation Q) : Bijective fun x => classesForm Q x := by
  obtain ⟨hinj, hsurj⟩ := form_bijective (Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
    ULift.moduleEquiv) hQ
  refine ⟨fun x y h => ?_, fun φ => ?_⟩
  · obtain ⟨a, rfl⟩ := (classesEquiv N).surjective x
    obtain ⟨b, rfl⟩ := (classesEquiv N).surjective y
    refine congrArg _ (hinj (LinearMap.ext fun c => ?_))
    simpa using LinearMap.congr_fun h (classesEquiv N c)
  · obtain ⟨a, ha⟩ := hsurj
      { toFun := fun c => φ (classesEquiv N c)
        map_add' := fun a b => by simp
        map_smul' := fun n y =>
          (congrArg (fun z => φ (classesEquiv N z)) (Int.cast_smul_eq_zsmul ℤ n y)).trans
            ((congrArg φ (map_zsmul (classesEquiv N) n y)).trans (map_smul φ n _)) }
    refine ⟨classesEquiv N a, LinearMap.ext fun y => ?_⟩
    obtain ⟨b, rfl⟩ := (classesEquiv N).surjective y
    simpa using LinearMap.congr_fun ha b

/-- The classes of a closed four-manifold are finitely generated. -/
theorem finite_classes (N : ClosedFour) : Module.Finite ℤ (Classes N) := by
  have h : Module.Finite ℤ (H₂ N.carrier) := by
    first
    | infer_instance
    | exact (AlgebraicTopology.exists_isHomologyFinite_of_compactSpace
        (𝓡∂ 4) N.carrier).choose_spec.1 2
  obtain ⟨s, hs⟩ := h.fg_top
  classical
  refine ⟨⟨s.image (classesEquiv N), eq_top_iff.2 fun x x_mem => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (classesEquiv N).surjective x
  have ha : a ∈ Submodule.span ℤ (↑s : Set (H₂ N.carrier)) := hs ▸ Submodule.mem_top
  clear x_mem
  induction ha using Submodule.span_induction with
  | mem b hb => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb))
  | zero => simp
  | add b c _ _ hb hc => rw [map_add]; exact Submodule.add_mem _ hb hc
  | smul k b _ hb =>
    exact ((congrArg (classesEquiv N) (Int.cast_smul_eq_zsmul ℤ k b)).trans
      (map_zsmul (classesEquiv N) k b)) ▸ Submodule.smul_mem _ k hb

/-- The classes of a simply connected closed four-manifold are a free abelian group. -/
theorem free_classes [SimplyConnectedSpace N.carrier]
    (hQ : IsHomologyIntersectionForm N.orientation Q) : Module.Free ℤ (Classes N) := by
  have := finite_classes N
  have : Module.IsTorsionFree ℤ (Classes N) :=
    ⟨fun r hr x y hxy => (classesForm_bijective hQ).1 (LinearMap.ext fun z => by
      have h := congrArg (fun v => classesForm Q v z) hxy
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hr.ne_zero h)⟩
  exact Module.free_of_finite_type_torsion_free'

/-- The maps of classes induced by positive diffeomorphisms. -/
def diffeoIsometries (N : ClosedFour) : Subgroup (Classes N ≃ₗ[ℤ] Classes N) where
  carrier := {g | ∃ φ : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier,
    N.orientation.Preserves N.orientation φ ∧ ∀ y,
      classesEquiv N (push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) y) =
        g (classesEquiv N y)}
  one_mem' := ⟨Diffeomorph.refl (𝓡∂ 4) N.carrier ∞, fun x => N.orientation.preservesAt_id x,
    fun y => congrArg _ ((LinearMap.congr_fun
      (congrArg push₂ (ContinuousMap.ext fun _ => rfl)) y).trans (push₂_id y))⟩
  mul_mem' := by
    rintro g h ⟨φ, hφ, hφg⟩ ⟨χ, hχ, hχh⟩
    refine ⟨χ.trans φ, fun x => (hχ.diffeomorph_trans hφ) x, fun y => ?_⟩
    rw [show (⟨χ.trans φ, (χ.trans φ).continuous⟩ : C(N.carrier, N.carrier)) =
      (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)).comp ⟨χ, χ.continuous⟩ from rfl,
      ← push₂_comp, hφg, hχh]
    rfl
  inv_mem' := by
    rintro g ⟨φ, hφ, hφg⟩
    refine ⟨φ.symm, hφ.diffeomorph_symm, fun y => g.injective ?_⟩
    rw [← hφg, push₂_comp]
    refine (congrArg _ ((LinearMap.congr_fun
      (congrArg push₂ (ContinuousMap.ext fun p => φ.apply_symm_apply p)) y).trans
        (push₂_id y))).trans ?_
    exact (g.apply_symm_apply _).symm

/-- Maps induced by positive diffeomorphisms are isometries. -/
theorem diffeoIsometries_le (hQ : IsHomologyIntersectionForm N.orientation Q) :
    diffeoIsometries N ≤ isometries (classesForm Q) := by
  rintro g ⟨φ, hφ, hφg⟩ x y
  obtain ⟨a, rfl⟩ := (classesEquiv N).surjective x
  obtain ⟨b, rfl⟩ := (classesEquiv N).surjective y
  rw [← hφg, ← hφg, classesForm_apply, classesForm_apply]
  exact hQ.apply_map_diffeomorph hQ φ hφ a b

/-- A positive diffeomorphism gives an element of the group. -/
theorem exists_mem_diffeoIsometries (φ : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier)
    (hφ : N.orientation.Preserves N.orientation φ) :
    ∃ k ∈ diffeoIsometries N, ∀ x, k (classesEquiv N x) =
      classesEquiv N (push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) x) := by
  let A : C(N.carrier, N.carrier) → Classes N →ₗ[ℤ] Classes N := fun α =>
    (((classesEquiv N).toAddMonoidHom.comp (push₂ α).toAddMonoidHom).comp
      (classesEquiv N).symm.toAddMonoidHom).toIntLinearMap
  have hA : ∀ α β : C(N.carrier, N.carrier), α.comp β = ContinuousMap.id _ →
      (A α).comp (A β) = LinearMap.id := fun α β h => LinearMap.ext fun y => by
    simp [A, push₂_comp, h, push₂_id]
  refine ⟨LinearEquiv.ofLinearMap (A ⟨φ, φ.continuous⟩) (A ⟨φ.symm, φ.symm.continuous⟩)
    (hA _ _ (ContinuousMap.ext fun p => φ.apply_symm_apply p))
    (hA _ _ (ContinuousMap.ext fun p => φ.symm_apply_apply p)), ⟨φ, hφ, fun y => ?_⟩, fun x => ?_⟩
  · simp [A]
  · simp [A]

end IntegralForm
