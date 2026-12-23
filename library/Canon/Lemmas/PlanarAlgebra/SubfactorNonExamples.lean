/-
Presentations that have all but one of the properties of a subfactor planar algebra.
-/
import Canon.PlanarAlgebra.Star
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.PlanarAlgebra.SubfactorModels
import Mathlib.Algebra.Star.Pi

/-!
# Presentations one property short of a subfactor planar algebra

The zero presentation, which is not planar; the tensors on two colours with twisted adjoints,
whose presenting maps do not respect the adjoints; the tensors over complex dual numbers, which
are degenerate.  Each is spherical and has the other properties of a subfactor planar algebra.
-/

namespace PlanarAlgebraB.StarModels

open WordCalc

/-- The presentation of the zero algebras. -/
noncomputable def zeroModel :
    Presentation ℂ (fun _ => ℂ) (fun _ => (Fin 0 → ℂ)) (fun _ => AlgHom.id ℂ (Fin 0 → ℂ)) where
  toFun _ := AlgHom.pi fun i : Fin 0 => i.elim0
  surjective _ x := ⟨0, Subsingleton.elim _ x⟩
  incl_injective _ _ _ _ := Subsingleton.elim _ _
  map_addStrand _ _ := Subsingleton.elim _ _
  annular _ _ _ _ _ := Subsingleton.elim _ _

/-- The partition function of the zero presentation takes its default value zero. -/
theorem zeroModel_partitionFunction (s : Bool)
    (x : MonoidAlgebra ℂ (TangleB (fun _ => ℂ) s 0 0)) :
    zeroModel.partitionFunction s x = 0 := by
  have h : ∀ (f : ℂ → (Fin 0 → ℂ)) (u : (Fin 0 → ℂ)), ¬ ∃! c : ℂ, f c = u := fun f u ⟨c, _, hu⟩ =>
    one_ne_zero ((hu 1 (Subsingleton.elim _ _)).trans (hu 0 (Subsingleton.elim _ _)).symm)
  cases s <;> exact dif_neg (h _ _)

/-- The zero presentation is spherical, finite-dimensional, non-degenerate and positive, and its
maps respect the adjoints; it is not planar. -/
theorem zeroModel_spec : zeroModel.IsSpherical ∧ (∀ _ : ℕ, Module.Finite ℂ (Fin 0 → ℂ)) ∧
    zeroModel.IsNondegenerate ∧
    (∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB (fun _ => ℂ) false k k)),
      zeroModel.toFun k (TangleB.starCombination y) = star (zeroModel.toFun k y)) ∧
    (∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB (fun _ => ℂ) false k k)), ∃ r : ℝ, 0 ≤ r ∧
      zeroModel.partitionFunction (shade false k)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
          (r : ℂ)) ∧
    ¬ zeroModel.IsPlanar :=
  ⟨fun _ _ => (zeroModel_partitionFunction _ _).trans (zeroModel_partitionFunction _ _).symm,
    fun _ => inferInstance, fun _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => ⟨0, le_rfl, (zeroModel_partitionFunction _ _).trans Complex.ofReal_zero.symm⟩,
    fun h => one_ne_zero (h.1.symm.trans Module.finrank_zero_of_subsingleton)⟩

/-- The reflected list of slices, in the form used by the tensor contraction. -/
theorem starWord_eq_adjWord_star {L : ℕ → Type} [∀ k, Star (L k)] (w : List (Slice L)) :
    starWord w = adjWord (fun _ => star) w := by
  refine congrArg List.reverse (List.map_congr_left fun g _ => ?_)
  rcases g with ⟨i, c | x⟩ <;> rfl

/-- Reflected combinations have the conjugate transposed values in the twisted model. -/
theorem swapped_toFun_starCombination (k : ℕ)
    (y : MonoidAlgebra ℂ (TangleB SwapLabel false k k)) :
    Tensor.toFun (fun _ (x : SwapLabel _) => x) k (TangleB.starCombination y) =
      (Tensor.toFun (fun _ (x : SwapLabel _) => x) k y).conjTranspose := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [TangleB.starCombination_zero, map_zero, Matrix.conjTranspose_zero]
  | add f g hf hg =>
    rw [TangleB.starCombination_add, map_add, map_add, hf, hg, Matrix.conjTranspose_add]
  | single T c =>
    rw [TangleB.starCombination_single, Tensor.toFun_single, Tensor.toFun_single,
      Matrix.conjTranspose_smul]
    obtain ⟨w, hw⟩ := T
    show _ • toMat k k (wordOp (fun _ (x : SwapLabel _) => x) (starWord w)) = _
    rw [starWord_eq_adjWord_star]
    exact congrArg _ (toMat_wordOp_adjWord (fun _ (x : SwapLabel _) => x) (fun _ => star)
      (fun _ _ => rfl) (Tensor.wf_of_valid hw))

/-- The twisted model is spherical, planar, finite-dimensional, non-degenerate and positive; its
maps do not respect the adjoints. -/
theorem swapped_spec : swapped.IsSpherical ∧ swapped.IsPlanar ∧
    (∀ k, Module.Finite ℂ (SwapLevel k)) ∧ swapped.IsNondegenerate ∧
    (∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB SwapLabel false k k)), ∃ r : ℝ, 0 ≤ r ∧
      swapped.partitionFunction (shade false k)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
          (r : ℂ)) ∧
    ¬ ∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB SwapLabel false k k)),
      swapped.toFun k (TangleB.starCombination y) = star (swapped.toFun k y) := by
  refine ⟨swapped_isSpherical, swapped_isPlanar, swapped_finite, swapped_isNondegenerate,
    fun k y => swapped_positive k y _ (swapped_toFun_starCombination k y), fun h => ?_⟩
  refine swapped_box_ne ?_
  have e := h 1 (MonoidAlgebra.single
    (TangleB.box (Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1)) 1)
  rw [TangleB.starCombination_single, map_one] at e
  have hb : (TangleB.box (L := SwapLabel)
        (Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1)).star =
      TangleB.box (L := SwapLabel)
        (Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1) := by
    have hs : star (Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1) =
        Matrix.single (fun _ => true) (fun _ => true) 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, _root_.star_one]
    refine Eq.trans ?_ (congrArg (TangleB.box (L := SwapLabel) (k := 1)) hs)
    rfl
  rw [hb] at e
  simpa [MonoidAlgebra.of_apply] using e

/-- The presenting maps of the model over complex dual numbers respect the adjoints. -/
theorem dualC_toFun_starCombination (k : ℕ)
    (y : MonoidAlgebra ℂ (TangleB DualLabel false k k)) :
    dualC.toFun k (TangleB.starCombination y) = star (dualC.toFun k y) :=
  dualC.toFun_starCombination_of_star k (fun T => by
    obtain ⟨w, hw⟩ := T
    refine Eq.trans ?_ (dualC_toFun_adjWord w hw (hw.adjWord fun _ x => x))
    exact congrArg (fun S => dualC.toFun k (MonoidAlgebra.of ℂ _ S))
      (congrArg (Quot.mk _) (Subtype.ext (starWord_eq_adjWord_star w)))) y

/-- The model over complex dual numbers is spherical, planar, finite-dimensional and positive and
its maps respect the adjoints; it is degenerate. -/
theorem dualC_spec : dualC.IsSpherical ∧ dualC.IsPlanar ∧
    (∀ k, Module.Finite ℂ (DualLevelC k)) ∧
    (∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB DualLabel false k k)),
      dualC.toFun k (TangleB.starCombination y) = star (dualC.toFun k y)) ∧
    (∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB DualLabel false k k)), ∃ r : ℝ, 0 ≤ r ∧
      dualC.partitionFunction (shade false k)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
          (r : ℂ)) ∧
    ¬ dualC.IsNondegenerate :=
  ⟨dualC_isSpherical, dualC_isPlanar, dualC_finite, dualC_toFun_starCombination,
    fun k y => dualC_positive k y _ (dualC_toFun_starCombination k y), dualC_not_isNondegenerate⟩

end PlanarAlgebraB.StarModels
