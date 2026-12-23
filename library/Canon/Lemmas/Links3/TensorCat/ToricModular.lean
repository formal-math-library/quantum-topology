/-
The toric code as a relative modular category with given modified dimensions.
-/
import Canon.Lemmas.Links3.TensorCat.PointedCircles
import Canon.RelativeModular.SurgeryInvariant

/-!
# The toric code is relative modular

The toric code is the pointed category of the bicharacter `(-1)^(x₁ y₂)` on `ℤ/2 × ℤ/2`.  It has
four simple objects.  With trivial groups `G` and `Z` it is relative modular for the trace that
multiplies scalars by a number `c ≠ 0`, so that all four objects have the modified dimension `c`.

## Main results

* `Published3.ToricModular.isRelativeModular`: the toric code is relative modular.
* `Published3.ToricModular.modularity`: circles coloured by all objects around two objects.
-/

namespace Published3.ToricModular

open CategoryTheory MonoidalCategory RelativeModular TensorCat TensorCat.Pointed PointedCircles

/-- The classes of objects of the toric code for the trivial group of degrees: all objects. -/
def allDegrees (g : Unit) : ObjectProperty (Pointed (toricBicharacter ℚ)) := fun x =>
  (0 : ZMod 2 × ZMod 2 →+ Unit) x.deg = g

/-- The trace on the projective objects that multiplies scalars by `c`. -/
def scaledTrace (c : ℚ) (P : (isProjective (Pointed (toricBicharacter ℚ))).FullSubcategory) :
    (P.obj ⟶ P.obj) →ₗ[ℚ] ℚ :=
  ModifiedTrace.Example.scalarForm c P.obj

/-- All objects have the modified dimension `c`. -/
theorem modifiedDim_scaledTrace (c : ℚ) (x : Pointed (toricBicharacter ℚ)) :
    modifiedDim (isProjective _) (scaledTrace c) x = c := by
  have h : isProjective (Pointed (toricBicharacter ℚ)) x := projective x
  rw [modifiedDim, dif_pos h]
  simp [scaledTrace]

/-- **The circles around two objects.**  Circles coloured by all four objects are `4 c ^ 2 / c`
times evaluation followed by coevaluation around `U ⊗ U^*`, and zero around `U ⊗ V^*` for different
objects `U` and `V`. -/
theorem modularity {c : ℚ} (hc : c ≠ 0) (U : Pointed (toricBicharacter ℚ)) :
    ∑ W ∈ allObjects (toricBicharacter ℚ), modifiedDim (isProjective _) (scaledTrace c) W •
        encircle (quadraticTwist (toricBicharacter ℚ)) W (U ⊗ Uᘁ) =
      (4 * c ^ 2 / modifiedDim (isProjective _) (scaledTrace c) U) •
        (ModifiedTrace.twistedEvaluation (quadraticTwist (toricBicharacter ℚ)) U ≫ η_ U Uᘁ) ∧
    ∀ V ∈ allObjects (toricBicharacter ℚ), U ≠ V →
      ∑ W ∈ allObjects (toricBicharacter ℚ), modifiedDim (isProjective _) (scaledTrace c) W •
        encircle (quadraticTwist (toricBicharacter ℚ)) W (U ⊗ Vᘁ) = 0 := by
  simp only [modifiedDim_scaledTrace]
  refine ⟨hom_ext ((scalar_sum_openHopfLink _ _ _).trans ?_), fun V _ hUV =>
    hom_ext ((scalar_sum_openHopfLink _ _ _).trans ?_)⟩
  · simp [Bicharacter.zero_left, Bicharacter.zero_right, scalar_smul, scalar_comp,
      scalar_twistedEvaluation_quadraticTwist, scalar_coevaluation]
    field_simp
  · have h1 : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 →
        ∑ a, (toricSign x a : ℤ) * (toricSign a x : ℤ) = 0 := by decide
    have h2 : U.deg - V.deg ≠ 0 := fun h =>
      hUV (congrArg (fun a => (⟨a⟩ : Pointed (toricBicharacter ℚ))) (sub_eq_zero.1 h))
    rw [scalar_zero, deg_tensorObj, deg_rightDual, ← sub_eq_add_neg]
    simp only [toricBicharacter, Bicharacter.ofSign_toFun]
    exact mul_eq_zero_of_right _ (by exact_mod_cast h1 _ h2)

/-- **The toric code is relative modular**, with the modified dimension `c ≠ 0` for all objects. -/
theorem isRelativeModular {c : ℚ} (hc : c ≠ 0) :
    IsRelativeModular (quadraticTwist (toricBicharacter ℚ)) allDegrees ∅
      (fun _ : Unit => 𝟙_ (Pointed (toricBicharacter ℚ))) (isProjective _) (scaledTrace c)
      (fun _ => allObjects (toricBicharacter ℚ)) := by
  refine ⟨isGrading_degree _ _, Example.isSmallSymmetric_empty, isSimple _, fun _ => rfl,
    ⟨Iso.refl _⟩, fun _ _ => ⟨λ_ _⟩, fun _ => quadraticTwist_hom_app_eq_id ?_,
    fun z hz => absurd (Subsingleton.elim z 0) hz, ?_, isRibbon_quadraticTwist _, ?_,
    ⟨⟨(), Set.notMem_empty _, ⟨0⟩, rfl, isSimple _⟩, fun g _ => ⟨(generic_semisimple_model _ _ g).1,
      (generic_semisimple_model _ _ g).2, fun V _ _ => projective V⟩⟩,
    fun g _ => ⟨fun U _ => ⟨rfl, isSimple U⟩, fun V _ _ => ?_⟩, 4 * c ^ 2, by positivity,
    fun g h _ _ U _ => ⟨(modifiedDim_scaledTrace c U).symm ▸ hc, modularity hc U⟩⟩
  · exact Bicharacter.zero_left _ _
  · refine ⟨fun _ _ => 1, fun _ _ _ => (one_mul 1).symm, fun _ _ _ => (one_mul 1).symm,
      fun g V _ z => (doubleBraiding_eq_smul _ _).trans ?_⟩
    rw [deg_tensorUnit, Bicharacter.zero_left, Bicharacter.zero_right, one_mul]
  · obtain ⟨h1, h2, -, -⟩ := isRightTrace_scalarTrace (b := toricBicharacter ℚ)
    refine ⟨h1, h2, fun V W f g => ?_, fun V W h f => ?_⟩
    · simp [scaledTrace, mul_comm]
    · simp only [scaledTrace, ModifiedTrace.Example.scalarForm_apply,
        scalar_rightPartialTrace_quadraticTwist]
  · refine ⟨V, ⟨mem_allObjects V, (), ⟨(ρ_ V).symm⟩⟩, ?_⟩
    rintro U ⟨-, _, ⟨e⟩⟩
    have h1 : V.deg = U.deg + 0 := deg_eq_of_iso e
    rw [add_zero] at h1
    exact congrArg (fun a => (⟨a⟩ : Pointed (toricBicharacter ℚ))) h1.symm

end Published3.ToricModular
