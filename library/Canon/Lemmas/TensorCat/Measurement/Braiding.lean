/-
Braidings of vacuum pairs and monodromy on isotypic components.
-/
import Canon.Lemmas.TensorCat.Measurement.Local
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.Unitary.PositiveTwist

/-!
# Braiding a vacuum pair, and the monodromy of two simple objects

## Main results

* `TensorCat.Measurement.exists_phase_braiding`, `exists_phase_braiding_inv`: either crossing
  of a vacuum pair is a phase times the vacuum pair in the other order.
* `TensorCat.Measurement.slide_crossings`: a strand slides across a vacuum pair.
* `TensorCat.Measurement.exists_monodromy_eigenvalue`: in a braided C*-fusion category the
  monodromy of two simple objects is a scalar on each isotypic component.
* `TensorCat.Measurement.exists_monodromy_eq_sum`: it is a combination of the isotypic
  projectors.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory

namespace TensorCat.Measurement

open DaggerCategory IsUnitaryFusion

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A strand slides across a pair created from the unit object. -/
theorem slide_crossings {a b : C} (x : C) (u : 𝟙_ C ⟶ a ⊗ b) :
    (ρ_ x).inv ≫ x ◁ u ≫ (α_ x a b).inv ≫ (β_ x a).hom ▷ b ≫ (α_ a x b).hom ≫
        a ◁ (β_ x b).hom ≫ (α_ a b x).inv = (λ_ x).inv ≫ u ▷ x := by
  rw [← braiding_tensor_right_hom, braiding_naturality_right, braiding_tensorUnit_right]
  simp

end Slide

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C]

/-- The counterclockwise crossing of a vacuum pair is a phase times the vacuum pair in the
other order. -/
theorem exists_phase_braiding [IsUnitaryBraidedFusion C] [IsCStarFusion C] {a b : C} [Simple b]
    (q : ExactPairing b a) {u : 𝟙_ C ⟶ a ⊗ b} (hu : u ≫ dagger u = 𝟙 (𝟙_ C))
    {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ u ≫ (β_ a b).hom = c • w := by
  refine exists_phase_smul_of_isometry q hw ?_
  rw [dagger_comp, IsUnitaryBraidedFusion.dagger_braiding, Category.assoc,
    Iso.hom_inv_id_assoc, hu]

/-- The clockwise crossing of a vacuum pair is a phase times the vacuum pair in the other
order. -/
theorem exists_phase_braiding_inv [IsUnitaryBraidedFusion C] [IsCStarFusion C] {a b : C}
    [Simple b] (q : ExactPairing b a) {u : 𝟙_ C ⟶ a ⊗ b} (hu : u ≫ dagger u = 𝟙 (𝟙_ C))
    {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ u ≫ (β_ b a).inv = c • w := by
  refine exists_phase_smul_of_isometry q hw ?_
  rw [dagger_comp, dagger_inv_of_dagger_hom _ (IsUnitaryBraidedFusion.dagger_braiding b a),
    Category.assoc, Iso.inv_hom_id_assoc, hu]

variable [IsCStarFusion C]

/-- A braided C*-fusion category has a twist. -/
theorem exists_isTwist : ∃ θ : 𝟭 C ≅ 𝟭 C, IsTwist θ := by
  obtain ⟨r, P, -, -⟩ := exists_isSpherical_scalarDim_eq_FPdim_of_isCStarFusion (C := C)
  let _ := r
  obtain ⟨θ, hθ⟩ := exists_isPositiveTwist_of_isCStarFusion (C := C)
  exact ⟨θ, hθ.1.2.1⟩

/-- The monodromy of two simple objects `a`, `b` is a scalar on the morphisms from each simple
object `z`. -/
theorem exists_monodromy_eigenvalue (a b z : C) [Simple a] [Simple b] [Simple z] :
    ∃ c : ℂ, ∀ f : z ⟶ a ⊗ b, f ≫ (β_ a b).hom ≫ (β_ b a).hom = c • f := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨θ, hθ⟩ := exists_isTwist (C := C)
  have hE := fun (x : C) [Simple x] => IsLocallyFinite.bijective_algebraMap_end ℂ x
  set s := twistScalar ℂ θ a * twistScalar ℂ θ b
  have hs : s ≠ 0 :=
    mul_ne_zero (twistScalar_ne_zero ℂ θ (hE a)) (twistScalar_ne_zero ℂ θ (hE b))
  refine ⟨twistScalar ℂ θ z * s⁻¹, fun f => ?_⟩
  have h1 : θ.hom.app (a ⊗ b) = s • ((β_ a b).hom ≫ (β_ b a).hom) := by
    rw [hθ a b, ← twistScalar_smul_id ℂ θ (hE a), ← twistScalar_smul_id ℂ θ (hE b)]
    simp [s, tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, smul_smul, mul_comm]
  have h2 : f ≫ θ.hom.app (a ⊗ b) = twistScalar ℂ θ z • f := by
    have h3 : f ≫ θ.hom.app (a ⊗ b) = θ.hom.app z ≫ f := θ.hom.naturality f
    rw [h3, ← twistScalar_smul_id ℂ θ (hE z)]
    exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (Category.id_comp f))
  rw [h1, Linear.comp_smul] at h2
  calc f ≫ (β_ a b).hom ≫ (β_ b a).hom
      = s⁻¹ • s • (f ≫ (β_ a b).hom ≫ (β_ b a).hom) := (inv_smul_smul₀ hs _).symm
    _ = (twistScalar ℂ θ z * s⁻¹) • f := by rw [h2, smul_smul, mul_comm]

/-- The monodromy of two simple objects is a linear combination of the isotypic projectors,
given as a family `P` that fixes the morphisms from `Z i` and kills those from the other `Z j`,
for representatives `Z` of the simple objects. -/
theorem exists_monodromy_eq_sum (a b : C) [Simple a] [Simple b] {ι : Type*} [Fintype ι]
    (Z : ι → C) [∀ i, Simple (Z i)] (hZ : ∀ (w : C) [Simple w], ∃ i, Nonempty (w ≅ Z i))
    (P : ι → (a ⊗ b ⟶ a ⊗ b)) (hfix : ∀ i (f : Z i ⟶ a ⊗ b), f ≫ P i = f)
    (hkill : ∀ i j (f : Z j ⟶ a ⊗ b), j ≠ i → f ≫ P i = 0) :
    ∃ μ : ι → ℂ, (β_ a b).hom ≫ (β_ b a).hom = ∑ i, μ i • P i := by
  choose μ hμ using fun i => exists_monodromy_eigenvalue a b (Z i)
  refine ⟨μ, hom_ext_simple fun w _ f => ?_⟩
  obtain ⟨j, ⟨e⟩⟩ := hZ w
  obtain ⟨g, rfl⟩ : ∃ g : Z j ⟶ a ⊗ b, f = e.hom ≫ g := ⟨e.inv ≫ f, by simp⟩
  rw [Category.assoc, Category.assoc, hμ, Preadditive.comp_sum, Finset.sum_eq_single j]
  · simp only [Linear.comp_smul, hfix]
  · intro i _ hi
    rw [Linear.comp_smul, hkill i j g hi.symm, smul_zero]
  · simp

end TensorCat.Measurement
