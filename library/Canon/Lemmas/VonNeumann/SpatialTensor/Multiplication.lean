/-
Multiplication as a homomorphism of the spatial tensor square.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.Algebra
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# Multiplication on the spatial tensor square

When an isometry `W : H → H ⊗ H` carries an algebra into both amplifications, multiplication is
a normal homomorphism of the spatial tensor square into the algebra. This holds for the scalars.

## Main results

* `VonNeumannAlgebra.exists_productHom`: the multiplication homomorphism.
* `VonNeumannAlgebra.exists_productHom_scalar`: the one of the scalars.
-/

universe u

open Filter
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

/-- An isometry into the tensor square that intertwines an algebra with both amplifications gives
multiplication on the spatial tensor square. -/
theorem exists_productHom {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (W : H →ₗᵢ[ℂ] HilbertTensor H H)
    (hl : ∀ x ∈ M, ∀ v, leftAmp x (W v) = W (x v))
    (hr : ∀ x ∈ M, ∀ v, rightAmp x (W v) = W (x v)) :
    ∃ Φ : NormalStarAlgHom (spatialTensor M M) M,
      (∀ x, Φ (leftFactor M x) = x) ∧ ∀ y, Φ (rightFactor M y) = y := by
  have hg : IsNormalMap fun z : (spatialTensor M M).toStarSubalgebra =>
      (spatialTensor M M).toStarSubalgebra.subtype z :=
    ⟨fun _ => le_rfl, fun _ _ => tendsto_comap.mono_left inf_le_left⟩
  obtain ⟨f, hfn, hf⟩ := exists_rep_of_isometry (M := spatialTensor M M) le_rfl
    (spatialTensor M M).toStarSubalgebra.subtype hg W <| by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨leftFactor M ⟨x, hx⟩, rfl, fun v => ⟨⟨_, (hl x hx v).symm⟩, (star x) v, ?_⟩⟩
        show W ((star x) v) = (star (leftAmp x) : HilbertTensor H H →L[ℂ] _) (W v)
        rw [HilbertTensor.leftAmp_eq_map, HilbertTensor.star_map, star_one,
          ← HilbertTensor.leftAmp_eq_map]
        exact (hl _ (star_mem hx) v).symm
      · refine ⟨rightFactor M ⟨x, hx⟩, rfl, fun v => ⟨⟨_, (hr x hx v).symm⟩, (star x) v, ?_⟩⟩
        show W ((star x) v) = (star (rightAmp x) : HilbertTensor H H →L[ℂ] _) (W v)
        rw [HilbertTensor.rightAmp_eq_map, HilbertTensor.star_map, star_one,
          ← HilbertTensor.rightAmp_eq_map]
        exact (hr _ (star_mem hx) v).symm
  have hfl : ∀ x : M.toStarSubalgebra, f (leftFactor M x) = x.1 := fun x =>
    ContinuousLinearMap.ext fun v => W.injective ((hf _ v).trans (hl x.1 x.2 v))
  have hfr : ∀ x : M.toStarSubalgebra, f (rightFactor M x) = x.1 := fun x =>
    ContinuousLinearMap.ext fun v => W.injective ((hf _ v).trans (hr x.1 x.2 v))
  have hmem : ∀ z, f z ∈ M.toStarSubalgebra :=
    IsNormalMap.apply_mem_of_generators (M := spatialTensor M M) le_rfl f hfn M <| by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨leftFactor M ⟨x, hx⟩, rfl, by rw [hfl]; exact hx⟩
      · exact ⟨rightFactor M ⟨x, hx⟩, rfl, by rw [hfr]; exact hx⟩
  exact ⟨⟨f.codRestrict M.toStarSubalgebra hmem, hfn⟩, fun x => Subtype.ext (hfl x),
    fun x => Subtype.ext (hfr x)⟩

/-- Multiplication on the tensor square of all operators on `ℂ`. -/
theorem exists_productHom_scalar (M : VonNeumannAlgebra ℂ) :
    ∃ Φ : NormalStarAlgHom (spatialTensor M M) M,
      (∀ x, Φ (leftFactor M x) = x) ∧ ∀ y, Φ (rightFactor M y) = y := by
  let W : ℂ →ₗᵢ[ℂ] HilbertTensor ℂ ℂ :=
    (LinearMap.toSpanSingleton ℂ _ (tensorVector (1 : ℂ) (1 : ℂ))).isometryOfInner fun a b => by
      simp [LinearMap.toSpanSingleton_apply, inner_smul_left, inner_smul_right,
        HilbertTensor.inner_tensorVector, mul_comm]
  have hW : ∀ c, W c = c • tensorVector (1 : ℂ) (1 : ℂ) := fun c => rfl
  refine exists_productHom M W (fun x _ v => ?_) fun x _ v => ?_ <;>
    rw [hW, hW, map_smul]
  · rw [leftAmp_tensorVector, show x 1 = x 1 • (1 : ℂ) by simp, HilbertTensor.smul_tensorVector,
      smul_smul, show x v = v * x 1 by simpa using x.map_smul v 1]
  · rw [rightAmp_tensorVector, show x 1 = x 1 • (1 : ℂ) by simp, HilbertTensor.tensorVector_smul,
      smul_smul, show x v = v * x 1 by simpa using x.map_smul v 1]

end VonNeumannAlgebra
