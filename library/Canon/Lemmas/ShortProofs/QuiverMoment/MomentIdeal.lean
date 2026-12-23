/-
The quantum Frobenius embedding carries fibres of the moment map into quantum moment ideals.
-/
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding
import Canon.QuantumGroup.QuantumQuiver.MomentMap
import Canon.Lemmas.ChainFactorization.Quiver.LocusChart
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentProductPowers

/-!
# The Frobenius embedding and the two moment maps

The quantum Frobenius embedding intertwines the two moment maps: the classical one goes to the
matrix `C` of `ℓ`-th powers of the quantum one.  Hence it carries the ideal of the fibre over
`ξ ^ ℓ` into the left ideal of the quantum moment map at `ξ`.

* `ShortProofs.QuiverMoment.exists_momentHom_frobeniusEmbedding`: the intertwining.
* `ShortProofs.QuiverMoment.frobeniusEmbedding_mem_momentIdeal`: the ideals.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

open Matrix

namespace ShortProofs.QuiverMoment

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver DetLocalizedQuantumQuiverAlgebra

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- The images of the coordinate functions are the matrices of `ℓ`-th powers of the generators. -/
theorem isPowerFamily_frobeniusEmbedding :
    IsPowerFamily q ℓ (DetLocalizedQuantumQuiverAlgebra.gen q Q d)
      (fun x => (FramedCoordinateRing.gen ℂ Q d x).map (frobeniusEmbedding Q d hℓ hℓ1 hq)) where
  edge e he := by
    constructor <;> ext i j
    · simp only [Matrix.map_apply, Matrix.smul_apply, frobeniusEmbedding_gen, powerMatrices,
        frobMatrix, dif_neg he, Matrix.of_apply, map_smul, map_pow, localizationEquiv_gen]
    · simp only [Matrix.map_apply, frobeniusEmbedding_gen, powerMatrices, frobMatrix, dif_neg he,
        Matrix.of_apply, map_pow, localizationEquiv_gen]
  loop e h := by
    let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
    refine ⟨L.toAlgHom.comp (loopHomLeft q Q d e h), L.toAlgHom.comp (loopHomRight q Q d e h),
      ?_, ?_, ?_, ?_⟩ <;> ext i j <;>
      simp only [sourceFactor, targetFactor, dif_pos h, atVertexMatrix, Matrix.map_apply,
        Matrix.submatrix_apply, AlgHom.comp_apply, id_eq]
    · exact (congrArg L (reflectionLift_gen _ _ _ _ _)).trans (localizationEquiv_gen ..)
    · exact (congrArg L (reflectionLift_gen _ _ _ _ _)).trans (localizationEquiv_gen ..)
    · rw [frobeniusEmbedding_gen, powerMatrices, frobMatrix, dif_pos h]
      rfl
    · rw [frobeniusEmbedding_gen, powerMatrices, frobMatrix, dif_pos h]
      rfl

/-- **The Frobenius embedding intertwines the moment maps**: a homomorphism out of the reflection
algebra with values the quantum moment map carries `C` to the image of the classical one. -/
theorem exists_momentHom_frobeniusEmbedding (v : Q.I₀) :
    ∃ f : ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
      (reflGen q _).map f = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v ∧
        (reflectionCoeff q _ ℓ).map f =
          (FramedCoordinateRing.momentMap ℂ Q d v).map (frobeniusEmbedding Q d hℓ hℓ1 hq) := by
  rw [FramedCoordinateRing.momentMap, map_momentProduct,
    DetLocalizedQuantumQuiverAlgebra.momentMap_eq]
  exact exists_hom_momentProduct hq hℓ hℓ1 DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen
    (isPowerFamily_frobeniusEmbedding hℓ hℓ1 hq)
    (fun e => by
      rw [← map_sourceFactor, ← Matrix.map_mul,
        Matrix.mul_nonsing_inv _ (isUnit_det_factor_gen e).1, map_one_matrix])
    (fun e => by
      rw [← map_targetFactor, ← Matrix.map_mul,
        Matrix.mul_nonsing_inv _ (isUnit_det_factor_gen e).2, map_one_matrix]) v

include hℓ hℓ1 hq in
/-- A homomorphism out of the reflection algebra with values the quantum moment map takes the matrix
of `ℓ`-th powers to the scalar `ξ ^ ℓ`, modulo the quantum moment ideal at `ξ`. -/
theorem map_reflectionCoeff_sub_mem_momentIdeal (ξ : Q.I₀ → ℂˣ) {v : Q.I₀}
    {f : ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    (hf : (reflGen q _).map f = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v)
    (i j : Fin (d v)) :
    ((reflectionCoeff q (d v) ℓ).map f - (ξ v : ℂ) ^ ℓ • 1) i j ∈
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d fun v => (ξ v : ℂ) := by
  obtain ⟨χ, hχ, -⟩ := exists_scalarCharacter (q := q) (N := d v) (ξ v)
  have hCχ : (reflectionCoeff q (d v) ℓ).map χ = (ξ v : ℂ) ^ ℓ • 1 :=
    map_reflectionCoeff_scalar hq hℓ hℓ1 (ξ v : ℂ) χ (Matrix.ext fun a b => by
      simp [hχ, Matrix.one_apply])
  set x := reflectionCoeff q (d v) ℓ i j -
    ((ξ v : ℂ) ^ ℓ • (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ)) i j • (1 : ReflectionAlgebra q (d v))
  have hx : χ x = 0 := by
    rw [map_sub, map_smul, map_one, ← Matrix.map_apply (f := χ), hCχ]
    simp
  have hfx : f x = ((reflectionCoeff q (d v) ℓ).map f - (ξ v : ℂ) ^ ℓ • 1) i j := by
    rw [map_sub, map_smul, map_one, Matrix.sub_apply, Matrix.map_apply]
    by_cases h : i = j <;> simp [h, Matrix.smul_apply]
  have hmem : f x ∈ Ideal.span (f '' {y | χ y = 0}) := Ideal.subset_span ⟨x, hx, rfl⟩
  rw [span_image_ker_eq f (ξ v) χ hχ, hf] at hmem
  rw [← hfx]
  refine (Submodule.span_le.2 ?_) hmem
  rintro y ⟨a, b, rfl⟩
  exact Submodule.subset_span ⟨v, a, b, rfl⟩

/-- **`Fr` takes the ideal of the fibre over `ξ ^ ℓ` into the quantum moment ideal at `ξ`.** -/
theorem frobeniusEmbedding_mem_momentIdeal (ξ : Q.I₀ → ℂˣ) {z : FramedCoordinateRing ℂ Q d}
    (hz : z ∈ FramedCoordinateRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) :
    frobeniusEmbedding Q d hℓ hℓ1 hq z ∈
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d fun v => (ξ v : ℂ) := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨v, i, j, rfl⟩ := ha
    obtain ⟨f, hf, hC⟩ := exists_momentHom_frobeniusEmbedding (Q := Q) (d := d) hℓ hℓ1 hq v
    convert map_reflectionCoeff_sub_mem_momentIdeal hℓ hℓ1 hq ξ hf i j using 1
    rw [hC, Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.map_apply]
    by_cases h : i = j <;> simp [h, Matrix.smul_apply]

end ShortProofs.QuiverMoment

end
