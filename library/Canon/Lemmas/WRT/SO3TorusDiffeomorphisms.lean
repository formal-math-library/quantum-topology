/-
All diffeomorphisms of the torus act on its space at roots of unity of twice an odd order.
-/
import Canon.Lemmas.FurtherTheorems.TorusSkein.SlopeLink
import Canon.Lemmas.WRT.SO3Torus
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# The diffeomorphisms of the torus

Let `A` have the order `2N`, for an odd `N ≥ 3`.  The Dehn twist and the exchange of the factors
generate `SL(2, ℤ)`, and every diffeomorphism of the torus acts on the skein algebra as a matrix
does.  So each diffeomorphism has an automorphism of the space of the torus that carries the
operators of curves as it does.

## Main result

* `WRT.SO3Torus.exists_of_diffeomorphism`.
-/

open scoped Manifold ContDiff
open Skein Set

noncomputable section

namespace WRT.SO3Torus

/-- On the skein algebra a diffeomorphism of the torus acts as a matrix does. -/
private theorem exists_matrix
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle))) (A : ℂˣ) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      curveClass Surface.torusOrientation ℂ A
          ((f : Circle × Circle ≃ₜ Circle × Circle) '' torusCurve 0 1) =
        curveClass Surface.torusOrientation ℂ A (torusCurve (M.1 0 1) (M.1 1 1)) ∧
      curveClass Surface.torusOrientation ℂ A
          ((f : Circle × Circle ≃ₜ Circle × Circle) '' torusCurve 1 0) =
        curveClass Surface.torusOrientation ℂ A (torusCurve (M.1 0 0) (M.1 1 0)) := by
  obtain ⟨K₁, K₂, -, -, ⟨h₁, h₂, -, -⟩, hc, -⟩ :=
    FurtherTheorems.TorusSkein.exists_isSkeinTriple_circles
  let Φ : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
    ⟨(f : Circle × Circle ≃ₜ Circle × Circle).toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
      Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩
  have hK (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1) : (K.mapDiffeo Φ).carrier =
      (f : Circle × Circle ≃ₜ Circle × Circle) '' K.carrier := K.carrier_mapDiffeo Φ
  obtain ⟨p, w, hw⟩ := FurtherTheorems.TorusSkein.exists_hasSlope ![K₁.mapDiffeo Φ, K₂.mapDiffeo Φ]
  have hw₁ : FurtherTheorems.TorusSkein.HasSlope p (K₁.mapDiffeo Φ) (w 0) := hw 0
  have hw₂ : FurtherTheorems.TorusSkein.HasSlope p (K₂.mapDiffeo Φ) (w 1) := hw 1
  have hdet := hw₁.det_eq hw₂ (by
    rw [hK, hK]
    exact hc.image (f : Circle × Circle ≃ₜ Circle × Circle).isOpenEmbedding)
  have e₁ := (hw₁.curveClass_eq_torusCurve (by rintro h; simp [h] at hdet)
    Surface.torusOrientation ℂ A).2
  have e₂ := (hw₂.curveClass_eq_torusCurve (by rintro h; simp [h] at hdet)
    Surface.torusOrientation ℂ A).2
  rw [hK, h₁] at e₁
  rw [hK, h₂] at e₂
  rcases hdet with h | h
  · exact ⟨⟨!![(w 0).1, (w 1).1; (w 0).2, (w 1).2], by rw [Matrix.det_fin_two_of]; linarith⟩, e₂,
      e₁⟩
  · exact ⟨⟨!![-(w 0).1, (w 1).1; -(w 0).2, (w 1).2], by rw [Matrix.det_fin_two_of]; linarith⟩, e₂,
      e₁.trans (by rw [← torusCurve_neg_neg]; rfl)⟩

private theorem image_mul (M M' : Matrix.SpecialLinearGroup (Fin 2) ℤ) (γ : Set (Circle × Circle)) :
    (Torus.slDiffeo Surface.torusOrientation (M * M') : Circle × Circle ≃ₜ Circle × Circle) '' γ =
      (Torus.slDiffeo Surface.torusOrientation M : Circle × Circle ≃ₜ Circle × Circle) ''
        ((Torus.slDiffeo Surface.torusOrientation M' : Circle × Circle ≃ₜ _) '' γ) := by
  rw [← image_comp, map_mul]
  rfl

variable {A : ℂˣ} (s : HeegaardSplitting Surface.torusOrientation 1) {N : ℕ}
  (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) (hN : Odd N) (h3 : 3 ≤ N)
  (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N)
include hl hb hN h3 hA

/-- At a root of unity of order `2N` every matrix has an automorphism that carries curves as it
does: the twist and the exchange generate. -/
private theorem exists_of_matrix (hAN : (A : ℂ) ^ N = -1)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ T, CarriesCurves s A (Torus.slDiffeo Surface.torusOrientation M) T := by
  have h1 (γ : Set (Circle × Circle)) : (Torus.slDiffeo Surface.torusOrientation 1 :
      Circle × Circle ≃ₜ Circle × Circle) '' γ = γ := by
    rw [map_one]
    exact image_id γ
  let G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
    { carrier := {M | ∃ T, CarriesCurves s A (Torus.slDiffeo Surface.torusOrientation M) T}
      mul_mem' := by
        rintro M M' ⟨T, hT⟩ ⟨T', hT'⟩
        refine ⟨T * T', fun γ => ?_⟩
        rw [image_mul, ← hT, ← hT']
        rfl
      one_mem' := ⟨1, fun γ => by rw [h1]; rfl⟩
      inv_mem' := by
        rintro M ⟨T, hT⟩
        refine ⟨T⁻¹, fun γ => T.conj.injective ?_⟩
        rw [hT, ← image_mul, mul_inv_cancel, h1]
        exact T.symm.conj.symm_apply_apply _ }
  have hS : ModularGroup.S ∈ G := by
    obtain ⟨T, hT, -⟩ := exists_swap s hl hb hN h3 hA
    exact ⟨T, hT⟩
  have hU : meridianTwist ∈ G := by
    obtain ⟨T, hT, -⟩ := exists_twist s hl hb hN h3 hA hAN
    exact ⟨T, hT⟩
  have hT : ModularGroup.T ∈ G := by
    rw [show ModularGroup.T = ModularGroup.S * meridianTwist⁻¹ * ModularGroup.S⁻¹ by decide]
    exact G.mul_mem (G.mul_mem hS (G.inv_mem hU)) (G.inv_mem hS)
  have hM : M ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top M
  exact (Subgroup.closure_le G).2 (by rintro _ (rfl | rfl) <;> assumption) hM

/-- At a root of unity of order `2N` every diffeomorphism of the torus has an automorphism that
carries curves as it does. -/
theorem exists_of_diffeomorphism (hAN : (A : ℂ) ^ N = -1)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle))) :
    ∃ T, CarriesCurves s A f T := by
  obtain ⟨M, hM, hL⟩ := exists_matrix f A
  obtain ⟨T, hT⟩ := exists_of_matrix s hl hb hN h3 hA hAN M
  exact ⟨T, carriesCurves_of_generators s (Checks.TorusSpace.pow_four_ne_one h3 hA) f
    ((hT _).trans (by rw [hM, QuantumRep.image_slDiffeo_torusCurve]; simp))
    ((hT _).trans (by rw [hL, QuantumRep.image_slDiffeo_torusCurve]; simp))⟩

end WRT.SO3Torus

end
