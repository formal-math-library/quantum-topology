/-
The gauge group of the flat three-torus: inverses, products, and the action on configurations.
-/
import Canon.SeibergWitten.Gauge
import Canon.Lemmas.SeibergWitten.TorusLinearization
import Canon.Lemmas.Manifold.TorusWeakIntegrals
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup.Core

/-!
# The action of the gauge group on the flat three-torus

On the flat three-torus with the spin-c structure of a nowhere vanishing vector field `u`, the
relation `SeibergWitten.IsGaugeImage` is the graph of a group action:

* `SeibergWitten.IsGaugeImage.symm_torusFrame`: if `γ` carries `c` to `c'`, then `γ⁻¹` carries
  `c'` to `c`.
* `SeibergWitten.IsGaugeTransformation.mul_torusFrame`: the product of two gauge transformations
  of class `L²_2` is a gauge transformation of class `L²_2`.
* `SeibergWitten.IsGaugeImage.trans_torusFrame`: if `γ` carries `c` to `c'` and `δ` carries `c'`
  to `c''`, then `γ δ` carries `c` to `c''`.

The field enters through its direction, which is a unit vector where the field does not vanish
(`SeibergWitten.direction_sq_add_sq_add_sq`); for a unit vector the complex numbers act on
spinors (`SeibergWitten.spinorSMul_spinorSMul`, `SeibergWitten.spinorSMul_inv_cancel`).
-/

open Set Quaternion Manifold MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

/-- The coordinate vector fields of the flat torus do not vanish. -/
theorem Manifold.FlatTorus.torusFrame_ne_zero {d : ℕ} (i : Fin d) (q : FlatTorus d) :
    torusFrame i q ≠ 0 := by
  intro h
  have h1 : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i = 0 := by
    rw [← torusFrame_apply i q, h]
    rfl
  simp at h1

namespace SeibergWitten

open Manifold.FlatTorus

section Direction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

end Direction

/-- **Inverses in the gauge action.**  On the flat three-torus with the spin-c structure of a
nowhere vanishing vector field `u`, if the gauge transformation `γ` carries the configuration
`c` to `c'`, then `γ⁻¹` carries `c'` to `c`. -/
theorem IsGaugeImage.symm_torusFrame {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, u q ≠ 0) {γ : FlatTorus 3 → ℂ}
    {c c' : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hγ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ)
    (h : IsGaugeImage (isLocalFrameOn_torusFrame (d := 3)) u γ c c') :
    IsGaugeImage (isLocalFrameOn_torusFrame (d := 3)) u (fun q => (γ q)⁻¹) c' c := by
  obtain ⟨dγ, hd, hae⟩ := h
  have hinv : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), conj (γ q) = (γ q)⁻¹ := by
    filter_upwards [hγ.2] with q hq
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hq]
    simp
  refine ⟨fun i q => conj (dγ i q), fun i => ?_, ?_⟩
  · exact ((hd i).clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).congr hinv (ae_eq_refl _)
  · filter_upwards [hγ.2, hae, hinv] with q hq hq' hqi
    obtain ⟨h1, h2⟩ := hq'
    have hq1 : ‖(γ q)⁻¹‖ = 1 := by rw [norm_inv, hq, inv_one]
    refine ⟨?_, fun i => ?_⟩
    · rw [h1, spinorSMul_inv_cancel (direction_sq_add_sq_add_sq _ u (hu q)) hq1]
    · rw [h2 i, inv_inv, ← hqi]
      have e : (γ q * conj (dγ i q)).im = -(conj (γ q) * dγ i q).im := by
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [e]
      ring

/-- A complex function on the flat torus is of Sobolev class `L²_2` if and only if it is square
integrable and has square integrable weak derivatives of the first and of the second order. -/
theorem memFrameL2Sobolev_two_torusFrame_iff {d : ℕ} {f : FlatTorus d → ℂ} :
    MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := d)) 2 f ↔ MemLp f 2 (haar d) ∧
      ∃ (g : Fin d → FlatTorus d → ℂ) (g₂ : Fin d → Fin d → FlatTorus d → ℂ), ∀ i,
        IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) i f (g i) ∧ MemLp (g i) 2 (haar d) ∧
          ∀ j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) j (g i) (g₂ i j) ∧
            MemLp (g₂ i j) 2 (haar d) := by
  constructor
  · rintro ⟨h2, g, hg⟩
    rw [frameVolume_torusFrame_eq_haar] at h2
    have hg' : ∀ i, ∃ g₂ : Fin d → FlatTorus d → ℂ,
        IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) i f (g i) ∧
          MemLp (g i) 2 (haar d) ∧
          ∀ j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) j (g i) (g₂ j) ∧
            MemLp (g₂ j) 2 (haar d) := by
      intro i
      obtain ⟨h1, h3, g₂, hg₂⟩ := hg i
      rw [frameVolume_torusFrame_eq_haar] at h3
      refine ⟨g₂, h1, h3, fun j => ⟨(hg₂ j).1, ?_⟩⟩
      have h4 : MemLp (g₂ j) 2 (frameVolume (torusFrame (d := d))) := (hg₂ j).2
      rwa [frameVolume_torusFrame_eq_haar] at h4
    choose g₂ hg₂ using hg'
    exact ⟨h2, g, g₂, hg₂⟩
  · rintro ⟨h2, g, g₂, hg⟩
    refine ⟨by rwa [frameVolume_torusFrame_eq_haar], g, fun i => ⟨(hg i).1, ?_, g₂ i, fun j =>
      ⟨((hg i).2.2 j).1, ?_⟩⟩⟩
    · rw [frameVolume_torusFrame_eq_haar]
      exact (hg i).2.1
    · have h4 : MemLp (g₂ i j) 2 (frameVolume (torusFrame (d := d))) := by
        rw [frameVolume_torusFrame_eq_haar]
        exact ((hg i).2.2 j).2
      exact h4

/-- The product of a square integrable function and a function of modulus at most one almost
everywhere, in this order, is square integrable. -/
theorem memLp_two_mul_of_norm_le_one_right {d : ℕ} {u φ : FlatTorus d → ℂ}
    (hu : MemLp u 2 (haar d)) (hφ : AEStronglyMeasurable φ (haar d))
    (hb : ∀ᵐ q ∂haar d, ‖φ q‖ ≤ 1) : MemLp (fun q : FlatTorus d => u q * φ q) 2 (haar d) := by
  have e : (fun q : FlatTorus d => u q * φ q) = fun q : FlatTorus d => φ q * u q :=
    funext fun q => mul_comm _ _
  rw [e]
  exact memLp_mul_of_norm_le_one hφ hb hu

/-- **Products in the gauge group.**  On the flat three-torus the product of two gauge
transformations of class `L²_2` is a gauge transformation of class `L²_2`: the mixed products of
first derivatives are square integrable because `L²_1 ⊆ L⁴` in dimension three. -/
theorem IsGaugeTransformation.mul_torusFrame {γ δ : FlatTorus 3 → ℂ}
    (hγ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ)
    (hδ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) δ) :
    IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) (fun q => γ q * δ q) := by
  obtain ⟨hγS, hγ1⟩ := hγ
  obtain ⟨hδS, hδ1⟩ := hδ
  rw [frameVolume_torusFrame_eq_haar] at hγ1 hδ1
  have hγb : ∀ᵐ q ∂haar 3, ‖γ q‖ ≤ 1 := hγ1.mono fun q h => h.le
  have hδb : ∀ᵐ q ∂haar 3, ‖δ q‖ ≤ 1 := hδ1.mono fun q h => h.le
  -- the derivatives of the two factors are of class `L²_1`, hence of class `L⁴`
  have hγ4 : ∀ {g : FlatTorus 3 → ℂ} {i : Fin 3},
      IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i γ g → MemLp g 4 (haar 3) :=
    fun hg => memLp_four_of_memFrameL2Sobolev_one (hγS.of_isWeakFrameDeriv hg)
  have hδ4 : ∀ {g : FlatTorus 3 → ℂ} {i : Fin 3},
      IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i δ g → MemLp g 4 (haar 3) :=
    fun hg => memLp_four_of_memFrameL2Sobolev_one (hδS.of_isWeakFrameDeriv hg)
  obtain ⟨hγ2, gγ, gγ₂, hgγ⟩ := memFrameL2Sobolev_two_torusFrame_iff.1 hγS
  obtain ⟨hδ2, gδ, gδ₂, hgδ⟩ := memFrameL2Sobolev_two_torusFrame_iff.1 hδS
  have h0 : MemLp (fun q : FlatTorus 3 => γ q * δ q) 2 (haar 3) :=
    memLp_mul_of_norm_le_one hγ2.1 hγb hδ2
  have h1 : ∀ i, MemLp (fun q : FlatTorus 3 => gγ i q * δ q) 2 (haar 3) := fun i =>
    memLp_two_mul_of_norm_le_one_right (hgγ i).2.1 hδ2.1 hδb
  have h1' : ∀ i, MemLp (fun q : FlatTorus 3 => γ q * gδ i q) 2 (haar 3) := fun i =>
    memLp_mul_of_norm_le_one hγ2.1 hγb (hgδ i).2.1
  have h2 : ∀ i j, MemLp (fun q : FlatTorus 3 => gγ₂ i j q * δ q + gγ i q * gδ j q) 2
      (haar 3) := fun i j =>
    (memLp_two_mul_of_norm_le_one_right ((hgγ i).2.2 j).2 hδ2.1 hδb).add
      (memLp_two_mul_of_memLp_four (hγ4 (hgγ i).1) (hδ4 (hgδ j).1))
  have h2' : ∀ i j, MemLp (fun q : FlatTorus 3 => gγ j q * gδ i q + γ q * gδ₂ i j q) 2
      (haar 3) := fun i j =>
    (memLp_two_mul_of_memLp_four (hγ4 (hgγ j).1) (hδ4 (hgδ i).1)).add
      (memLp_mul_of_norm_le_one hγ2.1 hγb ((hgδ i).2.2 j).2)
  refine ⟨memFrameL2Sobolev_two_torusFrame_iff.2 ⟨h0,
    fun i q => gγ i q * δ q + γ q * gδ i q,
    fun i j q => (gγ₂ i j q * δ q + gγ i q * gδ j q) + (gγ j q * gδ i q + γ q * gδ₂ i j q),
    fun i => ⟨?_, (h1 i).add (h1' i), fun j => ⟨?_, (h2 i j).add (h2' i j)⟩⟩⟩, ?_⟩
  · exact isWeakFrameDeriv_mul hγ2 hδ2 (hgγ i).2.1 (hgδ i).2.1 (hgγ i).1 (hgδ i).1 h0
      ((h1 i).add (h1' i))
  · exact (isWeakFrameDeriv_mul (hgγ i).2.1 hδ2 ((hgγ i).2.2 j).2 (hgδ j).2.1
      ((hgγ i).2.2 j).1 (hgδ j).1 (h1 i) (h2 i j)).add
      (isWeakFrameDeriv_mul hγ2 (hgδ i).2.1 (hgγ j).2.1 ((hgδ i).2.2 j).2 (hgγ j).1
        ((hgδ i).2.2 j).1 (h1' i) (h2' i j))
  · rw [frameVolume_torusFrame_eq_haar]
    filter_upwards [hγ1, hδ1] with q hq hq'
    rw [norm_mul, hq, hq', one_mul]

/-- **Composition in the gauge action.**  On the flat three-torus with the spin-c structure of
a nowhere vanishing vector field `u`, if the gauge transformation `γ` carries the configuration
`c` to `c'` and the gauge transformation `δ` carries `c'` to `c''`, then the product `γ δ`
carries `c` to `c''`. -/
theorem IsGaugeImage.trans_torusFrame {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, u q ≠ 0) {γ δ : FlatTorus 3 → ℂ}
    {c c' c'' : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hγ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ)
    (hδ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) δ)
    (h : IsGaugeImage (isLocalFrameOn_torusFrame (d := 3)) u γ c c')
    (h' : IsGaugeImage (isLocalFrameOn_torusFrame (d := 3)) u δ c' c'') :
    IsGaugeImage (isLocalFrameOn_torusFrame (d := 3)) u (fun q => γ q * δ q) c c'' := by
  obtain ⟨dγ, hdγ, haeγ⟩ := h
  obtain ⟨dδ, hdδ, haeδ⟩ := h'
  obtain ⟨hγS, hγ1⟩ := hγ
  obtain ⟨hδS, hδ1⟩ := hδ
  have hγ1' := hγ1
  have hδ1' := hδ1
  rw [frameVolume_torusFrame_eq_haar] at hγ1' hδ1'
  have hγb : ∀ᵐ q ∂haar 3, ‖γ q‖ ≤ 1 := hγ1'.mono fun q h => h.le
  have hδb : ∀ᵐ q ∂haar 3, ‖δ q‖ ≤ 1 := hδ1'.mono fun q h => h.le
  obtain ⟨hγ2, gγ, gγ₂, hgγ⟩ := memFrameL2Sobolev_two_torusFrame_iff.1 hγS
  obtain ⟨hδ2, gδ, gδ₂, hgδ⟩ := memFrameL2Sobolev_two_torusFrame_iff.1 hδS
  -- the weak derivatives of the relation are the square integrable ones
  have hdγ2 : ∀ i, MemLp (dγ i) 2 (haar 3) := fun i => by
    have hae := (hgγ i).1.ae_eq (hdγ i)
    rw [frameVolume_torusFrame_eq_haar] at hae
    exact (hgγ i).2.1.ae_eq hae
  have hdδ2 : ∀ i, MemLp (dδ i) 2 (haar 3) := fun i => by
    have hae := (hgδ i).1.ae_eq (hdδ i)
    rw [frameVolume_torusFrame_eq_haar] at hae
    exact (hgδ i).2.1.ae_eq hae
  have h0 : MemLp (fun q : FlatTorus 3 => γ q * δ q) 2 (haar 3) :=
    memLp_mul_of_norm_le_one hγ2.1 hγb hδ2
  refine ⟨fun i q => dγ i q * δ q + γ q * dδ i q, fun i => ?_, ?_⟩
  · exact isWeakFrameDeriv_mul hγ2 hδ2 (hdγ2 i) (hdδ2 i) (hdγ i) (hdδ i) h0
      ((memLp_two_mul_of_norm_le_one_right (hdγ2 i) hδ2.1 hδb).add
        (memLp_mul_of_norm_le_one hγ2.1 hγb (hdδ2 i)))
  · filter_upwards [hγ1, hδ1, haeγ, haeδ] with q hq hq' ha hb
    obtain ⟨a1, a2⟩ := ha
    obtain ⟨b1, b2⟩ := hb
    have hγ0 : γ q ≠ 0 := fun h0 => by simp [h0] at hq
    have hδ0 : δ q ≠ 0 := fun h0 => by simp [h0] at hq'
    refine ⟨?_, fun i => ?_⟩
    · rw [b1, a1, spinorSMul_spinorSMul (direction_sq_add_sq_add_sq _ u (hu q)), mul_inv]
    · rw [b2 i, a2 i]
      have e : (γ q * δ q)⁻¹ * (dγ i q * δ q + γ q * dδ i q) =
          (γ q)⁻¹ * dγ i q + (δ q)⁻¹ * dδ i q := by
        field_simp
      rw [e, Complex.add_im]
      ring

end SeibergWitten
