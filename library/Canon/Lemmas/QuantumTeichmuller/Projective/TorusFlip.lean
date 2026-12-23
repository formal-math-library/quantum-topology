/-
A monomial intertwiner between Schrödinger representations of the torus with one puncture.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.WeylSystem.Metaplectic
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.QuantumTeichmuller.Projective.Representation

/-!
# The monomial intertwiner of a flip of the torus in the Schrödinger representation

For central character zero the two triangulations of a flip of the torus with one puncture act on
`L²(ℝ)` by `x₁ - x₀` and `x₂ - x₀` going to position and to a multiple of momentum. The flip
`x'₁ ↦ -x₁`, `x'₀ ↦ x₀`, `x'₂ ↦ x₂ + 2 x₁` is carried by the reflection followed by the Gaussian
`exp (i y² / 4πħ)`.

## Main results

* `FareySet.Modular.exists_isMonomialIntertwiner_puncturedTorus`: the example.
-/

noncomputable section

open MeasureTheory QuantumTeichmuller WeylSystem

namespace FareySet.Modular

open IdealTriangulation

/-- The phase-space vector of the Schrödinger representation of the torus: `u ↦ (u₁ - u₀,
c (u₂ - u₀))`. -/
private def torusVector (c : ℝ) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  LinearMap.prod
    (LinearMap.pi fun _ => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
    (LinearMap.pi fun _ => c • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0))

/-- The Schrödinger operators of a cyclic matrix on three indices form an irreducible system with
character zero. -/
private theorem isCharacterSystem_torusVector {ħ : ℝ} (hħ : ħ ≠ 0) {ε : Matrix (Fin 3) (Fin 3) ℤ}
    {m : ℤ} (hm : m ≠ 0)
    (hε : ∀ i j, ε i j = if i = j + 1 then m else if j = i + 1 then -m else 0) :
    IsCharacterSystem ħ ε 0 fun u => schrodinger (torusVector (-(2 * Real.pi * ħ * m)) u) := by
  set c := -(2 * Real.pi * ħ * m) with hc
  have hc0 : c ≠ 0 := by simp [hc, hħ, hm, Real.pi_ne_zero]
  have hform : ∀ u v, stdForm (Fin 1) (torusVector c u) (torusVector c v) =
      xForm ħ ε (fun _ => 1) u v := fun u v => by
    rw [xForm_one_apply]
    simp [stdForm, torusVector, dotProduct, Fin.sum_univ_three, hε, hc]
    ring
  have hW := weylSystem_schrodinger (ι := Fin 1)
  refine ⟨⟨fun u => by rw [← hform, hW.alt], by rw [_root_.map_zero, hW.map_zero],
    fun u v => by rw [hW.map_mul, hform, map_add], fun u x => hW.norm_map _ x,
    fun u x => by simpa only [map_smul] using hW.continuous _ x⟩, fun K hK hinv => ?_,
    fun r hr => ?_, nontrivial_L2 1⟩
  · refine irreducible_schrodinger K hK fun w x hx => ?_
    have h := hinv ![0, w.1 0, w.2 0 / c] x hx
    rwa [show torusVector c ![0, w.1 0, w.2 0 / c] = w from Prod.ext
      (funext fun q => by simp [torusVector, Subsingleton.elim q 0])
      (funext fun q => by simp [torusVector, Subsingleton.elim q 0, mul_div_cancel₀ _ hc0])] at h
  · have h0 := mem_formRadical.1 hr 0
    have h1 := mem_formRadical.1 hr 1
    simp [Fin.sum_univ_three, hε] at h0 h1
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have e0 : (r 1 - r 2) * (m : ℝ) = 0 := by linear_combination h0
    have e1 : (r 2 - r 0) * (m : ℝ) = 0 := by linear_combination h1
    have e0' := sub_eq_zero.1 ((mul_eq_zero.1 e0).resolve_right hm')
    have e1' := sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right hm')
    simp only [LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rw [show torusVector c r = 0 from Prod.ext
      (funext fun q => by simp [torusVector, e0', e1'])
      (funext fun q => by simp [torusVector, e1']), hW.map_zero]

/-- Example: for a flip of the torus at the edge `1` and central character zero, both
triangulations are represented on `L²(ℝ)` by Schrödinger operators and the reflection followed
by the Gaussian `exp (i y² / 4πħ)` is a monomial intertwiner. -/
theorem exists_isMonomialIntertwiner_puncturedTorus {ħ : ℝ} (hħ : ħ ≠ 0)
    {T' : ModelTriangulation torusGroup Cusp (Fin 3)} (hT' : T'.IsNondegenerate)
    (hf : puncturedTorus.IsFlip T' 1) :
    let W := fun u : Fin 3 → ℝ => schrodinger ((fun _ => u 1 - u 0 : Fin 1 → ℝ),
      (fun _ => -(4 * Real.pi * ħ) * (u 2 - u 0) : Fin 1 → ℝ))
    let W' := fun u : Fin 3 → ℝ => schrodinger ((fun _ => u 1 - u 0 : Fin 1 → ℝ),
      (fun _ => 4 * Real.pi * ħ * (u 2 - u 0) : Fin 1 → ℝ))
    puncturedTorus.IsHeisenbergRepresentation ħ (fun _ => 0) W ∧
      T'.IsHeisenbergRepresentation ħ (fun _ => 0) W' ∧
      ∃ K : Schrodinger.L2 (Fin 1) ≃ₗᵢ[ℂ] Schrodinger.L2 (Fin 1),
        puncturedTorus.IsMonomialIntertwiner 1 W W' K ∧
        ∀ x, (K x : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y =>
          Complex.exp ((y 0 ^ 2 / (4 * Real.pi * ħ) : ℝ) * Complex.I) * x (-y) := by
  intro W W'
  have hT : puncturedTorus.IsNondegenerate := by
    rw [isNondegenerate_iff]
    intro i
    rw [cornerCount_puncturedTorus]
    revert i
    decide
  have hσ : ∀ i j, puncturedTorus.signedAdjacency i j =
      if i = j + 1 then 2 else if j = i + 1 then -2 else 0 := fun i j => by
    rw [hT.signedAdjacency_apply, adjacency_puncturedTorus]
  have hσ' : ∀ i j, T'.signedAdjacency i j =
      if i = j + 1 then -2 else if j = i + 1 then -(-2) else 0 := fun i j => by
    rw [hf.signedAdjacency_eq]
    simp only [Cluster.matrixMutation, Matrix.of_apply, id, hσ]
    revert i j
    decide
  have hin : ∀ (T : ModelTriangulation torusGroup Cusp (Fin 3)) i, T.IsInnerEdge i :=
    fun T i _ _ h => exists_sbtw_of_ne (T.isEdge_of_label_eq_some h).ne
  have hc : ∀ d : Cusp, ∃! j : Fin 1, d ∈ MulAction.orbit torusGroup
      ((fun _ => infty) j : Cusp) := fun d =>
    ⟨0, MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup infty d),
      fun _ _ => Subsingleton.elim _ _⟩
  have hWs : IsCharacterSystem ħ puncturedTorus.signedAdjacency 0 W := by
    convert isCharacterSystem_torusVector hħ (m := 2) two_ne_zero hσ using 1
    funext u
    simp only [W, torusVector]
    congr 1
    refine Prod.ext rfl (funext fun _ => ?_)
    simp
    left
    ring
  have hWs' : IsCharacterSystem ħ T'.signedAdjacency 0 W' := by
    convert isCharacterSystem_torusVector hħ (m := -2) (by decide) hσ' using 1
    funext u
    simp only [W', torusVector]
    congr 1
    refine Prod.ext rfl (funext fun _ => ?_)
    simp
    left
    ring
  refine ⟨hWs.isHeisenbergRepresentation hT fun _ => rfl,
    hWs'.isHeisenbergRepresentation hT' fun _ => rfl, ?_⟩
  -- the reflection and the Gaussian
  set N : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) := LinearEquiv.neg ℝ
  have hN : MeasurePreserving (fun y => N y) (volume : Measure (Fin 1 → ℝ)) volume :=
    Measure.measurePreserving_neg _
  set R := (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) (fun y => N y) hN)
  set k := (4 * Real.pi * ħ)⁻¹ with hk
  set q : C(Fin 1 → ℝ, ℝ) := ⟨fun y => k * y 0 ^ 2, by fun_prop⟩
  have hR : ∀ f, (R.toContinuousLinearMap f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y => f (N y) :=
    fun f => Lp.coeFn_compMeasurePreserving f hN
  have hq : ∀ f, (Schrodinger.phase q f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y =>
      Complex.exp ((q y : ℝ) * Complex.I) * f y := Schrodinger.coeFn_phase q
  have hsurj : Function.Surjective R := fun f => ⟨R f, Lp.ext <| by
    filter_upwards [hR (R f), hN.quasiMeasurePreserving.ae (hR f)] with y h1 h2
    exact h1.trans (h2.trans (by simp [N]))⟩
  have hqsurj : Function.Surjective (Schrodinger.phase q) :=
    fun f => ⟨Schrodinger.phase (-q) f, Lp.ext <| by
      filter_upwards [hq (Schrodinger.phase (-q) f), Schrodinger.coeFn_phase (-q) f] with y h1 h2
      rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
      simp⟩
  refine ⟨LinearIsometryEquiv.ofSurjective ⟨(Schrodinger.phase q ∘L R.toContinuousLinearMap
      ).toLinearMap, fun f => (Schrodinger.norm_phase_apply q (R f)).trans (R.norm_map f)⟩
    (hqsurj.comp hsurj), (isMonomialIntertwiner_iff hT hWs hWs' hf _).2 fun v x => ?_,
    fun x => ?_⟩
  · change Schrodinger.phase q (R.toContinuousLinearMap (schrodinger _ x)) =
      schrodinger _ (Schrodinger.phase q (R.toContinuousLinearMap x))
    rw [comp_linear_schrodinger R.toContinuousLinearMap N (fun a => -a)
      (fun a y => by simp [N]) hN.quasiMeasurePreserving hR,
      chirp_schrodinger (Schrodinger.phase q) q (fun s => (2 * k) • s) (fun y s => ?_)
        (fun s => ?_) hq]
    · have hmap : ∀ j, monomialMap puncturedTorus.signedAdjacency 1 v j =
          ![v 0, -v 1 + 2 * v 2, v 2] j := fun j => by
        rw [monomialMap_apply]
        fin_cases j <;> simp [hσ, Fin.sum_univ_three]
        ring
      congr 2
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp [N, hmap, hk]
        field_simp
        ring
      · simp [N, hmap]
    · simp [q, Subsingleton.elim (default : Fin 1) 0, dotProduct]
      ring
    · simp [q, dotProduct]
      ring
  · filter_upwards [hq (R.toContinuousLinearMap x), hR x] with y h1 h2
    change (Schrodinger.phase q (R.toContinuousLinearMap x) : (Fin 1 → ℝ) → ℂ) y = _
    rw [h1, h2]
    simp [q, N, hk, div_eq_inv_mul]

end FareySet.Modular

end
