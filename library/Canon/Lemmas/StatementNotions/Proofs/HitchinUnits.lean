/-
Hitchin's formula in the units of the curvature form of the line bundle.
-/
import Canon.Lemmas.FurtherProofs.Refutations.Proofs.HitchinFactor

/-!
# Hitchin's formula in the units of the curvature form

`QuantumRep.SUn.QuantumModuli.IsHitchinFormula` writes the operators `u(v)` of Hitchin's connection
in terms of the Chern form `Ω` of the line bundle.  In terms of its curvature form `ω = 2πΩ`, where
the connection of the line bundle has the curvature `-√-1 ω`, they are

`u(v) s = -(Δ_G s + 2 ∇_{G∂F} s + 4k v'[F] s) / 4(k + λ)`,

with `v[I] = G·ω`, `Ric = 2λω + 2√-1 ∂∂̄F` and the part `v'` of type `(1, 0)` of `v`.  This is the
usual form of the connection for a rigid family of Kähler structures.

## Main result

* `StatementNotions.isBivectorOperator_of_isHitchinFormula`
-/

open FlatConnection QuantumRep.SUn Disproofs FurtherProofs.HitchinFlatness
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace StatementNotions

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- **Hitchin's formula in the units of the curvature form**: the operators `u(v)` are
`-(Δ_G s + 2 ∇_{G∂F} s + 4k f s) / 4(k + λ)`, where `v[I] = G·ω` for the curvature form `ω` of the
line bundle, `F` is the Ricci potential and `f` its derivative along the part of type `(1, 0)` of
`v`. -/
theorem isBivectorOperator_of_isHitchinFormula {k : ℕ+}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (FurtherTheory.Faithful.IrrTotal Q → ℂ) →ₗ[ℂ] (FurtherTheory.Faithful.IrrTotal Q → ℂ)}
    (hu : Q.IsHitchinFormula k u) :
    ∃ F, Q.AreRicciPotentials F ∧ ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
      ∃ (G : irreducibleModuli g n d →
          LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ))
        (f : irreducibleModuli g n d → ℂ) (c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
        (hc' : IsSmoothMarkingCurve c'),
        (∀ m, IsContractedBivector (Q.complexStructure (c t) (hc.1 t) m)
          (Q.complexStructureVariation c hc t m) (complexCovector (curvatureBilin Q m)) (G m)) ∧
        c' t = c t ∧
        (∀ m, IsRotatedVariation (Q.complexStructure (c t) (hc.1 t) m)
          (Q.complexStructureVariation c hc t m) (Q.complexStructureVariation c' hc' t m)) ∧
        (∀ m, IsHolomorphicDerivative (fun τ => F (c τ) m) (fun τ => F (c' τ) m) (f m) t) ∧
        IsBivectorOperator Q (-4) 2 4 (Nat.gcd n d.val) G (F (c t)) f k
          fun s => u (c t) (markingVelocity c t) s := by
  obtain ⟨F, hF, h⟩ := hu
  refine ⟨F, hF, fun c hc t => ?_⟩
  obtain ⟨G, f, c', hc', hG, hct, hrot, hf, hval⟩ := h c hc t
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hcov : ∀ m Y, complexCovector (curvatureBilin Q m) Y =
      (2 * Real.pi : ℂ) • Q.formCovector m Y := fun m Y => by
    ext v
    change ((2 * Real.pi * Q.form m v Y : ℝ) : ℂ) = (2 * Real.pi : ℂ) * (Q.form m v Y : ℂ)
    push_cast
    ring
  refine ⟨fun m => (2 * Real.pi : ℂ)⁻¹ • G m, f, c', hc', fun m => ⟨fun α β =>
    congrArg (_ * ·) ((hG m).symm α β), fun α β h => (congrArg (_ * ·) ((hG m).vanish α β h)).trans
      (mul_zero _), fun α Y => ?_⟩, hct, hrot, hf, fun s hs p N a H W ha hH hW hGa => ?_⟩
  · rw [← (hG m).contract α Y, hcov, map_smul]
    change (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ hπ]
  have h1 := hval s hs p N (fun i j m => (2 * Real.pi : ℂ) * a i j m)
    (fun i m => (2 * Real.pi)⁻¹ * H i m) W ?_ ?_ ?_ ?_
  · refine h1.trans ?_
    simp only [hitchinFormulaValue, hitchinCombination, ricciConstant, mul_assoc (2 * Real.pi : ℂ),
      cov_const_mul _, ← Finset.mul_sum]
    have hk : ((k : ℕ) : ℂ) + (Nat.gcd n d.val : ℕ) ≠ 0 := by
      exact_mod_cast (Nat.add_pos_left k.pos _).ne'
    have hπ' : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
    ring
  · intro i j
    have h2 : ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi := by push_cast; rfl
    simp only [← h2, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact letI := Q.charted; ⟨contMDiff_const.mul (ha i j).1, contMDiff_const.mul (ha i j).2⟩
  · exact fun i => letI := Q.charted; contMDiff_const.mul (hH i)
  · filter_upwards [hW] with q hq i Y
    let := Q.charted
    have h3 : mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) (fun m => (2 * Real.pi)⁻¹ * H i m) (Q.projIrr q) =
        (2 * Real.pi)⁻¹ • mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) (Q.projIrr q) :=
      (((hH i).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul ((2 * Real.pi)⁻¹)).mfderiv
    have h4 : Q.dFunction (fun m => (2 * Real.pi)⁻¹ * H i m) (Q.projIrr q) Y =
        (2 * Real.pi)⁻¹ * Q.dFunction (H i) (Q.projIrr q) Y :=
      congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L Y) h3
    rw [h4, ← hq i Y]
    change _ = (2 * Real.pi)⁻¹ * (2 * Real.pi * Q.form (Q.projIrr q) (Q.dproj q (W i q)) Y)
    rw [inv_mul_cancel_left₀ (by positivity)]
  · filter_upwards [hGa] with q hq α Z
    have h5 := hq α Z
    rw [hcov, map_smul] at h5
    change (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * _) = _ at h5
    rw [mul_inv_cancel_left₀ hπ] at h5
    refine h5.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    change _ * ((2 * Real.pi * Q.form (Q.projIrr q) (Q.dproj q (W j q)) Z : ℝ) : ℂ) = _
    push_cast
    ring

end StatementNotions
