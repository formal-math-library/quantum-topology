/-
Horizontal lifts of curves to the circle bundle of a Hermitian line bundle with connection.
-/
import Canon.Lemmas.Manifold.HermitianLineConnection.OfVectorBundle
import Canon.Lemmas.Manifold.HermitianLineConnection.Transport
import Canon.Lemmas.Manifold.HermitianLineConnection.UnitBundle.Sections

/-!
# Horizontal lifts to the circle bundle

A parallel field of unit vectors along a curve is a horizontal curve in the circle bundle.  So every
continuously differentiable curve has a horizontal lift.

* `Manifold.HermitianLineConnection.exists_isHorizontalAt`: the lift.
-/

open Bundle Set QuantumRep.SUn
open scoped Manifold ContDiff Topology InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.HermitianLineConnection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {B : HermitianLineConnection I M} {γ : ℝ → M}

/-- A vector of norm one in a line is a point of the circle bundle. -/
theorem exists_unitCoordinate_eq {x : M} {v : B.Line x} (hv : ‖v‖ = 1) :
    ∃ p : B.UnitBundle, p.proj = x ∧
      ∀ i, x ∈ B.domain i → (unitCoordinate i p : ℂ) = ⟪B.frame i x, v⟫_ℂ := by
  set j := B.core.indexAt x
  have hj : x ∈ B.domain j := B.core.mem_baseSet_at x
  let c : Circle := ⟨⟪B.frame j x, v⟫_ℂ, mem_sphere_zero_iff_norm.2 (by
    rw [norm_inner_frame hj, hv])⟩
  refine ⟨B.ofUnitCoordinate j (x, c), rfl, fun i hi => ?_⟩
  have h1 : unitCoordinate j (B.ofUnitCoordinate j (x, c)) = c := congrArg Prod.snd
    ((B.circleCore.localTriv j).toOpenPartialHomeomorph.right_inv
      ((B.circleCore.mem_localTriv_target j (x, c)).2 hj))
  have h2 : v = (c : ℂ) • B.frame j x :=
    (inner_smul_eq_of_finrank_eq_one (B.finrank_line x) (B.norm_frame j x hj) v).symm
  have h3 := coe_unitCoordinate_eq (p := B.ofUnitCoordinate j (x, c)) (i := j) (j := i) hj hi
  rw [h3, h1, h2, inner_smul_right, mul_comm]
  rfl

/-- **Horizontal lifts** of curves to the circle bundle exist. -/
theorem exists_isHorizontalAt (hγ : ContMDiff 𝓘(ℝ) I 1 γ) :
    ∃ c : ℝ → B.UnitBundle, (∀ t, (c t).proj = γ t) ∧
      ∀ t, IsHorizontalAt (I.prod (𝓡 1)) B.unitCovector c t := by
  obtain ⟨i₀, hi₀⟩ := B.exists_mem_domain (γ 0)
  obtain ⟨u, ⟨hu, hu0⟩, -⟩ := existsUnique_isParallel hγ 0 (B.frame i₀ (γ 0))
  have hu1 (t : ℝ) : ‖u t‖ = 1 := by
    have h1 : B.IsParallelOn γ univ u := fun t _ => hu t
    rw [h1.norm_eq hγ.continuous isOpen_univ ordConnected_univ (mem_univ t) (mem_univ 0), hu0,
      B.norm_frame i₀ _ hi₀]
  choose c hcγ hc using fun t => exists_unitCoordinate_eq (hu1 t)
  refine ⟨c, hcγ, fun t => ?_⟩
  obtain ⟨i, hi⟩ := B.exists_mem_domain (γ t)
  have hev : ∀ᶠ s in 𝓝 t, γ s ∈ B.domain i :=
    hγ.continuous.continuousAt.eventually ((B.isOpen_domain i).mem_nhds hi)
  have h0 : ⟪B.frame i (γ t), u t⟫_ℂ ≠ 0 := norm_ne_zero_iff.1 (by
    rw [norm_inner_frame hi, hu1]
    exact one_ne_zero)
  have hd : MDifferentiableAt 𝓘(ℝ) (I.prod (𝓡 1)) c t := by
    have h1 := ((contMDiffAt_ofUnitCoordinate (B := B)
      (q := (γ t, Circle.exp (Complex.arg ⟪B.frame i (γ t), u t⟫_ℂ))) hi).mdifferentiableAt
        (by simp)).comp t ((hγ.mdifferentiableAt (x := t) (by simp)).prodMk
          (((FurtherProofs.PropertyP.contMDiffAt_exp_arg h0).mdifferentiableAt (by simp)).comp t
            (hu t i hi).differentiableAt.mdifferentiableAt))
    refine h1.congr_of_eventuallyEq (hev.mono fun s hs => ?_)
    have h2 := ofUnitCoordinate_eq (p := c s) (i := i) ((hcγ s).symm ▸ hs)
    rw [hcγ s, ← Circle.exp_arg (unitCoordinate i (c s)), hc s i hs] at h2
    exact h2.symm
  refine ⟨hd, (unitCovector_apply _ _).trans ?_⟩
  -- both sides of the equation of parallel fields
  have h1 := mfderiv_unitCoordinate_comp hd (i := i) ((hcγ t).symm ▸ hi) (1 : ℝ)
  have h2 := (hu t i hi).congr_of_eventuallyEq (hev.mono fun s hs => hc s i hs)
  have h3 : ∀ γ' : ℝ → M, γ' = γ → (B.form i (γ' t) ![mfderiv 𝓘(ℝ) I γ' t (1 : ℝ)] : ℝ) =
      B.form i (γ t) ![mfderiv 𝓘(ℝ) I γ t (1 : ℝ)] := by
    rintro _ rfl
    rfl
  rw [mfderiv_eq_fderiv, hc t i hi, h3 _ (funext hcγ)] at h1
  have h4 := h1.symm.trans h2.deriv
  refine Complex.ofReal_injective (mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero h0) ?_)
  push_cast at h4 ⊢
  linear_combination h4

end Manifold.HermitianLineConnection
