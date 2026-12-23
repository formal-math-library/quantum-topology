import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Twist
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity

/-!
# Isometries near the identity

An isometry of hyperbolic three-space that moves each of four points by little is the Poincaré
extension of a matrix close to `1`: the orientation-reversing isometries and the matrices away
from `1` and `-1` form compact families, none of whose members fixes all four points.

## Main results

* `Canon.UpperHalfSpace3.exists_finset_forall_exists_eq_toIsometryEquiv`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups ComplexConjugate Matrix

namespace Canon.UpperHalfSpace3

/-- An isometry that fixes `(0, 1)`, `(0, 2)`, `(1, 1)` and `(i, 1)` is the identity. -/
theorem eq_self_of_fixes_frame {f : UpperHalfSpace3 → UpperHalfSpace3} (hf : Isometry f)
    (h₁ : f default = default) (h₂ : f (axisPoint 2 two_pos) = axisPoint 2 two_pos)
    (h₃ : f ⟨1, 1, one_pos⟩ = ⟨1, 1, one_pos⟩)
    (h₄ : f ⟨Complex.I, 1, one_pos⟩ = ⟨Complex.I, 1, one_pos⟩) (p : UpperHalfSpace3) :
    f p = p :=
  eq_of_dist_eq (by rw [← hf.dist_eq p, h₁]) (by rw [← hf.dist_eq p, h₂])
    (by rw [← hf.dist_eq p, h₃]) (by rw [← hf.dist_eq p, h₄])

/-- The conjugation is not a Poincaré extension. -/
theorem conjugation_ne_smul (g : SL(2, ℂ)) : ¬∀ p, conjugation p = g • p := by
  intro h
  obtain ⟨-, -, hb⟩ := smul_base_of_smul_height_eq (a := g) fun p => by rw [← h p]; rfl
  have h0 := hb ⟨0, 1, one_pos⟩
  have h1 := hb ⟨1, 1, one_pos⟩
  have h2 := hb ⟨Complex.I, 1, one_pos⟩
  simp only [← h, conjugation] at h0 h1 h2
  simp only [IsometryEquiv.coe_mk, Equiv.coe_fn_mk, map_zero, map_one, Complex.conj_I, mul_zero,
    zero_add, mul_one] at h0 h1 h2
  refine Complex.I_ne_zero ?_
  linear_combination (1 / 2 : ℂ) * ((1 - Complex.I) * h0 - h2 + Complex.I * h1)

/-- The squares of the entries of a matrix are bounded by its displacement of `(0, 1)`. -/
theorem norm_apply_sq_le (g : SL(2, ℂ)) (i j : Fin 2) :
    ‖g i j‖ ^ 2 ≤ 2 * Real.cosh (dist (g • (default : UpperHalfSpace3)) default) := by
  have h := trace_toHermitian_mul_adjugate (g • (default : UpperHalfSpace3)) default
  rw [toHermitian_smul, toHermitian_default, Matrix.adjugate_one, Matrix.mul_one,
    Matrix.mul_one] at h
  have h' := congrArg Complex.re h
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj,
    Matrix.conjTranspose_apply, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow] at h'
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
    nlinarith [sq_nonneg ‖g 0 0‖, sq_nonneg ‖g 0 1‖, sq_nonneg ‖g 1 0‖, sq_nonneg ‖g 1 1‖]

/-- An isometry close enough to the identity at finitely many fixed points is the Poincaré
extension of a matrix close to `1`. -/
theorem exists_finset_forall_exists_eq_toIsometryEquiv :
    ∃ S : Finset UpperHalfSpace3, ∀ O ∈ 𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ),
      ∃ ε > 0, ∀ f : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, (∀ p ∈ S, dist (f p) p < ε) →
        ∃ C : SL(2, ℂ), (C : Matrix (Fin 2) (Fin 2) ℂ) ∈ O ∧ f = toIsometryEquiv C := by
  classical
  set S : Finset UpperHalfSpace3 :=
    {default, axisPoint 2 two_pos, ⟨1, 1, one_pos⟩, ⟨Complex.I, 1, one_pos⟩}
  refine ⟨S, fun O hO => ?_⟩
  obtain ⟨U, hUO, hU, h1U⟩ := mem_nhds_iff.1 hO
  set R := Real.sqrt (2 * Real.cosh 1)
  let K : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
    (univ.pi fun _ => univ.pi fun _ => Metric.closedBall (0 : ℂ) R) ∩ {A | A.det = 1}
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _).inter_right
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let γ : K → SL(2, ℂ) := fun A => ⟨A.1, A.2.2⟩
  have hγ : ∀ i j, Continuous fun A : K => γ A i j :=
    fun i j => (continuous_apply_apply i j).comp continuous_subtype_val
  have hsum : ∀ c : UpperHalfSpace3 → UpperHalfSpace3,
      Continuous fun A : K => ∑ p ∈ S, dist (γ A • c p) p := fun c =>
    continuous_finsetSum _ fun p _ =>
      (continuous_smul_of_continuous_entries hγ continuous_const).dist continuous_const
  have hfix : ∀ {f : UpperHalfSpace3 → UpperHalfSpace3}, Isometry f →
      ∑ p ∈ S, dist (f p) p ≤ 0 → ∀ p, f p = p := fun {f} hf h0 => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => dist_nonneg).1
      (le_antisymm h0 (Finset.sum_nonneg fun p _ => dist_nonneg))
    simp [S] at h
    exact eq_self_of_fixes_frame hf h.1 h.2.1 h.2.2.1 h.2.2.2
  -- orientation-preserving isometries away from the identity
  let s : Set K := {A | A.1 ∈ Uᶜ ∧ -A.1 ∈ Uᶜ}
  have hs : IsCompact s := ((hU.isClosed_compl.preimage continuous_subtype_val).inter
    (hU.isClosed_compl.preimage continuous_subtype_val.neg)).isCompact
  obtain ⟨a, ha, hle⟩ := hs.exists_forall_le' (hsum id).continuousOn (a := 0) fun A hA => by
    refine lt_of_not_ge fun h0 => ?_
    rcases eq_one_or_eq_neg_one_of_forall_smul_eq
      (hfix (isometry_smul UpperHalfSpace3 (γ A)) h0) with h1 | h1
    · exact hA.1 ((show A.1 = 1 from congrArg Subtype.val h1).symm ▸ h1U)
    · exact hA.2 (by
        rw [show A.1 = -1 from (congrArg Subtype.val h1).trans
          (Matrix.SpecialLinearGroup.coe_neg 1), neg_neg]
        exact h1U)
  -- orientation-reversing isometries
  obtain ⟨b, hb, hle'⟩ := isCompact_univ.exists_forall_le'
      (hsum conjugation).continuousOn (a := 0) fun A _ => by
    refine lt_of_not_ge fun h0 => conjugation_ne_smul (γ A)⁻¹ fun p => ?_
    rw [eq_inv_smul_iff]
    exact hfix ((isometry_smul UpperHalfSpace3 (γ A)).comp conjugation.isometry) h0 p
  refine ⟨min 1 (min a b / 5), by positivity, fun f hf => ?_⟩
  obtain ⟨A, hA⟩ := exists_eq_smul_or_eq_smul_conjugation f.isometry
  have hd : dist (f default) default ≤ 1 :=
    ((hf default (by simp [S])).trans_le (min_le_left _ _)).le
  have hd' : dist (A • (default : UpperHalfSpace3)) default ≤ 1 := by
    rcases hA with hA | hA <;> rw [hA] at hd
    · exact hd
    · rwa [show conjugation (default : UpperHalfSpace3) = default from
        UpperHalfSpace3.ext (map_zero _) rfl] at hd
  have hAK : (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ K := by
    refine ⟨fun i _ j _ => mem_closedBall_zero_iff.2 ?_, A.2⟩
    refine Real.le_sqrt_of_sq_le ((norm_apply_sq_le A i j).trans ?_)
    gcongr 2 * ?_
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_one]
    exact hd'
  have hsmall : ∑ p ∈ S, dist (f p) p < min a b := by
    calc ∑ p ∈ S, dist (f p) p ≤ ∑ _p ∈ S, min a b / 5 :=
          Finset.sum_le_sum fun p hp => ((hf p hp).trans_le (min_le_right _ _)).le
      _ ≤ 4 * (min a b / 5) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast Finset.card_le_four
      _ < min a b := by linarith [lt_min ha hb]
  rcases hA with hA | hA
  · by_contra hne
    have hAs : (⟨A, hAK⟩ : K) ∈ s :=
      ⟨fun hin => hne ⟨A, hUO hin, IsometryEquiv.ext hA⟩,
        fun hin => hne ⟨-A, hUO (by rwa [Matrix.SpecialLinearGroup.coe_neg]),
          (IsometryEquiv.ext hA).trans (toIsometryEquiv_neg A).symm⟩⟩
    have h1 : a ≤ ∑ p ∈ S, dist (f p) p :=
      (hle _ hAs).trans_eq (Finset.sum_congr rfl fun p _ => by rw [hA]; rfl)
    linarith [min_le_left a b]
  · have h1 : b ≤ ∑ p ∈ S, dist (f p) p :=
      (hle' ⟨A, hAK⟩ (mem_univ _)).trans_eq (Finset.sum_congr rfl fun p _ => by rw [hA]; rfl)
    linarith [min_le_right a b]

end Canon.UpperHalfSpace3

end
