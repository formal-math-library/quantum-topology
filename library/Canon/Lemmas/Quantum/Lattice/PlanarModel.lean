/-
One-site fields and a rotating spin on the square lattice.
-/
import Canon.Lemmas.Quantum.Lattice.DiagonalGap
import Canon.Lemmas.Quantum.Lattice.IsingModel
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Models on the square lattice of qubits

Fields at single sites and the field with one spin rotating, whose unique gapped ground state
moves with the angle.

## Main results

* `Quantum.Lattice.PlanarModel.field_groundState`: the ground state of positive one-site fields.
* `Quantum.Lattice.PlanarModel.rotated_groundStates`,
  `Quantum.Lattice.PlanarModel.rotated_regular`: the rotating spin.
-/

open Filter Topology Set
open scoped ComplexOrder

namespace Quantum.Lattice.PlanarModel

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- The one-site term of weight `c Z` on every singleton `Z`: `c Z` times `diag (0, 1)`. -/
noncomputable def siteTerm (c : Finset (Fin 2 → ℤ) → ℝ) (Z : Finset (Fin 2 → ℤ)) :
    VolumeOp (fun _ => 2) Z :=
  diagonalOp Z (siteEnergy 2 c Z)

/-- The unit field: `diag (0, 1)` at every site. -/
noncomputable def field : ∀ Z : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) Z :=
  siteTerm fun _ => 1

/-- The term of weight `c` is `c` times the field. -/
theorem siteTerm_eq_smul (c : Finset (Fin 2 → ℤ) → ℝ) (Z : Finset (Fin 2 → ℤ)) :
    siteTerm c Z = c Z • field Z := by
  rw [← Complex.coe_smul (c Z) (field Z), field, siteTerm, siteTerm, diagonalOp, diagonalOp,
    ← map_smul]
  congr 1
  rw [← Matrix.diagonal_smul]
  congr 1
  funext u
  simp [siteEnergy]
  split_ifs <;> simp

/-- Away from single sites there is no field. -/
theorem field_eq_zero {Z : Finset (Fin 2 → ℤ)} (h : Z.card ≠ 1) : field Z = 0 := by
  refine opMatrix_injective ?_
  rw [field, siteTerm, opMatrix_diagonalOp]
  ext a b
  simp [siteEnergy, h, opMatrix]

/-- At a site the field is the matrix `diag (0, 1)`. -/
theorem field_singleton (p : Fin 2 → ℤ) :
    field {p} = productOp fun _ => (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  have key : ∀ w : ∀ _ : ({p} : Finset (Fin 2 → ℤ)), Fin 2,
      w = fun _ => w ⟨p, Finset.mem_singleton_self p⟩ := fun w =>
    funext fun i => congrArg w (Subtype.ext (Finset.mem_singleton.1 i.2))
  rw [opMatrix_site, field, siteTerm, opMatrix_diagonalOp, key u, key v]
  generalize u ⟨p, Finset.mem_singleton_self p⟩ = a
  generalize v ⟨p, Finset.mem_singleton_self p⟩ = b
  fin_cases a <;> fin_cases b <;> simp [siteEnergy, Matrix.diagonal_apply, funext_iff]
  exact ⟨p, rfl, rfl⟩

/-- The field has norm at most one, and one at every site. -/
theorem norm_field (Z : Finset (Fin 2 → ℤ)) : ‖field Z‖ ≤ 1 ∧ (Z.card = 1 → ‖field Z‖ = 1) := by
  have hi : field Z * field Z = field Z := by
    rw [field, siteTerm, diagonalOp, ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext u
    simp [siteEnergy]
    split_ifs <;> simp
  have hsa := isSelfAdjoint_diagonalOp Z (siteEnergy 2 (fun _ => 1) Z)
  have he : ‖field Z‖ = ‖field Z‖ * ‖field Z‖ := by
    have h : star (field Z) = field Z := hsa.star_eq
    rw [← CStarRing.norm_star_mul_self, h, hi]
  refine ⟨by nlinarith [norm_nonneg (field Z)], fun h => ?_⟩
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
  refine mul_left_cancel₀ (fun h0 => ?_) (he.symm.trans (mul_one _).symm)
  have h1 := congrArg (fun T => opMatrix (d := fun _ => 2) T (fun _ => 1) fun _ => 1)
    (norm_eq_zero.1 h0)
  simp only [field_singleton, opMatrix_site] at h1
  simp [opMatrix] at h1

/-- Positive constant fields have the all-zero state as their one ground state, with gap. -/
theorem field_groundState (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {ω : A →ₗ[ℂ] ℂ}
    (hω : IsVacuum ι ω) {c : Finset (Fin 2 → ℤ) → ℝ} {γ : ℝ} (hγ : 0 < γ) (hc : ∀ p, γ ≤ c {p}) :
    IsGappedGroundState ι (siteTerm c) ω γ ∧ ∀ φ, IsGroundState ι (siteTerm c) φ → φ = ω :=
  ⟨hω.isGappedGroundState_onSite hι hγ hc,
    fun _ h => hω.eq_of_isGroundState_onSite hι (fun p => hγ.trans_le (hc p)) h⟩

/-- A range of one: only single sites. -/
theorem card_ne_one_of_dist {Z : Finset (Fin 2 → ℤ)} (h : ∃ x ∈ Z, ∃ y ∈ Z,
    (1 : ℝ) ≤ Real.sqrt (((x 0 - y 0 : ℤ) : ℝ) ^ 2 + ((x 1 - y 1 : ℤ) : ℝ) ^ 2)) :
    Z.card ≠ 1 := by
  intro h1
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
  obtain ⟨x, hx, y, hy, hd⟩ := h
  rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hd
  norm_num at hd

/-- Fields without a common bound on the difference quotients: the weight at the site `(k, 0)`
is `2 + sin (k² s) / k²`, with derivative `cos (k² s)`. -/
noncomputable def wiggle (s : ℝ) (Z : Finset (Fin 2 → ℤ)) : VolumeOp (fun _ => 2) Z :=
  (2 + Real.sin (((∑ x ∈ Z, |x 0| : ℤ) + 1 : ℝ) ^ 2 * s) /
    ((∑ x ∈ Z, |x 0| : ℤ) + 1 : ℝ) ^ 2) • field Z

/-- The field with a scalar on every pair of sites. -/
noncomputable def spread (_ : ℝ) (Z : Finset (Fin 2 → ℤ)) : VolumeOp (fun _ => 2) Z :=
  field Z + ((if Z.card = 2 then 1 else 0 : ℝ) : ℂ) • 1

/-- The field with the spin at the origin turned by the angle `s`. -/
noncomputable def rotated (s : ℝ) (Z : Finset (Fin 2 → ℤ)) : VolumeOp (fun _ => 2) Z :=
  if Z = {![0, 0]} then
    (Real.cos s • 1 + Real.sin s • productOp fun _ => turn) * field Z *
      (Real.cos s • 1 - Real.sin s • productOp fun _ => turn)
  else field Z

/-- The rotated fields are self-adjoint, of range one, continuously differentiable, bounded with
their derivatives, with uniformly convergent difference quotients. -/
theorem rotated_regular (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    (∀ s Z, IsSelfAdjoint (rotated s Z)) ∧
    (∀ s (Z : Finset (Fin 2 → ℤ)), (∃ x ∈ Z, ∃ y ∈ Z,
      (1 : ℝ) ≤ Real.sqrt (((x 0 - y 0 : ℤ) : ℝ) ^ 2 + ((x 1 - y 1 : ℤ) : ℝ) ^ 2)) →
        rotated s Z = 0) ∧
    (∀ Z, ContDiffOn ℝ 1 (fun s => rotated s Z) (Icc 0 1)) ∧
    (∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ Z,
      ‖rotated s Z‖ + Z.card * ‖derivWithin (fun r => rotated r Z) (Icc 0 1) s‖ ≤ C) ∧
    ∀ δ > 0, ∃ ε > 0, ∀ Z, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≠ t → |s - t| < ε →
      ‖(s - t)⁻¹ • (rotated s Z - rotated t Z) -
        derivWithin (fun r => rotated r Z) (Icc 0 1) t‖ ≤ δ := by
  classical
  have := nontrivial hι
  obtain ⟨hJ2, hJs⟩ := turn_mul
  set J := atSite ι ![0, 0] turn with hJ
  have hJ2' : J * J = -1 := by rw [hJ, atSite_mul, hJ2, atSite_neg, atSite_one]
  have hJs' : star J = -J := by rw [hJ, star_atSite, hJs, atSite_neg]
  have hJn : ‖J‖ = 1 := CStarRing.norm_of_mem_unitary
    (Unitary.mem_iff.2 (by constructor <;> simp [hJs', hJ2']))
  set u : ℝ → A := fun s => Real.cos s • 1 + Real.sin s • J with hu
  have hus : ∀ s, star (u s) = Real.cos s • 1 - Real.sin s • J := fun s => by
    simp [hu, hJs', sub_eq_add_neg]
  have huu : ∀ s, star (u s) * u s = 1 ∧ u s * star (u s) = 1 := fun s => by
    have hcs : Real.cos s * Real.cos s + Real.sin s * Real.sin s = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq s]
    rw [hus, hu]
    constructor <;>
    · simp only [sub_mul, mul_sub, mul_add, add_mul, smul_mul_smul_comm, one_mul, mul_one, hJ2',
        smul_neg, mul_comm (Real.sin s) (Real.cos s)]
      conv_rhs => rw [← one_smul ℝ (1 : A), ← hcs, add_smul]
      abel
  set e : ℝ → A ≃⋆ₐ[ℂ] A := fun s =>
    Unitary.conjStarAlgAut ℂ A ⟨u s, Unitary.mem_iff.2 (huu s)⟩ with he
  have heu : ∀ s a, e s a = u s * a * star (u s) := fun _ _ => rfl
  have hesymm : ∀ s a, (e s).symm a = star (u s) * a * u s := fun s a => by
    refine EquivLike.injective (e s) ?_
    rw [StarAlgEquiv.apply_symm_apply, heu, mul_assoc, mul_assoc, mul_assoc, (huu s).2, mul_one,
      ← mul_assoc, (huu s).2, one_mul]
  have hmap : ∀ (r : ℝ) {X : Finset (Fin 2 → ℤ)} (x : VolumeOp (fun _ => 2) X),
      ι X (r • x) = r • ι X x := fun r X x => by
    rw [show r • x = (r : ℂ) • x from
      ContinuousLinearMap.ext fun v => (Complex.coe_smul r (x v)).symm, map_smul, Complex.coe_smul]
  have hterm : ∀ s Z, e s (ι Z (field Z)) = ι Z (rotated s Z) := fun s Z => by
    rw [heu, rotated]
    split_ifs with hZ
    · subst hZ
      rw [hus]
      simp [hu, hJ, atSite, hmap]
    · rcases eq_or_ne Z.card 1 with h | h
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
        have hp : p ≠ ![0, 0] := fun hp => hZ (by rw [hp])
        have hc : Commute (u s) (ι {p} (field {p})) :=
          ((Commute.one_left _).smul_left _).add_left ((hι.commute_apply
            (Finset.disjoint_singleton.2 hp.symm) _ _).smul_left _)
        rw [hc.eq, mul_assoc, (huu s).2, mul_one]
      · rw [field_eq_zero h]
        simp
  have hloc : ∀ s (X : Finset (Fin 2 → ℤ)) (a : VolumeOp (fun _ => 2) X), ∃ (Y : _) (b : _),
      u s * ι X a * star (u s) = ι Y b ∧
        ∃ c, star (u s) * ι X a * u s = ι Y c := fun s X a => by
    let w := includeOp (Finset.subset_union_right (s₁ := X) (s₂ := {![(0 : ℤ), (0 : ℤ)]}))
      (Real.cos s • 1 + Real.sin s • productOp (d := fun _ => 2) fun _ => turn)
    have hw : ι (X ∪ {![0, 0]}) w = u s := by
      rw [hι.apply_includeOp]
      simp [hu, hJ, atSite, hmap]
    exact ⟨X ∪ {![0, 0]}, w * includeOp Finset.subset_union_left a * star w,
      by rw [map_mul, map_mul, map_star, hw, hι.apply_includeOp],
      star w * includeOp Finset.subset_union_left a * w,
      by rw [map_mul, map_mul, map_star, hw, hι.apply_includeOp]⟩
  have hsa : ∀ s Z, IsSelfAdjoint (rotated s Z) := fun s Z => by
    refine hι.injective Z ?_
    rw [map_star, ← hterm, ← map_star, ← map_star (ι Z),
      show star (field Z) = field Z from (isSelfAdjoint_diagonalOp Z _).star_eq]
  have hcd : ∀ Z, ContDiff ℝ 1 fun s => rotated s Z := fun Z => by
    unfold rotated
    split_ifs
    · fun_prop
    · exact contDiff_const
  have hconst : ∀ Z, Z ≠ {![0, 0]} → (fun s => rotated s Z) = fun _ => field Z := fun Z hZ =>
    funext fun s => if_neg hZ
  set D : ℝ → VolumeOp (fun _ => 2) {![(0 : ℤ), (0 : ℤ)]} :=
    fun s => derivWithin (fun r => rotated r {![0, 0]}) (Icc 0 1) s with hD
  have hDc : ContinuousOn D (Icc 0 1) :=
    (hcd _).contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hDc
  obtain ⟨K', hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd {![(0 : ℤ), (0 : ℤ)]}).continuous.continuousOn (s := Icc (0 : ℝ) 1)
  refine ⟨hsa, fun s Z h => ?_, fun Z => (hcd Z).contDiffOn,
    ⟨max 1 (K' + K), fun s hs Z => ?_⟩, fun δ hδ => ?_⟩
  · rw [rotated, if_neg (fun h0 => card_ne_one_of_dist h (by rw [h0]; rfl)),
      field_eq_zero (card_ne_one_of_dist h)]
  · rcases eq_or_ne Z {![0, 0]} with rfl | hZ
    · refine le_trans ?_ (le_max_right _ _)
      rw [Finset.card_singleton, Nat.cast_one, one_mul]
      exact add_le_add (hK' s hs) (hK s hs)
    · rw [hconst Z hZ, congrFun (hconst Z hZ) s, derivWithin_fun_const, Pi.zero_apply, norm_zero,
        mul_zero, add_zero]
      exact (norm_field Z).1.trans (le_max_left _ _)
  · obtain ⟨ε, hε, hU⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hDc) δ hδ
    refine ⟨ε, hε, fun Z s hs t ht hst hlt => ?_⟩
    rcases eq_or_ne Z {![0, 0]} with rfl | hZ
    · have hsub : uIcc t s ⊆ Icc (0 : ℝ) 1 := (convex_Icc 0 1).ordConnected.uIcc_subset ht hs
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => rotated r {![(0 : ℤ), (0 : ℤ)]} - r • D t) (f' := fun r => D r - D t)
        (s := uIcc t s) (C := δ) (fun r hr => ?_) (fun r hr => ?_) (convex_uIcc t s)
        left_mem_uIcc right_mem_uIcc
      · have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
        rw [show (s - t)⁻¹ • (rotated s {![(0 : ℤ), (0 : ℤ)]} - rotated t {![(0 : ℤ), (0 : ℤ)]}) -
            derivWithin (fun r => rotated r {![(0 : ℤ), (0 : ℤ)]}) (Icc 0 1) t =
          (s - t)⁻¹ • (rotated s {![(0 : ℤ), (0 : ℤ)]} - s • D t -
            (rotated t {![(0 : ℤ), (0 : ℤ)]} - t • D t)) by
              rw [hD]; match_scalars <;> (field_simp; try ring),
          norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hst')]
        linarith
      · have h1 := ((hcd {![(0 : ℤ), (0 : ℤ)]}).differentiable one_ne_zero r).differentiableWithinAt
          (s := Icc (0 : ℝ) 1) |>.hasDerivWithinAt
        simpa using (h1.mono hsub).fun_sub ((hasDerivWithinAt_id r _).smul_const (D t))
      · rw [← dist_eq_norm]
        refine (hU r (hsub hr) t ht ?_).le
        rw [Real.dist_eq]
        exact (Set.abs_sub_left_of_mem_uIcc hr).trans_lt hlt
    · rw [hconst Z hZ, derivWithin_fun_const, congrFun (hconst Z hZ) s, congrFun (hconst Z hZ) t]
      simpa using hδ.le

/-- The rotated ground states: gapped, the only ones, differentiable in the angle with a derivative
bounded by the norm, and moving: the value at `σ^x` of the origin starts with derivative `2`. -/
theorem rotated_groundStates (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ φ : ℝ → A →ₗ[ℂ] ℂ,
      (∀ s, IsGappedGroundState ι (rotated s) (φ s) 1 ∧
        ∀ ψ, IsGroundState ι (rotated s) ψ → ψ = φ s) ∧
      (∀ a s, ∃ D : ℂ, HasDerivAt (fun r => φ r a) D s ∧ ‖D‖ ≤ 8 * ‖a‖) ∧
      HasDerivAt (fun r => φ r (atSite ι ![0, 0] sx)) 2 0 := by
  classical
  have := nontrivial hι
  obtain ⟨hJ2, hJs⟩ := turn_mul
  set J := atSite ι ![0, 0] turn with hJ
  have hJ2' : J * J = -1 := by rw [hJ, atSite_mul, hJ2, atSite_neg, atSite_one]
  have hJs' : star J = -J := by rw [hJ, star_atSite, hJs, atSite_neg]
  have hJn : ‖J‖ = 1 := CStarRing.norm_of_mem_unitary
    (Unitary.mem_iff.2 (by constructor <;> simp [hJs', hJ2']))
  set u : ℝ → A := fun s => Real.cos s • 1 + Real.sin s • J with hu
  have hus : ∀ s, star (u s) = Real.cos s • 1 - Real.sin s • J := fun s => by
    simp [hu, hJs', sub_eq_add_neg]
  have huu : ∀ s, star (u s) * u s = 1 ∧ u s * star (u s) = 1 := fun s => by
    have hcs : Real.cos s * Real.cos s + Real.sin s * Real.sin s = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq s]
    rw [hus, hu]
    constructor <;>
    · simp only [sub_mul, mul_sub, mul_add, add_mul, smul_mul_smul_comm, one_mul, mul_one, hJ2',
        smul_neg, mul_comm (Real.sin s) (Real.cos s)]
      conv_rhs => rw [← one_smul ℝ (1 : A), ← hcs, add_smul]
      abel
  set e : ℝ → A ≃⋆ₐ[ℂ] A := fun s =>
    Unitary.conjStarAlgAut ℂ A ⟨u s, Unitary.mem_iff.2 (huu s)⟩ with he
  have heu : ∀ s a, e s a = u s * a * star (u s) := fun _ _ => rfl
  have hesymm : ∀ s a, (e s).symm a = star (u s) * a * u s := fun s a => by
    refine EquivLike.injective (e s) ?_
    rw [StarAlgEquiv.apply_symm_apply, heu, mul_assoc, mul_assoc, mul_assoc, (huu s).2, mul_one,
      ← mul_assoc, (huu s).2, one_mul]
  have hmap : ∀ (r : ℝ) {X : Finset (Fin 2 → ℤ)} (x : VolumeOp (fun _ => 2) X),
      ι X (r • x) = r • ι X x := fun r X x => by
    rw [show r • x = (r : ℂ) • x from
      ContinuousLinearMap.ext fun v => (Complex.coe_smul r (x v)).symm, map_smul, Complex.coe_smul]
  have hterm : ∀ s Z, e s (ι Z (field Z)) = ι Z (rotated s Z) := fun s Z => by
    rw [heu, rotated]
    split_ifs with hZ
    · subst hZ
      rw [hus]
      simp [hu, hJ, atSite, hmap]
    · rcases eq_or_ne Z.card 1 with h | h
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
        have hp : p ≠ ![0, 0] := fun hp => hZ (by rw [hp])
        have hc : Commute (u s) (ι {p} (field {p})) :=
          ((Commute.one_left _).smul_left _).add_left ((hι.commute_apply
            (Finset.disjoint_singleton.2 hp.symm) _ _).smul_left _)
        rw [hc.eq, mul_assoc, (huu s).2, mul_one]
      · rw [field_eq_zero h]
        simp
  have hloc : ∀ s (X : Finset (Fin 2 → ℤ)) (a : VolumeOp (fun _ => 2) X), ∃ (Y : _) (b : _),
      u s * ι X a * star (u s) = ι Y b ∧
        ∃ c, star (u s) * ι X a * u s = ι Y c := fun s X a => by
    let w := includeOp (Finset.subset_union_right (s₁ := X) (s₂ := {![(0 : ℤ), (0 : ℤ)]}))
      (Real.cos s • 1 + Real.sin s • productOp (d := fun _ => 2) fun _ => turn)
    have hw : ι (X ∪ {![0, 0]}) w = u s := by
      rw [hι.apply_includeOp]
      simp [hu, hJ, atSite, hmap]
    exact ⟨X ∪ {![0, 0]}, w * includeOp Finset.subset_union_left a * star w,
      by rw [map_mul, map_mul, map_star, hw, hι.apply_includeOp],
      star w * includeOp Finset.subset_union_left a * w,
      by rw [map_mul, map_mul, map_star, hw, hι.apply_includeOp]⟩
  have hsa : ∀ s Z, IsSelfAdjoint (rotated s Z) := fun s Z => by
    refine hι.injective Z ?_
    rw [map_star, ← hterm, ← map_star, ← map_star (ι Z),
      show star (field Z) = field Z from (isSelfAdjoint_diagonalOp Z _).star_eq]
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  have hg := field_groundState hι hω (c := fun _ => 1) one_pos fun _ => le_rfl
  have hexp : ∀ a, (fun r => (ω.comp (e r).symm.toAlgEquiv.toLinearMap) a) = fun r =>
      ((Real.cos r * Real.cos r : ℝ) : ℂ) * ω a +
        ((Real.cos r * Real.sin r : ℝ) : ℂ) * (ω (a * J) - ω (J * a)) -
        ((Real.sin r * Real.sin r : ℝ) : ℂ) * ω (J * a * J) := fun a => by
    funext r
    change ω ((e r).symm a) = _
    rw [hesymm, hus, hu]
    simp only [← Complex.coe_smul, mul_add, sub_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, map_add, map_sub, map_smul,
      smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    ring
  have huniq : ∀ s φ, IsGroundState ι (rotated s) φ →
      φ = ω.comp (e s).symm.toAlgEquiv.toLinearMap := fun s φ hφ => by
    have h := hφ.map (e s).symm (fun Z => isSelfAdjoint_diagonalOp Z _)
      (fun Z => (EquivLike.injective (e s))
        (by rw [StarAlgEquiv.apply_symm_apply]; exact (hterm s Z).symm))
      fun X a => by
        obtain ⟨Y, b, hb, -⟩ := hloc s X a
        exact ⟨Y, b, (heu s _).trans hb⟩
    refine LinearMap.ext fun a => ?_
    have := LinearMap.congr_fun (hg.2 _ h) ((e s).symm a)
    change φ (e s ((e s).symm a)) = _ at this
    rwa [StarAlgEquiv.apply_symm_apply] at this
  refine ⟨fun s => ω.comp (e s).symm.toAlgEquiv.toLinearMap, fun s => ⟨?_, huniq s⟩,
    fun a s => ?_, ?_⟩
  · refine hg.1.map (e s) (hsa s) (hterm s) (fun X a => ?_) (huniq s)
    obtain ⟨Y, -, -, c, hc⟩ := hloc s X a
    exact ⟨Y, c, (hesymm s _).trans hc⟩
  · rw [hexp]
    have hc := (Real.hasDerivAt_cos s).ofReal_comp
    have hsn := (Real.hasDerivAt_sin s).ofReal_comp
    refine ⟨_, (by
      simpa only [Complex.ofReal_mul] using (((hc.fun_mul hc).mul_const (ω a)).fun_add
        ((hc.fun_mul hsn).mul_const (ω (a * J) - ω (J * a)))).fun_sub
        ((hsn.fun_mul hsn).mul_const (ω (J * a * J)))), ?_⟩
    have hn := hω.isState.norm_apply_le
    have h1 : ‖ω (a * J) - ω (J * a)‖ ≤ 2 * ‖a‖ := by
      have := (hn (a * J)).trans (norm_mul_le _ _)
      have := (hn (J * a)).trans (norm_mul_le _ _)
      have := norm_sub_le (ω (a * J)) (ω (J * a))
      rw [hJn] at *
      linarith
    have h2 : ‖ω (J * a * J)‖ ≤ ‖a‖ := by
      refine (hn _).trans ((norm_mul_le _ _).trans ?_)
      have := norm_mul_le J a
      rw [hJn] at *
      linarith
    have hbs := Real.abs_sin_le_one s
    have hbc := Real.abs_cos_le_one s
    refine (norm_sub_le _ _).trans (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
    simp only [norm_mul, Complex.ofReal_neg]
    have e1 : ‖(-(Real.sin s : ℂ)) * Real.cos s + Real.cos s * -(Real.sin s : ℂ)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (Real.sin s), abs_nonneg (Real.cos s)]
    have e2 : ‖(-(Real.sin s : ℂ)) * Real.sin s + Real.cos s * (Real.cos s : ℂ)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (Real.sin s), abs_nonneg (Real.cos s)]
    have e3 : ‖(Real.cos s : ℂ) * Real.sin s + Real.sin s * (Real.cos s : ℂ)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (Real.sin s), abs_nonneg (Real.cos s)]
    calc _ ≤ 2 * ‖a‖ + 2 * (2 * ‖a‖) + 2 * ‖a‖ := add_le_add (add_le_add
          (mul_le_mul e1 (hn a) (norm_nonneg _) zero_le_two)
          (mul_le_mul e2 h1 (norm_nonneg _) zero_le_two))
          (mul_le_mul e3 h2 (norm_nonneg _) zero_le_two)
      _ ≤ _ := by linarith [norm_nonneg a]
  · have h := ((((Real.hasDerivAt_cos 0).ofReal_comp.fun_mul
      (Real.hasDerivAt_cos 0).ofReal_comp).mul_const (ω (atSite ι ![0, 0] sx))).fun_add
      (((Real.hasDerivAt_cos 0).ofReal_comp.fun_mul (Real.hasDerivAt_sin 0).ofReal_comp).mul_const
        (ω (atSite ι ![0, 0] sx * J) - ω (J * atSite ι ![0, 0] sx)))).fun_sub
      (((Real.hasDerivAt_sin 0).ofReal_comp.fun_mul (Real.hasDerivAt_sin 0).ofReal_comp).mul_const
        (ω (J * atSite ι ![0, 0] sx * J)))
    have h2 : ω (atSite ι ![0, 0] sx * J) - ω (J * atSite ι ![0, 0] sx) = 2 := by
      rw [hJ, atSite_mul, atSite_mul, atSite, atSite, hω.apply_local, hω.apply_local, opMatrix_site,
        opMatrix_site]
      norm_num [sx, turn, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hexp]
    simp only [Complex.ofReal_mul]
    simpa [h2] using h

end Quantum.Lattice.PlanarModel
