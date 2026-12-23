/-
Spaces of residual fields between two others.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.ShearedSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.DualClasses
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.SplittingKernel

/-!
# Spaces of residual fields between two others

A splitting along a reduction of `W` to `W'` gives a basis of the coefficient vectors of `W`: those
of the coordinates of `W'`, vectors `u` and their differentials.  The coordinates of `W'` with any
of the pairs `u`, `du` are the coordinates of a space of residual fields, which is a smaller one
than `W` and a larger one than `W'`.

## Main definitions

* `QuantisationTheory.BVBFV.Splitting.pairSpace`: this space.

## Main results

* `QuantisationTheory.BVBFV.exists_isResidualReduction_of_pairs`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Manifold Manifold.LocalCohomology Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The forms of a space of residual fields are a complex with a propagator. -/
theorem isPropagatedComplex (W : ResidualSpace P) :
    IsPropagatedComplex W.chi W.chiDual W.differential W.propagator := by
  have h : ∀ r s, pairingShear W.chi W.chiDual r s = 0 := fun r s => by
    rw [pairingShear]
    by_cases hd : W.deg r = W.deg s
    · by_cases e : r = s
      · rw [(W.duality r s hd).1 e, if_pos e, sub_self]
      · rw [(W.duality r s hd).2 e, if_neg e, sub_self]
    · have := W.deg_le r
      rw [P.wedgeIntegral_eq_zero_of_ne (by omega), if_neg fun e => hd (congrArg _ e), sub_self]
  exact {
    deg_le := W.deg_le
    differential_eq_zero := W.differential_eq_zero
    extDeriv_fst := W.extDeriv_chi
    extDeriv_snd := W.extDeriv_chiDual
    shear_shear r t := by simp [h]
    shear_differential s t := by simp [h]
    differential_shear r s := by simp [h]
    smooth_propagator := W.smooth_propagator
    propagator_aPart := W.propagator_aPart
    propagator_bPart := W.propagator_bPart
    extDeriv_propagator := W.extDeriv_propagator
    propagator_sphere := W.propagator_sphere }

section Periods

variable {R R' : Type} [Fintype R] [Fintype R'] {deg : R → ℕ} {deg' : R' → ℕ}
  {χ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg r)}
  {ψ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg r)}
  {χ' : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg' r)}
  {ψ' : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg' r)}
  {D : R → R → ℝ} {D' : R' → R' → ℝ} {η : P.PairForm n}

/-- **Dual families with the periods of a complex with a propagator have a propagator.** -/
theorem IsPropagatedComplex.exists_isPropagatedComplex (h : IsPropagatedComplex χ ψ D η)
    (hle : ∀ r, deg' r ≤ n + 1)
    (hdual : ∀ r s, pairingShear χ' ψ' r s = 0)
    (hD : ∀ r t, deg' t ≠ deg' r + 1 → D' r t = 0)
    (hχ : ∀ r x (w : Fin (deg' r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (χ' r).1 x w =
        ∑ t, D' r t * wedgeValue [⟨deg' t, (χ' t).1 x⟩] w)
    (hψ : ∀ t x (w : Fin (n + 1 - deg' t + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (ψ' t).1 x w =
        ∑ r, (-1) ^ (n + 1 + deg' r) * D' r t * wedgeValue [⟨n + 1 - deg' r, (ψ' r).1 x⟩] w)
    (hper : ∀ (i j : ℕ) (θ : P.closedB i) (φ : P.closedA j),
      ∑ r, P.wedgeIntegral θ.1.1 (χ r).1 * P.wedgeIntegral (ψ r).1 φ.1.1 =
        ∑ r, P.wedgeIntegral θ.1.1 (χ' r).1 * P.wedgeIntegral (ψ' r).1 φ.1.1) :
    ∃ η', IsPropagatedComplex χ' ψ' D' η' := by
  obtain ⟨γ, hγ, hγd, hγa, hγb⟩ :=
    h.exists_kernelChange hle (extDeriv_familyKernel χ' ψ' hD hle hχ hψ) hper
  exact ⟨η - γ, {
    deg_le := hle
    differential_eq_zero := hD
    extDeriv_fst := hχ
    extDeriv_snd := hψ
    shear_shear r t := by simp [hdual]
    shear_differential s t := by simp [hdual]
    differential_shear r s := by simp [hdual]
    smooth_propagator := h.smooth_propagator.sub (isSmoothOnTwoPoints_of_isSmoothForm hγ)
    propagator_aPart z hz y hne u w := (congrArg₂ (· - ·) (h.propagator_aPart z hz y hne u w)
      (hγa z hz y u w)).trans (sub_zero _)
    propagator_bPart z hz x hne u w := (congrArg₂ (· - ·) (h.propagator_bPart z hz x hne u w)
      (hγb z hz x u w)).trans (sub_zero _)
    extDeriv_propagator x hx w := (DFunLike.congr_fun (h.extDeriv_sub_kernelChange hγ hγd hx)
      w).trans (productSum_apply _ _ _ _ x w)
    propagator_sphere y hy := tendsto_integral_spherePair_sub h.smooth_propagator hγ hy
      (h.propagator_sphere y hy) }⟩

end Periods


variable {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

/-- The integral against a form of the `A`-fields in coefficients. -/
theorem wedgeIntegral_formA {p q : ℕ}
    (θ : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart p) {a : W.Res → ℝ}
    (ha : IsHomogeneous W q a) :
    P.wedgeIntegral θ.1 (formA W q a).1 = ∑ r, a r * P.wedgeIntegral θ.1 (W.chi r).1 := by
  show integralForm q p θ (formA W q a) = _
  simp only [formA, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : W.deg r = q
  · subst hr
    rw [chiTerm, dif_pos rfl]
    rfl
  · rw [ha r hr, zero_mul, zero_mul]

/-- The integral against a form of the `B`-fields in coefficients. -/
theorem wedgeIntegral_formB {p q : ℕ}
    (φ : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p) {b : W.Res → ℝ}
    (hb : ∀ r, n + 1 - W.deg r ≠ q → b r = 0) :
    P.wedgeIntegral (formB W q b).1 φ.1 = ∑ r, b r * P.wedgeIntegral (W.chiDual r).1 φ.1 := by
  show integralForm p q (formB W q b) φ = _
  simp only [formB, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval, map_sum, map_smul, smul_eq_mul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : n + 1 - W.deg r = q
  · subst hr
    rw [chiDualTerm, dif_pos rfl]
    rfl
  · rw [hb r hr, zero_mul, zero_mul]

/-- The differential of `W'` and of pairs `u`, `du`. -/
def extendedDifferential (W' : ResidualSpace P) (J : Type) : W'.Res ⊕ J ⊕ J → W'.Res ⊕ J ⊕ J → ℝ
  | .inl t, .inl u => W'.differential t u
  | .inr (.inl u), .inr (.inr v) => if u = v then 1 else 0
  | _, _ => 0

/-- The matrix of the coordinates of `W'` among those of `W'` and of pairs. -/
def coordinateMatrix (W' : ResidualSpace P) (J : Type) (_ : Bool) (t : W'.Res) :
    W'.Res ⊕ J ⊕ J → ℝ :=
  Sum.elim (fun u => if t = u then 1 else 0) 0

namespace Splitting

variable (S : Splitting W W' M) {J : Type} (j : J ↪ S.Index)

/-- The basis vectors of the coordinates of `W'` and of some of the pairs. -/
def pairIndex : W'.Res ⊕ J ⊕ J ↪ W'.Res ⊕ S.Index ⊕ S.Index :=
  (Function.Embedding.refl _).sumMap (j.sumMap j)

/-- The forms of the `A`-fields of these basis vectors. -/
def pairChi (i : W'.Res ⊕ J ⊕ J) : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart
    (S.basisDegree (S.pairIndex j i)) :=
  formA W _ (S.basis (S.pairIndex j i))

/-- The forms of the `B`-fields of the dual vectors. -/
def pairChiDual (i : W'.Res ⊕ J ⊕ J) : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart
    (n + 1 - S.basisDegree (S.pairIndex j i)) :=
  formB W _ (S.dual (S.pairIndex j i))

/-- The matrix of the basis vectors of the pairs. -/
def pairMatrix (k : Bool) (i : W'.Res ⊕ J ⊕ J) : W.Res → ℝ :=
  bif k then S.basis (S.pairIndex j i) else S.dual (S.pairIndex j i)

variable (hM : IsResidualReduction W W' M)
include hM

/-- The degrees are at most the dimension. -/
theorem basisDegree_le (g : W'.Res ⊕ S.Index ⊕ S.Index) : S.basisDegree g ≤ n + 1 := by
  obtain ⟨τ, hτ⟩ := S.exists_matching hM
  exact hτ g ▸ W.deg_le _

/-- The transposed differential kills the dual vectors of the first members of the pairs. -/
theorem differentialB_dual_inl (u : S.Index) :
    differentialB W (S.dual (Sum.inr (Sum.inl u))) = 0 := by
  rw [← S.differentialB_dual hM u]
  funext r
  simp only [differentialB_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun t _ => by rw [← Finset.sum_mul, differential_comp, zero_mul]

variable [Fintype J]

/-- The differential of the basis vectors. -/
theorem differentialA_pair (i : W'.Res ⊕ J ⊕ J) :
    differentialA W (S.basis (S.pairIndex j i)) =
      ∑ k, extendedDifferential W' J i k • S.basis (S.pairIndex j k) := by
  rcases i with t | u | u
  · refine (congrArg _ (S.basis_inl t)).trans ((differentialA_image_single hM t).trans ?_)
    simp [extendedDifferential, pairIndex, S.basis_inl]
  · refine (S.differential_basis _).trans ?_
    simp [extendedDifferential, pairIndex]
  · refine (congrArg _ (S.differential_basis _).symm).trans
      ((differentialA_differentialA _ _).trans ?_)
    simp [extendedDifferential]

/-- The transposed differential of the dual vectors. -/
theorem differentialB_pair (k : W'.Res ⊕ J ⊕ J) :
    differentialB W (S.dual (S.pairIndex j k)) =
      ∑ i, extendedDifferential W' J i k • S.dual (S.pairIndex j i) := by
  have hinl : ∀ t, S.dual (Sum.inl t) = M false t := fun t => funext fun r => S.coord_inl t r
  rcases k with t | u | u
  · refine (congrArg _ (hinl t)).trans ((differentialB_image_single hM t).trans ?_)
    funext r
    simp [extendedDifferential, pairIndex, hinl]
  · refine (S.differentialB_dual_inl hM _).trans ?_
    simp [extendedDifferential]
  · refine (S.differentialB_dual hM _).trans ?_
    simp [extendedDifferential, pairIndex]

/-- **The periods of the forms of the pairs** are those of the space. -/
theorem sum_wedgeIntegral_pair {p q : ℕ} (θ : P.closedB p) (φ : P.closedA q) :
    ∑ r, P.wedgeIntegral θ.1.1 (W.chi r).1 * P.wedgeIntegral (W.chiDual r).1 φ.1.1 =
      ∑ i, P.wedgeIntegral θ.1.1 (S.pairChi j i).1 *
        P.wedgeIntegral (S.pairChiDual j i).1 φ.1.1 := by
  set a : W.Res → ℝ := fun r => P.wedgeIntegral θ.1.1 (W.chi r).1
  set b : W.Res → ℝ := fun r => P.wedgeIntegral (W.chiDual r).1 φ.1.1
  have ha : ∀ u, ∑ r, S.basis (.inr (.inr u)) r * a r = 0 := fun u => by
    rw [← (isPropagatedComplex W).sum_boundary_mul_wedgeIntegral θ (S.basis (.inr (.inl u))),
      ← S.differential_basis]
    exact Finset.sum_congr rfl fun r _ => by rw [differentialA_apply]
  have hb : ∀ u, ∑ r, S.dual (.inr (.inl u)) r * b r = 0 := fun u => by
    rw [← S.differentialB_dual hM u]
    simp only [differentialB_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← mul_zero (S.dual (.inr (.inr u)) s),
      ← (isPropagatedComplex W).sum_wedgeIntegral_mul φ s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hA : ∀ i, P.wedgeIntegral θ.1.1 (S.pairChi j i).1 =
      ∑ r, S.basis (S.pairIndex j i) r * a r := fun i =>
    wedgeIntegral_formA θ.1 (S.isHomogeneous_basis hM _)
  have hB : ∀ i, P.wedgeIntegral (S.pairChiDual j i).1 φ.1.1 =
      ∑ r, S.dual (S.pairIndex j i) r * b r := fun i =>
    wedgeIntegral_formB φ.1 fun r hr => S.isHomogeneous_dual hM _ r fun e => hr (by rw [e])
  have hfull : ∑ r, a r * b r =
      ∑ g, (∑ r, S.basis g r * a r) * ∑ r, S.dual g r * b r := by
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    have h : ∀ s, ∑ g, S.basis g r * a r * (S.dual g s * b s) =
        (if r = s then 1 else 0) * (a r * b s) := fun s => by
      rw [← S.sum_basis_mul_dual_index, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by ring
    simp [h]
  rw [hfull, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [hA, hB]
  simp [pairIndex, ha, hb]

omit [Fintype J] in
/-- The forms of the pairs are dual. -/
theorem pairingShear_pair (r s : W'.Res ⊕ J ⊕ J) :
    pairingShear (S.pairChi j) (S.pairChiDual j) r s = 0 := by
  have key : P.wedgeIntegral (S.pairChiDual j r).1 (S.pairChi j s).1 =
      if S.pairIndex j r = S.pairIndex j s then 1 else 0 := by
    by_cases h : S.basisDegree (S.pairIndex j r) = S.basisDegree (S.pairIndex j s)
    · rw [pairChiDual, h]
      exact (wedgeIntegral_form W (S.basisDegree_le hM _) _ _ (S.isHomogeneous_basis hM _)).trans
        (S.sum_dual_mul_basis _ _)
    · have := S.basisDegree_le hM (S.pairIndex j r)
      rw [P.wedgeIntegral_eq_zero_of_ne (by omega), if_neg fun e => h (congrArg _ e)]
  refine sub_eq_zero.2 (key.trans ?_)
  by_cases e : r = s
  · rw [if_pos e, if_pos (congrArg _ e)]
  · rw [if_neg e, if_neg ((S.pairIndex j).injective.ne e)]

/-- Combinations of the forms of the `A`-fields of the pairs. -/
theorem sum_wedgeValue_pairChi (a : W'.Res ⊕ J ⊕ J → ℝ) (x : P.M) {q : ℕ}
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ i, a i * wedgeValue [⟨S.basisDegree (S.pairIndex j i), (S.pairChi j i).1 x⟩] w =
      ∑ r, (∑ i, a i * S.basis (S.pairIndex j i) r) * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w := by
  simp only [pairChi, wedgeValue_formA W (S.isHomogeneous_basis hM _), Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Combinations of the forms of the `B`-fields of the pairs. -/
theorem sum_wedgeValue_pairChiDual (a : W'.Res ⊕ J ⊕ J → ℝ) (x : P.M) {q : ℕ}
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ i, a i * wedgeValue [⟨n + 1 - S.basisDegree (S.pairIndex j i), (S.pairChiDual j i).1 x⟩] w =
      ∑ r, (∑ i, a i * S.dual (S.pairIndex j i) r) *
        wedgeValue [⟨n + 1 - W.deg r, (W.chiDual r).1 x⟩] w := by
  have h : ∀ g r, n + 1 - W.deg r ≠ n + 1 - S.basisDegree g → S.dual g r = 0 :=
    fun g r hr => S.isHomogeneous_dual hM g r fun e => hr (by rw [e])
  simp only [pairChiDual, wedgeValue_formB W (h _), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The forms of the pairs have a propagator. -/
theorem exists_isPropagatedComplex_pair :
    ∃ η, IsPropagatedComplex (S.pairChi j) (S.pairChiDual j) (extendedDifferential W' J) η := by
  refine (isPropagatedComplex W).exists_isPropagatedComplex (fun i => S.basisDegree_le hM _)
    (S.pairingShear_pair j hM) ?_ (fun i x w => ?_) (fun k x w => ?_)
    fun _ _ => S.sum_wedgeIntegral_pair j hM
  · rintro (r | r | r) (t | t | t) h <;> try rfl
    · exact W'.differential_eq_zero r t h
    · exact if_neg fun e => h (by subst e; rfl)
  · refine (DFunLike.congr_fun (congrFun (extDeriv_formA W _ _ (S.isHomogeneous_basis hM _)) x)
      w).trans ?_
    rw [S.differentialA_pair j hM, S.sum_wedgeValue_pairChi j hM]
    refine (formA_apply W _ _ x w).trans ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · refine (DFunLike.congr_fun (congrFun (extDeriv_formB W _ fun r hr =>
      S.isHomogeneous_dual hM _ r fun e => hr (by rw [e])) x) w).trans ?_
    rw [S.differentialB_pair j hM, S.sum_wedgeValue_pairChiDual j hM]
    refine (formB_apply W _ _ x w).trans (Finset.sum_congr rfl fun r _ => congrArg (· * _) ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : W.deg r = S.basisDegree (S.pairIndex j i)
    · rw [hi]
      ring
    · rw [S.isHomogeneous_dual hM _ r hi]
      ring

/-- **The space between** `W` and `W'` with the coordinates of `W'` and of some of the pairs. -/
@[reducible]
def pairSpace : ResidualSpace P :=
  (S.exists_isPropagatedComplex_pair j hM).choose_spec.shearedSpace

/-- Its forms of the `A`-fields are those of the pairs. -/
theorem chi_pairSpace : (S.pairSpace j hM).chi = S.pairChi j := funext fun s => by
  show shearedFamily _ _ s = _
  rw [shearedFamily, show (fun u => pairingShear (S.pairChi j) (S.pairChiDual j) u s) = 0 from
    funext fun u => S.pairingShear_pair j hM u s, map_zero, sub_zero]

/-- **It is smaller than** `W`. -/
theorem isResidualReduction_pairSpace :
    IsResidualReduction W (S.pairSpace j hM) (S.pairMatrix j) := by
  refine ⟨?_, fun t t' => (S.sum_basis_mul_dual _ _).trans ?_, fun t s => ?_, fun u s => ?_,
    fun q a β' β ha hval => ?_, fun q a β' β ha hval => ?_⟩
  · rintro (_ | _) t r hr
    exacts [S.isHomogeneous_dual hM _ r hr, S.isHomogeneous_basis hM _ r hr]
  · by_cases e : t = t'
    · rw [if_pos e, if_pos (congrArg _ e)]
    · rw [if_neg e, if_neg ((S.pairIndex j).injective.ne e)]
  · refine (differentialA_apply W _ s).symm.trans
      ((congrFun (S.differentialA_pair j hM t) s).trans ?_)
    simp [pairMatrix]
  · refine Eq.trans ?_ ((congrFun (S.differentialB_pair j hM u) s).trans ?_)
    · rw [differentialB_apply]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    · simp [pairMatrix]
  · refine congrArg _ (closed_ext fun x w => (hval x w).2.trans (Eq.trans ?_ (hval x w).1.symm))
    rw [S.chi_pairSpace j hM]
    exact (S.sum_wedgeValue_pairChi j hM a x w).symm
  · exact congrArg _ (closed_ext fun x w => (hval x w).2.trans
      ((S.sum_wedgeValue_pairChiDual j hM a x w).symm.trans (hval x w).1.symm))

/-- **It is larger than** `W'`. -/
theorem isResidualReduction_of_pairSpace :
    IsResidualReduction (S.pairSpace j hM) W' (coordinateMatrix W' J) := by
  have h1 : ∀ k t r, S.basisDegree (S.pairIndex j r) ≠ W'.deg t →
      coordinateMatrix W' J k t r = 0 := by
    rintro k t (u | u) hr
    · exact if_neg fun e => hr (by rw [e]; rfl)
    · rfl
  have h2 : ∀ t t', ∑ r, coordinateMatrix W' J true t r * coordinateMatrix W' J false t' r =
      if t = t' then 1 else 0 := fun t t' => by
    simp [coordinateMatrix]
  have h3 : ∀ t s, ∑ r, coordinateMatrix W' J true t r * extendedDifferential W' J r s =
        ∑ u, W'.differential t u * coordinateMatrix W' J true u s := by
    rintro t (s | s | s) <;> simp [extendedDifferential, coordinateMatrix]
  have h4 : ∀ u s, ∑ r, coordinateMatrix W' J false u r * extendedDifferential W' J s r =
        ∑ t, W'.differential t u * coordinateMatrix W' J false t s := by
    rintro u (s | s | s) <;> simp [extendedDifferential, coordinateMatrix]
  have h5 : ∀ (q : ℕ) (a : W'.Res → ℝ) (β' β : P.closedA q), (∀ t, W'.deg t ≠ q → a t = 0) →
      (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        β'.1.1 x w = ∑ t, a t * wedgeValue [⟨W'.deg t, (W'.chi t).1 x⟩] w ∧
        β.1.1 x w = ∑ r, (∑ t, a t * coordinateMatrix W' J true t r) *
          wedgeValue [⟨S.basisDegree (S.pairIndex j r), ((S.pairSpace j hM).chi r).1 x⟩] w) →
      P.classA q β = P.classA q β' := fun q a β' β ha hval => by
    refine hM.2.2.2.2.1 q a β' β ha fun x w => ⟨(hval x w).1, (hval x w).2.trans ?_⟩
    rw [S.chi_pairSpace j hM]
    refine (S.sum_wedgeValue_pairChi j hM _ x w).trans (Finset.sum_congr rfl fun r _ =>
      congrArg (· * _) ?_)
    simp [coordinateMatrix, pairIndex, S.basis_inl]
  exact ⟨h1, h2, h3, h4, h5, fun q b β' β _ h =>
    classB_eq_of_classA_eq (W := S.pairSpace j hM) (W' := W') _ (h1 true) h2 h3 h5 q b β' β h⟩

/-- The splitting along the reduction to `W'`. -/
def pairSplitting : Splitting (S.pairSpace j hM) W' (coordinateMatrix W' J) where
  Index := J
  fintypeIndex := inferInstance
  degree u := S.degree (j u)
  basis := Pi.basisFun ℝ _
  basis_inl t := funext fun r => by
    rcases r with r | r <;> simp [coordinateMatrix, Pi.single_apply, eq_comm]
  coord_inl t r := by
    rcases r with r | r <;> simp [coordinateMatrix, Pi.single_apply]
  homogeneous u r hr := by
    rw [Pi.basisFun_apply]
    exact Pi.single_eq_of_ne (fun e => hr (by rw [e]; rfl)) _
  differential_basis u := funext fun s => by
    rw [differentialA_apply]
    rcases s with s | s | s <;> simp [extendedDifferential, Pi.single_apply, eq_comm]

end Splitting

/-- **Any of the pairs of a splitting** are those of a space of residual fields between the two. -/
theorem exists_isResidualReduction_of_pairs (hM : IsResidualReduction W W' M)
    (S : Splitting W W' M) {J : Type} [Fintype J] (j : J ↪ S.Index) :
    ∃ (W'' : ResidualSpace P) (N : Bool → W''.Res → W.Res → ℝ)
      (M'' : Bool → W'.Res → W''.Res → ℝ) (S'' : Splitting W'' W' M'') (e : S''.Index ≃ J),
      IsResidualReduction W W'' N ∧ IsResidualReduction W'' W' M'' ∧
        ∀ u, S''.degree u = S.degree (j (e u)) :=
  ⟨S.pairSpace j hM, S.pairMatrix j, _, S.pairSplitting j hM, Equiv.refl _,
    S.isResidualReduction_pairSpace j hM, S.isResidualReduction_of_pairSpace j hM, fun _ => rfl⟩

end QuantisationTheory.BVBFV
