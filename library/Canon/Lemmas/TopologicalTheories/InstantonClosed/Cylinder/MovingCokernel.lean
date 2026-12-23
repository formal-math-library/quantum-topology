/-
A moving equation whose reversed equation has no bounded solution is onto.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingPairing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingReverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The cokernel of a moving equation

A decaying strong solution of a moving equation pairs to zero with every right hand side of a
bounded solution of the reversed equation with the adjoint term.  So the solutions are at most as
many as the cokernel of the reversed equation, and as the two indices cancel, an equation whose
reversed equation has no bounded solution is onto, whatever its kernel.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsStrongPath`: strong decaying solutions.

## Main results

* `FarTopology.InstantonClosed.Cylinder.integral_inner_eq_zero_of_isStrongPath`: orthogonality.
* `FarTopology.InstantonClosed.Cylinder.finrank_pathSolutions_le`: the count.
* `FarTopology.InstantonClosed.Cylinder.exists_solution_of_annihilates`: the annihilator.
* `FarTopology.InstantonClosed.Cylinder.pathRightHandSides_eq_top_of_reversed_kernel`: onto.
-/

open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- The path `v` is a decaying path of test vectors which solves the homogeneous equation. -/
def IsStrongPath (i : S →ₗ[ℝ] H) (A : ℝ → S →ₗ[ℝ] H) (B : ℝ → H →L[ℝ] H) (v : ℝ → H) : Prop :=
  (∃ κ > 0, IsDecayingPath κ v) ∧ ∃ w : ℝ → S, (∀ t, i (w t) = v t) ∧
    ∀ t, HasDerivAt v (-(A t (w t) + B t (v t))) t

/-- A decaying path pairs integrably with the bounded paths. -/
theorem integrable_inner_reverse {v : ℝ → H} (hv : Continuous v) {κ : ℝ} (hκ : 0 < κ)
    (hd : IsDecayingPath κ v) (f : ℝ →ᵇ H) : Integrable fun t => ⟪f t, v (-t)⟫ :=
  ((hd.reverse.integrable_norm hκ (hv.comp continuous_neg)).const_mul ‖f‖).mono'
    (f.continuous.inner (hv.comp continuous_neg)).aestronglyMeasurable
    (.of_forall fun t => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _)))

variable {B B' : ℝ → H →L[ℝ] H} (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫)
include hadj

/-- **Orthogonality.**  A decaying strong solution pairs to zero with the right hand sides of the
bounded solutions of the reversed equation. -/
theorem integral_inner_eq_zero_of_isStrongPath {v : ℝ → H} (hv : IsStrongPath i A B v)
    {f x : ℝ →ᵇ H} (hx : IsWeakPath i (fun t => A (-t)) B' f x) :
    ∫ t, ⟪f t, v (-t)⟫ = 0 := by
  obtain ⟨⟨κ, hκ, hd⟩, w, hw, hwd⟩ := hv
  have hc : Continuous v := continuous_iff_continuousAt.2 fun t => (hwd t).continuousAt
  have hderiv : ∀ t, HasDerivAt (fun s => ⟪x s, v (-s)⟫) ⟪f t, v (-t)⟫ t := fun t => by
    have hr : HasDerivAt (fun s => i (w (-s))) (A (-t) (w (-t)) + B (-t) (v (-t))) t := by
      have h := (hwd (-t)).scomp t (hasDerivAt_neg t)
      simpa [Function.comp_def, hw, add_comm] using h
    have h := hx.hasDerivAt_inner x.continuous (w := fun s => w (-s)) hr
    simp only [hw] at h
    refine h.congr_deriv ?_
    rw [hadj, inner_add_right]
    ring
  obtain ⟨D, hD⟩ := hd.reverse
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun t => |t|) l atTop →
      Tendsto (fun t => ⟪x t, v (-t)⟫) l (𝓝 0) := fun {l} hl => by
    refine squeeze_zero_norm (a := fun t => ‖x‖ * (D * Real.exp (-κ * |t|))) (fun t => ?_) ?_
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (x.norm_coe_le_norm t) (hD t) (norm_nonneg _) (norm_nonneg _))
    · simpa using ((Real.tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hκ))).const_mul D).const_mul ‖x‖
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_inner_reverse hc hκ hd f)
    (hlim tendsto_abs_atBot_atTop) (hlim tendsto_abs_atTop_atTop), sub_zero]

/-- **The pairing with the cokernel.**  If all bounded solutions are decaying strong solutions
their pairings embed them in the functionals on the cokernel of the reversed equation. -/
theorem exists_injective_pairing
    (hker : ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → IsStrongPath i A B v) :
    ∃ Φ : pathSolutions i A B →ₗ[ℝ]
        Module.Dual ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i (fun t => A (-t)) B'),
      Function.Injective Φ ∧ ∀ v f,
        Φ v (Submodule.Quotient.mk f) = ∫ t, ⟪f t, (v : ℝ →ᵇ H) (-t)⟫ := by
  set R := pathRightHandSides i (fun t => A (-t)) B'
  have hint : ∀ (v : pathSolutions i A B) (f : ℝ →ᵇ H),
      Integrable fun t => ⟪f t, (v : ℝ →ᵇ H) (-t)⟫ := fun v f => by
    obtain ⟨⟨κ, hκ, hd⟩, -⟩ := hker v v.2
    exact integrable_inner_reverse (v : ℝ →ᵇ H).continuous hκ hd f
  let pair : pathSolutions i A B →ₗ[ℝ] (ℝ →ᵇ H) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v f => ∫ t, ⟪f t, (v : ℝ →ᵇ H) (-t)⟫)
      (fun v v' f => by simpa [inner_add_right] using integral_add (hint v f) (hint v' f))
      (fun c v f => by simp [inner_smul_right, integral_const_mul])
      (fun v f f' => by simpa [inner_add_left] using integral_add (hint v f) (hint v f'))
      fun c v f => by simp [real_inner_smul_left, integral_const_mul]
  have hle : ∀ v : pathSolutions i A B, R ≤ LinearMap.ker (pair v) := fun v f hf => by
    obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 hf
    exact integral_inner_eq_zero_of_isStrongPath hadj (hker v v.2) hx
  let Φ : pathSolutions i A B →ₗ[ℝ] Module.Dual ℝ ((ℝ →ᵇ H) ⧸ R) :=
    { toFun := fun v => R.liftQ (pair v) (hle v)
      map_add' := fun v v' => by ext f; simp
      map_smul' := fun c v => by ext f; simp }
  refine ⟨Φ, (injective_iff_map_eq_zero Φ).2 fun v hv => Subtype.ext ?_, fun v f => rfl⟩
  set u : ℝ →ᵇ H := (v : ℝ →ᵇ H).compContinuous ⟨fun t => -t, continuous_neg⟩
  have h0 : ∫ t, ‖u t‖ ^ 2 = 0 := by
    have h := LinearMap.congr_fun hv (Submodule.Quotient.mk u)
    simpa [Φ, pair, u, real_inner_self_eq_norm_sq] using h
  have hi : Integrable fun t => ‖u t‖ ^ 2 := by
    simpa [u, real_inner_self_eq_norm_sq] using hint v u
  have := congrFun (((u.continuous.norm.pow 2).ae_eq_iff_eq volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖u t‖) hi).1 h0))
  refine BoundedContinuousFunction.ext fun t => ?_
  have h2 : ‖u (-t)‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 (this (-t))
  simpa [u] using h2

/-- **The count.**  If all bounded solutions are decaying strong solutions they are at most as many
as the cokernel of the reversed equation. -/
theorem finrank_pathSolutions_le
    (hker : ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → IsStrongPath i A B v)
    [FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i (fun t => A (-t)) B')] :
    finrank ℝ (pathSolutions i A B) ≤
      finrank ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i (fun t => A (-t)) B') := by
  obtain ⟨Φ, hΦ, -⟩ := exists_injective_pairing hadj hker
  exact (LinearMap.finrank_le_finrank_of_injective hΦ).trans Subspace.dual_finrank_eq.le

omit hadj

variable [CompleteSpace H] {A : ℝ → S →ₗ[ℝ] H}
  (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
  (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
  (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
    (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
      ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
  {θ : ℝ → ℝ} {lo hi a c : ℝ} (hθ : Continuous θ) (hθm : ∀ t, t ≤ -a → θ t = lo)
  (hθp : ∀ t, a ≤ t → θ t = hi)
  (hker : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ φ, A (lo + (hi - lo) * σ) φ + c • i φ = 0 → i φ = 0)
  {D D' : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H} {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  (hp : IsEndOperator i (A hi) Bp Gp) (hm : IsEndOperator i (A lo) Bm Gm)
  (hBp : Tendsto D atTop (𝓝 Bp)) (hBm : Tendsto D atBot (𝓝 Bm))
  (hBp' : Tendsto D' atTop (𝓝 Bm)) (hBm' : Tendsto D' atBot (𝓝 Bp))

include hsymm hrel heig hθ hθm hθp hp hm hBp hBm in
/-- The right hand sides have finite codimension. -/
theorem finiteDimensional_cokernel :
    FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i (fun t => A (θ t)) D) :=
  have := (isFredholm_graphMap_comp hsymm hrel heig hp hm hBp hBm hθ hθm hθp).finite_coker
  Module.Finite.equiv (Submodule.quotEquivOfEq _ _ range_graphMap)

include hsymm hrel heig hθ hθm hθp hker hp hm hBp hBm hBp' hBm' in
/-- **Onto**, if the reversed equation has no bounded solution and the solutions are strong. -/
theorem pathRightHandSides_eq_top_of_reversed_kernel
    (hadj : ∀ t p q, ⟪D' t p, q⟫ = ⟪p, D (-t) q⟫)
    (hv : ∀ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (θ t)) D 0 v →
      IsStrongPath i (fun t => A (θ t)) D v)
    (hv' : ∀ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (θ (-t))) D' 0 v → v = 0) :
    pathRightHandSides i (fun t => A (θ t)) D = ⊤ := by
  have := finiteDimensional_cokernel hsymm hrel heig hθ hθm hθp hp hm hBp hBm
  have hrev : FiniteDimensional ℝ
      ((ℝ →ᵇ H) ⧸ pathRightHandSides i (fun t => A (θ (-t))) D') :=
    finiteDimensional_cokernel hsymm hrel heig (θ := fun t => θ (-t)) (a := a)
      (hθ.comp continuous_neg) (fun t ht => hθp _ (by linarith))
      (fun t ht => hθm _ (by linarith)) hm hp hBp' hBm'
  have hle := finrank_pathSolutions_le hadj hv
  have hsum := pathIndex_add_reverse hsymm hrel heig hθ hθm hθp hker hp hm hBp hBm hBp' hBm'
  have hbot : pathSolutions i (fun t => A (θ (-t))) D' = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun v h => hv' v h
  rw [pathIndex, pathIndex, hbot, finrank_bot] at hsum
  have h0 : finrank ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i (fun t => A (θ t)) D) = 0 := by omega
  exact Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 h0)

omit hθ hθm hθp hker hp hm in
include hsymm hrel heig hBp hBm hBp' hBm' in
/-- **The annihilator.**  If the equation rests early and late and the solutions of both equations
are strong, a functional which kills the right hand sides is the pairing with a solution of the
reversed equation. -/
theorem exists_solution_of_annihilates (ha : 0 ≤ a) (hAl : ∀ t, t ≤ -a → A t = A (-a))
    (hAr : ∀ t, a ≤ t → A t = A a) (hker : ∀ t ∈ Icc (-a) a, ∀ φ, A t φ + c • i φ = 0 → i φ = 0)
    (hp : IsEndOperator i (A a) Bp Gp) (hm : IsEndOperator i (A (-a)) Bm Gm)
    (hadj : ∀ t p q, ⟪D' t p, q⟫ = ⟪p, D (-t) q⟫)
    (hv : ∀ v : ℝ →ᵇ H, IsWeakPath i A D 0 v → IsStrongPath i A D v)
    (hv' : ∀ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (-t)) D' 0 v →
      IsStrongPath i (fun t => A (-t)) D' v)
    {Λ : (ℝ →ᵇ H) →ₗ[ℝ] ℝ} (hΛ : pathRightHandSides i A D ≤ LinearMap.ker Λ) :
    ∃ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (-t)) D' 0 v ∧
      ∀ f, Λ f = ∫ t, ⟪f t, v (-t)⟫ := by
  set θ : ℝ → ℝ := fun t => max (-a) (min a t)
  have hθ : Continuous θ := by fun_prop
  have hθm : ∀ t, t ≤ -a → θ t = -a := fun t ht => max_eq_left ((min_le_right a t).trans ht)
  have hθp : ∀ t, a ≤ t → θ t = a := fun t ht => by
    simp only [θ, min_eq_left ht, max_eq_right (neg_le_self ha)]
  have hAθ : ∀ t, A (θ t) = A t := fun t => by
    rcases le_total t (-a) with h | h
    · rw [hθm t h, hAl t h]
    rcases le_total a t with h1 | h1
    · rw [hθp t h1, hAr t h1]
    · simp only [θ, min_eq_right h1, max_eq_right h]
  have hker' : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ φ, A (-a + (a - -a) * σ) φ + c • i φ = 0 → i φ = 0 :=
    fun σ hσ => hker _
      ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) hσ.1),
        by linarith [mul_le_of_le_one_right (show 0 ≤ a - -a by linarith) hσ.2]⟩
  have hAf : (fun t => A (θ t)) = A := funext hAθ
  have hAg : (fun t => A (θ (-t))) = fun t => A (-t) := funext fun t => hAθ (-t)
  have hF : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A D) :=
    hAf ▸ finiteDimensional_cokernel hsymm hrel heig hθ hθm hθp hp hm hBp hBm
  have hrev : FiniteDimensional ℝ
      ((ℝ →ᵇ H) ⧸ pathRightHandSides i (fun t => A (-t)) D') :=
    hAg ▸ finiteDimensional_cokernel hsymm hrel heig (θ := fun t => θ (-t))
      (a := a) (hθ.comp continuous_neg) (fun t ht => hθp _ (by linarith))
      (fun t ht => hθm _ (by linarith)) hm hp hBp' hBm'
  have hadj' : ∀ t p q, ⟪D t p, q⟫ = ⟪p, D' (-t) q⟫ := fun t p q => by
    rw [real_inner_comm, real_inner_comm _ p, hadj, neg_neg]
  have hle := finrank_pathSolutions_le hadj hv
  obtain ⟨Φ, hΦ, hΦv⟩ : ∃ Φ : pathSolutions i (fun t => A (-t)) D' →ₗ[ℝ]
      Module.Dual ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A D),
      Function.Injective Φ ∧ ∀ v f,
        Φ v (Submodule.Quotient.mk f) = ∫ t, ⟪f t, (v : ℝ →ᵇ H) (-t)⟫ := by
    have h := exists_injective_pairing hadj' (A := fun t => A (-t)) hv'
    rwa [show (fun t => (fun s => A (-s)) (-t)) = A from funext fun t =>
      congrArg A (neg_neg t)] at h
  have := FiniteDimensional.of_injective Φ hΦ
  have hle' := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [Subspace.dual_finrank_eq] at hle'
  have hsum := pathIndex_add_reverse hsymm hrel heig hθ hθm hθp hker' hp hm hBp hBm hBp' hBm'
  rw [hAf, hAg, pathIndex, pathIndex] at hsum
  have heq : finrank ℝ (pathSolutions i (fun t => A (-t)) D') =
      finrank ℝ (Module.Dual ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A D)) := by
    rw [Subspace.dual_finrank_eq]
    omega
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hΦ
    ((pathRightHandSides i A D).liftQ Λ hΛ)
  refine ⟨v, v.2, fun f => ?_⟩
  rw [← hΦv, hv, Submodule.liftQ_apply]

end FarTopology.InstantonClosed.Cylinder
