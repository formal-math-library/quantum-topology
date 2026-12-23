/-
The Drinfeld tensor product of two modules, by residues and by representations.
-/
import Canon.Lemmas.QuantumGroup.GTL.Contour
import Canon.Lemmas.QuantumGroup.GTL.Tensor.DrinfeldHom
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PolyJet
import Canon.QuantumGroup.Yangian.DrinfeldTensor
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The Drinfeld tensor product of modules

The contour integrals of `Yangian.IsDrinfeldTensor` are the residues in `tensorHom`: a module is
the Drinfeld tensor product of two modules exactly when it carries the representation
`QuantumGroup.GTL.tensorHom` of their actions.
-/

noncomputable section

open Polynomial Finset Filter Topology TensorProduct

namespace QuantumGroup.GTL

section Scalar

variable {c : ℕ → ℂ} {P : Finset ℂ} {K : ℕ}

/-- The Taylor coefficients of a polynomial function. -/
theorem jet_eval (f : ℂ[X]) (p : ℂ) (l : ℕ) :
    jet (fun z => f.eval z) p l = (taylor p f).coeff l := by
  simpa using jet_eval_smul f (1 : ℂ) p l

private theorem analyticAt_evalSeq_resolvent (c : ℕ → ℂ) (h : ℂ[X]) (s : ℂ) {u : ℂ}
    (hu : u - s ∉ P) :
    AnalyticAt ℂ (fun z => evalSeq c (h * resolvent P K (z - s))) u := by
  simp only [resolvent, mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun p hp => Finset.analyticAt_fun_sum _ fun l _ =>
    ((((analyticAt_id.sub analyticAt_const).sub analyticAt_const).pow _).inv
      (pow_ne_zero _ (sub_ne_zero.2 fun he => hu (by simp at he; exact he ▸ hp)))).mul
      analyticAt_const

/-- The Taylor coefficients of the rational function with parts of an adapted sequence. -/
theorem IsAdapted.jet_evalSeq_resolvent (hc : IsAdapted c P K) (s : ℂ) {u : ℂ} (hu : u - s ∉ P)
    (l : ℕ) (h : ℂ[X]) :
    jet (fun z => evalSeq c (h * resolvent P K (z - s))) u l =
      evalSeq c (h * dPoly P K (u - s) l) := by
  induction l generalizing h with
  | zero => simp [dPoly]
  | succ l ih =>
    set R := resolvent P K (u - s)
    set F := fun z => evalSeq c (h * resolvent P K (z - s))
    set G := fun z => (-1 : ℂ) • evalSeq c (h * R * resolvent P K (z - s))
    have hF : AnalyticAt ℂ F u := analyticAt_evalSeq_resolvent c h s hu
    have hG0 := analyticAt_evalSeq_resolvent (K := K) c (h * R) s hu
    have hne : ∀ᶠ z in 𝓝[≠] u, dslope F u z = G z := by
      have hev : ∀ᶠ z in 𝓝 u, z - s ∉ P := by
        have := (P.finite_toSet.isClosed.isOpen_compl.preimage
          (continuous_id.sub continuous_const)).mem_nhds (x := u) hu
        exact this
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzu
      rw [dslope_of_ne _ hzu, slope_def_module]
      simp only [F, G]
      have h1 := hc.evalSeq_resolvent_mul hu (h * resolvent P K (z - s))
      have h2 := hc.evalSeq_resolvent_mul hz (h * R)
      simp only [R] at h2 ⊢
      rw [← h1, ← h2, ← map_sub, ← map_smul, ← map_smul]
      congr 1
      simp only [smul_eq_C_mul, map_sub]
      have : Polynomial.C ((z - u)⁻¹) * (Polynomial.C z - Polynomial.C u) = 1 := by
        rw [← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hzu), map_one]
      rw [show (Polynomial.C (-1 : ℂ) : ℂ[X]) = -1 by simp]
      linear_combination (-(h * resolvent P K (z - s) * resolvent P K (u - s))) * this
    have hat : dslope F u u = G u :=
      tendsto_nhds_unique
        ((continuousAt_dslope_same.2 hF.differentiableAt).tendsto.mono_left nhdsWithin_le_nhds)
        (((hG0.fun_const_smul (c := (-1 : ℂ))).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).congr' (hne.mono fun _ h => h.symm))
    have heq : dslope F u =ᶠ[𝓝 u] G := by
      rw [eventually_nhdsWithin_iff] at hne
      filter_upwards [hne] with z hz
      rcases eq_or_ne z u with rfl | hzu
      exacts [hat, hz hzu]
    rw [jet_succ, jet_congr heq, jet_smul hG0, ih, dPoly, dPoly]
    simp only [mul_smul_comm, map_smul, smul_smul, R]
    rw [show h * resolvent P K (u - s) * resolvent P K (u - s) ^ (l + 1) =
      h * resolvent P K (u - s) ^ (l + 1 + 1) by ring]
    congr 1
    ring

/-- The sum of the residues of `z^r G(z) c(z - t)` at the poles of `c(z - t)`. -/
theorem IsAdapted.eventually_residues (hc : IsAdapted c P K) (t : ℂ) {G : ℂ → ℂ}
    (hG : ∀ q ∈ P, AnalyticAt ℂ G (q + t)) {T : Set ℂ} (hT : T ⊆ P)
    (hcT : ∀ q ∈ P, q ∉ T → ∀ l, part c P K q l = 0) (r : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ᶠ p ∈ T, (2 * Real.pi * Complex.I)⁻¹ *
      (∮ z in C(p + t, ε), z ^ r * G z * evalSeq c (resolvent P K (z - t))) =
        ∑ q ∈ P, ∑ l ∈ range K, jet G (q + t) l *
          evalSeq c ((X + Polynomial.C t) ^ r * interp P K q l) := by
  classical
  have key : ∀ q ∈ P, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (2 * Real.pi * Complex.I)⁻¹ *
      (∮ z in C(q + t, ε), z ^ r * G z * evalSeq c (resolvent P K (z - t))) =
        ∑ l ∈ range K, jet G (q + t) l *
          evalSeq c ((X + Polynomial.C t) ^ r * interp P K q l) := by
    intro q hq
    set g : ℂ → ℕ → ℂ → ℂ := fun x l z => z ^ r * G z * part c P K (x - t) l
    have hzr : AnalyticAt ℂ (fun z : ℂ => z ^ r) (q + t) := analyticAt_id.pow r
    have hg : ∀ x ∈ P.image (· + t), ∀ l, AnalyticAt ℂ (g x l) (q + t) := fun x _ l =>
      (hzr.mul (hG q hq)).mul analyticAt_const
    have hJ : ∀ l, jet (g (q + t) l) (q + t) l = part c P K q l *
        ∑ m ∈ range (l + 1), (taylor q ((X + Polynomial.C t) ^ r)).coeff m *
          jet G (q + t) (l - m) := by
      intro l
      have e : g (q + t) l = fun z => part c P K q l • (z ^ r * G z) := funext fun z => by
        simp [g, mul_comm]
      rw [e, jet_smul (hzr.fun_mul (hG q hq)), jet_mul hzr (hG q hq), smul_eq_mul]
      refine congrArg _ (sum_congr rfl fun m _ => ?_)
      rw [show (X + Polynomial.C t) ^ r = taylor t (X ^ r) by simp [taylor_apply],
        taylor_taylor, ← jet_eval]
      simp
    filter_upwards [eventually_circleIntegral_partialFractions (P.image (· + t))
      (mem_image_of_mem (· + t) hq) K hg] with ε hε
    rw [show (fun z => z ^ r * G z * evalSeq c (resolvent P K (z - t))) = fun z =>
        ∑ x ∈ P.image (· + t), ∑ l ∈ range K, ((z - x) ^ (l + 1))⁻¹ • g x l z by
      funext z
      rw [sum_image fun x _ y _ h => add_right_cancel h, evalSeq_resolvent, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      simp only [g, smul_eq_mul, add_sub_cancel_right, sub_sub, add_comm t x]
      ring, ← smul_eq_mul, hε, sum_congr rfl fun l _ => hJ l]
    set J := fun m => jet G (q + t) m
    set u := fun m => (taylor q ((X + Polynomial.C t) ^ r)).coeff m
    set v := fun m => part c P K q m
    have hv : ∀ n, K ≤ n → v n = 0 := fun n hn => part_eq_zero fun _ => hn
    calc ∑ n ∈ range K, v n * ∑ m ∈ range (n + 1), u m * J (n - m)
        = ∑ n ∈ range K, ∑ m ∈ range (n + 1), u m * J (n - m) * v (m + (n - m)) :=
          sum_congr rfl fun n _ => by
            rw [mul_sum]
            exact sum_congr rfl fun m hm => by
              rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 hm))]
              ring
      _ = ∑ m ∈ range K, ∑ j ∈ range (K - m), u m * J j * v (m + j) :=
          sum_range_diag_flip K fun m j => u m * J j * v (m + j)
      _ = ∑ m ∈ range K, ∑ j ∈ range K, u m * J j * v (m + j) :=
          sum_congr rfl fun m _ => sum_subset (range_mono (Nat.sub_le K m)) fun j _ hj => by
            rw [hv (m + j) (by rw [mem_range] at hj; omega), mul_zero]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [hc.evalSeq_mul_interp hq ((X + Polynomial.C t) ^ r), mul_sum]
          exact sum_congr rfl fun m _ => by
            simp only [u, J, v, smul_eq_mul, add_comm j m]
            ring
  filter_upwards [P.eventually_all.2 key] with ε hε
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := P.filter (· ∈ T)) _ (by
      ext x
      simp only [Set.mem_inter_iff, coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨hT h.1, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩),
    sum_filter]
  refine sum_congr rfl fun q hq => ?_
  split_ifs with hqT
  · exact hε q hq
  · refine (sum_eq_zero fun l _ => ?_).symm
    rw [hc.evalSeq_mul_interp hq ((X + Polynomial.C t) ^ r), sum_eq_zero fun m _ => by rw [hcT q hq hqT, smul_zero], mul_zero]

end Scalar

open Yangian

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W]

/-- The operators of a shifted series are the shifted sequence. -/
theorem shiftedOp_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (c : ℕ → M) (s : ℂ) (r : ℕ) :
    shiftedOp c s r = shiftedSeq c s r := by
  rw [shiftedOp, shiftedSeq, add_pow, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← map_pow, ← map_natCast (Polynomial.C : ℂ →+* ℂ[X]), mul_assoc, ← map_mul, mul_comm (X ^ k),
    ← smul_eq_C_mul, map_smul, evalSeq_X_pow, mul_comm]

variable (C ħ V W) in
/-- The action of the Yangian on the first factor of a tensor product. -/
def leftAction : Yangian C ħ →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  (Module.End.rTensorAlgHom ℂ V W).comp (Algebra.lsmul ℂ ℂ V)

variable (C ħ V W) in
/-- The action of the Yangian on the second factor of a tensor product. -/
def rightAction : Yangian C ħ →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  (Module.End.lTensorAlgHom ℂ W V).comp (Algebra.lsmul ℂ ℂ W)

/-- The actions on the two factors commute. -/
theorem commute_leftAction_rightAction (y z : Yangian C ħ) :
    Commute (leftAction C ħ V W y) (rightAction C ħ V W z) :=
  (LinearMap.rTensor_comp_lTensor _ _ _).trans (LinearMap.lTensor_comp_rTensor _ _ _).symm

omit [Module (Yangian C ħ) W] [IsScalarTower ℂ (Yangian C ħ) W] in
/-- A pole bound of a module is one of its action on a tensor product, on the left. -/
theorem isPoleBound_leftAction {P : I → Finset ℂ} {K : ℕ}
    (h : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K) :
    IsPoleBound (leftAction C ħ V W) P K :=
  h.comp _

omit [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] in
/-- A pole bound of a module is one of its action on a tensor product, on the right. -/
theorem isPoleBound_rightAction {Q : I → Finset ℂ} {K : ℕ}
    (h : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K) :
    IsPoleBound (rightAction C ħ V W) Q K :=
  h.comp _

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {P Q : I → Finset ℂ} {K : ℕ} {s : ℂ}
  (hħ : ħ ≠ 0) (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K)
  (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K) (hs : IsGenericShift P Q s)

/-- The Drinfeld tensor product of the actions on two modules. -/
def tensorAction : Yangian C ħ →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  tensorHom hħ (isPoleBound_leftAction hV) (isPoleBound_rightAction hW)
    commute_leftAction_rightAction hs

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] in
private theorem evalSeq_rTensor (c : ℕ → Module.End ℂ V) (f : ℂ[X]) :
    evalSeq (fun r => Module.End.rTensorAlgHom ℂ V W (c r)) f =
      Module.End.rTensorAlgHom ℂ V W (evalSeq c f) :=
  (map_evalSeq (Module.End.rTensorAlgHom ℂ V W).toLinearMap c f).symm

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] in
private theorem evalSeq_lTensor (c : ℕ → Module.End ℂ W) (f : ℂ[X]) :
    evalSeq (fun r => Module.End.lTensorAlgHom ℂ W V (c r)) f =
      Module.End.lTensorAlgHom ℂ W V (evalSeq c f) :=
  (map_evalSeq (Module.End.lTensorAlgHom ℂ W V).toLinearMap c f).symm

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] in
private theorem xiJet_leftAction (i : I) (u : ℂ) (l : ℕ) :
    xiJet ħ (xiSeq (leftAction C ħ V W) i) (P i) K u l =
      Module.End.rTensorAlgHom ℂ V W (xiJet ħ (xiOp C ħ V i) (P i) K u l) := by
  rw [xiJet, xiJet, map_add, map_smul, apply_ite (Module.End.rTensorAlgHom ℂ V W), map_one,
    map_zero, ← evalSeq_rTensor]
  rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] in
private theorem xiJet_rightAction (i : I) (u : ℂ) (l : ℕ) :
    xiJet ħ (xiSeq (rightAction C ħ V W) i) (Q i) K u l =
      Module.End.lTensorAlgHom ℂ W V (xiJet ħ (xiOp C ħ W i) (Q i) K u l) := by
  rw [xiJet, xiJet, map_add, map_smul, apply_ite (Module.End.lTensorAlgHom ℂ W V), map_one,
    map_zero, ← evalSeq_lTensor]
  rfl

/-- The tensor product on `ξ_{i,r}`. -/
theorem tensorAction_xi (i : I) (r : ℕ) (v : V) (w : W) :
    tensorAction hħ hV hW hs (xi C ħ i r) (v ⊗ₜ w) =
      shiftedOp (xiOp C ħ V i) s r v ⊗ₜ w + v ⊗ₜ (xi C ħ i r • w) +
        ħ • ∑ p ∈ range r, shiftedOp (xiOp C ħ V i) s p v ⊗ₜ (xi C ħ i (r - 1 - p) • w) := by
  rw [show tensorAction hħ hV hW hs (xi C ħ i r) = xiSeq (tensorAction hħ hV hW hs) i r from rfl,
    tensorAction, tensorHom_xi]
  simp only [tensorXi, shiftedSeq, shiftedOp_eq]
  have hl : ∀ f, evalSeq (xiSeq (leftAction C ħ V W) i) f =
      Module.End.rTensorAlgHom ℂ V W (evalSeq (xiOp C ħ V i) f) := fun f => evalSeq_rTensor _ f
  simp only [hl, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply]
  rfl

/-- A matrix coefficient of the tensor product on `x^+_{i,r}`. -/
theorem tensorAction_x_true (i : I) (r : ℕ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V)
    (w : W) :
    dualDistrib ℂ V W (φ ⊗ₜ ψ) (tensorAction hħ hV hW hs (x C ħ true i r) (v ⊗ₜ w)) =
      φ (shiftedOp (xOp C ħ V true i) s r v) * ψ w +
        ∑ q ∈ Q i, ∑ l ∈ range K, φ (xiJet ħ (xiOp C ħ V i) (P i) K (q - s) l v) *
          ψ (evalSeq (xOp C ħ W true i) (X ^ r * interp (Q i) K q l) w) := by
  rw [show tensorAction hħ hV hW hs (x C ħ true i r) =
      evalSeq (xSeq (tensorAction hħ hV hW hs) true i) (X ^ r) by rw [evalSeq_X_pow]; rfl,
    tensorAction, evalSeq_tensorHom_x_true, X_pow_comp]
  have h₁ : evalSeq (xSeq (leftAction C ħ V W) true i) ((X + Polynomial.C s) ^ r) =
      Module.End.rTensorAlgHom ℂ V W (shiftedOp (xOp C ħ V true i) s r) := by
    rw [shiftedOp_eq, shiftedSeq, ← evalSeq_rTensor]
    rfl
  have h₂ : ∀ f, evalSeq (xSeq (rightAction C ħ V W) true i) f =
      Module.End.lTensorAlgHom ℂ W V (evalSeq (xOp C ħ W true i) f) := fun f => evalSeq_lTensor _ f
  rw [h₁]
  simp only [h₂, xiJet_leftAction, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply,
    map_add, map_sum]
  congr 1

/-- A matrix coefficient of the tensor product on `x^-_{i,r}`. -/
theorem tensorAction_x_false (i : I) (r : ℕ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V)
    (w : W) :
    dualDistrib ℂ V W (φ ⊗ₜ ψ) (tensorAction hħ hV hW hs (x C ħ false i r) (v ⊗ₜ w)) =
      φ v * ψ (x C ħ false i r • w) +
        ∑ p ∈ P i, ∑ l ∈ range K, ψ (xiJet ħ (xiOp C ħ W i) (Q i) K (p + s) l w) *
          φ (evalSeq (xOp C ħ V false i) ((X + Polynomial.C s) ^ r * interp (P i) K p l) v) := by
  rw [show tensorAction hħ hV hW hs (x C ħ false i r) =
      evalSeq (xSeq (tensorAction hħ hV hW hs) false i) (X ^ r) by rw [evalSeq_X_pow]; rfl,
    tensorAction, evalSeq_tensorHom_x_false, X_pow_comp, evalSeq_X_pow]
  have h₁ : ∀ f, evalSeq (xSeq (leftAction C ħ V W) false i) f =
      Module.End.rTensorAlgHom ℂ V W (evalSeq (xOp C ħ V false i) f) := fun f => evalSeq_rTensor _ f
  simp only [h₁, xiJet_rightAction, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, map_add, map_sum]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun p _ => sum_congr rfl fun l _ => ?_)
  exact mul_comm _ _

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
include hV in
/-- The residues of the rational functions of a module, in a matrix coefficient. -/
private theorem eventually_residues_field {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Module (Yangian C ħ) U] [IsScalarTower ℂ (Yangian C ħ) U] {N : I → Finset ℂ}
    (hU : IsPoleBound (Algebra.lsmul ℂ ℂ U : Yangian C ħ →ₐ[ℂ] _) N K) (ε : Bool) (i : I)
    {t t' : ℂ} (ht : ∀ p ∈ P i, p + t - t' ∉ N i) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ U)
    (v : V) (u : U) (r : ℕ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∑ᶠ p ∈ RationalSeries.poles (xOp C ħ V ε i),
      (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(p + t, η), z ^ r *
        ψ (xiField C ħ U i (z - t') u) *
        φ (RationalSeries.value (xOp C ħ V ε i) (z - t) v)) =
      ∑ p ∈ P i, ∑ l ∈ range K, ψ (xiJet ħ (xiOp C ħ U i) (N i) K (p + t - t') l u) *
        φ (evalSeq (xOp C ħ V ε i) ((X + Polynomial.C t) ^ r * interp (P i) K p l) v) := by
  classical
  set L : Module.End ℂ V →ₗ[ℂ] ℂ := φ.comp (LinearMap.applyₗ v)
  set M : Module.End ℂ U →ₗ[ℂ] ℂ := ψ.comp (LinearMap.applyₗ u)
  set c : ℕ → ℂ := fun r => L (xOp C ħ V ε i r)
  set d : ℕ → ℂ := fun r => M (xiOp C ħ U i r)
  have ha : IsAdapted (xOp C ħ V ε i) (P i) K := hV ε i
  have hb : IsAdapted (xiOp C ħ U i) (N i) K := hU.xiSeq_adapted i
  have hc : IsAdapted c (P i) K := ha.map L
  have hd : IsAdapted d (N i) K := hb.map M
  set G : ℂ → ℂ := fun z => ψ u + ħ * evalSeq d (resolvent (N i) K (z - t'))
  have hG : ∀ p ∈ P i, AnalyticAt ℂ G (p + t) ∧ ∀ l, jet G (p + t) l =
      ψ (xiJet ħ (xiOp C ħ U i) (N i) K (p + t - t') l u) := by
    intro p hp
    have h0 := analyticAt_evalSeq_resolvent (K := K) d 1 t' (ht p hp)
    have h1 := fun l => hd.jet_evalSeq_resolvent t' (ht p hp) l 1
    simp only [one_mul] at h0 h1
    refine ⟨analyticAt_const.add (analyticAt_const.mul h0), fun l => ?_⟩
    have h2 := jet_smul h0 ħ l
    simp only [smul_eq_mul] at h2
    rw [show G = fun z => ψ u + ħ * evalSeq d (resolvent (N i) K (z - t')) from rfl,
      jet_add (f := fun _ => ψ u) (g := fun z => ħ * evalSeq d (resolvent (N i) K (z - t')))
        analyticAt_const (analyticAt_const.mul h0), jet_const, h2, h1,
      show evalSeq d _ = M (evalSeq (xiOp C ħ U i) _) from (map_evalSeq M _ _).symm, xiJet]
    split_ifs <;> simp [M, LinearMap.applyₗ_apply_apply]
  have hnear : ∀ p ∈ P i, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z ∈ Metric.sphere (p + t) η,
      z - t ∉ P i ∧ z - t' ∉ N i := by
    intro p hp
    have h1 : ∀ᶠ z in 𝓝[≠] (p + t), z - t ∉ P i ∧ z - t' ∉ N i := by
      have aux : ∀ F : Finset ℂ, ∀ᶠ z in 𝓝[≠] (p + t), z ∉ F := fun F => by
        have hF := (F.erase (p + t)).finite_toSet.isClosed.isOpen_compl.mem_nhds
          (x := p + t) (by simp)
        filter_upwards [nhdsWithin_le_nhds hF, self_mem_nhdsWithin] with z h1 h2 h
        exact h1 (mem_erase.2 ⟨h2, h⟩)
      have e1 := (aux ((P i).image (· + t))).and (aux ((N i).image (· + t')))
      filter_upwards [e1] with z hz
      exact ⟨fun h => hz.1 (mem_image.2 ⟨_, h, sub_add_cancel z t⟩),
        fun h => hz.2 (mem_image.2 ⟨_, h, sub_add_cancel z t'⟩)⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ, hδ'⟩ := h1
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη z hz
    rw [Metric.mem_sphere] at hz
    exact hδ' (hz.trans_lt hη.2) (by rintro rfl; simp at hz; exact hη.1.ne hz)
  filter_upwards [hc.eventually_residues t (fun p hp => (hG p hp).1) (T :=
      RationalSeries.poles (xOp C ħ V ε i)) ha.poles_subset (fun p hp hpT l => by
        rw [← map_part (c := xOp C ħ V ε i) L, ha.part_eq_zero_of_notMem hpT, map_zero]) r,
    (P i).eventually_all.2 hnear, self_mem_nhdsWithin] with η hη hz hpos
  refine (finsum_mem_congr rfl fun p hp => ?_).trans (hη.trans (sum_congr rfl fun p hp =>
    sum_congr rfl fun l _ => ?_))
  · refine congrArg _ (circleIntegral.integral_congr (le_of_lt hpos) fun z hzs => ?_)
    obtain ⟨h1, h2⟩ := hz p (ha.poles_subset hp) z hzs
    simp only [xiField, ha.value_eq h1, hb.value_eq h2, G, c, d, ← map_evalSeq, L, M]
    simp [LinearMap.applyₗ_apply_apply]
  · rw [(hG p hp).2 l, show evalSeq c _ = L (evalSeq (xOp C ħ V ε i) _) from
      (map_evalSeq L _ _).symm]
    rfl

/-- Matrix coefficients separate the elements of a tensor product. -/
theorem eq_of_forall_dualDistrib {a b : V ⊗[ℂ] W}
    (h : ∀ φ ψ, dualDistrib ℂ V W (φ ⊗ₜ ψ) a = dualDistrib ℂ V W (φ ⊗ₜ ψ) b) : a = b := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  obtain ⟨g, rfl⟩ := (TensorProduct.dualDistribEquiv ℂ V W).surjective f
  induction g using TensorProduct.induction_on with
  | zero => simp
  | tmul φ ψ =>
    rw [map_sub, sub_eq_zero]
    exact h φ ψ
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]

/-- **The definition by contour integrals gives the tensor product of the representations.** -/
theorem isDrinfeldTensor_iff {U : Type*} [AddCommGroup U] [Module ℂ U] [Module (Yangian C ħ) U]
    [IsScalarTower ℂ (Yangian C ħ) U] (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) :
    IsDrinfeldTensor C ħ s e ↔ Disjoint ((· + s) '' poleSet C ħ V) (poleSet C ħ W) ∧
      ∀ a t, a • e t = e (tensorAction hħ hV hW hs a t) := by
  have hp : ∀ (i : I) (r : ℕ) φ ψ (v : V) (w : W), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      dualDistrib ℂ V W (φ ⊗ₜ ψ) (tensorAction hħ hV hW hs (x C ħ true i r) (v ⊗ₜ w)) =
        φ (shiftedOp (xOp C ħ V true i) s r v) * ψ w +
          ∑ᶠ p ∈ RationalSeries.poles (xOp C ħ W true i),
            (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, η),
              z ^ r * φ (xiField C ħ V i (z - s) v) *
                ψ (RationalSeries.value (xOp C ħ W true i) z w) := by
    intro i r φ ψ v w
    filter_upwards [eventually_residues_field (t := 0) (t' := s) hW hV true i
      (fun q hq h => hs i i _ h (by simpa using hq)) ψ φ w v r] with η hη
    rw [tensorAction_x_true]
    simp only [add_zero, sub_zero, map_zero, add_zero] at hη
    rw [hη]
  have hm : ∀ (i : I) (r : ℕ) φ ψ (v : V) (w : W), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      dualDistrib ℂ V W (φ ⊗ₜ ψ) (tensorAction hħ hV hW hs (x C ħ false i r) (v ⊗ₜ w)) =
        φ v * ψ (x C ħ false i r • w) +
          ∑ᶠ p ∈ RationalSeries.poles (xOp C ħ V false i),
            (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p + s, η),
              z ^ r * φ (RationalSeries.value (xOp C ħ V false i) (z - s) v) *
                ψ (xiField C ħ W i z w) := by
    intro i r φ ψ v w
    filter_upwards [eventually_residues_field (t := s) (t' := 0) hV hW false i
      (fun p hp => by simpa using hs i i p hp) φ ψ v w r] with η hη
    rw [tensorAction_x_false]
    simp only [sub_zero] at hη
    rw [← hη]
    refine congrArg₂ (· + ·) rfl (finsum_mem_congr rfl fun p _ => congrArg _ ?_)
    refine congrArg (fun f => circleIntegral f (p + s) η) (funext fun z => ?_)
    ring
  constructor
  · refine fun h => ⟨h.disjoint_poleSet, fun a t => ?_⟩
    suffices heq : (LinearEquiv.conjAlgEquiv ℂ e.symm).toAlgHom.comp (Algebra.lsmul ℂ ℂ U) =
        tensorAction hħ hV hW hs by
      rw [← heq]
      simp
    have hext : ∀ (y : Yangian C ħ), (∀ v w, e.symm (y • e (v ⊗ₜ w)) =
        tensorAction hħ hV hW hs y (v ⊗ₜ w)) →
        (LinearEquiv.conjAlgEquiv ℂ e.symm).toAlgHom.comp (Algebra.lsmul ℂ ℂ U) y =
          tensorAction hħ hV hW hs y := fun y hy => TensorProduct.ext' fun v w => by
      simpa using hy v w
    refine algHom_ext_seq (funext fun i => funext fun r => hext _ fun v w => ?_)
      (funext fun ε => funext fun i => funext fun r => hext _ fun v w => ?_)
    · rw [h.xi_apply, e.symm_apply_apply, tensorAction_xi]
    · refine eq_of_forall_dualDistrib fun φ ψ => ?_
      cases ε
      · obtain ⟨η, h1, h2⟩ := ((h.xMinus_apply i r φ ψ v w).and (hm i r φ ψ v w)).exists
        rw [h1, h2]
      · obtain ⟨η, h1, h2⟩ := ((h.xPlus_apply i r φ ψ v w).and (hp i r φ ψ v w)).exists
        rw [h1, h2]
  · rintro ⟨hd, h⟩
    refine ⟨⟨inferInstance, inferInstance⟩, hd, fun i r v w => by rw [h, tensorAction_xi],
      fun i r φ ψ v w => ?_, fun i r φ ψ v w => ?_⟩
    · simpa only [h, e.symm_apply_apply] using hp i r φ ψ v w
    · simpa only [h, e.symm_apply_apply] using hm i r φ ψ v w

end QuantumGroup.GTL

end
