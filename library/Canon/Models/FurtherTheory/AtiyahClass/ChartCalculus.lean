/-
The covariant derivative of type (1, 0) on tensor valued functions in a chart.
-/
import Canon.Models.FurtherTheory.AtiyahClass.HomForms
import Canon.Lemmas.RozanskyWitten.TensorSpaces
import Mathlib.GroupTheory.Perm.Sign

/-!
# The covariant derivative in a chart

`C` are Christoffel symbols.  An endomorphism acts as a derivation on tensors with one
contravariant slot, and `nabla C g` is `∂g` plus the action of the symbols.

* `dbarAt_nabla`: `[∂̄, ∇]` is the action of `∂̄C`.
* `nabla_nabla_swap`: without torsion and without curvature of type `(2, 0)` two covariant
  derivatives commute.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.AtiyahClass

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {r : ℕ} {z : E}

/-- The complex linear part of a real linear map is continuous in the map. -/
def linearPartCLM : (E →L[ℝ] V) →L[ℂ] (E →L[ℂ] V) :=
  LinearMap.mkContinuous
    { toFun := linearPart
      map_add' := fun L L' => by ext u; simp only [linearPart_apply, add_apply]; module
      map_smul' := fun c L => by
        ext u; simp only [linearPart_apply, smul_apply, RingHom.id_apply]; module }
    1 fun L => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      show ‖(2 : ℂ)⁻¹ • (L u - I • L (I • u))‖ ≤ _
      have h1 := L.le_opNorm u
      have h2 : ‖I • L (I • u)‖ ≤ ‖L‖ * ‖u‖ := by
        simpa [norm_smul] using L.le_opNorm (I • u)
      calc ‖(2 : ℂ)⁻¹ • (L u - I • L (I • u))‖ ≤ 2⁻¹ * (‖L‖ * ‖u‖ + ‖L‖ * ‖u‖) := by
            rw [norm_smul, norm_inv, Complex.norm_ofNat]
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        _ = 1 * ‖L‖ * ‖u‖ := by ring

/-- The values of `linearPartCLM`. -/
theorem linearPartCLM_apply (L : E →L[ℝ] V) : linearPartCLM L = linearPart L := rfl

/-- `∂` of a constant is zero. -/
theorem dholAt_const (c : V) : dholAt (fun _ : E => c) z = 0 := by
  ext u
  simp [dholAt_apply]

/-- `∂` is additive. -/
theorem dholAt_fun_add {f g : E → V} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dholAt (fun y => f y + g y) z = dholAt f z + dholAt g z := by
  ext u
  simp only [dholAt_apply, fderiv_fun_add hf hg, add_apply]
  module

/-- `∂̄` is additive. -/
theorem dbarAt_fun_add {f g : E → V} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarAt (fun y => f y + g y) z = dbarAt f z + dbarAt g z :=
  dbarAt_add hf hg

/-- `∂̄` of a difference. -/
theorem dbarAt_fun_sub {f g : E → V} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarAt (fun y => f y - g y) z = dbarAt f z - dbarAt g z := by
  ext u
  simp only [dbarAt_apply, fderiv_fun_sub hf hg, sub_apply]
  module

/-- The product rule for `∂̄` of the value of a linear map. -/
theorem dbarAt_clm_apply {f : E → V →L[ℂ] W} {g : E → V} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (u : E) :
    dbarAt (fun y => f y (g y)) z u = dbarAt f z u (g z) + f z (dbarAt g z u) := by
  have h := (ContinuousLinearMap.fst ℂ (V →L[ℂ] W) V).hasFDerivAt.clm_apply
    ((ContinuousLinearMap.snd ℂ (V →L[ℂ] W) V).hasFDerivAt (x := (f z, g z)))
  replace h : HasFDerivAt (fun p : (V →L[ℂ] W) × V => p.1 p.2) _ (f z, g z) := h
  rw [dbarAt_comp_left (Ψ := fun p : (V →L[ℂ] W) × V => p.1 p.2) (f := fun y => (f y, g y))
    h.differentiableAt (hf.prodMk hg), h.fderiv, dbarAt_prodMk hf hg]
  simp [add_comm]

/-- The product rule for `∂` of the value of a linear map. -/
theorem dholAt_clm_apply {f : E → V →L[ℂ] W} {g : E → V} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (u : E) :
    dholAt (fun y => f y (g y)) z u = dholAt f z u (g z) + f z (dholAt g z u) := by
  have h := (ContinuousLinearMap.fst ℂ (V →L[ℂ] W) V).hasFDerivAt.clm_apply
    ((ContinuousLinearMap.snd ℂ (V →L[ℂ] W) V).hasFDerivAt (x := (f z, g z)))
  replace h : HasFDerivAt (fun p : (V →L[ℂ] W) × V => p.1 p.2) _ (f z, g z) := h
  rw [dholAt_comp_left (Ψ := fun p : (V →L[ℂ] W) × V => p.1 p.2) (f := fun y => (f y, g y))
    h.differentiableAt (hf.prodMk hg), h.fderiv, dholAt_prodMk hf hg]
  simp [add_comm]

/-- The value of a family of complex linear maps is real differentiable. -/
theorem differentiableAt_complexClm_apply {f : E → V →L[ℂ] W} {g : E → V}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (fun y => f y (g y)) z :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ).differentiableAt.comp z hf).clm_apply hg

/-- Two operators `∂` commute. -/
theorem dholAt_dholAt_symm {f : E → V} (hf : ContDiffAt ℝ 2 f z) (a b : E) :
    dholAt (fun y => dholAt f y b) z a = dholAt (fun y => dholAt f y a) z b := by
  have hs := fun p q => (hf.isSymmSndFDerivAt (by simp)).eq p q
  simp only [dholAt_apply _ z, fderiv_dholAt_apply hf]
  rw [hs a b, hs a (I • b), hs (I • a) b, hs (I • a) (I • b)]
  module

/-- The product rule for `∂` of the value of a multilinear map. -/
theorem dholAt_multilinear_apply {f : E → HomTensor E r} {g : E → Fin r → E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (u : E) :
    dholAt (fun y => f y (g y)) z u =
      dholAt f z u (g z) + ∑ i, f z (Function.update (g z) i (dholAt g z u i)) := by
  have h := (ContinuousLinearMap.fst ℂ (HomTensor E r)
      (Fin r → E)).hasFDerivAt.continuousMultilinearMap_apply (x := (f z, g z)) fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => E) i).comp
      (ContinuousLinearMap.snd ℂ (HomTensor E r) (Fin r → E))).hasFDerivAt
  replace h : HasFDerivAt (fun p : HomTensor E r × (Fin r → E) => p.1 p.2) _ (f z, g z) := h
  rw [dholAt_comp_left (Ψ := fun p : HomTensor E r × (Fin r → E) => p.1 p.2)
    (f := fun y => (f y, g y)) h.differentiableAt (hf.prodMk hg), h.fderiv, dholAt_prodMk hf hg]
  simp

/-- An endomorphism acting as a derivation on tensors with `r` covariant slots and one
contravariant slot. -/
def actHom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℕ) : (E →L[ℂ] E) →L[ℂ] HomTensor E r →L[ℂ] HomTensor E r :=
  ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin r => E) E E -
    ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ (fun _ : Fin r => E)
      (fun _ => E) E).linearDeriv fun _ => ContinuousLinearMap.id ℂ E).comp
      (ContinuousLinearMap.pi fun _ : Fin r => ContinuousLinearMap.id ℂ (E →L[ℂ] E))

/-- The values of the action. -/
theorem actHom_apply (A : E →L[ℂ] E) (t : HomTensor E r) (w : Fin r → E) :
    actHom E r A t w = A (t w) - ∑ i, t (Function.update w i (A (w i))) := by
  simp only [actHom, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.linearDeriv_apply, sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear_apply_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg t (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- The action respects the bracket. -/
theorem actHom_bracket (A B : E →L[ℂ] E) (t : HomTensor E r) :
    actHom E r A (actHom E r B t) - actHom E r B (actHom E r A t) =
      actHom E r (A.comp B - B.comp A) t := by
  refine ContinuousMultilinearMap.ext fun w => ?_
  let S : (E →L[ℂ] E) → (E →L[ℂ] E) → E := fun A B => ∑ i, ∑ j ∈ Finset.univ.erase i,
    t (Function.update (Function.update w i (A (w i))) j (B (w j)))
  have key : ∀ A B : E →L[ℂ] E, actHom E r A (actHom E r B t) w =
      A (B (t w)) - ∑ i, A (t (Function.update w i (B (w i)))) -
        ∑ i, B (t (Function.update w i (A (w i)))) +
        ((∑ i, t (Function.update w i (B (A (w i))))) + S A B) := fun A B => by
    rw [actHom_apply, actHom_apply, map_sub, map_sum, ← Finset.sum_add_distrib]
    simp only [actHom_apply]
    rw [Finset.sum_sub_distrib]
    have e : ∀ i, ∑ j, t (Function.update (Function.update w i (A (w i))) j
        (B (Function.update w i (A (w i)) j))) = t (Function.update w i (B (A (w i)))) +
          ∑ j ∈ Finset.univ.erase i,
            t (Function.update (Function.update w i (A (w i))) j (B (w j))) := fun i => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
        Function.update_idem]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [e]
    abel
  have hS : S A B = S B A := by
    simp only [S, ← Finset.filter_ne', Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne i j with rfl | h
    · simp
    · rw [if_pos h, if_pos h.symm, Function.update_comm h.symm]
  simp only [sub_apply, key, hS, actHom_apply, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.map_update_sub, Finset.sum_sub_distrib]
  abel

/-- The action on a tensor fed one vector in its first slot. -/
theorem actHom_cons (A : E →L[ℂ] E) (t : HomTensor E (r + 1)) (b : E) (w : Fin r → E) :
    actHom E (r + 1) A t (Fin.cons b w) =
      actHom E r A (t.curryLeft b) w - t.curryLeft (A b) w := by
  rw [actHom_apply, actHom_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update,
    ContinuousMultilinearMap.curryLeft_apply]
  abel

/-- A tensor is symmetric in all its covariant slots. -/
def IsSymmetric (t : HomTensor E r) : Prop :=
  ∀ (p : Equiv.Perm (Fin r)) (v : Fin r → E), t (v ∘ p) = t v

/-- The action keeps symmetric tensors symmetric. -/
theorem IsSymmetric.actHom {t : HomTensor E r} (ht : IsSymmetric t) (A : E →L[ℂ] E) :
    IsSymmetric (AtiyahClass.actHom E r A t) := fun p v => by
  rw [actHom_apply, actHom_apply, ht p v]
  congr 1
  refine Fintype.sum_equiv p _ _ fun i => ?_
  rw [← ht p (Function.update v (p i) (A (v (p i))))]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · rw [Function.update_of_ne h, Function.comp_apply, Function.comp_apply,
      Function.update_of_ne (p.injective.ne h)]

/-- Symmetry in all slots but the first, and in the first two, is symmetry in all. -/
theorem isSymmetric_of_tail {r : ℕ} {t : HomTensor E (r + 2)}
    (htail : ∀ a, IsSymmetric (t.curryLeft a))
    (hswap : ∀ a b (w : Fin r → E), t (Fin.cons a (Fin.cons b w)) = t (Fin.cons b (Fin.cons a w))) :
    IsSymmetric t := by
  let H : Submonoid (Equiv.Perm (Fin (r + 2))) :=
    { carrier := {p | ∀ v : Fin (r + 2) → E, t (v ∘ p) = t v}
      one_mem' := fun v => rfl
      mul_mem' := fun {p q} hp hq v => by
        rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hq, hp] }
  suffices ∀ p, p ∈ H from fun p v => this p v
  have htop := Equiv.Perm.mclosure_swap_castSucc_succ (r + 1)
  have hle : Submonoid.closure (Set.range fun i : Fin (r + 1) =>
      Equiv.swap i.castSucc i.succ) ≤ H := by
    rw [Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩ v
    induction i using Fin.cases with
    | zero =>
      have h := hswap (v 1) (v 0) fun j => v j.succ.succ
      convert h using 2
      · funext j
        induction j using Fin.cases with
        | zero => simp
        | succ j =>
          induction j using Fin.cases with
          | zero => simp
          | succ j =>
            simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _), Fin.ext_iff]
      · funext j
        induction j using Fin.cases with
        | zero => simp
        | succ j =>
          induction j using Fin.cases with
          | zero => simp
          | succ j => simp
    | succ i =>
      have h := htail (v 0) (Equiv.swap i.castSucc i.succ) fun j => v j.succ
      rw [ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.curryLeft_apply] at h
      convert h using 2
      · funext j
        induction j using Fin.cases with
        | zero =>
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
            (by simp [Fin.ext_iff]) (Fin.succ_ne_zero _).symm, Fin.cons_zero]
        | succ j =>
          rw [Function.comp_apply, Fin.cons_succ, Function.comp_apply]
          congr 1
          show Equiv.swap i.succ.castSucc i.succ.succ j.succ = _
          rw [← Fin.succ_castSucc, (Fin.succ_injective _).swap_apply]
      · funext j
        induction j using Fin.cases with
        | zero => simp
        | succ j => simp
  intro p
  exact hle (by rw [htop]; trivial)

/-- Currying the first slot, as a linear isometry. -/
def uncurryCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℕ) : (E →L[ℂ] HomTensor E r) →L[ℂ] HomTensor E (r + 1) :=
  (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (r + 1) => E) E).symm.toLinearIsometry.toContinuousLinearMap

/-- The values of an uncurried map. -/
theorem uncurryCLM_apply (L : E →L[ℂ] HomTensor E r) (v : Fin (r + 1) → E) :
    uncurryCLM E r L v = L (v 0) (Fin.tail v) := rfl

/-- The values of an uncurried map on a tuple with the first entry apart. -/
theorem uncurryCLM_cons (L : E →L[ℂ] HomTensor E r) (a : E) (w : Fin r → E) :
    uncurryCLM E r L (Fin.cons a w) = L a w := by
  rw [uncurryCLM_apply, Fin.cons_zero, Fin.tail_cons]

/-- Symbols act on a tensor: `(c, t) ↦ (a ↦ c (a) · t)`. -/
def symbolAct (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℕ) :
    (E →L[ℂ] E →L[ℂ] E) →L[ℂ] HomTensor E r →L[ℂ] E →L[ℂ] HomTensor E r :=
  (ContinuousLinearMap.flipₗᵢ ℂ E (HomTensor E r)
      (HomTensor E r)).toLinearIsometry.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℂ E (E →L[ℂ] E) (HomTensor E r →L[ℂ] HomTensor E r) (actHom E r))

/-- The values of the action of symbols. -/
theorem symbolAct_apply (c : E →L[ℂ] E →L[ℂ] E) (t : HomTensor E r) (a : E) :
    symbolAct E r c t a = actHom E r (c a) t := rfl

/-- The covariant derivative of type `(1, 0)` of a tensor valued function for the symbols `C`:
the new slot is the first. -/
def nabla (C : E → E →L[ℂ] E →L[ℂ] E) (g : E → HomTensor E r) (z : E) : HomTensor E (r + 1) :=
  uncurryCLM E r (dholAt g z + symbolAct E r (C z) (g z))

/-- The values of the covariant derivative. -/
theorem nabla_apply (C : E → E →L[ℂ] E →L[ℂ] E) (g : E → HomTensor E r) (z : E)
    (v : Fin (r + 1) → E) :
    nabla C g z v = dholAt g z (v 0) (Fin.tail v) + C z (v 0) (g z (Fin.tail v)) -
      ∑ i, g z (Function.update (Fin.tail v) i (C z (v 0) (Fin.tail v i))) := by
  rw [nabla, uncurryCLM_apply, add_apply, add_apply, symbolAct_apply, actHom_apply]
  abel

/-- The covariant derivative of a one-form with values in tensors. -/
def nablaForm (C : E → E →L[ℂ] E →L[ℂ] E) (F : E → E →L[ℝ] HomTensor E r) (z : E) :
    E →L[ℝ] HomTensor E (r + 1) :=
  ((uncurryCLM E r).restrictScalars ℝ).comp
    ((linearPartCLM.restrictScalars ℝ).comp (fderiv ℝ F z).flip +
      ((symbolAct E r (C z)).restrictScalars ℝ).comp (F z))

/-- The covariant derivative of a form is that of its values on a fixed vector. -/
theorem nablaForm_apply {C : E → E →L[ℂ] E →L[ℂ] E} {F : E → E →L[ℝ] HomTensor E r}
    (hF : DifferentiableAt ℝ F z) (u : E) : nablaForm C F z u = nabla C (fun y => F y u) z := by
  have h : fderiv ℝ (fun y => F y u) z = (fderiv ℝ F z).flip u := by
    ext e : 1
    rw [(hF.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).fderiv]
    simp
  show uncurryCLM E r (linearPart ((fderiv ℝ F z).flip u) + symbolAct E r (C z) (F z u)) = _
  rw [← h]
  rfl

variable {C : E → E →L[ℂ] E →L[ℂ] E} {g : E → HomTensor E r}

/-- The covariant derivative commutes with scalars. -/
theorem nabla_const_smul (hg : DifferentiableAt ℝ g z) (c : ℂ) :
    nabla C (fun y => c • g y) z = c • nabla C g z := by
  have h : dholAt (fun y => c • g y) z = c • dholAt g z := ContinuousLinearMap.ext fun u => by
    simpa using dholAt_clm (c • ContinuousLinearMap.id ℂ (HomTensor E r)) hg u
  rw [nabla, nabla, h, map_smul, ← smul_add, map_smul]

/-- The covariant derivative is additive. -/
theorem nabla_fun_sub {g' : E → HomTensor E r} (hg : DifferentiableAt ℝ g z)
    (hg' : DifferentiableAt ℝ g' z) :
    nabla C (fun y => g y - g' y) z = nabla C g z - nabla C g' z := by
  have h : dholAt (fun y => g y - g' y) z = dholAt g z - dholAt g' z := by
    ext1 u
    simp only [dholAt_apply, fderiv_fun_sub hg hg', sub_apply]
    module
  simp only [nabla, h, map_sub, map_add]
  abel

/-- `∂g` is differentiable. -/
theorem differentiableAt_dholAt (hg : ContDiffAt ℝ 2 g z) :
    DifferentiableAt ℝ (dholAt g) z :=
  DifferentiableAt.congr_of_eventuallyEq
    ((linearPartCLM (E := E) (V := HomTensor E r)).restrictScalars ℝ |>.differentiableAt.comp z
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
    (Filter.Eventually.of_forall fun _ => rfl)

/-- The symbols applied to a function are differentiable. -/
theorem differentiableAt_symbolAct (hC : DifferentiableAt ℝ C z)
    (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (fun y => symbolAct E r (C y) (g y)) z :=
  ((ContinuousLinearMap.restrictScalarsL ℂ (HomTensor E r) (E →L[ℂ] HomTensor E r) ℝ
    ℝ).differentiableAt.comp z
      (((symbolAct E r).restrictScalars ℝ).differentiableAt.comp z hC)).clm_apply hg

/-- The commutation relation: `∂̄` of the covariant derivative is the covariant derivative of `∂̄`
plus the action of `∂̄C`. -/
theorem dbarAt_nabla (hC : DifferentiableAt ℝ C z) (hg : ContDiffAt ℝ 2 g z) (u : E) :
    dbarAt (nabla C g) z u =
      nabla C (fun y => dbarAt g y u) z + uncurryCLM E r (symbolAct E r (dbarAt C z u) (g z)) := by
  have hg1 := hg.differentiableAt (by norm_num)
  have hd := differentiableAt_dholAt hg
  have hsC : DifferentiableAt ℝ (fun y => symbolAct E r (C y)) z :=
    ((symbolAct E r).restrictScalars ℝ).differentiableAt.comp z hC
  have h1 : dbarAt (dholAt g) z u = dholAt (fun y => dbarAt g y u) z := by
    ext1 a
    rw [← dbarAt_dholAt hg a u]
    exact (dbarAt_clm (ContinuousLinearMap.apply ℂ (HomTensor E r) a) hd u).symm
  show dbarAt (fun y => uncurryCLM E r (dholAt g y + symbolAct E r (C y) (g y))) z u = _
  rw [dbarAt_clm (uncurryCLM E r) (hd.fun_add (differentiableAt_symbolAct hC hg1)),
    dbarAt_fun_add hd (differentiableAt_symbolAct hC hg1), add_apply, h1,
    dbarAt_clm_apply hsC hg1, dbarAt_clm (symbolAct E r) hC, nabla, ← map_add]
  congr 1
  abel

/-- Without torsion and without curvature of type `(2, 0)` two covariant derivatives commute. -/
theorem nabla_nabla_swap (hC : DifferentiableAt ℝ C z) (hg : ContDiffAt ℝ 2 g z)
    (hsymm : ∀ a b, C z a b = C z b a)
    (hflat : ∀ a b c, dholAt C z a b c + C z a (C z b c) = dholAt C z b a c + C z b (C z a c))
    (a b : E) (w : Fin r → E) :
    nabla C (nabla C g) z (Fin.cons a (Fin.cons b w)) =
      nabla C (nabla C g) z (Fin.cons b (Fin.cons a w)) := by
  have hg1 := hg.differentiableAt (by norm_num)
  have hd := differentiableAt_dholAt hg
  have hs := differentiableAt_symbolAct hC hg1
  have hD : DifferentiableAt ℝ (fun y => dholAt g y + symbolAct E r (C y) (g y)) z := hd.fun_add hs
  have hsC : DifferentiableAt ℝ (fun y => symbolAct E r (C y)) z :=
    ((symbolAct E r).restrictScalars ℝ).differentiableAt.comp z hC
  have hcurry : ∀ b, (nabla C g z).curryLeft b =
      dholAt g z b + actHom E r (C z b) (g z) := fun b => by
    refine ContinuousMultilinearMap.ext fun w => ?_
    rw [ContinuousMultilinearMap.curryLeft_apply, nabla, uncurryCLM_cons]
    rfl
  have key : ∀ a b, nabla C (nabla C g) z (Fin.cons a (Fin.cons b w)) =
      (dholAt (fun y => dholAt g y b) z a + actHom E r (dholAt C z a b) (g z) +
        actHom E r (C z b) (dholAt g z a) + actHom E r (C z a) (dholAt g z b) +
        actHom E r (C z a) (actHom E r (C z b) (g z)) -
        (nabla C g z).curryLeft (C z a b)) w := fun a b => by
    rw [nabla, uncurryCLM_cons, add_apply, add_apply, symbolAct_apply, actHom_cons,
      show dholAt (nabla C g) z a = uncurryCLM E r
        (dholAt (fun y => dholAt g y + symbolAct E r (C y) (g y)) z a) from
          dholAt_clm (uncurryCLM E r) hD a,
      uncurryCLM_cons, dholAt_fun_add hd hs, add_apply, dholAt_clm_apply hsC hg1,
      dholAt_clm (symbolAct E r) hC, hcurry b, map_add]
    simp only [add_apply, sub_apply, symbolAct_apply]
    rw [show dholAt (dholAt g) z a b = dholAt (fun y => dholAt g y b) z a from
      (dholAt_clm (ContinuousLinearMap.apply ℂ (HomTensor E r) b) hd a).symm]
    abel
  rw [key a b, key b a, dholAt_dholAt_symm hg a b, hsymm b a]
  have hop : dholAt C z a b - dholAt C z b a +
      ((C z a).comp (C z b) - (C z b).comp (C z a)) = 0 := ContinuousLinearMap.ext fun c => by
    have h := sub_eq_zero.2 (hflat a b c)
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, zero_apply]
    rw [← h]
    abel
  have h0 := congrArg (fun A => actHom E r A (g z)) hop
  rw [map_add, add_apply, ← actHom_bracket, map_sub, sub_apply, map_zero, zero_apply] at h0
  have h0' := DFunLike.congr_fun h0 w
  simp only [add_apply, sub_apply, zero_apply] at h0' ⊢
  rw [← sub_eq_zero, ← h0']
  abel

/-- The covariant derivative of symmetric tensors is symmetric in the old slots. -/
theorem isSymmetric_curryLeft_nabla (hg : DifferentiableAt ℝ g z)
    (hsym : ∀ᶠ y in 𝓝 z, IsSymmetric (g y)) (a : E) :
    IsSymmetric ((nabla C g z).curryLeft a) := fun p v => by
  rw [ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.curryLeft_apply, nabla,
    uncurryCLM_cons, uncurryCLM_cons, add_apply, add_apply, add_apply, symbolAct_apply,
    hsym.self_of_nhds.actHom (C z a) p v]
  congr 1
  let A := fun v : Fin r → E => ContinuousMultilinearMap.apply ℂ (fun _ : Fin r => E) E v
  refine (dholAt_clm (A (v ∘ p)) hg a).symm.trans ((?_ : _ = _).trans (dholAt_clm (A v) hg a))
  simp only [A, ContinuousMultilinearMap.apply_apply]
  rw [Filter.EventuallyEq.dholAt_eq (hsym.mono fun y hy => hy p v)]

/-- The covariant derivative of a smooth family is smooth. -/
theorem contDiffOn_nablaForm {s : Set E} (hs : IsOpen s) (hC : ContDiffOn ℝ ∞ C s)
    {F : E → E →L[ℝ] HomTensor E r} (hF : ContDiffOn ℝ ∞ F s) :
    ContDiffOn ℝ ∞ (nablaForm C F) s := by
  have h1 : ContDiffOn ℝ ∞ (fun y => (linearPartCLM.restrictScalars ℝ).comp
      ((fderiv ℝ F y).flip)) s :=
    (contDiffOn_const (c := (linearPartCLM (E := E) (V := HomTensor E r)).restrictScalars ℝ)).clm_comp
      ((ContinuousLinearMap.flipₗᵢ ℝ E E (HomTensor E r)).contDiff.comp_contDiffOn
        (hF.fderiv_of_isOpen hs (by simp)))
  have h2 : ContDiffOn ℝ ∞ (fun y => ((symbolAct E r (C y)).restrictScalars ℝ).comp (F y)) s :=
    ((ContinuousLinearMap.restrictScalarsL ℂ (HomTensor E r) (E →L[ℂ] HomTensor E r) ℝ
      ℝ).contDiff.comp_contDiffOn
        (((symbolAct E r).restrictScalars ℝ).contDiff.comp_contDiffOn hC)).clm_comp hF
  exact contDiffOn_const.clm_comp (h1.add h2)

end FurtherTheory.AtiyahClass

end
