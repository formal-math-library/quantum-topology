/-
Integrals of closed two-forms over maps of a torus.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.PrimitiveOn
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Analysis.SmoothDivision

/-!
# Integrals over tori

A doubly periodic map of the plane is a torus, and the integral of a closed two-form over it is
unchanged under homotopies inside the domain of the form.

## Main definitions and results

* `Manifold.torusIntegral I T ν`: the integral over a period square.
* `Manifold.torusIntegral_eq_of_homotopy`: homotopy invariance.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- In three variables, periodic in the last two, the integral over a period square in these of a
closed two-form does not depend on the first. -/
theorem integral_square_eq_of_closed {σ : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hd : ∀ p, _root_.extDeriv σ p = 0)
    (hu : ∀ s u v, σ (s, u + 1, v) = σ (s, u, v)) (hv : ∀ s u v, σ (s, u, v + 1) = σ (s, u, v))
    (a b : ℝ) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, σ (a, u, v) ![(0, 1, 0), (0, 0, 1)]) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, σ (b, u, v) ![(0, 1, 0), (0, 0, 1)] := by
  let E3 := ℝ × ℝ × ℝ
  set es : E3 := (1, 0, 0)
  set eu : E3 := (0, 1, 0)
  set ev : E3 := (0, 0, 1)
  let P12 : E3 → ℝ := fun p => σ p ![eu, ev]
  let P02 : E3 → ℝ := fun p => σ p ![es, ev]
  let P01 : E3 → ℝ := fun p => σ p ![es, eu]
  have hP : ∀ w : Fin 2 → E3, ContDiff ℝ ∞ fun p => σ p w := fun w =>
    (ContinuousAlternatingMap.apply ℝ E3 ℝ w).contDiff.comp hσ
  have hD : ∀ (w : Fin 2 → E3) (e : E3), ContDiff ℝ ∞ fun p => fderiv ℝ (fun p => σ p w) p e :=
    fun w e => ((hP w).fderiv_right (by simp)).clm_apply contDiff_const
  have hkey : ∀ p, fderiv ℝ P12 p es = fderiv ℝ P02 p eu - fderiv ℝ P01 p ev := by
    intro p
    have h := congrArg (fun χ : E3 [⋀^Fin 3]→L[ℝ] ℝ => χ ![es, eu, ev]) (hd p)
    rw [_root_.extDeriv_apply (hσ.differentiable (by simp) p), Fin.sum_univ_three] at h
    have h0 : Fin.removeNth (0 : Fin 3) ![es, eu, ev] = ![eu, ev] := by
      funext j; fin_cases j <;> rfl
    have h1 : Fin.removeNth (1 : Fin 3) ![es, eu, ev] = ![es, ev] := by
      funext j; fin_cases j <;> rfl
    have h2 : Fin.removeNth (2 : Fin 3) ![es, eu, ev] = ![es, eu] := by
      funext j; fin_cases j <;> rfl
    rw [h0, h1, h2] at h
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, Fin.val_two,
      even_two, Even.neg_pow, one_pow, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h
    linarith
  have hs : ∀ (F : E3 → ℝ), ContDiff ℝ ∞ F → ∀ s u v,
      HasDerivAt (fun s => F (s, u, v)) (fderiv ℝ F (s, u, v) es) s := fun F hF s u v =>
    (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk ((hasDerivAt_const s u).prodMk (hasDerivAt_const s v)))
  have hu' : ∀ (F : E3 → ℝ), ContDiff ℝ ∞ F → ∀ s u v,
      HasDerivAt (fun u => F (s, u, v)) (fderiv ℝ F (s, u, v) eu) u := fun F hF s u v =>
    (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u s).prodMk ((hasDerivAt_id' u).prodMk (hasDerivAt_const u v)))
  have hv' : ∀ (F : E3 → ℝ), ContDiff ℝ ∞ F → ∀ s u v,
      HasDerivAt (fun v => F (s, u, v)) (fderiv ℝ F (s, u, v) ev) v := fun F hF s u v =>
    (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v s).prodMk ((hasDerivAt_const v u).prodMk (hasDerivAt_id' v)))
  have h12 := hP ![eu, ev]
  have h02 := hP ![es, ev]
  have h01 := hP ![es, eu]
  let J : ℝ → ℝ → ℝ := fun s u => ∫ v in (0 : ℝ)..1, P12 (s, u, v)
  let J' : ℝ → ℝ → ℝ := fun s u => ∫ v in (0 : ℝ)..1, fderiv ℝ P12 (s, u, v) es
  let Q : ℝ → ℝ → ℝ := fun s u => ∫ v in (0 : ℝ)..1, P02 (s, u, v)
  let Q' : ℝ → ℝ → ℝ := fun s u => ∫ v in (0 : ℝ)..1, fderiv ℝ P02 (s, u, v) eu
  have hJ : ∀ s u, HasDerivAt (fun s => J s u) (J' s u) s := fun s u =>
    SmoothDivision.hasDerivAt_intervalIntegral_of_continuous (fun x v => hs P12 h12 x u v)
      (fun x => h12.continuous.comp (by fun_prop))
      ((hD ![eu, ev] es).continuous.comp (by fun_prop)) 0 1 s
  have hJc : Continuous (Function.uncurry J) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q : ℝ × ℝ => fun v => P12 (q.1, q.2, v)) (h12.continuous.comp (by fun_prop)) 0 1
  have hJ'c : Continuous (Function.uncurry J') :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q : ℝ × ℝ => fun v => fderiv ℝ P12 (q.1, q.2, v) es)
      ((hD ![eu, ev] es).continuous.comp (by fun_prop)) 0 1
  have hQ : ∀ s u, HasDerivAt (Q s) (Q' s u) u := fun s u =>
    SmoothDivision.hasDerivAt_intervalIntegral_of_continuous (fun x v => hu' P02 h02 s x v)
      (fun x => h02.continuous.comp (by fun_prop))
      ((hD ![es, ev] eu).continuous.comp (by fun_prop)) 0 1 u
  have hQ'c : ∀ s, Continuous (Q' s) := fun s =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u : ℝ => fun v => fderiv ℝ P02 (s, u, v) eu)
      ((hD ![es, ev] eu).continuous.comp (by fun_prop)) 0 1
  have hJQ : ∀ s u, J' s u = Q' s u := by
    intro s u
    have hR : (∫ v in (0 : ℝ)..1, fderiv ℝ P01 (s, u, v) ev) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hv' P01 h01 s u v)
        (((hD ![es, eu] ev).continuous.comp (by fun_prop)).intervalIntegrable 0 1)]
      have := hv s u 0
      rw [zero_add] at this
      simp [P01, this]
    simp only [J', Q', hkey]
    have hc : ∀ (w : Fin 2 → E3) (e : E3),
        Continuous fun v : ℝ => fderiv ℝ (fun p => σ p w) (s, u, v) e := fun w e =>
      (hD w e).continuous.comp (by fun_prop : Continuous fun v : ℝ => ((s, u, v) : E3))
    refine (intervalIntegral.integral_sub ((hc ![es, ev] eu).intervalIntegrable 0 1)
      ((hc ![es, eu] ev).intervalIntegrable 0 1)).trans ?_
    rw [show (∫ v in (0 : ℝ)..1, fderiv ℝ (fun p => σ p ![es, eu]) (s, u, v) ev) = 0 from hR,
      sub_zero]
  have hA : ∀ s, HasDerivAt (fun s => ∫ u in (0 : ℝ)..1, J s u) 0 s := by
    intro s
    refine (SmoothDivision.hasDerivAt_intervalIntegral_of_continuous hJ
      (fun x => hJc.comp (by fun_prop : Continuous fun u : ℝ => (x, u))) hJ'c 0 1 s).congr_deriv ?_
    simp only [hJQ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hQ s u)
      ((hQ'c s).intervalIntegrable 0 1)]
    have := fun v => hu s 0 v
    simp only [zero_add] at this
    simp [Q, P02, this]
  exact is_const_of_deriv_eq_zero (fun s => (hA s).differentiableAt) (fun s => (hA s).deriv) a b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The integral of a two-form over a period square of a doubly periodic map of the plane. -/
def torusIntegral (T : ℝ × ℝ → M) (ν : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    (show (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ from pullback 𝓘(ℝ, ℝ × ℝ) I T ν (u, v)) ![(1, 0), (0, 1)]

variable [IsManifold I ∞ M] {W : Set M} {ν ν' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The pull-back of a smooth form to a normed space is a smooth map. -/
theorem IsSmoothFormOn.contDiff_pullback {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (h : IsSmoothFormOn I W θ)
    {f : P → M} (hf : ContMDiff 𝓘(ℝ, P) I ∞ f) (hfW : ∀ p, f p ∈ W) :
    ContDiff ℝ ∞ (fun p => (show P [⋀^Fin k]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, P) I f θ p)) :=
  contDiff_iff_contDiffAt.2 fun p => isSmoothFormOn_self_iff.1
    (h.pullback isOpen_univ (fun x _ => hf x) fun x _ => hfW x) p (mem_univ p)

/-- The integral over a torus is additive. -/
theorem torusIntegral_sub {T : ℝ × ℝ → M} (hT : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ T)
    (hTW : ∀ p, T p ∈ W) (hν : IsSmoothFormOn I W ν) (hν' : IsSmoothFormOn I W ν') :
    torusIntegral I T (ν - ν') = torusIntegral I T ν - torusIntegral I T ν' := by
  let g : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) → ℝ × ℝ → ℝ := fun θ p =>
    (show (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ from pullback 𝓘(ℝ, ℝ × ℝ) I T θ p) ![(1, 0), (0, 1)]
  have hc : ∀ θ, IsSmoothFormOn I W θ → Continuous (g θ) := fun θ h =>
    ((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![((1 : ℝ), (0 : ℝ)), (0, 1)]).contDiff.comp
      (h.contDiff_pullback hT hTW)).continuous
  have hc' : ∀ θ, IsSmoothFormOn I W θ → ∀ u : ℝ, Continuous fun v : ℝ => g θ (u, v) :=
    fun θ h u => (hc θ h).comp (Continuous.prodMk_right u)
  have hi : ∀ θ, IsSmoothFormOn I W θ →
      Continuous fun u : ℝ => ∫ v in (0 : ℝ)..1, g θ (u, v) := fun θ h =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v => g θ (u, v)) (hc θ h) 0 1
  have h1 : ∀ u : ℝ, (∫ v in (0 : ℝ)..1, g (ν - ν') (u, v)) =
      (∫ v in (0 : ℝ)..1, g ν (u, v)) - ∫ v in (0 : ℝ)..1, g ν' (u, v) := fun u =>
    intervalIntegral.integral_sub ((hc' ν hν u).intervalIntegrable 0 1)
      ((hc' ν' hν' u).intervalIntegrable 0 1)
  exact (intervalIntegral.integral_congr fun u _ => h1 u).trans
    (intervalIntegral.integral_sub ((hi ν hν).intervalIntegrable 0 1)
      ((hi ν' hν').intervalIntegrable 0 1))

omit [IsManifold I ∞ M] in
/-- The integral over a torus of a multiple. -/
theorem torusIntegral_smul (T : ℝ × ℝ → M) (c : ℝ)
    (θ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    torusIntegral I T (c • θ) = c * torusIntegral I T θ := by
  simp only [torusIntegral, ← intervalIntegral.integral_const_mul]
  rfl

/-- The integral over a torus of a finite sum. -/
theorem torusIntegral_sum {T : ℝ × ℝ → M} (hT : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ T)
    (hTW : ∀ p, T p ∈ W) {ι : Type*} (t : Finset ι)
    {f : ι → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ i ∈ t, IsSmoothFormOn I W (f i)) :
    torusIntegral I T (∑ i ∈ t, f i) = ∑ i ∈ t, torusIntegral I T (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using torusIntegral_smul (I := I) T 0
      (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
  | insert i t hi ih =>
    have h1 := h i (Finset.mem_insert_self i t)
    have h2 := isSmoothFormOn_sum t fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih fun j hj => h j (Finset.mem_insert_of_mem hj)]
    have h3 := torusIntegral_sub hT hTW (h1.add h2) h2
    rw [add_sub_cancel_right] at h3
    linarith

/-- **The integral of a closed two-form over a torus is invariant under homotopy.** -/
theorem torusIntegral_eq_of_homotopy {T : ℝ → ℝ × ℝ → M}
    (hT : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => T q.1 q.2)
    (hTW : ∀ s p, T s p ∈ W) (hν : IsSmoothFormOn I W ν) (hd : ∀ x ∈ W, extDeriv I ν x = 0)
    (hu : ∀ s u v, T s (u + 1, v) = T s (u, v)) (hv : ∀ s u v, T s (u, v + 1) = T s (u, v))
    (a b : ℝ) : torusIntegral I (T a) ν = torusIntegral I (T b) ν := by
  set F : ℝ × ℝ × ℝ → M := fun q => T q.1 q.2 with hF
  set σ : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ := pullback 𝓘(ℝ, ℝ × ℝ × ℝ) I F ν
  have hσ : ContDiff ℝ ∞ σ := hν.contDiff_pullback hT fun q => hTW q.1 q.2
  have hσd : ∀ p, _root_.extDeriv σ p = 0 := by
    intro p
    have h1 := hν.extDeriv_pullback isOpen_univ (fun q _ => hT q) (fun q _ => hTW q.1 q.2)
      (mem_univ p)
    refine (congrFun (extDeriv_self (E := ℝ × ℝ × ℝ) (V := ℝ) (k := 2) σ) p).symm.trans
      (h1.trans (ContinuousAlternatingMap.ext fun w => ?_))
    rw [pullback_apply, hd _ (hTW p.1 p.2)]
    rfl
  have hper : ∀ c : ℝ × ℝ × ℝ, (∀ q, F (q + c) = F q) → ∀ q, σ (q + c) = σ q := by
    intro c hc q
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F q = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F (q + c) := by
      conv_lhs => rw [show F = F ∘ fun y => y + c from funext fun y => (hc y).symm]
      have hdv : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y + c)
          (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) q := (hasFDerivAt_id q).add_const c
      rw [mfderiv_comp q (hT.mdifferentiableAt (by simp)) hdv.hasMFDerivAt.mdifferentiableAt,
        hdv.hasMFDerivAt.mfderiv]
      rfl
    refine ContinuousAlternatingMap.ext fun w => ?_
    show ν (F (q + c)) (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F (q + c) (w i)) =
      ν (F q) (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F q (w i))
    rw [← h1, hc q]
    rfl
  have hslice : ∀ s, torusIntegral I (T s) ν =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, σ (s, u, v) ![(0, 1, 0), (0, 0, 1)] := by
    intro s
    refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => ?_
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => ((s, p) : ℝ × ℝ × ℝ))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (u, v) :=
      hasFDerivAt_prodMk_right s (u, v)
    show ν (F (s, u, v)) (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) I (F ∘ fun p : ℝ × ℝ => (s, p)) (u, v)
        (![((1 : ℝ), (0 : ℝ)), (0, 1)] i)) =
      ν (F (s, u, v)) (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F (s, u, v)
        (![((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0, 0, 1)] i))
    rw [mfderiv_comp (u, v) (hT.mdifferentiableAt (by simp))
      h2.hasMFDerivAt.mdifferentiableAt, h2.hasMFDerivAt.mfderiv]
    refine congrArg (ν (F (s, u, v))) (funext fun i => ?_)
    fin_cases i <;> rfl
  rw [hslice, hslice]
  refine integral_square_eq_of_closed hσ hσd (fun s u v => ?_) (fun s u v => ?_) a b
  · have := hper (0, 1, 0) (fun ⟨q, u, v⟩ => by simpa [F] using hu q u v) (s, u, v)
    simpa using this
  · have := hper (0, 0, 1) (fun ⟨q, u, v⟩ => by simpa [F] using hv q u v) (s, u, v)
    simpa using this

end Manifold

end
