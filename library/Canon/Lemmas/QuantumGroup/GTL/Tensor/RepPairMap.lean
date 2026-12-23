/-
The twist of a pair of representations under maps of algebras.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalUnique
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Step
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepAlgebra
import Canon.QuantumGroup.Yangian.DrinfeldTensor
import Mathlib.Algebra.Algebra.Prod
import Mathlib.RingTheory.Artinian.Module

/-!
# Functoriality of the twist

A map of algebras sending one pair of representations to another sends the R-matrices and the twist
of the first to those of the second, on a set given by the exceptional set of the step of the first
alone.  Through the product of two pairs this makes the twist natural; it is one when one of the
logarithms vanishes.

## Main results

* `QuantumGroup.GTL.RepPair.isStep_map`: the exceptional set of the image.
* `QuantumGroup.GTL.RepPair.twistElt_map`, `QuantumGroup.GTL.RepPair.rMatrix_map`
* `QuantumGroup.GTL.RepPair.eventually_twistElt_natural`
* `QuantumGroup.GTL.RepPair.twistElt_ofModules_eq_one`
-/

noncomputable section

open Filter Topology Finset
open scoped Matrix.Norms.Operator TensorProduct

namespace QuantumGroup.GTL

open Yangian

universe u v w v' w'

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}

/-- The exceptional set may be any finite set off which the step is an analytic unit. -/
theorem IsStep.of_analytic {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] {B L : ℂ → A}
    {a : A} {F : Finset ℂ} (h : IsStep B L a F) {G : Finset ℂ}
    (hG : ∀ z ∉ G, AnalyticAt ℂ B z ∧ IsUnit (B z)) : IsStep B L a G := by
  obtain ⟨r, C, hr⟩ := h.atInfty
  refine ⟨h.meromorphic, fun z hz => (hG z hz).1, fun z hz => (hG z hz).2,
    max r (∑ p ∈ G, ‖p‖), C, fun z hz => ⟨fun hm => absurd
      (single_le_sum (fun p _ => norm_nonneg p) hm) (not_le.2 ((le_max_right _ _).trans_lt hz)),
      (hr z ((le_max_left _ _).trans_lt hz)).2⟩⟩

section Basic

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (π : RepPair C ħ R)
  {R' : Type*} [NormedRing R'] [NormedAlgebra ℂ R'] (π' : RepPair C ħ R')

/-- The element `ξ_{i,r}` in the algebra. -/
theorem RepPair.coe_xi (b : Bool) (i : I) (r : ℕ) :
    (π.xi b i r : R) = xiSeq (π.rep b) i r :=
  rfl

variable {π π'} in
/-- The map of Cartan subalgebras of two pairs of which the second is the image of the first. -/
def RepPair.cartanHom (φ : R →ₐ[ℂ] R') (hφ : ∀ b, φ.comp (π.rep b) = π'.rep b) :
    π.cartan →ₐ[ℂ] π'.cartan :=
  (φ.comp π.cartan.val).codRestrict π'.cartan fun x => by
    suffices h : π.cartan ≤ π'.cartan.comap φ from h x.2
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨b, i, r⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨(b, i, r), by simp only [← hφ b]; rfl⟩

variable {π π'}

/-- The image of a pair under a map of algebras. -/
def RepPair.map (π : RepPair C ħ R) (φ : R →ₐ[ℂ] R') : RepPair C ħ R' where
  rep b := φ.comp (π.rep b)
  commute y z := (π.commute y z).map φ

/-- Units of the Cartan subalgebra are the elements that are units of the algebra. -/
theorem RepPair.isUnit_coe_iff [FiniteDimensional ℂ R] {x : π.cartan} :
    IsUnit (x : R) ↔ IsUnit x := by
  refine ⟨fun hx => ?_, fun hx => hx.map π.cartan.val⟩
  have : IsArtinianRing π.cartan := IsArtinianRing.of_finite ℂ π.cartan
  refine IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_right.2 fun a ha => Subtype.ext ?_)
  exact hx.mul_left_eq_zero.1 (congrArg Subtype.val ha)

/-- An algebra map commutes with the values of `ξ_i(u)`. -/
theorem map_xiVal {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
    (ρ : Yangian C ħ →ₐ[ℂ] A) (P : I → Finset ℂ) (K : ℕ) (i : I) (u : ℂ) :
    φ (xiVal ρ P K i u) = xiVal (φ.comp ρ) P K i u := by
  simp only [xiVal, xiPart, map_add, map_one, map_smul, map_sum]
  refine congrArg _ (congrArg _ (sum_congr rfl fun p _ => sum_congr rfl fun l _ => congrArg _ ?_))
  exact map_part φ.toLinearMap p l

/-- `ξ_i(u)` of a slot in the algebra. -/
theorem RepPair.coe_xiPair [FiniteDimensional ℂ R] (P : Bool → I → Finset ℂ) (K : ℕ) (b : Bool)
    (i : I) (u : ℂ) : (π.xiPair P K b i u : R) = xiVal (π.rep b) (P b) K i u := by
  rw [RepPair.xiPair, RepPair.incl]
  exact (Subalgebra.coe_inclusion _ _).trans (coe_xiCartan i u)

/-- Its value in the algebra. -/
@[simp]
theorem RepPair.coe_cartanHom (φ : R →ₐ[ℂ] R') (hφ : ∀ b, φ.comp (π.rep b) = π'.rep b)
    (x : π.cartan) : (RepPair.cartanHom φ hφ x : R') = φ x :=
  rfl

/-- The logarithms go to the logarithms. -/
theorem RepPair.cartanHom_log (φ : R →ₐ[ℂ] R') (hφ : ∀ b, φ.comp (π.rep b) = π'.rep b) (b : Bool)
    (i : I) (p : ℕ) : RepPair.cartanHom φ hφ (π.log b i p) = π'.log b i p := by
  refine Subtype.ext ?_
  rw [RepPair.coe_cartanHom, π.coe_log, π'.coe_log, map_logCoeff]
  simp only [map_unitSeries, ← hφ b]
  rfl

variable [Fintype I] (l : ℕ) (c : I → I → LaurentPolynomial ℤ)

/-- The logarithm of the step goes to that of the image. -/
theorem RepPair.cartanHom_stepLog (φ : R →ₐ[ℂ] R') (hφ : ∀ b, φ.comp (π.rep b) = π'.rep b)
    (m : ℕ) : RepPair.cartanHom φ hφ (π.stepLog l c m) = π'.stepLog l c m := by
  simp only [RepPair.stepLog, map_sum, map_smul, map_pairCoeff, RepPair.cartanHom_log]

/-- The residue goes to that of the image. -/
theorem RepPair.cartanHom_stepResidue (φ : R →ₐ[ℂ] R') (hφ : ∀ b, φ.comp (π.rep b) = π'.rep b) :
    RepPair.cartanHom φ hφ (π.stepResidue l c) = π'.stepResidue l c := by
  rw [RepPair.stepResidue, RepPair.stepResidue, map_neg, map_smul, RepPair.cartanHom_stepLog]

/-- The step is the value of one rational exponential at a translated point. -/
theorem RepPair.step_eq (σ : Bool) (z : ℂ) :
    π.step l c σ z =
      ratExpVal (-(sgn σ • π.stepLog l c)) (z - if σ then 0 else l * ħ) := by
  cases σ <;> simp [RepPair.step, sgn]

/-- That exponential is rational. -/
theorem RepPair.isRationalExp_sgn_stepLog [FiniteDimensional ℂ R] {P : Bool → I → Finset ℂ}
    {K : ℕ} (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (σ : Bool) :
    IsRationalExp (-(sgn σ • π.stepLog l c)) := by
  have h' := RepPair.isRationalExp_stepLog h l c
  cases σ
  · simpa [sgn] using h'
  · simpa [sgn] using h'.neg

variable [FiniteDimensional ℂ R] {l c} {P : Bool → I → Finset ℂ} {K : ℕ} {σ : Bool} {F : Finset ℂ}
  {L : ℂ → π.cartan} {a : π.cartan}

/-- Off the exceptional set of the first step the steps correspond. -/
theorem RepPair.step_map (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (φ : R →ₐ[ℂ] R')
    (hφ : ∀ b, φ.comp (π.rep b) = π'.rep b) (hF : IsStep (π.step l c σ) L a F) {z : ℂ}
    (hz : z ∉ F) : π'.step l c σ z = RepPair.cartanHom φ hφ (π.step l c σ z) := by
  set e := -(sgn σ • π.stepLog l c)
  have he : IsRationalExp e := RepPair.isRationalExp_sgn_stepLog l c h σ
  obtain ⟨hp, -⟩ := he.notMem_poles_and_eq (ContinuousLinearMap.id ℂ π.cartan)
    Function.injective_id (if σ then 0 else l * ħ) hF.analytic
    ⟨0, fun w _ => (π.step_eq l c σ w).symm⟩ hz
  rw [π.step_eq, π'.step_eq, he.map_ratExpVal _ hp]
  congr 1
  funext m
  simp [e, RepPair.cartanHom_stepLog]

variable [FiniteDimensional ℂ R']

/-- **An exceptional set of the step is one of the step of the image.** -/
theorem RepPair.isStep_map (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (φ : R →ₐ[ℂ] R')
    (hφ : ∀ b, φ.comp (π.rep b) = π'.rep b) (hF : IsStep (π.step l c σ) L a F) :
    IsStep (π'.step l c σ) (π'.stepVal l c σ) (sgn σ • π'.stepLog l c 2) F := by
  have h' : ∀ b, IsPoleBound (π'.rep b) (P b) K := fun b => hφ b ▸ (h b).comp φ
  obtain ⟨F', hF'⟩ := RepPair.exists_isStep (l := l) (c := c) h' σ
  refine hF'.of_analytic fun z hz => ⟨?_, ?_⟩
  · refine AnalyticAt.congr
      (((RepPair.cartanHom φ hφ).toLinearMap.toContinuousLinearMap.analyticAt _).comp
        (hF.analytic z hz)) ?_
    filter_upwards [F.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact (RepPair.step_map h φ hφ hF hw).symm
  · rw [RepPair.step_map h φ hφ hF hz]
    exact (hF.isUnit z hz).map _

omit [FiniteDimensional ℂ R'] in
/-- **A map of algebras commutes with the R-matrix.** -/
theorem RepPair.rMatrix_map (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (φ : R →ₐ[ℂ] R')
    (hφ : ∀ b, φ.comp (π.rep b) = π'.rep b) (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (hF : IsStep (π.step l c σ) L a F) {s : ℂ} (hs : s ∈ stepSet F (stepShift ħ l σ)) :
    (π'.rMatrix l c σ s : R') = φ (π.rMatrix l c σ s) :=
  congrArg Subtype.val (hF.stepSolution_map hω (RepPair.cartanHom φ hφ)
    (LinearMap.continuous_of_finiteDimensional (RepPair.cartanHom φ hφ).toLinearMap)
    (fun _ hz => RepPair.step_map h φ hφ hF hz) hs hs)

/-- **A map of algebras commutes with the twist.** -/
theorem RepPair.twistElt_map (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (φ : R →ₐ[ℂ] R')
    (hφ : ∀ b, φ.comp (π.rep b) = π'.rep b) (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (hF : IsStep (π.step l c σ) L (sgn σ • π.stepLog l c 2) F) {s : ℂ}
    (hs : s ∈ regStepSet F (stepShift ħ l σ)) :
    (π'.twistElt l c σ s : R') = φ (π.twistElt l c σ s) := by
  have := hF.regStepSolution_map hω (RepPair.cartanHom φ hφ)
    (LinearMap.continuous_of_finiteDimensional (RepPair.cartanHom φ hφ).toLinearMap)
    (fun _ hz => RepPair.step_map h φ hφ hF hz) hs hs
  rw [RepPair.neg_inv_smul_stepLog, RepPair.cartanHom_stepResidue] at this
  exact congrArg Subtype.val this

/-! ### The product of two pairs -/

variable (π π') in
/-- Two pairs in one product of algebras. -/
def RepPair.prod : RepPair C ħ (R × R') where
  rep b := (π.rep b).prod (π'.rep b)
  commute y z := (π.commute y z).prod (π'.commute y z)

omit [Fintype I] [FiniteDimensional ℂ R] [FiniteDimensional ℂ R'] in
/-- The product has the union of the poles. -/
theorem RepPair.isPoleBound_prod {P' : Bool → I → Finset ℂ} {K' : ℕ}
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (h' : ∀ b, IsPoleBound (π'.rep b) (P' b) K')
    (b : Bool) :
    IsPoleBound ((π.prod π').rep b) (fun i => P b i ∪ P' b i) (max K K') := fun ε i f =>
  Prod.ext
    ((map_evalSeq (AlgHom.fst ℂ R R').toLinearMap _ _).trans
      ((h b ε i).mono subset_union_left (le_max_left K K') f))
    ((map_evalSeq (AlgHom.snd ℂ R R').toLinearMap _ _).trans
      ((h' b ε i).mono subset_union_right (le_max_right K K') f))

/-- **What holds of both sets of `ξ_{i,r}` holds of both twists**, off a discrete set. -/
theorem RepPair.eventually_twistElt_mem {P' : Bool → I → Finset ℂ} {K' : ℕ}
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (h' : ∀ b, IsPoleBound (π'.rep b) (P' b) K')
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) (S : Subalgebra ℂ (R × R'))
    (hS : ∀ b i r, (xiSeq (π.rep b) i r, xiSeq (π'.rep b) i r) ∈ S) :
    ∀ᶠ s in codiscrete ℂ, ((π.twistElt l c σ s : R), (π'.twistElt l c σ s : R')) ∈ S := by
  have hp := RepPair.isPoleBound_prod h h'
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) hp σ
  filter_upwards [regStepSet_mem_codiscrete hω F] with s hs
  rw [RepPair.twistElt_map hp (AlgHom.fst ℂ R R') (fun _ => rfl) hω hF hs,
    RepPair.twistElt_map hp (AlgHom.snd ℂ R R') (fun _ => rfl) hω hF hs]
  refine (Algebra.adjoin_le ?_ : (π.prod π').cartan ≤ S) (SetLike.coe_mem _)
  rintro _ ⟨⟨b, i, r⟩, rfl⟩
  exact hS b i r

omit [FiniteDimensional ℂ R] [FiniteDimensional ℂ R'] in
/-- **The twist is one when the logarithm of one representation vanishes.** -/
theorem RepPair.twistElt_eq_one {b : Bool} (hlog : ∀ i p, π.log b i p = 0) (s : ℂ) :
    π.twistElt l c σ s = 1 := by
  have he : ∀ m, π.stepLog l c m = 0 := fun m => by
    cases b <;> simp [RepPair.stepLog, pairCoeff, hlog]
  have hc : (fun n => QuantumAffine.expCoeff (0 : ℕ → π.cartan) (n + 1)) = fun _ => 0 := funext
    fun n => by rw [← coeff_expSeries, expSeries_zero, PowerSeries.coeff_one, if_neg n.succ_ne_zero]
  have hB : ∀ z, π.step l c σ z = 1 := by
    intro z
    rw [π.step_eq, show -(sgn σ • π.stepLog l c) = 0 from funext fun m => by simp [he], ratExpVal,
      hc]
    have h0 : IsAdapted (fun _ : ℕ => (0 : π.cartan)) ∅ 0 := fun f => by
      simp [evalSeq_apply, LinearRecurrence.starProd, Polynomial.sum]
    rw [h0.value_eq (Finset.notMem_empty _), evalSeq_resolvent]
    simp
  have h1 : ∀ w, stepSolution (π.step l c σ) (stepShift ħ l σ) w = 1 := fun w => by
    simp only [stepSolution, hB, prod_const_one]
    exact tendsto_const_nhds.limUnder_eq
  simp only [RepPair.twistElt, regStepSolution, h1, RepPair.stepResidue, he, smul_zero, neg_zero,
    NormedSpace.exp_zero, mul_one, prod_const_one]
  exact tendsto_const_nhds.limUnder_eq

omit [Fintype I] [FiniteDimensional ℂ R] [FiniteDimensional ℂ R'] in
/-- The logarithm vanishes when the `ξ_{i,r}` do. -/
theorem RepPair.log_eq_zero {b : Bool} (hξ : ∀ i r, xiSeq (π.rep b) i r = 0) (i : I) (p : ℕ) :
    π.log b i p = 0 := by
  have hx : π.xi b i = fun _ => 0 := funext fun r => Subtype.ext (hξ i r)
  rw [RepPair.log, hx]
  induction p + 1 using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [logCoeff]
    | succ n =>
      rw [logCoeff, Finset.sum_eq_zero fun m _ => by rw [ih m m.2, zero_mul, smul_zero]]
      simp

end Basic

/-! ### Modules -/

section Intertwiners

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {V' : Type*} [AddCommGroup V'] [Module ℂ V']

/-- The pairs of operators that intertwine a linear map. -/
def intertwiners (m : V →ₗ[ℂ] V') : Subalgebra ℂ (Module.End ℂ V × Module.End ℂ V') where
  carrier := {x | m ∘ₗ x.1 = x.2 ∘ₗ m}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, Module.End.mul_eq_comp] at hx hy ⊢
    rw [← LinearMap.comp_assoc, hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hx hy ⊢
    rw [LinearMap.comp_add, hx, hy, LinearMap.add_comp]
  algebraMap_mem' a := by
    ext v
    simp [Module.algebraMap_end_apply]

end Intertwiners

section Modules

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
  {V' : Type v'} [AddCommGroup V'] [Module ℂ V'] [Module (Yangian C ħ) V']
  [IsScalarTower ℂ (Yangian C ħ) V'] [FiniteDimensional ℂ V']
  {W' : Type w'} [AddCommGroup W'] [Module ℂ W'] [Module (Yangian C ħ) W']
  [IsScalarTower ℂ (Yangian C ħ) W'] [FiniteDimensional ℂ W']
  [Fintype I] {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {σ : Bool}

/-- **The twist of two modules is natural.** -/
theorem RepPair.eventually_twistElt_natural {P P' : Bool → I → Finset ℂ} {K K' : ℕ}
    (h : ∀ b, IsPoleBound ((RepPair.ofModules C ħ V W).rep b) (P b) K)
    (h' : ∀ b, IsPoleBound ((RepPair.ofModules C ħ V' W').rep b) (P' b) K')
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) (f : V →ₗ[ℂ] V')
    (hf : ∀ (a : Yangian C ħ) x, f (a • x) = a • f x) (g : W →ₗ[ℂ] W')
    (hg : ∀ (a : Yangian C ħ) x, g (a • x) = a • g x) :
    ∀ᶠ s in codiscrete ℂ,
      TensorProduct.map f g ∘ₗ
          (tensorMatrix V W).symm ((RepPair.ofModules C ħ V W).twistElt l c σ s) =
        (tensorMatrix V' W').symm ((RepPair.ofModules C ħ V' W').twistElt l c σ s) ∘ₗ
          TensorProduct.map f g := by
  refine RepPair.eventually_twistElt_mem h h' hω ((intertwiners (TensorProduct.map f g)).comap
    (((tensorMatrix V W).symm.toAlgHom.comp (AlgHom.fst ℂ _ _)).prod
      ((tensorMatrix V' W').symm.toAlgHom.comp (AlgHom.snd ℂ _ _)))) ?_
  intro b i r
  change TensorProduct.map f g ∘ₗ
    (tensorMatrix V W).symm (xiSeq ((RepPair.ofModules C ħ V W).rep b) i r) =
      (tensorMatrix V' W').symm (xiSeq ((RepPair.ofModules C ħ V' W').rep b) i r) ∘ₗ
        TensorProduct.map f g
  refine TensorProduct.ext' fun x y => ?_
  cases b <;> simp [RepPair.ofModules, xiSeq, TensorProduct.liftAux_tmul, hf, hg]

/-- **The twist is one when a factor is trivial.** -/
theorem RepPair.twistElt_ofModules_eq_one
    (h : IsTrivialModule C ħ V ∨ IsTrivialModule C ħ W) (s : ℂ) :
    (RepPair.ofModules C ħ V W).twistElt l c σ s = 1 := by
  rcases h with h | h
  · refine RepPair.twistElt_eq_one (b := true) (RepPair.log_eq_zero fun i r => ?_) s
    refine (tensorMatrix V W).symm.injective (TensorProduct.ext' fun x y => ?_)
    simp [RepPair.ofModules, xiSeq, TensorProduct.liftAux_tmul, (h.2 x i r).1]
  · refine RepPair.twistElt_eq_one (b := false) (RepPair.log_eq_zero fun i r => ?_) s
    refine (tensorMatrix V W).symm.injective (TensorProduct.ext' fun x y => ?_)
    simp [RepPair.ofModules, xiSeq, TensorProduct.liftAux_tmul, (h.2 y i r).1]

end Modules

end QuantumGroup.GTL

end
