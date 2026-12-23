import Canon.Models.TuraevBraid.PartialTrace

namespace TuraevBraid

open TensorProduct

section Core

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
  [FiniteDimensional K A] [FiniteDimensional K V]

omit [FiniteDimensional K A] in
/-- `Tr₂(X (μ ⊗ μ)) = Tr₂(X (id ⊗ μ)) ∘ μ`. -/
theorem partialTrace_mul_map_self (X : Module.End K (V ⊗[K] V)) (μ : Module.End K V) :
    LinearMap.partialTrace K V V (X * TensorProduct.map μ μ) =
      LinearMap.partialTrace K V V (X * μ.lTensor V) * μ := by
  rw [← partialTrace_mul_rTensor, mul_assoc, Module.End.mul_eq_comp (μ.lTensor V),
    LinearMap.lTensor_comp_rTensor]

omit [FiniteDimensional K A] in
/-- The case `n = 0` of stabilization: if `Tr₂(X (id ⊗ μ)) = c · id`, then
`Tr(X (μ ⊗ μ)) = c · Tr(μ)`. -/
theorem trace_mul_map_self (X : Module.End K (V ⊗[K] V)) (μ : Module.End K V) (c : K)
    (h : LinearMap.partialTrace K V V (X * μ.lTensor V) = c • 1) :
    LinearMap.trace K (V ⊗[K] V) (X * TensorProduct.map μ μ) = c * LinearMap.trace K V μ := by
  rw [trace_eq_trace_partialTrace, partialTrace_mul_map_self, h, smul_mul_assoc, one_mul,
    map_smul, smul_eq_mul]

omit [FiniteDimensional K A] [FiniteDimensional K V] in
/-- The enhancement `m ⊗ μ ⊗ μ` of `(A ⊗ V) ⊗ V` is `m` on `A` after `μ ⊗ μ` on the last two
factors. -/
theorem map_map_eq (m : Module.End K A) (μ : Module.End K V) :
    TensorProduct.map (TensorProduct.map m μ) μ =
      (m.rTensor V).rTensor V *
        (TensorProduct.assoc K A V V).symm.conj ((TensorProduct.map μ μ).lTensor A) := by
  refine TensorProduct.ext_threefold fun a v w => ?_
  simp [LinearEquiv.conj_apply_apply]

omit [FiniteDimensional K A] in
/-- Moving `m` on `A` past `X` on the last two factors, and collecting. -/
theorem rTensor_mul_conj_mul_map_map (F : Module.End K (A ⊗[K] V))
    (X : Module.End K (V ⊗[K] V)) (m : Module.End K A) (μ : Module.End K V) :
    F.rTensor V * (TensorProduct.assoc K A V V).symm.conj (X.lTensor A) *
        TensorProduct.map (TensorProduct.map m μ) μ =
      (F * m.rTensor V).rTensor V *
        (TensorProduct.assoc K A V V).symm.conj ((X * TensorProduct.map μ μ).lTensor A) := by
  induction X using end_tensor_induction with
  | h0 => simp
  | hadd x y hx hy =>
    simp only [LinearMap.lTensor_add, map_add, mul_add, add_mul] at hx hy ⊢
    rw [hx, hy]
  | hmap x y =>
    rw [map_map_eq]
    refine TensorProduct.ext_threefold fun a v w => ?_
    simp [LinearEquiv.conj_apply_apply]

/-- The traced enhancement law, the algebraic core of Markov's stabilization move: if
`Tr₂(X (id ⊗ μ)) = c · id`, then `Tr((F ⊗ id)(id ⊗ X)(m ⊗ μ ⊗ μ)) = c · Tr(F (m ⊗ μ))`. -/
theorem trace_stabilization_core (F : Module.End K (A ⊗[K] V)) (X : Module.End K (V ⊗[K] V))
    (m : Module.End K A) (μ : Module.End K V) (c : K)
    (h : LinearMap.partialTrace K V V (X * μ.lTensor V) = c • 1) :
    LinearMap.trace K ((A ⊗[K] V) ⊗[K] V)
        (F.rTensor V * (TensorProduct.assoc K A V V).symm.conj (X.lTensor A) *
          TensorProduct.map (TensorProduct.map m μ) μ) =
      c * LinearMap.trace K (A ⊗[K] V) (F * TensorProduct.map m μ) := by
  rw [rTensor_mul_conj_mul_map_map, trace_eq_trace_partialTrace,
    partialTrace_rTensor_mul_lTensor, partialTrace_mul_map_self, h, smul_mul_assoc, one_mul,
    LinearMap.lTensor_smul, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc,
    Module.End.mul_eq_comp (m.rTensor V), LinearMap.rTensor_comp_lTensor]

end Core

section Operator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Stabilization at `n = 0`, on `V ⊗ V`: `Tr(R (μ ⊗ μ)) = a b Tr(μ)`. -/
theorem trace_R_mul_map_μ (S : EnhancedYangBaxterOperator K V) :
    LinearMap.trace K (V ⊗[K] V) (S.R.toLinearMap * TensorProduct.map S.μ.toLinearMap S.μ) =
      ((S.a * S.b : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap :=
  trace_mul_map_self _ _ _ S.partialTrace_R

/-- Stabilization at `n = 0`, on `V ⊗ V`, negative crossing: `Tr(R⁻¹ (μ ⊗ μ)) = a⁻¹ b Tr(μ)`. -/
theorem trace_R_symm_mul_map_μ (S : EnhancedYangBaxterOperator K V) :
    LinearMap.trace K (V ⊗[K] V)
        (S.R.symm.toLinearMap * TensorProduct.map S.μ.toLinearMap S.μ) =
      ((S.a⁻¹ * S.b : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap :=
  trace_mul_map_self _ _ _ S.partialTrace_R_symm

end Operator

end TuraevBraid

namespace TuraevBraid

open TensorProduct

section Enhancement

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- `lastSplit k` carries `μ^{⊗k} ⊗ μ` to `μ^{⊗(k+1)}`. -/
theorem lastSplit_map (k : ℕ) (μ : Module.End K V) (x : ⨂[K]^k V ⊗[K] V) :
    lastSplit k (TensorProduct.map (PiTensorProduct.map fun _ : Fin k => μ) μ x) =
      PiTensorProduct.map (fun _ : Fin (k + 1) => μ) (lastSplit k x) := by
  have key : (lastSplit (K := K) (V := V) k).toLinearMap ∘ₗ
        TensorProduct.map (PiTensorProduct.map fun _ : Fin k => μ) μ =
      PiTensorProduct.map (fun _ : Fin (k + 1) => μ) ∘ₗ
        (lastSplit (K := K) (V := V) k).toLinearMap := by
    refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun a =>
      LinearMap.ext fun v => ?_))
    simp only [lastSplit, LinearMap.compr₂ₛₗ_apply, LinearMap.compMultilinearMap_apply,
      TensorProduct.mk_apply, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
      PiTensorProduct.map_tprod, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      PiTensorProduct.subsingletonEquiv_symm_apply']
    rw [← TensorPower.gMul_def, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod,
      TensorPower.tprod_mul_tprod, PiTensorProduct.map_tprod]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  exact LinearMap.congr_fun key x

omit [FiniteDimensional K V] in
/-- The enhancement on `V^{⊗(k+1)}` is `μ^{⊗k} ⊗ μ` moved along `lastSplit k`. -/
theorem map_succ_eq_conj (k : ℕ) (μ : Module.End K V) :
    PiTensorProduct.map (fun _ : Fin (k + 1) => μ) =
      (lastSplit k).conj (TensorProduct.map (PiTensorProduct.map fun _ : Fin k => μ) μ) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearEquiv.conj_apply_apply, lastSplit_map, LinearEquiv.apply_symm_apply]

end Enhancement

section Assembly

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The splitting `(V^{⊗k} ⊗ V) ⊗ V ≃ V^{⊗(k+2)}` of the last two factors, one at a time. -/
noncomputable def lastTwoSplit' (k : ℕ) : (⨂[K]^k V ⊗[K] V) ⊗[K] V ≃ₗ[K] ⨂[K]^(k + 2) V :=
  TensorProduct.congr (lastSplit k) (LinearEquiv.refl K V) ≪≫ₗ lastSplit (k + 1)

omit [FiniteDimensional K V] in
/-- Conjugation is multiplicative. -/
theorem conj_mul {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (e : M ≃ₗ[K] N) (f g : Module.End K M) : e.conj (f * g) = e.conj f * e.conj g := by
  rw [Module.End.mul_eq_comp, LinearEquiv.conj_comp]
  rfl

omit [FiniteDimensional K V] in
/-- Conjugating by a composite of equivalences is conjugating by each in turn. -/
theorem conj_trans_apply {M N P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] [AddCommGroup P] [Module K P] (e₁ : M ≃ₗ[K] N) (e₂ : N ≃ₗ[K] P)
    (f : Module.End K M) : (e₁ ≪≫ₗ e₂).conj f = e₂.conj (e₁.conj f) :=
  rfl

omit [FiniteDimensional K V] in
/-- Conjugating `Z ⊗ μ` by `e ⊗ id` gives `(e Z e⁻¹) ⊗ μ`. -/
theorem congr_conj_map {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (e : M ≃ₗ[K] N) (Z : Module.End K M) (μ : Module.End K V) :
    (TensorProduct.congr e (LinearEquiv.refl K V)).conj (TensorProduct.map Z μ) =
      TensorProduct.map (e.conj Z) μ := by
  refine TensorProduct.ext' fun a v => ?_
  simp [LinearEquiv.conj_apply_apply]

/-- Traced stabilization on tensor powers: with `G` on `V^{⊗(n+1)}` placed as `G ⊗ id` and `X`
on the last two factors, if `Tr₂(X (id ⊗ μ)) = c · id` then
`Tr((G ⊗ id)(id^{⊗n} ⊗ X) μ^{⊗(n+2)}) = c · Tr(G μ^{⊗(n+1)})`. -/
theorem trace_stabilization_tensorPower (n : ℕ) (G : Module.End K (⨂[K]^(n + 1) V))
    (X : Module.End K (V ⊗[K] V)) (μ : Module.End K V) (c : K)
    (h : LinearMap.partialTrace K V V (X * μ.lTensor V) = c • 1) :
    LinearMap.trace K (⨂[K]^(n + 2) V)
        ((lastSplit (n + 1)).conj (G.rTensor V) * (lastTwoSplit n).conj (X.lTensor _) *
          PiTensorProduct.map fun _ => μ) =
      c * LinearMap.trace K (⨂[K]^(n + 1) V) (G * PiTensorProduct.map fun _ => μ) := by
  have hG : G = (lastSplit n).conj ((lastSplit n).symm.conj G) := by simp
  have h4 : (PiTensorProduct.map fun _ : Fin (n + 1) => μ) =
      (lastSplit n).conj (TensorProduct.map (PiTensorProduct.map fun _ : Fin n => μ) μ) :=
    map_succ_eq_conj n μ
  have h1 : (lastSplit (n + 1)).conj (G.rTensor V) =
      (lastTwoSplit' n).conj (((lastSplit n).symm.conj G).rTensor V) := by
    show _ = (lastSplit (n + 1)).conj
      ((TensorProduct.congr (lastSplit n) (LinearEquiv.refl K V)).conj _)
    rw [congr_conj_rTensor, ← hG]
  have h2 : (lastTwoSplit n).conj (X.lTensor (⨂[K]^n V)) =
      (lastTwoSplit' n).conj ((TensorProduct.assoc K (⨂[K]^n V) V V).symm.conj (X.lTensor _)) :=
    rfl
  have h3 : (PiTensorProduct.map fun _ : Fin (n + 2) => μ) =
      (lastTwoSplit' n).conj (TensorProduct.map
        (TensorProduct.map (PiTensorProduct.map fun _ : Fin n => μ) μ) μ) := by
    show _ = (lastSplit (n + 1)).conj
      ((TensorProduct.congr (lastSplit n) (LinearEquiv.refl K V)).conj _)
    rw [congr_conj_map, ← h4]
    exact map_succ_eq_conj (n + 1) μ
  have h5 : ∀ A B C : Module.End K ((⨂[K]^n V ⊗[K] V) ⊗[K] V),
      (lastTwoSplit' n).conj A * (lastTwoSplit' n).conj B * (lastTwoSplit' n).conj C =
        (lastTwoSplit' n).conj (A * B * C) := fun A B C =>
    LinearMap.ext fun x => by simp [LinearEquiv.conj_apply_apply]
  have h6 : ∀ A B : Module.End K (⨂[K]^n V ⊗[K] V),
      (lastSplit n).conj A * (lastSplit n).conj B = (lastSplit n).conj (A * B) := fun A B =>
    LinearMap.ext fun x => by simp [LinearEquiv.conj_apply_apply]
  rw [h1, h2, h3, h5]
  have ht2 : ∀ Z : Module.End K ((⨂[K]^n V ⊗[K] V) ⊗[K] V),
      LinearMap.trace K (⨂[K]^(n + 2) V) ((lastTwoSplit' n).conj Z) =
        LinearMap.trace K ((⨂[K]^n V ⊗[K] V) ⊗[K] V) Z := by
    intro Z
    have ha : ∀ Y : Module.End K (⨂[K]^(n + 1) V ⊗[K] V),
        LinearMap.trace K (⨂[K]^(n + 2) V) ((lastSplit (n + 1)).conj Y) =
          LinearMap.trace K (⨂[K]^(n + 1) V ⊗[K] V) Y := fun Y => LinearMap.trace_conj' Y _
    exact (ha _).trans (LinearMap.trace_conj' (R := K) (M := (⨂[K]^n V ⊗[K] V) ⊗[K] V)
      (N := ⨂[K]^(n + 1) V ⊗[K] V) Z
      (TensorProduct.congr (lastSplit (K := K) (V := V) n) (LinearEquiv.refl K V)))
  have ht1 : ∀ Z : Module.End K (⨂[K]^n V ⊗[K] V),
      LinearMap.trace K (⨂[K]^(n + 1) V) ((lastSplit n).conj Z) =
        LinearMap.trace K (⨂[K]^n V ⊗[K] V) Z := fun Z => LinearMap.trace_conj' Z _
  refine (ht2 _).trans ?_
  refine (trace_stabilization_core _ _ _ _ _ h).trans ?_
  rw [h4]
  conv_rhs => rw [hG]
  rw [h6]
  exact congrArg (c * ·) (ht1 _).symm

end Assembly

end TuraevBraid

namespace TuraevBraid

open TensorProduct

section Statement

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- One step of stabilization on tensor powers, for a group element `g` acting as
`id^{⊗n} ⊗ X` with `Tr₂(X (id ⊗ μ)) = c · id`. -/
theorem braidTrace_addStrand_mul (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (h₁ : TuraevBraid.ArtinRelatorsActTrivially S (n + 1))
    (h₂ : TuraevBraid.ArtinRelatorsActTrivially S (n + 2)) (β : BraidGroup (n + 1))
    (g : BraidGroup (n + 2)) (X : Module.End K (V ⊗[K] V)) (c : K)
    (hadd : (TuraevBraid.braidGroupRep S (n + 2) h₂ (BraidGroup.addStrand n β)).toLinearMap =
      (lastSplit (n + 1)).conj ((TuraevBraid.braidGroupRep S (n + 1) h₁ β).toLinearMap.rTensor V))
    (hg : (TuraevBraid.braidGroupRep S (n + 2) h₂ g).toLinearMap =
      (lastTwoSplit n).conj (X.lTensor (⨂[K]^n V)))
    (hc : LinearMap.partialTrace K V V (X * S.μ.toLinearMap.lTensor V) = c • 1) :
    TuraevBraid.braidTrace S (n + 2) h₂ (BraidGroup.addStrand n β * g) =
      c * TuraevBraid.braidTrace S (n + 1) h₁ β := by
  unfold TuraevBraid.braidTrace
  rw [map_mul, LinearEquiv.coe_toLinearMap_mul, hadd, hg]
  exact trace_stabilization_tensorPower n _ X S.μ.toLinearMap c hc

/-- Stabilization up to placement: the stabilization statement follows from the placement of `addStrand β`
as `ρ(β) ⊗ id` and of `σ_{n+1}` as `id^{⊗n} ⊗ R` on `V^{⊗(n+2)}`. -/
theorem stabilization_of_placement (S : EnhancedYangBaxterOperator K V)
    (hadd : ∀ (n : ℕ) (h₁ : TuraevBraid.ArtinRelatorsActTrivially S (n + 1))
      (h₂ : TuraevBraid.ArtinRelatorsActTrivially S (n + 2)) (β : BraidGroup (n + 1)),
      (TuraevBraid.braidGroupRep S (n + 2) h₂ (BraidGroup.addStrand n β)).toLinearMap =
        (lastSplit (n + 1)).conj ((TuraevBraid.braidGroupRep S (n + 1) h₁ β).toLinearMap.rTensor V))
    (hsig : ∀ (n : ℕ) (h₂ : TuraevBraid.ArtinRelatorsActTrivially S (n + 2)),
      (braidGroupRep S (n + 2) h₂ (BraidGroup.sigma (n := n + 2) (Fin.last n))).toLinearMap =
        (lastTwoSplit n).conj (S.R.toLinearMap.lTensor (⨂[K]^n V))) :
    TuraevBraid.StabilizationStatement S := by
  intro n h₁ h₂ β ε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, zpow_one, zpow_one]
    exact braidTrace_addStrand_mul S n h₁ h₂ β _ _ _ (hadd n h₁ h₂ β) (hsig n h₂) S.partialTrace_R
  · rw [Units.val_neg, Units.val_one, zpow_neg_one, zpow_neg_one]
    refine braidTrace_addStrand_mul S n h₁ h₂ β _ (S.R.symm.toLinearMap) _ (hadd n h₁ h₂ β) ?_
      S.partialTrace_R_symm
    rw [map_inv]
    refine LinearMap.ext fun x => ?_
    apply (braidGroupRep S (n + 2) h₂ (BraidGroup.sigma (n := n + 2) (Fin.last n))).injective
    have h := LinearMap.congr_fun (hsig n h₂)
      ((lastTwoSplit n).conj (S.R.symm.toLinearMap.lTensor (⨂[K]^n V)) x)
    simp only [LinearEquiv.coe_coe] at h
    rw [h]
    simp [LinearEquiv.conj_apply_apply, ← LinearMap.lTensor_comp_apply]

end Statement

end TuraevBraid
