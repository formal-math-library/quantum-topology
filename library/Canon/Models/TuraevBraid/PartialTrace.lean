import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.AddStrand

namespace TuraevBraid

open TensorProduct

section General

variable {R A V : Type*} [Field R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  [FiniteDimensional R A] [FiniteDimensional R V]

/-- The partial trace of `f ⊗ g` is `tr(g) • f`. -/
theorem partialTrace_map (f : Module.End R A) (g : Module.End R V) :
    LinearMap.partialTrace R A V (TensorProduct.map f g) = LinearMap.trace R V g • f := by
  have h : TensorProduct.map f g = homTensorHomEquiv R A V A V (f ⊗ₜ g) := by simp
  rw [h, LinearMap.partialTrace]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- An induction principle for endomorphisms of `A ⊗ V`: a property that holds at `0`, is closed
under sums and holds for every `f ⊗ g` holds for every endomorphism. -/
theorem end_tensor_induction {P : Module.End R (A ⊗[R] V) → Prop} (x : Module.End R (A ⊗[R] V))
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hmap : ∀ (f : Module.End R A) (g : Module.End R V), P (TensorProduct.map f g)) : P x := by
  obtain ⟨t, rfl⟩ := (homTensorHomEquiv R A V A V).surjective x
  induction t using TensorProduct.induction_on with
  | zero => simpa using h0
  | tmul f g => simpa using hmap f g
  | add s t hs ht => simpa [map_add] using hadd _ _ hs ht

/-- The full trace of `A ⊗ V` is the trace of `A` after the partial trace over `V`. -/
theorem trace_eq_trace_partialTrace (x : Module.End R (A ⊗[R] V)) :
    LinearMap.trace R (A ⊗[R] V) x = LinearMap.trace R A (LinearMap.partialTrace R A V x) := by
  induction x using end_tensor_induction with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmap f g => rw [LinearMap.trace_tensorProduct', partialTrace_map, map_smul, smul_eq_mul,
      mul_comm]

/-- Naturality on the right: `Tr₂(x ∘ (h ⊗ id)) = Tr₂(x) ∘ h`. -/
theorem partialTrace_mul_rTensor (x : Module.End R (A ⊗[R] V)) (h : Module.End R A) :
    LinearMap.partialTrace R A V (x * h.rTensor V) = LinearMap.partialTrace R A V x * h := by
  induction x using end_tensor_induction with
  | h0 => simp
  | hadd x y hx hy => simp [add_mul, hx, hy]
  | hmap f g => rw [Module.End.mul_eq_comp, LinearMap.map_comp_rTensor, partialTrace_map,
      partialTrace_map, smul_mul_assoc, Module.End.mul_eq_comp]

/-- Naturality on the left: `Tr₂((h ⊗ id) ∘ x) = h ∘ Tr₂(x)`. -/
theorem partialTrace_rTensor_mul (x : Module.End R (A ⊗[R] V)) (h : Module.End R A) :
    LinearMap.partialTrace R A V (h.rTensor V * x) = h * LinearMap.partialTrace R A V x := by
  induction x using end_tensor_induction with
  | h0 => simp
  | hadd x y hx hy => simp [mul_add, hx, hy]
  | hmap f g => rw [Module.End.mul_eq_comp, LinearMap.rTensor_comp_map, partialTrace_map,
      partialTrace_map, mul_smul_comm, Module.End.mul_eq_comp]

omit [FiniteDimensional R A] [FiniteDimensional R V] in
/-- `id_A ⊗ (x ⊗ y)`, moved to `(A ⊗ V) ⊗ V` along the associator, is `(id_A ⊗ x) ⊗ y`. -/
theorem assoc_symm_conj_lTensor_map (x y : Module.End R V) :
    (TensorProduct.assoc R A V V).symm.conj ((TensorProduct.map x y).lTensor A) =
      TensorProduct.map (x.lTensor A) y := by
  refine TensorProduct.ext_threefold fun a v w => ?_
  simp [LinearEquiv.conj_apply_apply]

/-- The second naturality: `Tr₃((F ⊗ id)(id ⊗ X)) = F ∘ (id ⊗ Tr₂ X)` on `(A ⊗ V) ⊗ V`, where
`id_A ⊗ X` is moved from `A ⊗ (V ⊗ V)` along the associator. -/
theorem partialTrace_rTensor_mul_lTensor (F : Module.End R (A ⊗[R] V))
    (X : Module.End R (V ⊗[R] V)) :
    LinearMap.partialTrace R (A ⊗[R] V) V
        (F.rTensor V * (TensorProduct.assoc R A V V).symm.conj (X.lTensor A)) =
      F * (LinearMap.partialTrace R V V X).lTensor A := by
  induction X using end_tensor_induction with
  | h0 => simp
  | hadd x y hx hy => simp [LinearMap.lTensor_add, mul_add, hx, hy]
  | hmap x y =>
    rw [assoc_symm_conj_lTensor_map, Module.End.mul_eq_comp, LinearMap.rTensor_comp_map,
      partialTrace_map, partialTrace_map, LinearMap.lTensor_smul, mul_smul_comm,
      Module.End.mul_eq_comp]

/-- Cyclicity of the partial trace under a change of the first factor: conjugating by
`e ⊗ id` commutes with the partial trace. -/
theorem partialTrace_congr_conj {B : Type*} [AddCommGroup B] [Module R B]
    [FiniteDimensional R B] (e : A ≃ₗ[R] B) (x : Module.End R (A ⊗[R] V)) :
    LinearMap.partialTrace R B V ((TensorProduct.congr e (LinearEquiv.refl R V)).conj x) =
      e.conj (LinearMap.partialTrace R A V x) := by
  induction x using end_tensor_induction with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmap f g =>
    have : (TensorProduct.congr e (LinearEquiv.refl R V)).conj (TensorProduct.map f g) =
        TensorProduct.map (e.conj f) g := by
      refine TensorProduct.ext' fun a v => ?_
      simp [LinearEquiv.conj_apply_apply]
    rw [this, partialTrace_map, partialTrace_map, map_smul]

end General

end TuraevBraid

namespace TuraevBraid

open TensorProduct

section TensorPowerTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The splitting `V^{⊗k} ⊗ V ≃ V^{⊗(k+1)}` of the last factor, along which
`TensorPower.partialTrace k` is the partial trace over `V`. -/
noncomputable def lastSplit (k : ℕ) : ⨂[K]^k V ⊗[K] V ≃ₗ[K] ⨂[K]^(k + 1) V :=
  TensorProduct.congr (LinearEquiv.refl K _)
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm ≪≫ₗ
    TensorPower.mulEquiv

/-- `TensorPower.partialTrace k` is the partial trace over `V`, after `lastSplit k`. -/
theorem tensorPower_partialTrace_eq (k : ℕ) (f : Module.End K (⨂[K]^(k + 1) V)) :
    TensorPower.partialTrace k f =
      LinearMap.partialTrace K (⨂[K]^k V) V ((lastSplit k).symm.conj f) :=
  rfl

/-- The trace of `V^{⊗(k+1)}` is the trace of `V^{⊗k}` after `TensorPower.partialTrace k`. -/
theorem trace_eq_trace_tensorPower_partialTrace (k : ℕ) (f : Module.End K (⨂[K]^(k + 1) V)) :
    LinearMap.trace K (⨂[K]^(k + 1) V) f =
      LinearMap.trace K (⨂[K]^k V) (TensorPower.partialTrace k f) := by
  rw [tensorPower_partialTrace_eq, ← trace_eq_trace_partialTrace, LinearMap.trace_conj']

/-- Naturality on the right: `Tr_{k+1}(g ∘ (h ⊗ id)) = Tr_{k+1}(g) ∘ h`, `h ⊗ id` placed on
`V^{⊗(k+1)}` along `lastSplit k`. -/
theorem tensorPower_partialTrace_mul_rTensor (k : ℕ) (g : Module.End K (⨂[K]^(k + 1) V))
    (h : Module.End K (⨂[K]^k V)) :
    TensorPower.partialTrace k (g * (lastSplit k).conj (h.rTensor V)) =
      TensorPower.partialTrace k g * h := by
  rw [tensorPower_partialTrace_eq, tensorPower_partialTrace_eq, Module.End.mul_eq_comp,
    LinearEquiv.conj_comp, LinearEquiv.conj_symm_conj, ← Module.End.mul_eq_comp,
    partialTrace_mul_rTensor]

/-- Naturality on the left: `Tr_{k+1}((h ⊗ id) ∘ g) = h ∘ Tr_{k+1}(g)`. -/
theorem tensorPower_partialTrace_rTensor_mul (k : ℕ) (g : Module.End K (⨂[K]^(k + 1) V))
    (h : Module.End K (⨂[K]^k V)) :
    TensorPower.partialTrace k ((lastSplit k).conj (h.rTensor V) * g) =
      h * TensorPower.partialTrace k g := by
  rw [tensorPower_partialTrace_eq, tensorPower_partialTrace_eq, Module.End.mul_eq_comp,
    LinearEquiv.conj_comp, LinearEquiv.conj_symm_conj, ← Module.End.mul_eq_comp,
    partialTrace_rTensor_mul]

/-- The splitting `V^{⊗k} ⊗ (V ⊗ V) ≃ V^{⊗(k+2)}` of the last two factors. -/
noncomputable def lastTwoSplit (k : ℕ) : ⨂[K]^k V ⊗[K] (V ⊗[K] V) ≃ₗ[K] ⨂[K]^(k + 2) V :=
  (TensorProduct.assoc K (⨂[K]^k V) V V).symm ≪≫ₗ
    TensorProduct.congr (lastSplit k) (LinearEquiv.refl K V) ≪≫ₗ lastSplit (k + 1)

omit [FiniteDimensional K V] in
/-- Conjugating `h ⊗ id_V` by `e ⊗ id_V` gives `(e h e⁻¹) ⊗ id_V`. -/
theorem congr_conj_rTensor {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (e : M ≃ₗ[K] N) (h : Module.End K M) :
    (TensorProduct.congr e (LinearEquiv.refl K V)).conj (h.rTensor V) = (e.conj h).rTensor V := by
  refine TensorProduct.ext' fun a v => ?_
  simp [LinearEquiv.conj_apply_apply]

/-- The second naturality on tensor powers: for `F` on `V^{⊗(k+1)}` and `X` on `V ⊗ V`,
`Tr_{k+2}((F ⊗ id)(id^{⊗k} ⊗ X)) = F ∘ (id^{⊗k} ⊗ Tr₂ X)`. -/
theorem tensorPower_partialTrace_rTensor_mul_lTensor (k : ℕ)
    (F : Module.End K (⨂[K]^(k + 1) V)) (X : Module.End K (V ⊗[K] V)) :
    TensorPower.partialTrace (k + 1)
        ((lastSplit (k + 1)).conj (F.rTensor V) * (lastTwoSplit k).conj (X.lTensor _)) =
      F * (lastSplit k).conj ((LinearMap.partialTrace K V V X).lTensor _) := by
  set C := TensorProduct.congr (lastSplit (K := K) (V := V) k) (LinearEquiv.refl K V)
  set F' := (lastSplit k).symm.conj F
  have hF : F = (lastSplit k).conj F' := by simp [F']
  have hX : (lastSplit (k + 1)).symm.conj ((lastTwoSplit k).conj (X.lTensor (⨂[K]^k V))) =
      C.conj ((TensorProduct.assoc K (⨂[K]^k V) V V).symm.conj (X.lTensor _)) := by
    ext x
    simp [lastTwoSplit, C, LinearEquiv.conj_apply_apply]
  rw [tensorPower_partialTrace_eq, Module.End.mul_eq_comp, LinearEquiv.conj_comp,
    LinearEquiv.conj_symm_conj, hX, hF, ← congr_conj_rTensor, ← LinearEquiv.conj_comp,
    ← Module.End.mul_eq_comp, partialTrace_congr_conj, partialTrace_rTensor_mul_lTensor,
    Module.End.mul_eq_comp, LinearEquiv.conj_comp, LinearEquiv.conj_conj_symm,
    ← Module.End.mul_eq_comp]

end TensorPowerTrace

end TuraevBraid

namespace TuraevBraid

open TensorProduct

section Cyclic

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- If an automorphism commutes with `M`, so does its inverse. -/
theorem commute_symm_toLinearMap {e : W ≃ₗ[K] W} {M : Module.End K W}
    (h : Commute e.toLinearMap M) : Commute e.symm.toLinearMap M := by
  show e.symm.toLinearMap * M = M * e.symm.toLinearMap
  refine LinearMap.ext fun v => e.injective ?_
  have := LinearMap.congr_fun h.eq (e.symm v)
  simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
  exact this.symm

/-- If the images under `ρ` of a generating set of `G` commute with `M`, so does every image. -/
theorem commute_of_closure {G : Type*} [Group G] (ρ : G →* (W ≃ₗ[K] W)) (M : Module.End K W)
    {s : Set G} (hs : Subgroup.closure s = ⊤) (hgen : ∀ g ∈ s, Commute (ρ g).toLinearMap M)
    (g : G) : Commute (ρ g).toLinearMap M := by
  have hg : g ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hgen x hx
  | one => rw [map_one]; exact Commute.one_left M
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_left hy
  | inv x _ hx => rw [map_inv]; exact commute_symm_toLinearMap hx

/-- Trace cyclicity for a group representation whose image commutes with `M`:
`Tr(ρ(αβα⁻¹) ∘ M) = Tr(ρ(β) ∘ M)`. -/
theorem trace_conj_of_commute {G : Type*} [Group G] (ρ : G →* (W ≃ₗ[K] W))
    (M : Module.End K W) (hc : ∀ g, Commute (ρ g).toLinearMap M) (α β : G) :
    LinearMap.trace K W ((ρ (α * β * α⁻¹)).toLinearMap ∘ₗ M) =
      LinearMap.trace K W ((ρ β).toLinearMap ∘ₗ M) := by
  have hprod : (ρ (α * β * α⁻¹)).toLinearMap =
      (ρ α).toLinearMap * (ρ β).toLinearMap * (ρ α⁻¹).toLinearMap := by
    rw [map_mul, map_mul]; rfl
  have hinv : (ρ α⁻¹).toLinearMap * (ρ α).toLinearMap = 1 := by
    rw [← LinearEquiv.coe_toLinearMap_mul, ← map_mul, inv_mul_cancel, map_one]; rfl
  calc LinearMap.trace K W ((ρ (α * β * α⁻¹)).toLinearMap ∘ₗ M)
      = LinearMap.trace K W ((ρ α).toLinearMap * (ρ β).toLinearMap *
          ((ρ α⁻¹).toLinearMap * M)) := by rw [hprod, ← Module.End.mul_eq_comp, mul_assoc]
    _ = LinearMap.trace K W (((ρ α).toLinearMap * (ρ β).toLinearMap * M) *
          (ρ α⁻¹).toLinearMap) := by rw [(hc α⁻¹).eq]; simp only [mul_assoc]
    _ = LinearMap.trace K W ((ρ α⁻¹).toLinearMap *
          ((ρ α).toLinearMap * (ρ β).toLinearMap * M)) := LinearMap.trace_mul_comm _ _ _
    _ = LinearMap.trace K W (((ρ α⁻¹).toLinearMap * (ρ α).toLinearMap) *
          ((ρ β).toLinearMap * M)) := by simp only [mul_assoc]
    _ = LinearMap.trace K W ((ρ β).toLinearMap ∘ₗ M) := by rw [hinv, one_mul]; rfl

end Cyclic

section Braids

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On a generator, the braid group representation is the braid word representation of the
corresponding letter. -/
theorem braidGroupRep_of (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (h : TuraevBraid.ArtinRelatorsActTrivially S n) (i : Fin (n - 1)) :
    braidGroupRep S n h (BraidGroup.sigma i) =
      QuantumGroup.braidWordHom S.R n (FreeGroup.of i) := by
  simp only [TuraevBraid.braidGroupRep, QuantumGroup.braidGroupRepresentation,
    QuantumGroup.braidWordHom,
    FreeGroup.lift_apply_of, BraidGroup.sigma, CoxeterMatrix.braidGenerator]
  exact PresentedGroup.toGroup.of h

/-- Conjugation up to the position lemma: if every generator `σ_i` acts on `V^{⊗n}` by a map that commutes
with `μ^{⊗n}`, the enhanced trace is unchanged by conjugation (`ConjugationStatement`). -/
theorem conjugation_of_commute_generators (S : EnhancedYangBaxterOperator K V)
    (hgen : ∀ (n : ℕ) (i : Fin (n - 1)),
      Commute (QuantumGroup.braidWordHom S.R n (FreeGroup.of i)).toLinearMap
        (PiTensorProduct.map fun _ => S.μ.toLinearMap)) :
    TuraevBraid.ConjugationStatement S := by
  intro n h α β
  refine trace_conj_of_commute _ _ (fun g => ?_) α β
  refine commute_of_closure _ _ (PresentedGroup.closure_range_of _) ?_ g
  rintro _ ⟨i, rfl⟩
  show Commute (TuraevBraid.braidGroupRep S n h (BraidGroup.sigma i)).toLinearMap _
  rw [braidGroupRep_of]
  exact hgen n i

end Braids

end TuraevBraid
