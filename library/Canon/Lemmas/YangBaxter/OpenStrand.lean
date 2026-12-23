import Canon.Lemmas.YangBaxter.Examples
import Canon.Lemmas.YangBaxter.Stabilisation
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Position
import Canon.RepresentationTheory.QuantumGroup.YangBaxter

/-!
# Closing all the strands of a braid but the first

Lemmas on the partial traces of a tensor power `V^{⊗(m+1)}` that trace out every tensor factor
but the first, as they enter the operator that an enhanced Yang–Baxter operator attaches to a
braid with its first strand left open.

* `OpenStrand.tensorPower_partialTrace_map`, `OpenStrand.tensorPower_partialTrace_oneSite_mul`,
  `OpenStrand.trace_tensorPower_partialTrace`: the partial trace over the last factor on tensor
  products of endomorphisms, its linearity over the other factors, and the trace.
* `OpenStrand.trace_iterated`, `OpenStrand.iterated_map`, `OpenStrand.iterated_oneSite_mul`: the
  same for every family of maps `End (V^{⊗(m+1)}) → End (V^{⊗1})` that starts with the identity
  and traces out the last factor at each step.
* `OpenStrand.trace_mul_conj_iterated`: the trace of `μ` times the operator left on the first
  strand is the trace with `μ` on every strand.
* `OpenStrand.partialTrace_sigma`, `OpenStrand.partialTrace_sigma_inv`: on two strands, closing
  the second strand of `σ_1^{±1}` leaves the scalar `a^{±1} b`.
* `OpenStrand.scaledFlip`: the enhanced Yang–Baxter operator `(r • flip, m • id, r, m)`.
* `OpenStrand.exists_eq_smul_one_of_forall_commute`: an endomorphism that commutes with every
  automorphism of a finite-dimensional space is a scalar.
-/

open TensorProduct

namespace OpenStrand

section PartialTrace

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The partial trace of a tensor product of maps `f ⊗ g` is `tr g • f`. -/
theorem partialTrace_map (f : Module.End K A) (g : Module.End K V) :
    LinearMap.partialTrace K A V (TensorProduct.map f g) = LinearMap.trace K V g • f := by
  have h : (homTensorHomEquiv K A V A V).symm (TensorProduct.map f g) = f ⊗ₜ g := by
    rw [LinearEquiv.symm_apply_eq, homTensorHomEquiv_apply, homTensorHomMap_apply]
  simp [LinearMap.partialTrace, h]

/-- `LinearMap.partialTrace` is the partial trace `YangBaxter.partialTraceRight`. -/
theorem partialTrace_eq_partialTraceRight :
    LinearMap.partialTrace K A V = YangBaxter.partialTraceRight K A V :=
  YangBaxter.end_tensor_hom_ext fun f g => by
    rw [partialTrace_map, YangBaxter.partialTraceRight_map]

end PartialTrace

section TensorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `TensorPower.partialTrace k` is `YangBaxter.traceLast K V k`. -/
theorem tensorPower_partialTrace_eq (k : ℕ) :
    TensorPower.partialTrace (K := K) (V := V) k = YangBaxter.traceLast K V k := by
  rw [YangBaxter.traceLast, ← partialTrace_eq_partialTraceRight]
  rfl

/-- The partial trace over the last factor of a tensor product of endomorphisms
`F 0 ⊗ ⋯ ⊗ F k` of `V` is `tr (F k) • F 0 ⊗ ⋯ ⊗ F (k - 1)`. -/
theorem tensorPower_partialTrace_map (k : ℕ) (F : Fin (k + 1) → Module.End K V) :
    TensorPower.partialTrace k (PiTensorProduct.map F) =
      LinearMap.trace K V (F (Fin.last k)) • PiTensorProduct.map fun i : Fin k => F i.castSucc := by
  have h : PiTensorProduct.map F = (YangBaxter.joinLast K V k).conj
      (TensorProduct.map (PiTensorProduct.map fun i : Fin k => F i.castSucc) (F (Fin.last k))) := by
    refine (YangBaxter.conj_eq_of_comp_eq _ _ _ (YangBaxter.hom_ext_tprod_tmul fun a x => ?_)).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      PiTensorProduct.map_tprod, YangBaxter.joinLast_tprod_tmul]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [tensorPower_partialTrace_eq, h, YangBaxter.traceLast_conj_map]

/-- The partial trace over the last factor keeps the trace. -/
theorem trace_tensorPower_partialTrace (k : ℕ) (f : Module.End K (⨂[K]^(k + 1) V)) :
    LinearMap.trace K (⨂[K]^k V) (TensorPower.partialTrace k f) =
      LinearMap.trace K (⨂[K]^(k + 1) V) f := by
  rw [tensorPower_partialTrace_eq, YangBaxter.trace_traceLast]

/-- The partial trace over the last factor is linear over the endomorphisms of the other
factors: an endomorphism `A` acting on a factor `p` other than the last one comes out of it. -/
theorem tensorPower_partialTrace_oneSite_mul (k : ℕ) (p : Fin k) (A : Module.End K V)
    (f : Module.End K (⨂[K]^(k + 1) V)) :
    TensorPower.partialTrace k (YangBaxter.oneSite K V p.castSucc A * f) =
      YangBaxter.oneSite K V p A * TensorPower.partialTrace k f := by
  rw [tensorPower_partialTrace_eq, YangBaxter.traceLast, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, ← YangBaxter.joinLast_conj_rTensor_oneSite,
    Module.End.mul_eq_comp, LinearEquiv.conj_comp, LinearEquiv.conj_symm_conj,
    ← Module.End.mul_eq_comp, YangBaxter.partialTraceRight_rTensor_mul]

end TensorPower

/-! ### Iterated partial traces -/

section Iterated

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {P : (m : ℕ) → Module.End K (⨂[K]^(m + 1) V) →ₗ[K] Module.End K (⨂[K]^1 V)}

/-- A family `P m : End (V^{⊗(m+1)}) → End (V^{⊗1})` that starts with the identity and traces out
the last tensor factor at each step keeps the trace. -/
theorem trace_iterated (h0 : P 0 = LinearMap.id)
    (hs : ∀ m, P (m + 1) = P m ∘ₗ TensorPower.partialTrace (m + 1)) (m : ℕ)
    (f : Module.End K (⨂[K]^(m + 1) V)) :
    LinearMap.trace K (⨂[K]^1 V) (P m f) = LinearMap.trace K (⨂[K]^(m + 1) V) f := by
  induction m with
  | zero => rw [h0]; rfl
  | succ m ih => rw [hs, LinearMap.comp_apply, ih, trace_tensorPower_partialTrace]

/-- Such a family sends a tensor product of endomorphisms `F 0 ⊗ F 1 ⊗ ⋯ ⊗ F m` of `V` to
`tr (F 1) ⋯ tr (F m) • F 0`. -/
theorem iterated_map (h0 : P 0 = LinearMap.id)
    (hs : ∀ m, P (m + 1) = P m ∘ₗ TensorPower.partialTrace (m + 1)) (m : ℕ)
    (F : Fin (m + 1) → Module.End K V) :
    P m (PiTensorProduct.map F) =
      (∏ j : Fin m, LinearMap.trace K V (F j.succ)) •
        PiTensorProduct.map fun _ : Fin 1 => F 0 := by
  induction m with
  | zero =>
    rw [h0, Finset.univ_eq_empty, Finset.prod_empty, one_smul, LinearMap.id_apply]
    congr 1
    funext j
    exact congrArg F (Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega))
  | succ m ih =>
    rw [hs, LinearMap.comp_apply, tensorPower_partialTrace_map, map_smul, ih, smul_smul,
      Fin.prod_univ_castSucc, mul_comm]
    rfl

/-- Such a family is linear over the endomorphisms of the first tensor factor. -/
theorem iterated_oneSite_mul (h0 : P 0 = LinearMap.id)
    (hs : ∀ m, P (m + 1) = P m ∘ₗ TensorPower.partialTrace (m + 1)) (m : ℕ) (A : Module.End K V)
    (f : Module.End K (⨂[K]^(m + 1) V)) :
    P m (YangBaxter.oneSite K V 0 A * f) = YangBaxter.oneSite K V 0 A * P m f := by
  induction m with
  | zero => rw [h0]; rfl
  | succ m ih =>
    rw [hs, LinearMap.comp_apply, LinearMap.comp_apply, ← ih,
      ← tensorPower_partialTrace_oneSite_mul]
    rfl

end Iterated

/-! ### One and two strands -/

section TwoStrands

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Through `V^{⊗1} ≃ V`, the operator `g^{⊗1}` is `g`. -/
theorem subsingletonEquiv_conj_map (g : Module.End K V) :
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
      (PiTensorProduct.map fun _ : Fin 1 => g) = g := by
  refine LinearMap.ext fun v => ?_
  rw [LinearEquiv.conj_apply_apply, PiTensorProduct.subsingletonEquiv_symm_apply',
    PiTensorProduct.map_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- Through `V ≃ V^{⊗1}`, the operator `g` is `g^{⊗1}`. -/
theorem subsingletonEquiv_symm_conj (g : Module.End K V) :
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm.conj g =
      PiTensorProduct.map fun _ : Fin 1 => g :=
  (congrArg _ (subsingletonEquiv_conj_map g).symm).trans (LinearEquiv.conj_symm_conj _ _)

/-- On `V^{⊗1}`, an endomorphism acting on the only factor is its tensor power. -/
theorem oneSite_fin_one (g : Module.End K V) :
    YangBaxter.oneSite K V (0 : Fin 1) g = PiTensorProduct.map fun _ : Fin 1 => g := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    YangBaxter.oneSite_tprod, PiTensorProduct.map_tprod]
  congr 1
  funext j
  rw [Subsingleton.elim j 0, Function.update_self]

/-- The tensor power of `μ` is `μ` on the first factor after `μ` on all the other factors. -/
theorem map_eq_map_ite_mul_oneSite (n : ℕ) (μ : Module.End K V) :
    (PiTensorProduct.map fun _ : Fin (n + 1) => μ) =
      (PiTensorProduct.map fun j : Fin (n + 1) => if j = 0 then LinearMap.id else μ) *
        YangBaxter.oneSite K V (0 : Fin (n + 1)) μ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    Module.End.mul_apply, YangBaxter.oneSite_tprod, PiTensorProduct.map_tprod,
    PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j = 0
  · rw [hj, if_pos rfl, Function.update_self, LinearMap.id_apply]
  · rw [if_neg hj, Function.update_of_ne hj]

/-- The empty braid word acts by the identity. -/
theorem braidWordHom_mk_nil (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (n : ℕ) :
    (QuantumGroup.braidWordHom c (n + 1)
        (FreeGroup.mk ([] : List (Fin n × Bool)))).toLinearMap = LinearMap.id := by
  rw [← FreeGroup.one_eq_mk, map_one]
  rfl

/-- On one strand, the operator that is the identity on the first factor and `μ` on the others
is the identity. -/
theorem map_ite_one (μ : Module.End K V) :
    (PiTensorProduct.map fun j : Fin (0 + 1) => if j = 0 then LinearMap.id else μ) =
      LinearMap.id := by
  have h : (fun j : Fin (0 + 1) => if j = 0 then (LinearMap.id : Module.End K V) else μ) =
      fun _ => LinearMap.id := funext fun j => if_pos (Fin.fin_one_eq_zero j)
  rw [h, PiTensorProduct.map_id]

/-- Through `V ⊗ V ≃ V^{⊗2}`, a tensor product of maps `f ⊗ g` is the tensor product of the
family `(f, g)`. -/
theorem tensorSquareEquiv_conj_map (f g : Module.End K V) :
    TensorPower.tensorSquareEquiv.conj (TensorProduct.map f g) =
      PiTensorProduct.map (fun j : Fin (1 + 1) => if j = 0 then f else g) := by
  refine YangBaxter.conj_eq_of_comp_eq _ _ _ (TensorProduct.ext' fun x y => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    TuraevBraid.tensorSquareEquiv_tmul, TuraevBraid.tensorSquareEquiv_tmul,
    PiTensorProduct.map_tprod]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- On two strands, `id ⊗ μ` on `V^{⊗2}` is `id ⊗ μ` on `V ⊗ V`. -/
theorem map_ite_two (μ : Module.End K V) :
    (PiTensorProduct.map fun j : Fin (1 + 1) => if j = 0 then LinearMap.id else μ) =
      TensorPower.tensorSquareEquiv.conj (μ.lTensor V) :=
  (tensorSquareEquiv_conj_map LinearMap.id μ).symm

/-- On two strands the generator `σ_1` acts by `c`, read through `V ⊗ V ≃ V^{⊗2}`. -/
theorem braidWordHom_two_of (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) :
    QuantumGroup.braidWordHom c (1 + 1) (FreeGroup.of 0) =
      TensorPower.tensorSquareEquiv.symm ≪≫ₗ c ≪≫ₗ TensorPower.tensorSquareEquiv := by
  refine LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun g => ?_))
  have hins : TuraevBraid.insertPair (F := K) (1 + 1) 0 g =
      (TensorPower.tensorSquareEquiv (F := K) (W := V)).toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    rw [TuraevBraid.insertPair_tmul, LinearEquiv.coe_coe, TuraevBraid.tensorSquareEquiv_tmul]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
    QuantumGroup.braidWordHom, FreeGroup.lift_apply_of,
    TuraevBraid.braidGeneratorAction_tprod, hins, LinearEquiv.trans_apply]
  have hg : (TensorPower.tensorSquareEquiv (F := K) (W := V)).symm (PiTensorProduct.tprod K g) =
      g 0 ⊗ₜ[K] g 1 := TuraevBraid.tensorSquareEquiv_symm_tprod g
  rw [hg]
  rfl

/-- On two strands the word `σ_1` acts by `c`. -/
theorem braidWordHom_two_mk_true (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) :
    (QuantumGroup.braidWordHom c (1 + 1)
        (FreeGroup.mk ([(0, true)] : List (Fin 1 × Bool)))).toLinearMap =
      TensorPower.tensorSquareEquiv.conj c.toLinearMap := by
  have h : (FreeGroup.mk ([(0, true)] : List (Fin 1 × Bool))) = FreeGroup.of 0 := rfl
  rw [h, braidWordHom_two_of]
  rfl

/-- On two strands the word `σ_1⁻¹` acts by the inverse of `c`. -/
theorem braidWordHom_two_mk_false (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) :
    (QuantumGroup.braidWordHom c (1 + 1)
        (FreeGroup.mk ([(0, false)] : List (Fin 1 × Bool)))).toLinearMap =
      TensorPower.tensorSquareEquiv.conj c.symm.toLinearMap := by
  have h : (FreeGroup.mk ([(0, false)] : List (Fin 1 × Bool))) = (FreeGroup.of 0)⁻¹ := rfl
  rw [h, map_inv, braidWordHom_two_of]
  refine LinearMap.ext fun x => ?_
  rw [LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe]
  rfl

end TwoStrands

/-! ### Closing all strands but the first -/

section Closing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On two strands, the partial trace over the last tensor factor is the partial trace over the
second factor of `V ⊗ V`, read through `V ⊗ V ≃ V^{⊗2}` and `V ≃ V^{⊗1}`. -/
theorem tensorPower_partialTrace_one_conj (X : Module.End K (V ⊗[K] V)) :
    TensorPower.partialTrace 1 (TensorPower.tensorSquareEquiv.conj X) =
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm.conj
        (LinearMap.partialTrace K V V X) := by
  have key : TensorPower.partialTrace 1 ∘ₗ
        (TensorPower.tensorSquareEquiv (F := K) (W := V)).conj.toLinearMap =
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm.conj.toLinearMap ∘ₗ
        LinearMap.partialTrace K V V :=
    YangBaxter.end_tensor_hom_ext fun f g => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        tensorSquareEquiv_conj_map, tensorPower_partialTrace_map, partialTrace_map, map_smul,
        subsingletonEquiv_symm_conj, if_neg (by decide : Fin.last 1 ≠ (0 : Fin (1 + 1)))]
      congr 2
      funext i
      have hi : i.castSucc = (0 : Fin (1 + 1)) := by rw [Subsingleton.elim i 0]; rfl
      rw [if_pos hi]
  exact LinearMap.congr_fun key X

/-- With `μ` on the first tensor factor, the trace of an iterated partial trace of
`X ∘ (id ⊗ μ ⊗ ⋯ ⊗ μ)` is the trace of `X ∘ (μ ⊗ μ ⊗ ⋯ ⊗ μ)`. -/
theorem trace_mul_conj_iterated
    {P : (m : ℕ) → Module.End K (⨂[K]^(m + 1) V) →ₗ[K] Module.End K (⨂[K]^1 V)}
    (h0 : P 0 = LinearMap.id) (hs : ∀ m, P (m + 1) = P m ∘ₗ TensorPower.partialTrace (m + 1))
    (n : ℕ) (μ : Module.End K V) (X : Module.End K (⨂[K]^(n + 1) V)) :
    LinearMap.trace K V (μ * (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
        (P n (X ∘ₗ PiTensorProduct.map fun j => if j = 0 then LinearMap.id else μ))) =
      LinearMap.trace K (⨂[K]^(n + 1) V) (X ∘ₗ PiTensorProduct.map fun _ => μ) := by
  set Y := X ∘ₗ PiTensorProduct.map fun j : Fin (n + 1) => if j = 0 then LinearMap.id else μ
    with hY
  have hμ : μ * (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj (P n Y) =
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
        (YangBaxter.oneSite K V (0 : Fin 1) μ * P n Y) := by
    rw [Module.End.mul_eq_comp (YangBaxter.oneSite K V (0 : Fin 1) μ), LinearEquiv.conj_comp,
      oneSite_fin_one, subsingletonEquiv_conj_map]
    rfl
  rw [hμ, LinearMap.trace_conj', ← iterated_oneSite_mul h0 hs, trace_iterated h0 hs,
    LinearMap.trace_mul_comm, map_eq_map_ite_mul_oneSite, hY]
  rfl

variable (S : EnhancedYangBaxterOperator K V)

/-- Closing the second strand of the braid `σ_1` with `μ` leaves `a b • id`. -/
theorem partialTrace_sigma :
    TensorPower.partialTrace 1
        ((QuantumGroup.braidWordHom S.R (1 + 1)
            (FreeGroup.mk ([(0, true)] : List (Fin 1 × Bool)))).toLinearMap ∘ₗ
          PiTensorProduct.map fun j : Fin (1 + 1) =>
            if j = 0 then LinearMap.id else S.μ.toLinearMap) =
      ((S.a * S.b : Kˣ) : K) • 1 := by
  rw [braidWordHom_two_mk_true, map_ite_two, ← LinearEquiv.conj_comp,
    tensorPower_partialTrace_one_conj, ← Module.End.mul_eq_comp, S.partialTrace_R, map_smul,
    Module.End.one_eq_id, LinearEquiv.conj_id]
  rfl

/-- Closing the second strand of the braid `σ_1⁻¹` with `μ` leaves `a⁻¹ b • id`. -/
theorem partialTrace_sigma_inv :
    TensorPower.partialTrace 1
        ((QuantumGroup.braidWordHom S.R (1 + 1)
            (FreeGroup.mk ([(0, false)] : List (Fin 1 × Bool)))).toLinearMap ∘ₗ
          PiTensorProduct.map fun j : Fin (1 + 1) =>
            if j = 0 then LinearMap.id else S.μ.toLinearMap) =
      ((S.a⁻¹ * S.b : Kˣ) : K) • 1 := by
  rw [braidWordHom_two_mk_false, map_ite_two, ← LinearEquiv.conj_comp,
    tensorPower_partialTrace_one_conj, ← Module.End.mul_eq_comp, S.partialTrace_R_symm, map_smul,
    Module.End.one_eq_id, LinearEquiv.conj_id]
  rfl

end Closing

/-! ### The scaled flip -/

section ScaledFlip

/-- Multiplication by a unit `r`, as a linear equivalence, sends `x` to `r • x`. -/
theorem smulOfUnit_apply {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (r : Kˣ) (x : M) :
    LinearEquiv.smulOfUnit r x = (r : K) • x :=
  rfl

/-- The inverse of multiplication by a unit `r` sends `x` to `r⁻¹ • x`. -/
theorem smulOfUnit_symm_apply {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (r : Kˣ)
    (x : M) : (LinearEquiv.smulOfUnit r).symm x = ((r⁻¹ : Kˣ) : K) • x :=
  rfl

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The enhanced Yang–Baxter operator `(r • flip, m • id, r, m)` on `V`, for units `r`, `m` of
`K`: the flip `x ⊗ y ↦ r • (y ⊗ x)` with the enhancement `x ↦ m • x`. -/
noncomputable def scaledFlip [Nontrivial V] (r m : Kˣ) : EnhancedYangBaxterOperator K V where
  R := (TensorProduct.comm K V V).trans (LinearEquiv.smulOfUnit r)
  μ := LinearEquiv.smulOfUnit m
  a := r
  b := m
  yangBaxter := by
    have hR : ((TensorProduct.comm K V V).trans (LinearEquiv.smulOfUnit r)).toLinearMap =
        (r : K) • (TensorProduct.comm K V V).toLinearMap := LinearMap.ext fun _ => rfl
    have hc (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (hc : c = TensorProduct.comm K V V) :
        (TensorProduct.assoc K V V V).conj (c.toLinearMap.rTensor V) * c.toLinearMap.lTensor V *
            (TensorProduct.assoc K V V V).conj (c.toLinearMap.rTensor V) =
          c.toLinearMap.lTensor V * (TensorProduct.assoc K V V V).conj (c.toLinearMap.rTensor V) *
            c.toLinearMap.lTensor V := by
      subst hc
      ext x y z
      simp [LinearEquiv.conj_apply]
    rw [hR, LinearMap.rTensor_smul, LinearMap.lTensor_smul, map_smul]
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [hc _ rfl]
  commute_map_μ := by
    have hμ : (LinearEquiv.smulOfUnit m : V ≃ₗ[K] V).toLinearMap = (m : K) • LinearMap.id :=
      LinearMap.ext fun _ => rfl
    rw [hμ, TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_id]
    exact ((Commute.one_right _).smul_right _).smul_right _
  partialTrace_R := by
    have h : ((TensorProduct.comm K V V).trans (LinearEquiv.smulOfUnit r)).toLinearMap *
        (LinearEquiv.smulOfUnit m).toLinearMap.lTensor V =
        ((r * m : Kˣ) : K) • (TensorProduct.comm K V V).toLinearMap := by
      ext x y
      simp [smulOfUnit_apply, smul_smul, mul_comm]
    rw [h, map_smul, partialTrace_eq_partialTraceRight, YangBaxter.partialTraceRight_comm]
    rfl
  partialTrace_R_symm := by
    have h : ((TensorProduct.comm K V V).trans (LinearEquiv.smulOfUnit r)).symm.toLinearMap *
        (LinearEquiv.smulOfUnit m).toLinearMap.lTensor V =
        ((r⁻¹ * m : Kˣ) : K) • (TensorProduct.comm K V V).toLinearMap := by
      ext x y
      simp [smulOfUnit_apply, smulOfUnit_symm_apply, smul_smul, mul_comm]
    rw [h, map_smul, partialTrace_eq_partialTraceRight, YangBaxter.partialTraceRight_comm]
    rfl

/-- The enhancement of the scaled flip is `m • id`. -/
theorem scaledFlip_μ [Nontrivial V] (r m : Kˣ) :
    (scaledFlip K V r m).μ.toLinearMap = (m : K) • LinearMap.id :=
  LinearMap.ext fun _ => rfl

end ScaledFlip

/-! ### Endomorphisms that commute with every automorphism -/

section Scalar

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- An endomorphism of a finite-dimensional vector space that commutes with every automorphism is
a scalar multiple of the identity. -/
theorem exists_eq_smul_one_of_forall_commute (T : Module.End K V)
    (h : ∀ g : V ≃ₗ[K] V, Commute T g.toLinearMap) : ∃ c : K, T = c • 1 := by
  classical
  let b := Module.finBasis K V
  have hM : LinearMap.toMatrix b b T ∈ Set.range (Matrix.scalar (Fin (Module.finrank K V))) := by
    refine Matrix.mem_range_scalar_of_commute_transvectionStruct fun t => ?_
    have h1 := congrArg (LinearMap.toMatrix b b)
      (h (LinearEquiv.ofLinearMap (Matrix.toLin b b t.toMatrix) (Matrix.toLin b b t.inv.toMatrix)
        (by rw [← Matrix.toLin_mul, t.mul_inv, Matrix.toLin_one])
        (by rw [← Matrix.toLin_mul, t.inv_mul, Matrix.toLin_one]))).eq
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul] at h1
    have h2 : LinearMap.toMatrix b b (LinearEquiv.ofLinearMap (Matrix.toLin b b t.toMatrix)
        (Matrix.toLin b b t.inv.toMatrix)
        (by rw [← Matrix.toLin_mul, t.mul_inv, Matrix.toLin_one])
        (by rw [← Matrix.toLin_mul, t.inv_mul, Matrix.toLin_one])).toLinearMap =
        t.toMatrix := LinearMap.toMatrix_toLin b b _
    rw [h2] at h1
    exact h1.symm
  obtain ⟨c, hc⟩ := hM
  refine ⟨c, (LinearMap.toMatrix b b).injective ?_⟩
  rw [← hc, map_smul, LinearMap.toMatrix_one, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

end Scalar

end OpenStrand
