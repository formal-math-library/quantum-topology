/-
The exponent of an involutory triangular Hopf algebra divides its dimension, in characteristic
zero.
-/
import Canon.Lemmas.Hopf.Triangular.ExponentDvd
import Canon.Lemmas.StandardForms.HopfExponent.FiniteOrderTrace

/-!
# Periods in the transmutation over any field of characteristic zero

Let `A` be an involutory triangular Hopf algebra of dimension `n` over a field `k` with
`CharZero`, with some trivial Sweedler power of positive index. The invariant idempotent forms
`powForm hR m` of the transmuted coalgebra give, for an invariant idempotent `f` absorbed by the
`d`-th power and orthogonal to the smaller ones, natural numbers `t (n / d) ^ j` for all `j`; so
`d ∣ n` and `f` absorbs the `n`-th power. Splitting the unit along the `powForm hR m` finishes
the proof. The library has this argument over `ℂ`, in `Canon.Lemmas.Hopf.Triangular.ExponentDvd`;
here only the lemma on endomorphisms of finite order sees the field.

* `StandardForms.HopfExponent.dvd_finrank_of_powForm`: the divisibility.
* `StandardForms.HopfExponent.convPow_id_finrank_eq_one`: the `n`-th Sweedler power is trivial.
-/

open Coalgebra TensorProduct HopfAlgebra WithConv Module
open Hopf Hopf.Triangular

namespace StandardForms.HopfExponent

universe w u

variable {k : Type w} [Field k] [CharZero k] {A : Type u} [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Nontrivial A] {R : A ⊗[k] A} (hR : IsTriangular k R)
  (hS : IsInvolutory k A)

include hR hS

/-- An invariant idempotent form which absorbs `powForm hR m` absorbs the `m`-th power of the
identity, if that has finite order. -/
theorem scalar_mul_toSelf_pow {g : WithConv (Transmuted hR →ₗ[k] k)}
    (hg : g ∈ invariantForms hR) (hgi : IsIdempotentElem g) {m : ℕ}
    (hm : g * powForm hR m = g) {N : ℕ} (hN : 0 < N) (hNP : toSelf hR ^ N = 1) :
    scalar hR A g * toSelf hR ^ m = scalar hR A g := by
  set L := convComp hR (Algebra.lmul k A) with hL
  set x := L (toSelf hR ^ m) with hx
  set e := scalar hR (Module.End k A) g with he
  have hce : Commute x e := (commute_ofId hg x).symm
  have h1 : traceForm hR x = (finrank k A : k) • powForm hR m := by
    refine (ev hR).injective (LinearMap.ext fun c => ?_)
    rw [ev_traceForm, LinearMap.comp_apply, map_smul, LinearMap.smul_apply, ev_powForm,
      LinearMap.comp_apply]
    simp only [hx, hL, ev_convComp, LinearMap.comp_apply, AlgHom.toLinearMap_apply, lam,
      LinearMap.smul_apply, smul_eq_mul, traceFunctional_apply,
      antipode_comp_antipode_of_involutive hS, LinearMap.comp_id]
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr finrank_pos.ne'), one_mul]
    rfl
  have h0 : traceForm hR (1 : WithConv (Transmuted hR →ₗ[k] Module.End k A)) =
      (finrank k A : k) • 1 := by
    refine (ev hR).injective (LinearMap.ext fun c => ?_)
    simp [ev_one, Algebra.algebraMap_eq_smul_one, mul_comm]
  have htr : traceForm hR (x * e) = (1 : k) • traceForm hR e := by
    rw [one_smul, he, traceForm_mul_scalar, h1, ← one_mul (scalar hR (Module.End k A) g),
      traceForm_mul_scalar, h0, smul_mul_assoc, smul_mul_assoc, one_mul,
      (commute_of_mem hR (powForm_mem hR hS m) g).eq, hm]
  have hpow : comulOperator k (Transmuted hR) A x ^ N = 1 := by
    rw [hx, ← map_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, hNP, one_pow, map_one, map_one]
  have key := mul_eq_self_of_pow_eq_one_of_trace_mul_eq hN hpow
    ((hgi.map (scalar hR (Module.End k A))).map (comulOperator k (Transmuted hR) A))
    (hce.map (comulOperator k (Transmuted hR) A))
    (by rw [← map_mul, trace_comulOperator_eq hR _ _ 1 htr, one_mul])
  rw [← map_mul] at key
  have hinj : Function.Injective L := fun p q hpq =>
    (ev hR).injective <| LinearMap.ext fun c => by
      simpa [hL] using congrArg
        (fun r : WithConv (Transmuted hR →ₗ[k] Module.End k A) => ev hR r c (1 : A)) hpq
  refine hinj ?_
  rw [map_mul, hL, convComp_scalar, ← hL, ← hx, ← he, ← hce.eq, comulOperator_injective key]

/-- An invariant idempotent with absorbed `d`-th power, orthogonal to the smaller ones, gives
natural numbers `(n / d) ^ j tr β` for each equivariant idempotent `β` under it. -/
theorem exists_natCast_eq_pow_mul_trace {f : WithConv (Transmuted hR →ₗ[k] k)}
    (hf : f ∈ invariantForms hR) {d : ℕ} (hd : 0 < d)
    (hfd : scalar hR A f * toSelf hR ^ d = scalar hR A f)
    (hlt : ∀ m, 0 < m → m < d → f * powForm hR m = 0) :
    ∀ (j : ℕ) (V : Type (max w u)) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : A →ₐ[k] Module.End k V) (β : WithConv (Transmuted hR →ₗ[k] Module.End k V)),
      IsEquivariant hR ρ β → IsIdempotentElem β → β * scalar hR (Module.End k V) f = β →
      ∃ t : ℕ, (t : k) = ((finrank k A : k) / d) ^ j *
        LinearMap.trace k _ (comulOperator k (Transmuted hR) V β) := by
  intro j
  induction j with
  | zero =>
    intro V _ _ _ ρ β _ hβ _
    obtain ⟨t, ht, -⟩ := exists_trace_eq_natCast (hβ.map (comulOperator k (Transmuted hR) V))
    exact ⟨t, by rw [pow_zero, one_mul, ht]⟩
  | succ j ih =>
    intro V _ _ _ ρ β hρβ hβ hβf
    set r := convComp hR (Module.End.rTensorAlgHom k V A) with hr
    set bl := convComp hR (braidLeftHom hR ρ) with hbl
    set B := r β with hB
    set Y := bl (toSelf hR) with hY
    have hYm : ∀ m : ℕ, Y ^ m = bl (toSelf hR ^ m) := fun m => (map_pow bl _ m).symm
    have hBY : Commute B Y := commute_rTensor_braidLeft hρβ isAdjointHom_toSelf
    have hBf : B * scalar hR _ f = B := by
      rw [hB, ← convComp_scalar hR (Module.End.rTensorAlgHom k V A) f, ← hr, ← map_mul, hβf]
    have hYd : B * Y ^ d = B := by
      have e : scalar hR _ f * Y ^ d = scalar hR _ f := by
        rw [hYm, ← convComp_scalar hR (braidLeftHom hR ρ) f, ← hbl, ← map_mul, hfd]
      calc B * Y ^ d = B * (scalar hR _ f * Y ^ d) := by rw [← mul_assoc, hBf]
        _ = B := by rw [e, hBf]
    set β' := (d : k)⁻¹ • ∑ m ∈ Finset.range d, B * Y ^ m with hβ'
    have h1 : IsEquivariant hR (tensorRep ρ) β' :=
      (IsEquivariant.sum hR fun m _ => hρβ.rTensor.mul
        (by rw [hYm]; exact (isAdjointHom_toSelf.pow m).braidLeft ρ)).smul hR _
    have h2 : IsIdempotentElem β' :=
      isIdempotentElem_average (Nat.cast_ne_zero.mpr hd.ne') (hβ.map r) hBY hYd
    have h3 : β' * scalar hR _ f = β' := by
      rw [hβ', smul_mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_assoc, ← (commute_ofId hf (Y ^ m)).eq, ← mul_assoc, hBf]
    obtain ⟨t, ht⟩ := ih (V ⊗[k] A) (tensorRep ρ) β' h1 h2 h3
    refine ⟨t, ?_⟩
    have hsum : ∑ m ∈ Finset.range d, traceForm hR β * powForm hR m = traceForm hR β := by
      have hff : traceForm hR β * f = traceForm hR β := by rw [← traceForm_mul_scalar, hβf]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd) fun m hm hm0 => ?_,
        powForm_eq_one hR hS (pow_zero _), mul_one]
      rw [← hff, mul_assoc, hlt m (Nat.pos_of_ne_zero hm0) (Finset.mem_range.mp hm), mul_zero]
    have htr : traceForm hR β' = ((finrank k A : k) / d) • traceForm hR β := by
      simp only [hβ', map_smul, map_sum, hYm, hB, hr, hbl,
        traceForm_rTensor_mul_braidLeft hR hS, ← Finset.smul_sum, hsum, smul_smul]
      rw [inv_mul_eq_div]
    rw [ht, trace_comulOperator_eq hR β' β _ htr, pow_succ, mul_assoc]

/-- An invariant idempotent form `f ≠ 0` absorbing the `d`-th power and orthogonal to the forms
of smaller index forces `d ∣ dim A`. -/
theorem dvd_finrank_of_powForm {f : WithConv (Transmuted hR →ₗ[k] k)}
    (hf : f ∈ invariantForms hR) (hfi : IsIdempotentElem f) (hf0 : f ≠ 0) {d : ℕ} (hd : 0 < d)
    (hfd : scalar hR A f * toSelf hR ^ d = scalar hR A f)
    (hlt : ∀ m, 0 < m → m < d → f * powForm hR m = 0) : d ∣ finrank k A := by
  let V := ULift.{max w u} k
  let ρ₀ : A →ₐ[k] Module.End k V :=
    (Algebra.ofId k (Module.End k V)).comp (Bialgebra.counitAlgHom k A)
  set β := scalar hR (Module.End k V) f with hβ
  have hβi : IsIdempotentElem β := hfi.map _
  obtain ⟨T, hT, hT0⟩ := exists_trace_eq_natCast (hβi.map (comulOperator k (Transmuted hR) V))
  refine dvd_of_forall_pow_dvd hd (hT0 fun h => hf0 ?_) fun j => ?_
  · have h' : β = 0 := comulOperator_injective (h.trans (map_zero _).symm)
    refine (ev hR).injective (LinearMap.ext fun c => ?_)
    have h'' := congrArg
      (fun r : WithConv (Transmuted hR →ₗ[k] Module.End k V) => ev hR r c (ULift.up 1)) h'
    have h1 : (ULift.up 1 : V) ≠ 0 := fun h => one_ne_zero (congrArg ULift.down h)
    simpa [hβ, Algebra.algebraMap_eq_smul_one, h1] using h''
  · obtain ⟨t, ht⟩ := exists_natCast_eq_pow_mul_trace hR hS hf hd hfd hlt j V ρ₀ β
      (isEquivariant_ofId ρ₀ hf) hβi hβi
    refine ⟨t, ?_⟩
    have hd' : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [hT, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hd')] at ht
    exact_mod_cast (by linear_combination -ht :
      (T : k) * (finrank k A : k) ^ j = (d : k) ^ j * (t : k))

/-- If some positive transmuted power of the identity is trivial, so is the `dim A`-th. -/
theorem toSelf_pow_finrank_eq_one {N : ℕ} (hN : 0 < N) (hNP : toSelf hR ^ N = 1) :
    toSelf hR ^ finrank k A = 1 := by
  set n := finrank k A
  set φ := powForm hR
  have hφc : ∀ m x, Commute (φ m) x := fun m x => commute_of_mem hR (powForm_mem hR hS m) x
  suffices key : ∀ j, ∀ f ∈ invariantForms hR, IsIdempotentElem f → ∀ m, N ≤ m + j →
      (∀ i, 0 < i → i ≤ m → f * φ i = 0) → scalar hR A f * toSelf hR ^ n = scalar hR A f by
    simpa using key N 1 (one_mem _) IsIdempotentElem.one 0 (by omega) (fun i _ _ => by omega)
  intro j
  induction j with
  | zero =>
    intro f hf _ m hm horth
    have h := horth N hN (by omega)
    rw [show φ N = 1 from powForm_eq_one hR hS hNP, mul_one] at h
    simp [h]
  | succ j ih =>
    intro f hf hfi m hm horth
    -- `f` is the sum of a part absorbing the `(m + 1)`-th form and a part orthogonal to it
    have hmem : f * φ (m + 1) ∈ invariantForms hR := mul_mem hf (powForm_mem hR hS _)
    have hidem : IsIdempotentElem (f * φ (m + 1)) :=
      hfi.mul_of_commute (commute_of_mem hR hf _) (powForm_mul_self hR hS _)
    have hfix : scalar hR A (f * φ (m + 1)) * toSelf hR ^ n = scalar hR A (f * φ (m + 1)) := by
      rcases eq_or_ne (f * φ (m + 1)) 0 with h0 | h0
      · simp [h0]
      have hfd := scalar_mul_toSelf_pow hR hS hmem hidem
        (m := m + 1) (by rw [mul_assoc, powForm_mul_self hR hS]) hN hNP
      obtain ⟨q, hq⟩ := dvd_finrank_of_powForm hR hS hmem hidem h0 (Nat.succ_pos m) hfd
        fun i h1 h2 => by
          rw [mul_assoc, (hφc (m + 1) (φ i)).eq, ← mul_assoc, horth i h1 (by omega), zero_mul]
      rw [show n = (m + 1) * q from hq, pow_mul]
      clear hq
      induction q with
      | zero => simp
      | succ q ihq => rw [pow_succ, ← mul_assoc, ihq, hfd]
    have hrest : scalar hR A (f - f * φ (m + 1)) * toSelf hR ^ n =
        scalar hR A (f - f * φ (m + 1)) := by
      refine ih _ (sub_mem hf hmem) ?_ (m + 1) (by omega) fun i h1 h2 => ?_
      · rw [← mul_one_sub]
        exact hfi.mul_of_commute (commute_of_mem hR hf _)
          (IsIdempotentElem.one_sub (powForm_mul_self hR hS _))
      · rcases Nat.lt_or_ge i (m + 1) with hi | hi
        · rw [sub_mul, mul_assoc, (hφc (m + 1) (φ i)).eq, ← mul_assoc, horth i h1 (by omega),
            zero_mul, sub_zero]
        · rw [le_antisymm h2 hi, sub_mul, mul_assoc, powForm_mul_self hR hS, sub_self]
    rw [← sub_add_cancel f (f * φ (m + 1)), map_add, add_mul, hrest, hfix]

/-- The `dim A`-th Sweedler power of an involutory triangular Hopf algebra over a field with
`CharZero` is trivial, when some positive one is. -/
theorem convPow_id_finrank_eq_one {N : ℕ} (hN : 0 < N)
    (hNP : toConv (LinearMap.id (R := k) (M := A)) ^ N = 1) :
    toConv (LinearMap.id (R := k) (M := A)) ^ finrank k A = 1 :=
  (toSelf_pow_eq_one_iff hR hS _).mp
    (toSelf_pow_finrank_eq_one hR hS hN ((toSelf_pow_eq_one_iff hR hS N).mpr hNP))

end StandardForms.HopfExponent
