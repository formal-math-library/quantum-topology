/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechFiniteness
import Canon.Lemmas.OblomkovRozansky.RootCoefficients
import Mathlib.RingTheory.Flat.Basic

/-!
# Finiteness for modules with operators of the roots

On a space with a Noetherian ring of functions the Čech homology of the forms of a finite module
with operators of the roots is finite-dimensional in every weight as soon as it is so for the free
modules of rank one with zero operators: a flag reduces free modules to those of rank one, and
descending induction on the degree of forms and cochains reduces all modules to free ones.

## Main results

* `MatrixFactorization.RootModule.finiteDimensional_homology`.
-/

noncomputable section

open LocalizedCech OblomkovRozansky TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {ι : Type} [LinearOrder ι]

namespace RootModule

variable (φ : S.CoverFamily ι) (M : RootModule S) (I : Finset ι)

/-- The homology of the forms vanishes in the weights in which the counter of the degree of forms
takes none of the possible values. -/
theorem finiteDimensional_homology_of_counter {c : FormsTorus n ℓ →* ℂˣ} {r : ℂˣ}
    (h : ∀ (T : Finset (Root n ℓ)) (J : Finset ι), J ∈ cover I →
      r ^ T.card ≠ c (1, r) * r⁻¹ ^ J.card) :
    FiniteDimensional ℂ ((M.formsModule φ).Homology I c) := by
  have hz : ∀ x ∈ (M.formsModule φ).graded I c, x = 0 := by
    intro x hx
    funext J
    by_cases hJ : J ∈ cover I
    swap
    · exact hx.1 J hJ
    obtain ⟨k, m, hm, hk⟩ := hx.2 J
    refine (M.formsModule φ).smul_pow_injective J k ?_
    show _ • x J = _ • (0 : (M.formsModule φ).Local J)
    rw [smul_zero, hk]
    suffices hm0 : m = 0 by rw [hm0]; exact map_zero _
    funext T
    have e₁ : M.action (((1, r) : FormsTorus n ℓ).1) = 1 := map_one M.action
    have e : (formWeight T ((1, r) : FormsTorus n ℓ) : ℂ) • M.action ((1, r) : FormsTorus n ℓ).1
        (m T) = (((c * formsDegree n ℓ ^ J.card *
          WeightedModule.weightProd φ.formsCharacter J ^ k : FormsTorus n ℓ →* ℂˣ) (1, r) : ℂˣ) :
            ℂ) • m T := congrFun (hm ((1, r) : FormsTorus n ℓ)) T
    rw [e₁, Module.End.one_apply] at e
    have hw : formWeight T ((1, r) : FormsTorus n ℓ) = r ^ T.card := by
      simp [formWeight, generatorWeight]
    have hc : (c * formsDegree n ℓ ^ J.card * WeightedModule.weightProd φ.formsCharacter J ^ k :
        FormsTorus n ℓ →* ℂˣ) (1, r) = c (1, r) * r⁻¹ ^ J.card := by
      simp [formsDegree, WeightedModule.weightProd, BorelSpace.CoverFamily.formsCharacter]
    rw [hw, hc, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
    exact e.resolve_left (sub_ne_zero.2 fun e' => h T J hJ (Units.ext e'))
  have : (M.formsModule φ).cycles I c = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => hz x hx.1
  exact Submodule.finite_quotient_submoduleOf_iff.2 ⟨⊥, Submodule.fg_bot, by rw [this]; exact bot_le⟩

end RootModule

namespace RootCoefficients

variable (φ : S.CoverFamily ι) {I : Finset ι}

/-- The map of free modules of a map of coefficients. -/
def freeMap {C C' : RootCoefficients n ℓ} (g : C.carrier →ₗ[ℂ] C'.carrier) :
    (C.baseChange S).carrier →ₗ[S.ring] (C'.baseChange S).carrier :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id g

theorem isHom_freeMap {C C' : RootCoefficients n ℓ} (g : C.carrier →ₗ[ℂ] C'.carrier)
    (hact : ∀ x v, C'.action x (g v) = g (C.action x v))
    (hop : ∀ a v, g (C.operator a v) = C'.operator a (g v)) :
    RootOperators.IsHom (freeMap (S := S) g) := by
  let F : S.ring ⊗[ℂ] C.carrier →ₗ[S.ring] S.ring ⊗[ℂ] C'.carrier :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id g
  have h₁ : ∀ x (m : S.ring ⊗[ℂ] C.carrier),
      C'.freeAction S x (F m) = F (C.freeAction S x m) := by
    intro x m
    induction m with
    | zero => simp
    | tmul f w => simp [F, freeAction_tmul, hact]
    | add m m' hm hm' => simp only [map_add, hm, hm']
  have h₂ : ∀ a (m : S.ring ⊗[ℂ] C.carrier),
      F (C.freeOperator S a m) = C'.freeOperator S a (F m) := by
    intro a m
    induction m with
    | zero => simp
    | tmul f w => simp [F, freeOperator_tmul, hop]
    | add m m' hm hm' => simp only [map_add, hm, hm']
  exact ⟨h₁, h₂⟩

/-- **Flags.** The homology of a free module is finite-dimensional when those of rank one with
zero operators have finite-dimensional homology. -/
theorem finiteDimensional_homology_baseChange
    (hbase : ∀ C : RootCoefficients n ℓ, Module.finrank ℂ C.carrier = 1 →
      (∀ a, C.operator a = 0) → ∀ c,
        FiniteDimensional ℂ (((C.baseChange S).formsModule φ).Homology I c))
    (C : RootCoefficients n ℓ) (c : FormsTorus n ℓ →* ℂˣ) :
    FiniteDimensional ℂ (((C.baseChange S).formsModule φ).Homology I c) := by
  induction hd : Module.finrank ℂ C.carrier generalizing C with
  | zero =>
    have : Subsingleton C.carrier := Module.finrank_zero_iff.1 hd
    have : Subsingleton ((C.baseChange S).formsModule φ).carrier := by
      show Subsingleton (Finset (Root n ℓ) → S.ring ⊗[ℂ] C.carrier)
      infer_instance
    refine Submodule.finite_quotient_submoduleOf_iff.2 ⟨⊥, Submodule.fg_bot, fun x _ => ?_⟩
    rw [show x = 0 from funext fun J => Subsingleton.elim _ _]
    exact zero_mem _
  | succ d ih =>
    have : Nontrivial C.carrier := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨v, hv, ⟨χ, hχ⟩, hop⟩ := C.exists_fixed_weightVector
    have hUact : ∀ x, ∀ u ∈ Submodule.span ℂ {v}, C.action x u ∈ Submodule.span ℂ {v} := by
      intro x u hu
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [map_smul, hχ x, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    have hUop : ∀ a, ∀ u ∈ Submodule.span ℂ {v}, C.operator a u = 0 := by
      intro a u hu
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [map_smul, hop a, smul_zero]
    let U := Submodule.span ℂ {v}
    have hUop' : ∀ a, ∀ u ∈ U, C.operator a u ∈ U := fun a u hu => by
      rw [hUop a u hu]
      exact zero_mem _
    let K := C.sub U hUact hUop'
    let Q := C.quotient U hUact hUop'
    have hK : Module.finrank ℂ K.carrier = 1 := finrank_span_singleton hv
    have hQ : Module.finrank ℂ Q.carrier = d := by
      have h := Submodule.finrank_quotient_add_finrank U
      rw [show Module.finrank ℂ U = 1 from finrank_span_singleton hv, hd] at h
      show Module.finrank ℂ (C.carrier ⧸ U) = d
      omega
    have hg := isHom_freeMap (S := S) (C := K) (C' := C) U.subtype (fun _ _ => rfl)
      (fun _ _ => rfl)
    have hf := isHom_freeMap (S := S) (C := C) (C' := Q) U.mkQ (fun _ _ => rfl) (fun _ _ => rfl)
    refine WeightedModule.finiteDimensional_homology_of_shortExact_middle
      (RootOperators.formsHom φ (freeMap (S := S) (C := K) (C' := C) U.subtype))
      (RootOperators.formsHom φ (freeMap (S := S) (C := C) (C' := Q) U.mkQ))
      (RootOperators.formsHom_injective φ ?_) (RootOperators.formsHom_surjective φ ?_)
      (RootOperators.ker_formsHom φ ?_) (hg.formsHom_action φ) (hf.formsHom_action φ)
      (hg.formsHom_differential φ) (hf.formsHom_differential φ)
      ((C.baseChange S).formsModule_differential_mul_self φ)
      (hbase K hK (fun a => LinearMap.ext fun u => Subtype.ext (hUop a u.1 u.2)) c) (ih Q hQ)
    · exact Module.Flat.lTensor_preserves_injective_linearMap (M := S.ring) U.subtype
        U.injective_subtype
    · exact LinearMap.lTensor_surjective S.ring U.mkQ_surjective
    · exact SetLike.ext fun x =>
        lTensor_exact S.ring (LinearMap.exact_subtype_mkQ U) U.mkQ_surjective x

end RootCoefficients

namespace RootModule

/-- **Finiteness.** The homology of the forms of every finite module with operators of the roots
is finite-dimensional when that of the free modules of rank one with zero operators is. -/
theorem finiteDimensional_homology [IsNoetherianRing S.ring] (φ : S.CoverFamily ι) (I : Finset ι)
    (hbase : ∀ C : RootCoefficients n ℓ, Module.finrank ℂ C.carrier = 1 →
      (∀ a, C.operator a = 0) → ∀ c,
        FiniteDimensional ℂ (((C.baseChange S).formsModule φ).Homology I c))
    (M : RootModule S) (c : FormsTorus n ℓ →* ℂˣ) :
    FiniteDimensional ℂ ((M.formsModule φ).Homology I c) := by
  classical
  let r : ℂˣ := Units.mk0 2 two_ne_zero
  have hr : Function.Injective fun k : ℕ => c ((1, r) : FormsTorus n ℓ) * r ^ k := fun a b e => by
    have e' := congrArg (fun u : ℂˣ => (u : ℂ)) (mul_left_cancel e)
    simp only [Units.val_pow_eq_pow_val, r, Units.val_mk0] at e'
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast e')
  obtain ⟨k, hk⟩ := Set.Finite.exists_notMem
    ((((Finset.univ ×ˢ I.powerset).image fun p : Finset (Root n ℓ) × Finset ι =>
      r ^ (p.1.card + p.2.card)).finite_toSet).preimage hr.injOn)
  refine WeightedModule.finiteDimensional_homology_of_resolutions
    (fun Y => ∃ X : RootModule S, X.formsModule φ = Y) ?_ k ?_ _ ⟨M, rfl⟩
  · rintro _ ⟨X, rfl⟩
    obtain ⟨C, f, hsurj, hf⟩ := X.exists_coefficients
    have hact : ∀ x, ∀ m ∈ LinearMap.ker f, (C.baseChange S).action x m ∈ LinearMap.ker f :=
      fun x m hm => by
        rw [LinearMap.mem_ker, ← hf.map_action, LinearMap.mem_ker.1 hm, map_zero]
    have hop : ∀ a, ∀ m ∈ LinearMap.ker f, (C.baseChange S).operator a m ∈ LinearMap.ker f :=
      fun a m hm => by
        rw [LinearMap.mem_ker, hf.map_operator, LinearMap.mem_ker.1 hm, map_zero]
    have hg := (C.baseChange S).isHom_sub_subtype (LinearMap.ker f) hact hop
    exact ⟨((C.baseChange S).sub _ hact hop).formsModule φ, (C.baseChange S).formsModule φ,
      RootOperators.formsHom φ (M := ((C.baseChange S).sub _ hact hop).toRootOperators)
        (N := (C.baseChange S).toRootOperators) (LinearMap.ker f).subtype,
      RootOperators.formsHom φ f, ⟨_, rfl⟩,
      RootOperators.formsHom_injective φ (LinearMap.ker f).injective_subtype,
      RootOperators.formsHom_surjective φ hsurj,
      RootOperators.ker_formsHom φ (K := ((C.baseChange S).sub _ hact hop).toRootOperators)
        (LinearMap.ker f).range_subtype.symm,
      hg.formsHom_action φ, hf.formsHom_action φ, hg.formsHom_differential φ,
      hf.formsHom_differential φ, (C.baseChange S).formsModule_differential_mul_self φ,
      RootCoefficients.finiteDimensional_homology_baseChange φ hbase C⟩
  · rintro _ ⟨X, rfl⟩ e he
    refine X.finiteDimensional_homology_of_counter φ I (r := r) fun T J hJ heq => hk ?_
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image]
    refine ⟨(T, J), by simp [hJ.2], ?_⟩
    have hcr : c ((1, r) : FormsTorus n ℓ) = e ((1, r) : FormsTorus n ℓ) * r⁻¹ ^ k := by
      rw [← he]
      simp [formsDegree]
    rw [hcr, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one, pow_add, heq, mul_assoc,
      ← mul_pow, inv_mul_cancel, one_pow, mul_one]

end RootModule

end MatrixFactorization
