import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Associativity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Faithful
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Juxtaposition is injective

Over a field a juxtaposition acts on products of polynomials in two disjoint sets of variables
factor by factor, so it is zero only if the tensor is.

## Main statements

* `Canon.KLR.juxtapose_injective`
-/

noncomputable section

namespace Canon.KLR

universe u v

open MvPolynomial DividedDifference

open scoped TensorProduct

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ν ν' : I →₀ ℕ}

lemma del_rename_of_injective {f : ℕ → ℕ} (hf : f.Injective) {a b : ℕ} (h : a ≠ b)
    (g : MvPolynomial ℕ k) : rename f (del a b g) = del (f a) (f b) (rename f g) ∧
      rename f (swapVars a b g) = swapVars (f a) (f b) (rename f g) := by
  have hs : rename f (swapVars a b g) = swapVars (f a) (f b) (rename f g) := by
    rw [swapVars, swapVars, rename_rename, rename_rename]
    refine congrArg (fun e => rename e g) (funext fun q => ?_)
    simp only [Function.comp_apply, Equiv.swap_apply_def, hf.eq_iff]
    split_ifs <;> rfl
  refine ⟨mul_left_cancel₀ (sub_ne_zero.2 fun e => h (hf (X_injective (R := k) e))) ?_, hs⟩
  have e₁ := congrArg (rename f) (eq_swapVars_add a b g)
  have e₂ := eq_swapVars_add (f a) (f b) (rename f g)
  simp only [map_add, map_mul, map_sub, rename_X, hs] at e₁
  linear_combination e₂ - e₁

lemma rename_tauLocal_of_injective {f : ℕ → ℕ} (hf : f.Injective) {a b : ℕ} (ha : f a = b)
    (ha' : f (a + 1) = b + 1) (i j : I) (g : MvPolynomial ℕ k) :
    rename f (tauLocal P a i j g) = tauLocal P b i j (rename f g) := by
  obtain ⟨h₁, h₂⟩ := del_rename_of_injective hf (show a ≠ a + 1 by omega) g
  rw [ha, ha'] at h₁ h₂
  rcases eq_or_ne i j with rfl | hij
  · simpa [tauLocal] using h₁
  · simp [tauLocal, hij, h₂, rename_pairEval, ha, ha']

/-- A crossing commutes with the multiplication by a polynomial fixed by its transposition. -/
lemma tauLocal_mul_of_swap_eq {a : ℕ} {h : MvPolynomial ℕ k} (hh : swapVars a (a + 1) h = h)
    (i j : I) (g : MvPolynomial ℕ k) :
    tauLocal P a i j (g * h) = tauLocal P a i j g * h := by
  rcases eq_or_ne i j with rfl | hij
  · have h2 : del a (a + 1) h = 0 := by
      refine (mul_eq_zero.1 (?_ : (X a - X (a + 1)) * del a (a + 1) h = 0)).resolve_left
        (sub_ne_zero.2 fun e => absurd (X_injective (R := k) e) (by omega))
      have := eq_swapVars_add a (a + 1) h
      rw [hh] at this
      linear_combination -this
    simp only [tauLocal, if_true]
    rw [mul_comm g h, del_mul, h2, hh]
    ring
  · simp [tauLocal, hij, hh]
    ring

/-- The places of the variables of the left block, with fresh ones for the others. -/
def leftVar (ν ν' : I →₀ ℕ) (q : ℕ) : ℕ := if q < size ν then q else size (ν + ν') + 2 * q

/-- The places of the variables of the right block, with fresh ones for the others. -/
def rightVar (ν ν' : I →₀ ℕ) (q : ℕ) : ℕ :=
  if q < size ν' then size ν + q else size (ν + ν') + (2 * q + 1)

lemma leftVar_injective : (leftVar ν ν').Injective := fun a b h => by
  simp only [leftVar, size_add] at h
  split_ifs at h <;> omega

lemma rightVar_injective : (rightVar ν ν').Injective := fun a b h => by
  simp only [rightVar, size_add] at h
  split_ifs at h <;> omega

lemma leftVar_ne_rightVar (a b : ℕ) : leftVar ν ν' a ≠ rightVar ν ν' b := fun h => by
  simp only [leftVar, rightVar, size_add] at h
  split_ifs at h <;> omega

variable (ν ν') in
open scoped Classical in
/-- The product of polynomials of the two blocks, at concatenated colours. -/
def blockProduct : PolySpace k ν →ₗ[k] PolySpace k ν' →ₗ[k] PolySpace k (ν + ν') :=
  LinearMap.mk₂ k (fun v w => ∑ p : Seq ν, ∑ q : Seq ν',
      (Pi.single (p.append q) (rename (leftVar ν ν') (v p) * rename (rightVar ν ν') (w q)) :
        PolySpace k (ν + ν')))
    (fun v v' w => by simp [add_mul, Pi.single_add, Finset.sum_add_distrib])
    (fun c v w => by simp [Finset.smul_sum, ← Pi.single_smul])
    (fun v w w' => by simp [mul_add, Pi.single_add, Finset.sum_add_distrib])
    (fun c v w => by simp [Finset.smul_sum, ← Pi.single_smul])

open scoped Classical in
lemma blockProduct_single (s : Seq ν) (t : Seq ν') (g h : MvPolynomial ℕ k) :
    blockProduct ν ν' (Pi.single s g) (Pi.single t h) =
      Pi.single (s.append t) (rename (leftVar ν ν') g * rename (rightVar ν ν') h) := by
  simp only [blockProduct, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single s (fun p _ hp => by simp [hp]) (by simp),
    Finset.sum_eq_single t (fun q _ hq => by simp [hq]) (by simp), Pi.single_eq_same,
    Pi.single_eq_same]

open scoped Classical in
lemma blockProduct_apply_append (v : PolySpace k ν) (w : PolySpace k ν') (p : Seq ν)
    (q : Seq ν') : blockProduct ν ν' v w (p.append q) =
      rename (leftVar ν ν') (v p) * rename (rightVar ν ν') (w q) := by
  simp only [blockProduct, LinearMap.mk₂_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q, Pi.single_eq_same]
  · exact fun q' _ h => Pi.single_eq_of_ne (fun e => h (Seq.append_injective e).2.symm) _
  · simp
  · exact fun p' _ h => Finset.sum_eq_zero fun q' _ =>
      Pi.single_eq_of_ne (fun e => h (Seq.append_injective e).1.symm) _
  · simp

open scoped Classical in
lemma polynomialRepresentation_concatUnit_single (s : Seq ν) (t : Seq ν')
    (f : MvPolynomial ℕ k) :
    polynomialRepresentation P (ν + ν') (concatUnit P ν ν') (Pi.single (s.append t) f) =
      Pi.single (s.append t) f := by
  have h := LinearMap.congr_fun (congrArg (polynomialRepresentation P (ν + ν'))
    (concatUnit_mul_e_append P ν ν' s t)) (Pi.single (s.append t) f)
  rwa [map_mul, Module.End.mul_apply, polynomialRepresentation_e, if_pos rfl] at h

open scoped Classical in
/-- Juxtaposition acts on products of polynomials of the two blocks factor by factor. -/
theorem polynomialRepresentation_juxtapose (a : KLRAlgebra P ν) (b : KLRAlgebra P ν')
    (v : PolySpace k ν) (w : PolySpace k ν') :
    polynomialRepresentation P (ν + ν') (juxtapose P ν ν' (a ⊗ₜ b)) (blockProduct ν ν' v w) =
      blockProduct ν ν' (polynomialRepresentation P ν a v)
        (polynomialRepresentation P ν' b w) := by
  have hext : ∀ {F : Module.End k (PolySpace k (ν + ν'))} {A : Module.End k (PolySpace k ν)}
      {B : Module.End k (PolySpace k ν')},
      (∀ s g t h, F (blockProduct ν ν' (Pi.single s g) (Pi.single t h)) =
        blockProduct ν ν' (A (Pi.single s g)) (B (Pi.single t h))) →
      ∀ v w, F (blockProduct ν ν' v w) = blockProduct ν ν' (A v) (B w) := by
    intro F A B h v w
    have e : ((blockProduct ν ν').compr₂ F) = (blockProduct ν ν').compl₁₂ A B :=
      LinearMap.pi_ext fun s g => LinearMap.pi_ext fun t g' => h s g t g'
    exact LinearMap.congr_fun₂ e v w
  have hone : ∀ s g t h, polynomialRepresentation P (ν + ν') (concatUnit P ν ν')
      (blockProduct ν ν' (Pi.single s g) (Pi.single t h)) =
      blockProduct ν ν' (Pi.single s g) (Pi.single t h) := fun s g t h => by
    rw [blockProduct_single, polynomialRepresentation_concatUnit_single]
  have hleft : ∀ v w, polynomialRepresentation P (ν + ν') (juxtapose P ν ν' (a ⊗ₜ 1))
      (blockProduct ν ν' v w) = blockProduct ν ν' (polynomialRepresentation P ν a v) w := by
    induction a using KLR.induction with
    | algebraMap r =>
      refine hext (B := 1) fun s g t h => ?_
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, juxtapose_one,
        map_smul, LinearMap.smul_apply, hone, map_smul, map_one, LinearMap.smul_apply,
        Module.End.one_apply, map_smul]
      rfl
    | e s₀ =>
      refine hext (B := 1) fun s g t h => ?_
      rw [← sum_e P (ν := ν'), TensorProduct.tmul_sum, map_sum, map_sum, LinearMap.sum_apply,
        polynomialRepresentation_e, blockProduct_single, Module.End.one_apply]
      rw [Finset.sum_eq_single t (fun u _ hu => by
        rw [juxtapose_e, polynomialRepresentation_e,
          if_neg fun e => hu (Seq.append_injective e).2]) (by simp),
        juxtapose_e, polynomialRepresentation_e]
      rcases eq_or_ne s₀ s with rfl | hs
      · rw [if_pos rfl, if_pos rfl, blockProduct_single]
      · rw [if_neg hs, if_neg fun e => hs (Seq.append_injective e).1, map_zero,
          LinearMap.zero_apply]
    | x c =>
      refine hext (B := 1) fun s g t h => ?_
      rcases lt_or_ge c (size ν) with hc | hc
      · rw [juxtapose_x_one P hc, map_mul, Module.End.mul_apply, hone, blockProduct_single,
          polynomialRepresentation_x P (by rw [size_add]; omega), polynomialRepresentation_x P hc,
          Module.End.one_apply, blockProduct_single, map_mul, rename_X, leftVar, if_pos hc,
          mul_assoc]
      · simp [x_out P hc]
    | tau c =>
      refine hext (B := 1) fun s g t h => ?_
      rcases lt_or_ge (c + 1) (size ν) with hc | hc
      · obtain ⟨l₁, l₂, i, j, hs, hl⟩ := s.exists_split₂ hc
        rw [juxtapose_tau_one P hc, map_mul, Module.End.mul_apply, hone, blockProduct_single,
          polynomialRepresentation_tau P (s := s.append t) (l₂ := l₂ ++ t.1)
            (i := i) (j := j) (by simp [hs]) hl, polynomialRepresentation_tau P hs hl,
          Module.End.one_apply,
          blockProduct_single, tauLocal_mul_of_swap_eq P ?_, rename_tauLocal_of_injective P
            leftVar_injective (b := c) (by simp [leftVar]; omega) (by simp [leftVar]; omega)]
        · congr 1
          exact Seq.ext (swapAt_append_left _ _ (by simpa using hc))
        · rw [swapVars, rename_rename]
          refine congrArg (fun e => rename e h) (funext fun q => ?_)
          refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
            simp only [rightVar, size_add] <;> split_ifs <;> omega
      · simp [tau_out P hc]
    | add p q hp hq =>
      intro v w
      rw [TensorProduct.add_tmul, map_add, map_add, LinearMap.add_apply, hp, hq, map_add,
        LinearMap.add_apply, map_add, LinearMap.add_apply]
    | mul p q hp hq =>
      intro v w
      rw [← one_mul (1 : KLRAlgebra P ν'), juxtapose_mul_mul, map_mul, Module.End.mul_apply,
        hq, hp, map_mul, Module.End.mul_apply]
  have hright : ∀ v w, polynomialRepresentation P (ν + ν') (juxtapose P ν ν' (1 ⊗ₜ b))
      (blockProduct ν ν' v w) = blockProduct ν ν' v (polynomialRepresentation P ν' b w) := by
    clear hleft
    induction b using KLR.induction with
    | algebraMap r =>
      refine hext (A := 1) fun s g t h => ?_
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, map_smul, juxtapose_one,
        map_smul, LinearMap.smul_apply, hone, map_smul, map_one, LinearMap.smul_apply,
        Module.End.one_apply, map_smul]
      rfl
    | e t₀ =>
      refine hext (A := 1) fun s g t h => ?_
      rw [← sum_e P (ν := ν), TensorProduct.sum_tmul, map_sum, map_sum, LinearMap.sum_apply,
        polynomialRepresentation_e, blockProduct_single, Module.End.one_apply]
      rw [Finset.sum_eq_single s (fun u _ hu => by
        rw [juxtapose_e, polynomialRepresentation_e,
          if_neg fun e => hu (Seq.append_injective e).1]) (by simp),
        juxtapose_e, polynomialRepresentation_e]
      rcases eq_or_ne t₀ t with rfl | ht
      · rw [if_pos rfl, if_pos rfl, blockProduct_single]
      · rw [if_neg ht, if_neg fun e => ht (Seq.append_injective e).2, map_zero]
    | x c =>
      refine hext (A := 1) fun s g t h => ?_
      rcases lt_or_ge c (size ν') with hc | hc
      · rw [juxtapose_one_x, map_mul, Module.End.mul_apply, hone, blockProduct_single,
          polynomialRepresentation_x P (by rw [size_add]; omega), polynomialRepresentation_x P hc,
          Module.End.one_apply, blockProduct_single, map_mul (rename (rightVar ν ν')), rename_X,
          rightVar, if_pos hc, mul_left_comm]
      · simp [x_out P hc]
    | tau c =>
      refine hext (A := 1) fun s g t h => ?_
      rcases lt_or_ge (c + 1) (size ν') with hc | hc
      · obtain ⟨l₁, l₂, i, j, hs, hl⟩ := t.exists_split₂ hc
        rw [juxtapose_one_tau, map_mul, Module.End.mul_apply, hone, blockProduct_single,
          polynomialRepresentation_tau P (s := s.append t) (l₁ := s.1 ++ l₁)
            (l₂ := l₂) (i := i) (j := j) (by simp [hs])
            (by simp [hl]), polynomialRepresentation_tau P hs hl, Module.End.one_apply,
          blockProduct_single, mul_comm (rename (leftVar ν ν') g),
          tauLocal_mul_of_swap_eq P ?_, rename_tauLocal_of_injective P rightVar_injective
            (b := size ν + c) (by simp [rightVar]; omega) (by simp [rightVar, add_assoc]; omega),
          mul_comm]
        · congr 1
          refine Seq.ext ?_
          show swapAt (s.1 ++ t.1) (size ν + c) = s.1 ++ swapAt t.1 c
          rw [← Seq.length_eq s, swapAt_append_right]
        · rw [swapVars, rename_rename]
          refine congrArg (fun e => rename e g) (funext fun q => ?_)
          refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
            simp only [leftVar, size_add] <;> split_ifs <;> omega
      · simp [tau_out P hc]
    | add p q hp hq =>
      intro v w
      rw [TensorProduct.tmul_add, map_add, map_add, LinearMap.add_apply, hp, hq, map_add,
        LinearMap.add_apply, map_add]
    | mul p q hp hq =>
      intro v w
      rw [← one_mul (1 : KLRAlgebra P ν), juxtapose_mul_mul, map_mul, Module.End.mul_apply,
        hq, hp, map_mul, Module.End.mul_apply]
  nth_rewrite 1 [← mul_one a, ← one_mul b]
  rw [juxtapose_mul_mul, map_mul, Module.End.mul_apply, hright, hleft]

/-- A sum of products of polynomials in disjoint variables vanishes only if all combinations of
the second factors by coefficients of the first do. -/
lemma sum_coeff_smul_eq_zero {ι : Type*} (S : Finset ι) (A B : ι → MvPolynomial ℕ k)
    {f g : ℕ → ℕ} (hf : f.Injective) (hg : g.Injective) (hfg : ∀ a b, f a ≠ g b)
    (h : ∑ i ∈ S, rename f (A i) * rename g (B i) = 0) (μ : ℕ →₀ ℕ) :
    ∑ i ∈ S, coeff μ (A i) • B i = 0 := by
  classical
  let θ : ℕ → ℕ ⊕ ℕ := fun z =>
    if h : ∃ a, f a = z then Sum.inl h.choose
    else if h' : ∃ b, g b = z then Sum.inr h'.choose else Sum.inr 0
  have hθf : θ ∘ f = Sum.inl := funext fun a => by
    have he : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [Function.comp_apply, θ, dif_pos he]
    rw [hf he.choose_spec]
  have hθg : θ ∘ g = Sum.inr := funext fun b => by
    have hn : ¬ ∃ a, f a = g b := fun ⟨a, ha⟩ => hfg a b ha
    have he : ∃ b', g b' = g b := ⟨b, rfl⟩
    simp only [Function.comp_apply, θ, dif_neg hn, dif_pos he]
    rw [hg he.choose_spec]
  let Φ : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ (MvPolynomial ℕ k) :=
    (sumAlgEquiv k ℕ ℕ).toAlgHom.comp (rename θ)
  have hA : ∀ p, Φ (rename f p) = MvPolynomial.map (C : k →+* MvPolynomial ℕ k) p := fun p => by
    show sumAlgEquiv k ℕ ℕ (rename θ (rename f p)) = _
    rw [rename_rename, hθf]
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p a hp => simp [map_mul, hp]
  have hB : ∀ p, Φ (rename g p) = C p := fun p => by
    show sumAlgEquiv k ℕ ℕ (rename θ (rename g p)) = _
    rw [rename_rename, hθg]
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p a hp => simp [map_mul, hp]
  have h' := congrArg (fun p => coeff μ (Φ p)) h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (by simpa only [map_sum, map_mul, hA, hB, coeff_sum, map_zero, coeff_zero] using h')
  rw [mul_comm, coeff_C_mul, coeff_map, smul_eq_C_mul, mul_comm]

variable (ν ν') in
/-- Juxtaposition is injective. -/
theorem juxtapose_injective : Function.Injective (juxtapose P ν ν') := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  let b := Module.Basis.ofVectorSpace k (KLRAlgebra P ν')
  let E := TensorProduct.equivFinsuppOfBasisRight (M := KLRAlgebra P ν) b
  have hsum : z = ∑ i ∈ (E z).support, E z i ⊗ₜ[k] b i := by
    conv_lhs => rw [← E.symm_apply_apply z]
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    rfl
  suffices hall : ∀ i ∈ (E z).support, E z i = 0 by
    rw [hsum]
    exact Finset.sum_eq_zero fun i hi => by rw [hall i hi, TensorProduct.zero_tmul]
  intro i hi
  refine polynomialRepresentation_injective P (LinearMap.ext fun v => funext fun p => ?_)
  rw [map_zero, LinearMap.zero_apply, Pi.zero_apply]
  refine MvPolynomial.ext _ _ fun μ => ?_
  rw [coeff_zero]
  let c : Module.Basis.ofVectorSpaceIndex k (KLRAlgebra P ν') → k := fun l =>
    coeff μ (polynomialRepresentation P ν (E z l) v p)
  have h0 : ∑ l ∈ (E z).support, c l • b l = 0 := by
    refine polynomialRepresentation_injective P (LinearMap.ext fun w => funext fun q => ?_)
    rw [map_zero, LinearMap.zero_apply, Pi.zero_apply, map_sum, LinearMap.sum_apply,
      Finset.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply]
    refine sum_coeff_smul_eq_zero _ _ _ (leftVar_injective (ν := ν) (ν' := ν'))
      (rightVar_injective (ν := ν)) leftVar_ne_rightVar ?_ μ
    have e := congrFun (LinearMap.congr_fun (congrArg (polynomialRepresentation P (ν + ν'))
      (hsum ▸ hz)) (blockProduct ν ν' v w)) (p.append q)
    simpa only [map_sum, LinearMap.sum_apply, polynomialRepresentation_juxtapose,
      Finset.sum_apply, blockProduct_apply_append, map_zero, LinearMap.zero_apply,
      Pi.zero_apply] using e
  exact linearIndependent_iff'.1 b.linearIndependent _ c h0 i hi

end Canon.KLR

end
