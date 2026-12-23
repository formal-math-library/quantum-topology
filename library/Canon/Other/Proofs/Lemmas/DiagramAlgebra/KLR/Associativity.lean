import Canon.Other.Proofs.DiagramAlgebra.KLR.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SmallWeights

/-!
# Associativity of juxtaposition and of induction

Juxtaposition of KLR diagrams is associative and has the empty diagram as its unit, up to the
identification of the weights. So induction makes `K₀(R)` an associative unital algebra, in which
the projective of a concatenated sequence of divided powers is the product of the projectives of
the two parts.

## Main statements

* `Canon.KLR.juxtapose_assoc`: juxtaposition is associative.
* `Canon.KLR.indProduct_assoc`, `Canon.KLR.indProduct_one`, `Canon.KLR.one_indProduct`.
* `Canon.KLR.of_seqModule_append`: `[P_(v ++ w)] = [P_v] * [P_w]`.
-/

noncomputable section

namespace Canon.KLR

open scoped TensorProduct

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

section weightCast

variable {μ ν : I →₀ ℕ} (h : μ = ν)

/-- The identification of the algebras of two equal weights. -/
def weightCast : KLRAlgebra P μ ≃ₐ[k] KLRAlgebra P ν :=
  h ▸ AlgEquiv.refl

lemma weightCast_rfl (r : KLRAlgebra P μ) : weightCast P rfl r = r := rfl

lemma weightCast_e (s : Seq μ) : weightCast P h (e P s) = e P ⟨s.1, h ▸ s.2⟩ := by
  subst h; rfl

lemma weightCast_x (a : ℕ) : weightCast P h (x P μ a) = x P ν a := by
  subst h; rfl

lemma weightCast_tau (a : ℕ) : weightCast P h (tau P μ a) = tau P ν a := by
  subst h; rfl

lemma weightCast_weightCast (h' : ν = μ) (r : KLRAlgebra P ν) :
    weightCast P h (weightCast P h' r) = r := by
  subst h; rfl

/-- Modules over the algebras of equal weights with the same presentation have the same class. -/
lemma K0.of_eq_of_presentation (M : Proj P μ) (N : Proj P ν) (σ : M.index ≃ N.index)
    (hdeg : ∀ i, N.deg (σ i) = M.deg i)
    (hidem : ∀ i j, N.idem (σ i) (σ j) = weightCast P h (M.idem i j)) :
    K0.of P M = K0.of P N := by
  subst h
  rw [K0.of, K0.of, GradedProjective.K0.of_eq_of_iso (GradedProjective.isoOfEquiv σ hdeg
    (Matrix.ext fun i j => ?_))]
  simpa [weightCast_rfl] using hidem (σ.symm i) (σ.symm j)

end weightCast

section gens

variable {ν ν' : I →₀ ℕ}

lemma juxtapose_mul_mul (a a' : KLRAlgebra P ν) (b b' : KLRAlgebra P ν') :
    juxtapose P ν ν' ((a * a') ⊗ₜ (b * b')) =
      juxtapose P ν ν' (a ⊗ₜ b) * juxtapose P ν ν' (a' ⊗ₜ b') := by
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

lemma juxtapose_x_one {a : ℕ} (ha : a < size ν) :
    juxtapose P ν ν' (x P ν a ⊗ₜ 1) = x P (ν + ν') a * concatUnit P ν ν' := by
  rw [juxtapose_tmul, map_one, Corner.val_one, Corner.val_mul_concatUnit, leftPlacement, x,
    lift_mk, val_leftGen_x ha]

lemma juxtapose_tau_one {a : ℕ} (ha : a + 1 < size ν) :
    juxtapose P ν ν' (tau P ν a ⊗ₜ 1) = tau P (ν + ν') a * concatUnit P ν ν' := by
  rw [juxtapose_tmul, map_one, Corner.val_one, Corner.val_mul_concatUnit, leftPlacement, tau,
    lift_mk, val_leftGen_tau ha]

lemma juxtapose_one_x (b : ℕ) :
    juxtapose P ν ν' (1 ⊗ₜ x P ν' b) = x P (ν + ν') (size ν + b) * concatUnit P ν ν' := by
  rw [juxtapose_tmul, map_one, Corner.val_one, Corner.concatUnit_mul_val, rightPlacement, x,
    lift_mk, val_rightGen_x]

lemma juxtapose_one_tau (b : ℕ) :
    juxtapose P ν ν' (1 ⊗ₜ tau P ν' b) = tau P (ν + ν') (size ν + b) * concatUnit P ν ν' := by
  rw [juxtapose_tmul, map_one, Corner.val_one, Corner.concatUnit_mul_val, rightPlacement, tau,
    lift_mk, val_rightGen_tau]

lemma concatUnit_mul_juxtapose_tmul (a : KLRAlgebra P ν) (b : KLRAlgebra P ν') :
    concatUnit P ν ν' * juxtapose P ν ν' (a ⊗ₜ b) = juxtapose P ν ν' (a ⊗ₜ b) := by
  rw [← juxtapose_one, ← juxtapose_mul_mul, one_mul, one_mul]

lemma juxtapose_x_mul {a : ℕ} (ha : a < size ν) (z : KLRAlgebra P ν) (w : KLRAlgebra P ν') :
    juxtapose P ν ν' ((x P ν a * z) ⊗ₜ w) = x P (ν + ν') a * juxtapose P ν ν' (z ⊗ₜ w) := by
  nth_rewrite 1 [← one_mul w]
  rw [juxtapose_mul_mul, juxtapose_x_one P ha, mul_assoc, concatUnit_mul_juxtapose_tmul]

lemma juxtapose_tau_mul {a : ℕ} (ha : a + 1 < size ν) (z : KLRAlgebra P ν)
    (w : KLRAlgebra P ν') :
    juxtapose P ν ν' ((tau P ν a * z) ⊗ₜ w) = tau P (ν + ν') a * juxtapose P ν ν' (z ⊗ₜ w) := by
  nth_rewrite 1 [← one_mul w]
  rw [juxtapose_mul_mul, juxtapose_tau_one P ha, mul_assoc, concatUnit_mul_juxtapose_tmul]

lemma juxtapose_mul_x (b : ℕ) (z : KLRAlgebra P ν) (w : KLRAlgebra P ν') :
    juxtapose P ν ν' (z ⊗ₜ (x P ν' b * w)) =
      x P (ν + ν') (size ν + b) * juxtapose P ν ν' (z ⊗ₜ w) := by
  nth_rewrite 1 [← one_mul z]
  rw [juxtapose_mul_mul, juxtapose_one_x, mul_assoc, concatUnit_mul_juxtapose_tmul]

lemma juxtapose_mul_tau (b : ℕ) (z : KLRAlgebra P ν) (w : KLRAlgebra P ν') :
    juxtapose P ν ν' (z ⊗ₜ (tau P ν' b * w)) =
      tau P (ν + ν') (size ν + b) * juxtapose P ν ν' (z ⊗ₜ w) := by
  nth_rewrite 1 [← one_mul z]
  rw [juxtapose_mul_mul, juxtapose_one_tau, mul_assoc, concatUnit_mul_juxtapose_tmul]

/-- Two multiplicative linear maps out of `R(ν)` are equal if they agree on the colour
idempotents and treat multiplication by a dot or a crossing in the same way. -/
lemma eq_of_generators {B : Type*} [NonUnitalRing B] [Module k B]
    (f g : KLRAlgebra P ν →ₗ[k] B) (hf : ∀ a b, f (a * b) = f a * f b)
    (hg : ∀ a b, g (a * b) = g a * g b) (he : ∀ s, f (e P s) = g (e P s))
    (hx : ∀ a, a < size ν → f (x P ν a * 1) = g (x P ν a * 1))
    (ht : ∀ a, a + 1 < size ν → f (tau P ν a * 1) = g (tau P ν a * 1)) (r : KLRAlgebra P ν) :
    f r = g r := by
  have h1 : f 1 = g 1 := by
    rw [← sum_e P, map_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ => he s
  induction r using KLR.induction with
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
  | e s => exact he s
  | x a =>
    rcases lt_or_ge a (size ν) with h | h
    · simpa using hx a h
    · rw [x_out P h, map_zero, map_zero]
  | tau a =>
    rcases lt_or_ge (a + 1) (size ν) with h | h
    · simpa using ht a h
    · rw [tau_out P h, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a b ha hb => rw [hf, hg, ha, hb]

end gens

section assoc

variable (ν₁ ν₂ ν₃ : I →₀ ℕ)

/-- Juxtaposition is associative. -/
theorem juxtapose_assoc (a : KLRAlgebra P ν₁) (b : KLRAlgebra P ν₂) (c : KLRAlgebra P ν₃) :
    juxtapose P (ν₁ + ν₂) ν₃ (juxtapose P ν₁ ν₂ (a ⊗ₜ b) ⊗ₜ c) =
      weightCast P (add_assoc ν₁ ν₂ ν₃).symm
        (juxtapose P ν₁ (ν₂ + ν₃) (a ⊗ₜ juxtapose P ν₂ ν₃ (b ⊗ₜ c))) := by
  let F (a : KLRAlgebra P ν₁) (b : KLRAlgebra P ν₂) (c : KLRAlgebra P ν₃) :=
    juxtapose P (ν₁ + ν₂) ν₃ (juxtapose P ν₁ ν₂ (a ⊗ₜ b) ⊗ₜ c)
  let G (a : KLRAlgebra P ν₁) (b : KLRAlgebra P ν₂) (c : KLRAlgebra P ν₃) :=
    weightCast P (add_assoc ν₁ ν₂ ν₃).symm
      (juxtapose P ν₁ (ν₂ + ν₃) (a ⊗ₜ juxtapose P ν₂ ν₃ (b ⊗ₜ c)))
  have hF (a a' b b' c c') : F (a * a') (b * b') (c * c') = F a b c * F a' b' c' := by
    simp only [F, juxtapose_mul_mul]
  have hG (a a' b b' c c') : G (a * a') (b * b') (c * c') = G a b c * G a' b' c' := by
    simp only [G, juxtapose_mul_mul, map_mul]
  have hee (s : Seq ν₁) (t : Seq ν₂) (u : Seq ν₃) :
      F (e P s) (e P t) (e P u) = G (e P s) (e P t) (e P u) := by
    simp only [F, G, juxtapose_e, weightCast_e]
    exact congrArg (e P) (Seq.ext (List.append_assoc _ _ _))
  have h₁ : F 1 1 1 = G 1 1 1 := by
    simp only [F, G, ← sum_e P (ν := ν₁), ← sum_e P (ν := ν₂), ← sum_e P (ν := ν₃),
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
    repeat refine Finset.sum_congr rfl fun _ _ => ?_
    exact hee _ _ _
  have hfst (a : KLRAlgebra P ν₁) : F a 1 1 = G a 1 1 := by
    refine eq_of_generators P
      { toFun := fun a => F a 1 1, map_add' := ?_, map_smul' := ?_ }
      { toFun := fun a => G a 1 1, map_add' := ?_, map_smul' := ?_ } ?_ ?_ (fun s => ?_)
      (fun m hm => ?_) (fun m hm => ?_) a
    · exact fun a a' => by simp only [F, TensorProduct.add_tmul, map_add]
    · exact fun r a => by simp only [F, ← TensorProduct.smul_tmul', map_smul, RingHom.id_apply]
    · exact fun a a' => by simp only [G, TensorProduct.add_tmul, map_add]
    · exact fun r a => by simp only [G, ← TensorProduct.smul_tmul', map_smul, RingHom.id_apply]
    · exact fun a a' => (by rw [← hF, one_mul, one_mul] : F (a * a') 1 1 = F a 1 1 * F a' 1 1)
    · exact fun a a' => (by rw [← hG, one_mul, one_mul] : G (a * a') 1 1 = G a 1 1 * G a' 1 1)
    · show F (e P s) 1 1 = G (e P s) 1 1
      simp only [F, G, ← sum_e P (ν := ν₂), ← sum_e P (ν := ν₃), TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, map_sum]
      repeat refine Finset.sum_congr rfl fun _ _ => ?_
      exact hee _ _ _
    · show F (x P ν₁ m * 1) 1 1 = G (x P ν₁ m * 1) 1 1
      simp only [F, G, juxtapose_x_mul P hm, map_mul, weightCast_x]
      rw [juxtapose_x_mul P (hm.trans_le (by rw [size_add]; omega))]
      exact congrArg _ h₁
    · show F (tau P ν₁ m * 1) 1 1 = G (tau P ν₁ m * 1) 1 1
      simp only [F, G, juxtapose_tau_mul P hm, map_mul, weightCast_tau]
      rw [juxtapose_tau_mul P (hm.trans_le (by rw [size_add]; omega))]
      exact congrArg _ h₁
  have hsnd (b : KLRAlgebra P ν₂) : F 1 b 1 = G 1 b 1 := by
    refine eq_of_generators P
      { toFun := fun b => F 1 b 1, map_add' := ?_, map_smul' := ?_ }
      { toFun := fun b => G 1 b 1, map_add' := ?_, map_smul' := ?_ } ?_ ?_ (fun t => ?_)
      (fun m hm => ?_) (fun m hm => ?_) b
    · exact fun a a' => by simp only [F, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
    · exact fun r a => by
        simp only [F, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul,
          RingHom.id_apply]
    · exact fun a a' => by simp only [G, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
    · exact fun r a => by
        simp only [G, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul,
          RingHom.id_apply]
    · exact fun b b' => (by rw [← hF, one_mul, one_mul] : F 1 (b * b') 1 = F 1 b 1 * F 1 b' 1)
    · exact fun b b' => (by rw [← hG, one_mul, one_mul] : G 1 (b * b') 1 = G 1 b 1 * G 1 b' 1)
    · show F 1 (e P t) 1 = G 1 (e P t) 1
      simp only [F, G, ← sum_e P (ν := ν₁), ← sum_e P (ν := ν₃), TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, map_sum]
      repeat refine Finset.sum_congr rfl fun _ _ => ?_
      exact hee _ _ _
    · show F 1 (x P ν₂ m * 1) 1 = G 1 (x P ν₂ m * 1) 1
      simp only [F, G, juxtapose_mul_x, juxtapose_x_mul P hm, map_mul, weightCast_x]
      rw [juxtapose_x_mul P (show size ν₁ + m < size (ν₁ + ν₂) by rw [size_add]; omega)]
      exact congrArg _ h₁
    · show F 1 (tau P ν₂ m * 1) 1 = G 1 (tau P ν₂ m * 1) 1
      simp only [F, G, juxtapose_mul_tau, juxtapose_tau_mul P hm, map_mul, weightCast_tau]
      rw [juxtapose_tau_mul P (show size ν₁ + m + 1 < size (ν₁ + ν₂) by rw [size_add]; omega)]
      exact congrArg _ h₁
  have hthd (c : KLRAlgebra P ν₃) : F 1 1 c = G 1 1 c := by
    refine eq_of_generators P
      { toFun := fun c => F 1 1 c, map_add' := ?_, map_smul' := ?_ }
      { toFun := fun c => G 1 1 c, map_add' := ?_, map_smul' := ?_ } ?_ ?_ (fun u => ?_)
      (fun m hm => ?_) (fun m hm => ?_) c
    · exact fun a a' => by simp only [F, TensorProduct.tmul_add, map_add]
    · exact fun r a => by simp only [F, TensorProduct.tmul_smul, map_smul, RingHom.id_apply]
    · exact fun a a' => by simp only [G, TensorProduct.tmul_add, map_add]
    · exact fun r a => by simp only [G, TensorProduct.tmul_smul, map_smul, RingHom.id_apply]
    · exact fun b b' => (by rw [← hF, one_mul, one_mul] : F 1 1 (b * b') = F 1 1 b * F 1 1 b')
    · exact fun b b' => (by rw [← hG, one_mul, one_mul] : G 1 1 (b * b') = G 1 1 b * G 1 1 b')
    · show F 1 1 (e P u) = G 1 1 (e P u)
      simp only [F, G, ← sum_e P (ν := ν₁), ← sum_e P (ν := ν₂), TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, map_sum]
      repeat refine Finset.sum_congr rfl fun _ _ => ?_
      exact hee _ _ _
    · show F 1 1 (x P ν₃ m * 1) = G 1 1 (x P ν₃ m * 1)
      simp only [F, G, juxtapose_mul_x, map_mul, weightCast_x, size_add, add_assoc]
      exact congrArg _ h₁
    · show F 1 1 (tau P ν₃ m * 1) = G 1 1 (tau P ν₃ m * 1)
      simp only [F, G, juxtapose_mul_tau, map_mul, weightCast_tau, size_add, add_assoc]
      exact congrArg _ h₁
  calc F a b c = F (a * 1 * 1) (1 * b * 1) (1 * 1 * c) := by simp only [mul_one, one_mul]
    _ = F a 1 1 * F 1 b 1 * F 1 1 c := by rw [hF, hF]
    _ = G a 1 1 * G 1 b 1 * G 1 1 c := by rw [hfst, hsnd, hthd]
    _ = G (a * 1 * 1) (1 * b * 1) (1 * 1 * c) := by rw [hG, hG]
    _ = G a b c := by simp only [mul_one, one_mul]

end assoc

section unit

variable (ν : I →₀ ℕ)

lemma size_of_zero : size (0 : I →₀ ℕ) = 0 := by simp [size]

variable {ν} in
lemma juxtapose_zero_e (s : Seq ν) :
    weightCast P (zero_add ν) (juxtapose P 0 ν (1 ⊗ₜ e P s)) = e P s := by
  let o : Seq (0 : I →₀ ℕ) := ⟨[], by simp⟩
  rw [← sum_e P (ν := (0 : I →₀ ℕ)), TensorProduct.sum_tmul, map_sum,
    Fintype.sum_eq_single o fun t ht => absurd (Seq.eq_of_weight_zero rfl t o) ht, juxtapose_e,
    weightCast_e]
  rfl

/-- The empty diagram is a left unit of juxtaposition. -/
theorem juxtapose_one_left (r : KLRAlgebra P ν) :
    weightCast P (zero_add ν) (juxtapose P 0 ν (1 ⊗ₜ r)) = r := by
  have hu : weightCast P (zero_add ν) (juxtapose P 0 ν (1 ⊗ₜ 1)) = 1 := by
    simp only [← sum_e P (ν := ν), TensorProduct.tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ => juxtapose_zero_e P s
  refine eq_of_generators P
    ({ toFun := fun r => weightCast P (zero_add ν) (juxtapose P 0 ν (1 ⊗ₜ r))
       map_add' := fun a b => by simp only [TensorProduct.tmul_add, map_add]
       map_smul' := fun c a => by
        simp only [TensorProduct.tmul_smul, map_smul, RingHom.id_apply] } :
      KLRAlgebra P ν →ₗ[k] KLRAlgebra P ν)
    LinearMap.id (fun a b => ?_) (fun _ _ => rfl) (fun s => ?_) (fun m _ => ?_) (fun m _ => ?_) r
  · show weightCast P _ (juxtapose P 0 ν (1 ⊗ₜ (a * b))) =
      weightCast P _ (juxtapose P 0 ν (1 ⊗ₜ a)) * weightCast P _ (juxtapose P 0 ν (1 ⊗ₜ b))
    rw [← map_mul, ← juxtapose_mul_mul, one_mul]
  · exact juxtapose_zero_e P s
  · show weightCast P _ (juxtapose P 0 ν (1 ⊗ₜ (x P ν m * 1))) = x P ν m * 1
    rw [juxtapose_mul_x, size_of_zero, map_mul, weightCast_x, zero_add, hu]
  · show weightCast P _ (juxtapose P 0 ν (1 ⊗ₜ (tau P ν m * 1))) = tau P ν m * 1
    rw [juxtapose_mul_tau, size_of_zero, map_mul, weightCast_tau, zero_add, hu]

variable {ν} in
lemma juxtapose_e_zero (s : Seq ν) :
    weightCast P (add_zero ν) (juxtapose P ν 0 (e P s ⊗ₜ 1)) = e P s := by
  let o : Seq (0 : I →₀ ℕ) := ⟨[], by simp⟩
  rw [← sum_e P (ν := (0 : I →₀ ℕ)), TensorProduct.tmul_sum, map_sum,
    Fintype.sum_eq_single o fun t ht => absurd (Seq.eq_of_weight_zero rfl t o) ht, juxtapose_e,
    weightCast_e]
  exact congrArg (e P) (Seq.ext (List.append_nil _))

/-- The empty diagram is a right unit of juxtaposition. -/
theorem juxtapose_one_right (r : KLRAlgebra P ν) :
    weightCast P (add_zero ν) (juxtapose P ν 0 (r ⊗ₜ 1)) = r := by
  have hu : weightCast P (add_zero ν) (juxtapose P ν 0 (1 ⊗ₜ 1)) = 1 := by
    simp only [← sum_e P (ν := ν), TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun s _ => juxtapose_e_zero P s
  refine eq_of_generators P
    ({ toFun := fun r => weightCast P (add_zero ν) (juxtapose P ν 0 (r ⊗ₜ 1))
       map_add' := fun a b => by simp only [TensorProduct.add_tmul, map_add]
       map_smul' := fun c a => by
        simp only [← TensorProduct.smul_tmul', map_smul, RingHom.id_apply] } :
      KLRAlgebra P ν →ₗ[k] KLRAlgebra P ν)
    LinearMap.id (fun a b => ?_) (fun _ _ => rfl) (fun s => ?_) (fun m hm => ?_) (fun m hm => ?_) r
  · show weightCast P _ (juxtapose P ν 0 ((a * b) ⊗ₜ 1)) =
      weightCast P _ (juxtapose P ν 0 (a ⊗ₜ 1)) * weightCast P _ (juxtapose P ν 0 (b ⊗ₜ 1))
    rw [← map_mul, ← juxtapose_mul_mul, one_mul]
  · exact juxtapose_e_zero P s
  · show weightCast P _ (juxtapose P ν 0 ((x P ν m * 1) ⊗ₜ 1)) = x P ν m * 1
    rw [juxtapose_x_mul P hm, map_mul, weightCast_x, hu]
  · show weightCast P _ (juxtapose P ν 0 ((tau P ν m * 1) ⊗ₜ 1)) = tau P ν m * 1
    rw [juxtapose_tau_mul P hm, map_mul, weightCast_tau, hu]

end unit

section classes

/-- Linear maps out of `K₀(R)` are determined by their values on the classes of modules. -/
lemma K0.linearMap_ext {M : Type*} [AddCommGroup M] [Module (LaurentPolynomial ℤ) M]
    {f g : K0 P →ₗ[LaurentPolynomial ℤ] M}
    (h : ∀ (ν : I →₀ ℕ) (X : Proj P ν), f (K0.of P X) = g (K0.of P X)) : f = g := by
  classical
  exact DirectSum.linearMap_ext _ fun ν => GradedProjective.K0.hom_ext (h ν)

/-- Induction is associative. -/
theorem indProduct_assoc (u v w : K0 P) :
    indProduct P (indProduct P u v) w = indProduct P u (indProduct P v w) := by
  refine DFunLike.congr_fun (K0.linearMap_ext P (g := (indProduct P).flip (indProduct P v w))
    (f := (indProduct P).flip w ∘ₗ (indProduct P).flip v) fun ν X => ?_) u
  refine DFunLike.congr_fun (K0.linearMap_ext P (g := indProduct P (K0.of P X) ∘ₗ
      (indProduct P).flip w) (f := (indProduct P).flip w ∘ₗ indProduct P (K0.of P X))
    fun ν' Y => ?_) v
  refine DFunLike.congr_fun (K0.linearMap_ext P (g := indProduct P (K0.of P X) ∘ₗ
      indProduct P (K0.of P Y)) (f := indProduct P (indProduct P (K0.of P X) (K0.of P Y)))
    fun ν'' Z => ?_) w
  simp only [LinearMap.comp_apply, indProduct_of]
  exact K0.of_eq_of_presentation P (add_assoc ν ν' ν'') _ _ (Equiv.prodAssoc _ _ _)
    (fun i => (add_assoc _ _ _).symm) fun i j => by
      refine Eq.trans ?_ (congrArg _ (juxtapose_assoc P ν ν' ν'' _ _ _)).symm
      exact (weightCast_weightCast P _ _ _).symm

/-- The class of the trivial module is a left unit. -/
theorem one_indProduct (u : K0 P) : indProduct P (K0.of P (unitModule P)) u = u := by
  refine DFunLike.congr_fun (K0.linearMap_ext P (g := LinearMap.id)
    (f := indProduct P (K0.of P (unitModule P))) fun ν X => ?_) u
  rw [indProduct_of, LinearMap.id_apply]
  exact K0.of_eq_of_presentation P (zero_add ν) _ _ (Equiv.punitProd _)
    (fun i => (zero_add _).symm) fun i j => (juxtapose_one_left P ν _).symm

/-- The class of the trivial module is a right unit. -/
theorem indProduct_one (u : K0 P) : indProduct P u (K0.of P (unitModule P)) = u := by
  refine DFunLike.congr_fun (K0.linearMap_ext P (g := LinearMap.id)
    (f := (indProduct P).flip (K0.of P (unitModule P))) fun ν X => ?_) u
  rw [LinearMap.flip_apply, indProduct_of, LinearMap.id_apply]
  exact K0.of_eq_of_presentation P (add_zero ν) _ _ (Equiv.prodPUnit _)
    (fun i => (add_zero _).symm) fun i j => (juxtapose_one_right P ν _).symm

/-- The projective of a concatenated sequence of divided powers is induced from the projectives
of the two parts. -/
theorem of_seqModule_append (v w : List (I × ℕ)) :
    K0.of P (seqModule P (v ++ w)) =
      indProduct P (K0.of P (seqModule P v)) (K0.of P (seqModule P w)) := by
  induction v with
  | nil =>
    refine (one_indProduct P _).symm.trans ?_
    rw [indProduct_of, indProduct_of]
    rfl
  | cons p v ih =>
    have hcons : ∀ u : List (I × ℕ), K0.of P (seqModule P (p :: u)) =
        indProduct P (K0.of P (GradedProjective.ofIdempotent (-(D.d p.1 * p.2.choose 2 : ℤ))
          (dividedPowerIdempotent P p.1 p.2) (dividedPowerIdempotent_mem_degreePiece P p.1 p.2)
          (dividedPowerIdempotent_mul_self P p.1 p.2))) (K0.of P (seqModule P u)) := fun u => by
      rw [indProduct_of]
      exact K0.of_eq_of_presentation P rfl _ _ (Equiv.punitProd _).symm
        (fun _ => (neg_add _ _).symm) fun _ _ => rfl
    rw [List.cons_append, hcons, hcons, ih, indProduct_assoc]

end classes

end Canon.KLR
