import Canon.Lemmas.Supergeometry.GradedTensor
import Mathlib.LinearAlgebra.Contraction

/-!
# Tensor products of linear maps between super vector spaces

## Main definitions

* `SuperCommAlgebra.homParity`: the grading involution of the linear maps.
* `SuperCommAlgebra.homTensor`: the tensor product of linear maps by the sign rule, between two
  tensor products of super vector spaces.
-/

open Function
open scoped TensorProduct

noncomputable section

namespace SuperCommAlgebra

variable {F G H F' G' H' M : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  [AddCommGroup H] [Module ℝ H] [AddCommGroup F'] [Module ℝ F'] [AddCommGroup G'] [Module ℝ G']
  [AddCommGroup H'] [Module ℝ H'] [AddCommGroup M] [Module ℝ M]

/-- The linear map that corresponds to another one under bijections of the sources and targets. -/
def homMap {a : F →ₗ[ℝ] G} {a' : F' →ₗ[ℝ] G'} (h : Bijective a) (h' : Bijective a') :
    (F →ₗ[ℝ] F') ≃ₗ[ℝ] (G →ₗ[ℝ] G') :=
  (LinearEquiv.ofBijective a h).arrowCongr (.ofBijective a' h')

theorem homMap_apply {a : F →ₗ[ℝ] G} {a' : F' →ₗ[ℝ] G'} (h : Bijective a) (h' : Bijective a')
    (f : F →ₗ[ℝ] F') (v : F) : homMap h h' f (a v) = a' (f v) :=
  congrArg (fun v => a' (f v)) ((LinearEquiv.ofBijective a h).symm_apply_apply v)

theorem homMap_eq {a : F →ₗ[ℝ] G} {a' : F' →ₗ[ℝ] G'} (h : Bijective a) (h' : Bijective a')
    {f : F →ₗ[ℝ] F'} {g : G →ₗ[ℝ] G'} (e : ∀ v, g (a v) = a' (f v)) : homMap h h' f = g := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := h.2 w
  rw [e, homMap_apply]

theorem homMap_comp {F'' G'' : Type*} [AddCommGroup F''] [Module ℝ F''] [AddCommGroup G'']
    [Module ℝ G''] {a b : F →ₗ[ℝ] G} {a' b' : F' →ₗ[ℝ] G'} {a'' b'' : F'' →ₗ[ℝ] G''} (e : a = b)
    (e' : b' = a') (e'' : a'' = b'') (h : Bijective a) (h'' : Bijective a'') (k : Bijective b)
    (k' : Bijective b') (h' : Bijective a') (k'' : Bijective b'') (x : F' →ₗ[ℝ] F'')
    (y : F →ₗ[ℝ] F') : homMap h h'' (x ∘ₗ y) = homMap h' k'' x ∘ₗ homMap k k' y := by
  subst e e' e''
  refine homMap_eq _ _ fun v => ?_
  rw [LinearMap.comp_apply, homMap_apply, homMap_apply, LinearMap.comp_apply]

/-- The grading involution of the linear maps between two super vector spaces with the involutions
`Q` and `Q'`. -/
def homParity (Q : G →ₗ[ℝ] G) (Q' : G' →ₗ[ℝ] G') : Module.End ℝ (G →ₗ[ℝ] G') :=
  LinearMap.lcomp ℝ _ Q ∘ₗ LinearMap.compRight ℝ Q'

variable {P : F →ₗ[ℝ] F} {Q : G →ₗ[ℝ] G} {Q' : G' →ₗ[ℝ] G'} {β : F →ₗ[ℝ] G →ₗ[ℝ] H}
  {β' : F' →ₗ[ℝ] G' →ₗ[ℝ] H'} {p q : ℕ}

theorem homParity_apply (g : G →ₗ[ℝ] G') (w : G) : homParity Q Q' g w = Q' (g (Q w)) :=
  rfl

theorem homParity_homParity (hQ : ∀ w, Q (Q w) = w) (hQ' : ∀ w, Q' (Q' w) = w) (g : G →ₗ[ℝ] G') :
    homParity Q Q' (homParity Q Q' g) = g :=
  LinearMap.ext fun w => by rw [homParity_apply, homParity_apply, hQ, hQ']

/-- The involution changes the sign of a homogeneous map by its degree. -/
theorem homParity_pow {g : G →ₗ[ℝ] G'} (hg : homParity Q Q' g = (-1 : ℤ) ^ p • g) (q : ℕ) :
    (homParity Q Q' ^ q) g = (-1 : ℤ) ^ (p * q) • g := by
  induction q with
  | zero => rw [mul_zero, pow_zero, pow_zero, one_smul, Module.End.one_apply]
  | succ q h => rw [pow_succ', Module.End.mul_apply, h, map_zsmul, hg, smul_smul, ← pow_add,
      Nat.mul_succ]

/-- Linear maps that agree on the products of homogeneous elements are equal. -/
theorem hom_ext_of_tensor (hP : ∀ v, P (P v) = v) (hQ : ∀ w, Q (Q w) = w)
    (hβ : Bijective (TensorProduct.lift β)) {k k' : H →ₗ[ℝ] M}
    (h : ∀ p q v w, P v = (-1 : ℤ) ^ p • v → Q w = (-1 : ℤ) ^ q • w → k (β v w) = k' (β v w)) :
    k = k' := by
  have e : β.compr₂ k = β.compr₂ k' := LinearMap.ext₂ fun v w => by
    obtain ⟨v₀, v₁, h₀, h₁, rfl⟩ := exists_eq_add_of_parity hP v
    obtain ⟨w₀, w₁, h₀', h₁', rfl⟩ := exists_eq_add_of_parity hQ w
    simp only [map_add, LinearMap.add_apply, LinearMap.compr₂_apply, h _ _ _ _ h₀ h₀',
      h _ _ _ _ h₀ h₁', h _ _ _ _ h₁ h₀', h _ _ _ _ h₁ h₁']
  refine LinearMap.ext fun z => ?_
  obtain ⟨t, rfl⟩ := hβ.2 z
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' h h' => simp only [map_add, h, h']
  | tmul v w => exact LinearMap.congr_fun₂ e v w

variable (P Q Q' β') in
/-- The tensor product of linear maps by the sign rule. -/
def homTensor (hβ : Bijective (TensorProduct.lift β)) :
    (F →ₗ[ℝ] F') →ₗ[ℝ] (G →ₗ[ℝ] G') →ₗ[ℝ] H →ₗ[ℝ] H' :=
  ((TensorProduct.mapBilinear (.id ℝ) F G F' G').compl₁₂
      (LinearMap.lcomp ℝ F' ((2⁻¹ : ℝ) • (LinearMap.id + P))) .id +
    (TensorProduct.mapBilinear (.id ℝ) F G F' G').compl₁₂
      (LinearMap.lcomp ℝ F' ((2⁻¹ : ℝ) • (LinearMap.id - P))) (homParity Q Q')).compr₂
    (LinearMap.lcomp ℝ H' (LinearEquiv.ofBijective _ hβ).symm.toLinearMap ∘ₗ
      LinearMap.compRight ℝ (TensorProduct.lift β'))

theorem homTensor_apply (hβ : Bijective (TensorProduct.lift β)) {v : F}
    (hv : P v = (-1 : ℤ) ^ p • v) (hQ : ∀ w, Q (Q w) = w) (hQ' : ∀ w, Q' (Q' w) = w)
    (f : F →ₗ[ℝ] F') (g : G →ₗ[ℝ] G') (w : G) :
    homTensor P Q Q' β' hβ f g (β v w) = β' (f v) ((homParity Q Q' ^ p) g w) := by
  have e : (LinearEquiv.ofBijective _ hβ).symm (β v w) = v ⊗ₜ w :=
    (LinearEquiv.symm_apply_eq _).2 (TensorProduct.lift.tmul v w).symm
  have e' : homTensor P Q Q' β' hβ f g (β v w) = β' (f ((2⁻¹ : ℝ) • (v + P v))) (g w) +
      β' (f ((2⁻¹ : ℝ) • (v - P v))) (homParity Q Q' g w) := by
    simp [homTensor, e]
  rw [e', hv]
  have h2 : (2⁻¹ : ℝ) • (v + v) = v := by
    rw [← two_smul ℝ v, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hs : homParity Q Q' ^ 2 = 1 := LinearMap.ext fun g => by
    rw [sq, Module.End.mul_apply, homParity_homParity hQ hQ', Module.End.one_apply]
  rcases p.even_or_odd with h | h
  · obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 h
    rw [h.neg_one_pow, one_smul, sub_self, smul_zero, map_zero, map_zero, LinearMap.zero_apply,
      add_zero, h2, pow_mul, hs, one_pow, Module.End.one_apply]
  · obtain ⟨k, rfl⟩ := h
    rw [Odd.neg_one_pow ⟨k, rfl⟩, neg_one_smul, add_neg_cancel, smul_zero, map_zero, map_zero,
      LinearMap.zero_apply, zero_add, sub_neg_eq_add, h2, pow_succ, pow_mul, hs, one_pow, one_mul]

theorem bijective_homTensor [Module.Finite ℝ F] [Module.Finite ℝ G] (hP : ∀ v, P (P v) = v)
    (hQ : ∀ w, Q (Q w) = w) (hQ' : ∀ w, Q' (Q' w) = w) (hβ : Bijective (TensorProduct.lift β))
    (hβ' : Bijective (TensorProduct.lift β')) :
    Bijective (TensorProduct.lift (homTensor P Q Q' β' hβ)) := by
  let e₀ : F →ₗ[ℝ] F := (2⁻¹ : ℝ) • (LinearMap.id + P)
  let e₁ : F →ₗ[ℝ] F := (2⁻¹ : ℝ) • (LinearMap.id - P)
  have h₀₀ : e₀ ∘ₗ e₀ = e₀ := LinearMap.ext fun v => by simp [e₀, hP]; module
  have h₁₁ : e₁ ∘ₗ e₁ = e₁ := LinearMap.ext fun v => by simp [e₁, hP]; module
  have h₀₁ : e₀ ∘ₗ e₁ = 0 := LinearMap.ext fun v => by simp [e₀, e₁, hP]; module
  have h₁₀ : e₁ ∘ₗ e₀ = 0 := LinearMap.ext fun v => by simp [e₀, e₁, hP]; module
  have h : e₀ + e₁ = .id := LinearMap.ext fun v => by simp [e₀, e₁]; module
  let s : (F →ₗ[ℝ] F') ⊗[ℝ] (G →ₗ[ℝ] G') →ₗ[ℝ] (F →ₗ[ℝ] F') ⊗[ℝ] (G →ₗ[ℝ] G') :=
    TensorProduct.map (LinearMap.lcomp ℝ F' e₀) .id +
      TensorProduct.map (LinearMap.lcomp ℝ F' e₁) (homParity Q Q')
  have hs : Involutive s := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul f g =>
      simp only [s, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.lcomp_apply',
        LinearMap.id_apply, map_add, LinearMap.comp_assoc, h₀₀, h₁₁, h₀₁, h₁₀, LinearMap.comp_zero,
        TensorProduct.zero_tmul, homParity_homParity hQ hQ', add_zero, zero_add]
      rw [← TensorProduct.add_tmul, ← LinearMap.comp_add, h, LinearMap.comp_id]
  have e : TensorProduct.lift (homTensor P Q Q' β' hβ) =
      ((LinearEquiv.ofBijective _ hβ).arrowCongr (LinearEquiv.ofBijective _ hβ')).toLinearMap ∘ₗ
        (homTensorHomEquiv ℝ F G F' G').toLinearMap ∘ₗ s :=
    TensorProduct.ext' fun f g => by
      rw [homTensorHomEquiv_toLinearMap]
      rfl
  rw [e]
  exact ((LinearEquiv.ofBijective _ hβ).arrowCongr (.ofBijective _ hβ')).bijective.comp
    ((homTensorHomEquiv ℝ F G F' G').bijective.comp hs.bijective)

section Square

variable {F₁ G₁ H₁ F₁' G₁' H₁' : Type*} [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup G₁]
  [Module ℝ G₁] [AddCommGroup H₁] [Module ℝ H₁] [AddCommGroup F₁'] [Module ℝ F₁'] [AddCommGroup G₁']
  [Module ℝ G₁'] [AddCommGroup H₁'] [Module ℝ H₁'] {P₁ : F₁ →ₗ[ℝ] F₁} {Q₁ : G₁ →ₗ[ℝ] G₁}
  {Q₁' : G₁' →ₗ[ℝ] G₁'} {β₁ : F₁ →ₗ[ℝ] G₁ →ₗ[ℝ] H₁} {β₁' : F₁' →ₗ[ℝ] G₁' →ₗ[ℝ] H₁'}
  {a : F →ₗ[ℝ] F₁} {b : G →ₗ[ℝ] G₁} {c : H →ₗ[ℝ] H₁} {a' : F' →ₗ[ℝ] F₁'} {b' : G' →ₗ[ℝ] G₁'}
  {c' : H' →ₗ[ℝ] H₁'}

theorem homParity_pow_comm (hb : ∀ w, b (Q w) = Q₁ (b w)) (hb' : ∀ w, b' (Q' w) = Q₁' (b' w))
    {g : G →ₗ[ℝ] G'} {g₁ : G₁ →ₗ[ℝ] G₁'} (hg : ∀ w, g₁ (b w) = b' (g w)) (p : ℕ) (w : G) :
    (homParity Q₁ Q₁' ^ p) g₁ (b w) = b' ((homParity Q Q' ^ p) g w) := by
  induction p generalizing w with
  | zero => exact hg w
  | succ p h =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, homParity_apply,
      homParity_apply, ← hb, h, hb']

/-- The tensor product of linear maps is natural. -/
theorem homTensor_square (hP : ∀ v, P (P v) = v) (hQ : ∀ w, Q (Q w) = w)
    (hQ' : ∀ w, Q' (Q' w) = w) (hQ₁ : ∀ w, Q₁ (Q₁ w) = w) (hQ₁' : ∀ w, Q₁' (Q₁' w) = w)
    (hβ : Bijective (TensorProduct.lift β)) (hβ₁ : Bijective (TensorProduct.lift β₁))
    (ha : ∀ v, a (P v) = P₁ (a v)) (hb : ∀ w, b (Q w) = Q₁ (b w))
    (hb' : ∀ w, b' (Q' w) = Q₁' (b' w)) (hc : ∀ v w, c (β v w) = β₁ (a v) (b w))
    (hc' : ∀ v w, c' (β' v w) = β₁' (a' v) (b' w)) {f : F →ₗ[ℝ] F'} {f₁ : F₁ →ₗ[ℝ] F₁'}
    {g : G →ₗ[ℝ] G'} {g₁ : G₁ →ₗ[ℝ] G₁'} (hf : ∀ v, f₁ (a v) = a' (f v))
    (hg : ∀ w, g₁ (b w) = b' (g w)) (z : H) :
    homTensor P₁ Q₁ Q₁' β₁' hβ₁ f₁ g₁ (c z) = c' (homTensor P Q Q' β' hβ f g z) := by
  refine LinearMap.congr_fun (hom_ext_of_tensor (k := homTensor P₁ Q₁ Q₁' β₁' hβ₁ f₁ g₁ ∘ₗ c)
    (k' := c' ∘ₗ homTensor P Q Q' β' hβ f g) hP hQ hβ fun p q v w hv hw => ?_) z
  have hv' : P₁ (a v) = (-1 : ℤ) ^ p • a v := by rw [← ha, hv, map_zsmul]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc, homTensor_apply hβ₁ hv' hQ₁ hQ₁',
    homTensor_apply hβ hv hQ hQ', hc', hf, homParity_pow_comm hb hb' hg]

end Square

/-- The involution respects the tensor product of linear maps. -/
theorem homParity_homTensor {R : H →ₗ[ℝ] H} {P' : F' →ₗ[ℝ] F'} {R' : H' →ₗ[ℝ] H'}
    (hP : ∀ v, P (P v) = v) (hQ : ∀ w, Q (Q w) = w) (hR : ∀ z, R (R z) = z)
    (hQ' : ∀ w, Q' (Q' w) = w) (hβ : Bijective (TensorProduct.lift β))
    (hβR : ∀ v w, R (β v w) = β (P v) (Q w)) (hβR' : ∀ v w, R' (β' v w) = β' (P' v) (Q' w))
    (f : F →ₗ[ℝ] F') (g : G →ₗ[ℝ] G') :
    homParity R R' (homTensor P Q Q' β' hβ f g) =
      homTensor P Q Q' β' hβ (homParity P P' f) (homParity Q Q' g) :=
  LinearMap.ext fun z => by
    refine (homTensor_square hP hQ hQ' hQ hQ' hβ hβ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hβR hβR' (fun v => ?_) (fun w => ?_) (R z)).symm.trans (congrArg _ (hR z))
    · rw [homParity_apply, hP]
    · rw [homParity_apply, hQ]

theorem homParity_pow_homTensor {R : H →ₗ[ℝ] H} {P' : F' →ₗ[ℝ] F'} {R' : H' →ₗ[ℝ] H'}
    (hP : ∀ v, P (P v) = v) (hQ : ∀ w, Q (Q w) = w) (hR : ∀ z, R (R z) = z)
    (hQ' : ∀ w, Q' (Q' w) = w) (hβ : Bijective (TensorProduct.lift β))
    (hβR : ∀ v w, R (β v w) = β (P v) (Q w)) (hβR' : ∀ v w, R' (β' v w) = β' (P' v) (Q' w))
    (f : F →ₗ[ℝ] F') (g : G →ₗ[ℝ] G') (p : ℕ) :
    (homParity R R' ^ p) (homTensor P Q Q' β' hβ f g) =
      homTensor P Q Q' β' hβ ((homParity P P' ^ p) f) ((homParity Q Q' ^ p) g) := by
  induction p with
  | zero => rfl
  | succ p h =>
    rw [pow_succ', pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, h, homParity_homTensor hP hQ hR hQ' hβ hβR hβR']

/-- A homogeneous map changes the degree of a homogeneous vector by its degree. -/
theorem parity_apply_of_homParity {P' : F' →ₗ[ℝ] F'} (hP : ∀ v, P (P v) = v) {f : F →ₗ[ℝ] F'}
    (hf : homParity P P' f = (-1 : ℤ) ^ p • f) {v : F} (hv : P v = (-1 : ℤ) ^ q • v) :
    P' (f v) = (-1 : ℤ) ^ (p + q) • f v := by
  have h := LinearMap.congr_fun hf (P v)
  rw [homParity_apply, hP, LinearMap.smul_apply, hv, map_zsmul, smul_smul, ← pow_add] at h
  exact h

/-- Exchanging the factors of a tensor product of homogeneous maps gives the sign of the degrees. -/
theorem homTensor_comm {P' : F' →ₗ[ℝ] F'} {γ : G →ₗ[ℝ] F →ₗ[ℝ] H} {γ' : G' →ₗ[ℝ] F' →ₗ[ℝ] H'}
    (hP : ∀ v, P (P v) = v) (hQ : ∀ w, Q (Q w) = w) (hP' : ∀ v, P' (P' v) = v)
    (hQ' : ∀ w, Q' (Q' w) = w) (hβ : Bijective (TensorProduct.lift β))
    (hγ : Bijective (TensorProduct.lift γ)) (h : ∀ v w p q, P v = (-1 : ℤ) ^ p • v →
      Q w = (-1 : ℤ) ^ q • w → β v w = (-1 : ℤ) ^ (p * q) • γ w v)
    (h' : ∀ v w p q, P' v = (-1 : ℤ) ^ p • v → Q' w = (-1 : ℤ) ^ q • w →
      β' v w = (-1 : ℤ) ^ (p * q) • γ' w v) {f : F →ₗ[ℝ] F'} {g : G →ₗ[ℝ] G'}
    (hf : homParity P P' f = (-1 : ℤ) ^ p • f) (hg : homParity Q Q' g = (-1 : ℤ) ^ q • g) :
    homTensor P Q Q' β' hβ f g = (-1 : ℤ) ^ (p * q) • homTensor Q P P' γ' hγ g f := by
  refine hom_ext_of_tensor hP hQ hβ fun r s v w hv hw => ?_
  rw [homTensor_apply hβ hv hQ hQ', homParity_pow hg, LinearMap.smul_apply, map_zsmul,
    h' _ _ _ _ (parity_apply_of_homParity hP hf hv) (parity_apply_of_homParity hQ hg hw),
    LinearMap.smul_apply, h _ _ _ _ hv hw, map_zsmul, homTensor_apply hγ hw hP hP',
    homParity_pow hf, LinearMap.smul_apply, map_zsmul]
  simp only [smul_smul, ← pow_add]
  refine congrArg (· • _) (neg_one_pow_congr (even_iff_even_of_cast_eq ?_))
  push_cast
  linear_combination (q * r : ZMod 2) * CharTwo.two_eq_zero (R := ZMod 2)

/-- The composite of two tensor products of linear maps. -/
theorem homTensor_comp {F'' G'' H'' : Type*} [AddCommGroup F''] [Module ℝ F''] [AddCommGroup G'']
    [Module ℝ G''] [AddCommGroup H''] [Module ℝ H''] {P' : F' →ₗ[ℝ] F'} {Q'' : G'' →ₗ[ℝ] G''}
    {β'' : F'' →ₗ[ℝ] G'' →ₗ[ℝ] H''} (hP : ∀ v, P (P v) = v) (hQ : ∀ w, Q (Q w) = w)
    (hQ' : ∀ w, Q' (Q' w) = w) (hQ'' : ∀ w, Q'' (Q'' w) = w) (hβ : Bijective (TensorProduct.lift β))
    (hβ' : Bijective (TensorProduct.lift β')) {f : F →ₗ[ℝ] F'} {g' : G' →ₗ[ℝ] G''}
    (hf : homParity P P' f = (-1 : ℤ) ^ p • f) (hg : homParity Q' Q'' g' = (-1 : ℤ) ^ q • g')
    (f' : F' →ₗ[ℝ] F'') (g : G →ₗ[ℝ] G') :
    homTensor P' Q' Q'' β'' hβ' f' g' ∘ₗ homTensor P Q Q' β' hβ f g =
      (-1 : ℤ) ^ (p * q) • homTensor P Q Q'' β'' hβ (f' ∘ₗ f) (g' ∘ₗ g) := by
  have key (r : ℕ) (w : G) : (homParity Q Q'' ^ r) (g' ∘ₗ g) w =
      (-1 : ℤ) ^ (q * r) • g' ((homParity Q Q' ^ r) g w) := by
    induction r generalizing w with
    | zero => simp
    | succ r h =>
      have e (u : G') : Q'' (g' u) = (-1 : ℤ) ^ q • g' (Q' u) := by
        rw [← LinearMap.smul_apply, ← hg, homParity_apply, hQ']
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, homParity_apply,
        homParity_apply, h, map_zsmul, e, smul_smul, ← pow_add, Nat.mul_succ]
  refine hom_ext_of_tensor hP hQ hβ fun r s v w hv hw => ?_
  rw [LinearMap.comp_apply, homTensor_apply hβ hv hQ hQ',
    homTensor_apply hβ' (parity_apply_of_homParity hP hf hv) hQ' hQ'', homParity_pow hg,
    LinearMap.smul_apply, map_zsmul, LinearMap.smul_apply, homTensor_apply hβ hv hQ hQ'', key,
    map_zsmul, smul_smul, ← pow_add, mul_add, mul_comm q p]
  rfl

/-- The tensor product of linear maps is associative. -/
theorem homTensor_assoc {F₁ F₂ F₃ F₁₂ F₂₃ F₁' F₂' F₃' F₁₂' F₂₃' : Type*} [AddCommGroup F₁]
    [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂] [AddCommGroup F₃] [Module ℝ F₃]
    [AddCommGroup F₁₂] [Module ℝ F₁₂] [AddCommGroup F₂₃] [Module ℝ F₂₃] [AddCommGroup F₁']
    [Module ℝ F₁'] [AddCommGroup F₂'] [Module ℝ F₂'] [AddCommGroup F₃'] [Module ℝ F₃']
    [AddCommGroup F₁₂'] [Module ℝ F₁₂'] [AddCommGroup F₂₃'] [Module ℝ F₂₃'] {P₁ : F₁ →ₗ[ℝ] F₁}
    {P₂ : F₂ →ₗ[ℝ] F₂} {P₃ : F₃ →ₗ[ℝ] F₃} {P₁₂ : F₁₂ →ₗ[ℝ] F₁₂} {P₂₃ : F₂₃ →ₗ[ℝ] F₂₃}
    {P₂' : F₂' →ₗ[ℝ] F₂'} {P₃' : F₃' →ₗ[ℝ] F₃'} {P₂₃' : F₂₃' →ₗ[ℝ] F₂₃'}
    {a : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] F₁₂} {b : F₁₂ →ₗ[ℝ] F₃ →ₗ[ℝ] F} {c : F₂ →ₗ[ℝ] F₃ →ₗ[ℝ] F₂₃}
    {d : F₁ →ₗ[ℝ] F₂₃ →ₗ[ℝ] F} {a' : F₁' →ₗ[ℝ] F₂' →ₗ[ℝ] F₁₂'} {b' : F₁₂' →ₗ[ℝ] F₃' →ₗ[ℝ] F'}
    {c' : F₂' →ₗ[ℝ] F₃' →ₗ[ℝ] F₂₃'} {d' : F₁' →ₗ[ℝ] F₂₃' →ₗ[ℝ] F'} (h₁ : ∀ v, P₁ (P₁ v) = v)
    (h₂ : ∀ v, P₂ (P₂ v) = v) (h₃ : ∀ v, P₃ (P₃ v) = v) (h₂₃ : ∀ v, P₂₃ (P₂₃ v) = v)
    (h₂' : ∀ v, P₂' (P₂' v) = v) (h₃' : ∀ v, P₃' (P₃' v) = v) (h₂₃' : ∀ v, P₂₃' (P₂₃' v) = v)
    (ha : Bijective (TensorProduct.lift a)) (hb : Bijective (TensorProduct.lift b))
    (hc : Bijective (TensorProduct.lift c)) (hd : Bijective (TensorProduct.lift d))
    (haP : ∀ v w, P₁₂ (a v w) = a (P₁ v) (P₂ w)) (hcP : ∀ v w, P₂₃ (c v w) = c (P₂ v) (P₃ w))
    (hcP' : ∀ v w, P₂₃' (c' v w) = c' (P₂' v) (P₃' w)) (h : ∀ u v w, b (a u v) w = d u (c v w))
    (h' : ∀ u v w, b' (a' u v) w = d' u (c' v w)) (x : F₁ →ₗ[ℝ] F₁') (y : F₂ →ₗ[ℝ] F₂')
    (z : F₃ →ₗ[ℝ] F₃') :
    homTensor P₁₂ P₃ P₃' b' hb (homTensor P₁ P₂ P₂' a' ha x y) z =
      homTensor P₁ P₂₃ P₂₃' d' hd x (homTensor P₂ P₃ P₃' c' hc y z) := by
  refine hom_ext_of_tensor h₁ h₂₃ hd fun p _ u t hu _ => LinearMap.congr_fun (hom_ext_of_tensor
    (k := homTensor P₁₂ P₃ P₃' b' hb (homTensor P₁ P₂ P₂' a' ha x y) z ∘ₗ d u)
    (k' := homTensor P₁ P₂₃ P₂₃' d' hd x (homTensor P₂ P₃ P₃' c' hc y z) ∘ₗ d u) h₂ h₃ hc
    fun q _ v w hv _ => ?_) t
  have hp : P₁₂ (a u v) = (-1 : ℤ) ^ (p + q) • a u v := by
    rw [haP, hu, hv, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add, add_comm]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, homTensor_apply hd hu h₂₃ h₂₃',
    homParity_pow_homTensor h₂ h₃ h₂₃ h₃' hc hcP hcP', homTensor_apply hc hv h₃ h₃', ← h,
    homTensor_apply hb hp h₃ h₃', homTensor_apply ha hu h₂ h₂', h', add_comm, pow_add,
    Module.End.mul_apply]

theorem sum_coord_smulRight {ι : Type*} [Fintype ι] (c : Module.Basis ι ℝ F) (z : F →ₗ[ℝ] G) :
    ∑ j, (c.coord j).smulRight (z (c j)) = z := by
  classical
  exact c.ext fun i => by simp [Finsupp.single_apply]

/-- The composition of linear maps through a nonzero space is a tensor product over its
endomorphisms. -/
theorem existsUnique_comp [Module.Finite ℝ F] {e : G} (he : e ≠ 0)
    (b : (G →ₗ[ℝ] H) →ₗ[ℝ] (F →ₗ[ℝ] G) →ₗ[ℝ] M)
    (hb : ∀ x (a : G →ₗ[ℝ] G) y, b (x ∘ₗ a) y = b x (a ∘ₗ y)) :
    ∃! L : (F →ₗ[ℝ] H) →ₗ[ℝ] M, ∀ x y, L (x ∘ₗ y) = b x y := by
  obtain ⟨ε, hε⟩ := Module.Projective.exists_dual_eq_one ℝ he
  let c := Module.finBasis ℝ F
  refine ⟨∑ j, b.flip ((c.coord j).smulRight e) ∘ₗ LinearMap.smulRightₗ ε ∘ₗ .applyₗ (c j),
    fun x y => ?_, fun L hL => LinearMap.ext fun z => ?_⟩
  · have h (j) : b (ε.smulRight (x (y (c j)))) ((c.coord j).smulRight e) =
        b x ((c.coord j).smulRight (y (c j))) := by
      have e₁ : ε.smulRight (x (y (c j))) = x ∘ₗ ε.smulRight (y (c j)) :=
        LinearMap.ext fun v => (map_smul x _ _).symm
      have e₂ : ε.smulRight (y (c j)) ∘ₗ (c.coord j).smulRight e =
          (c.coord j).smulRight (y (c j)) := LinearMap.ext fun v => by simp [hε]
      rw [e₁, hb, e₂]
    refine (LinearMap.sum_apply _ _ _).trans ((Finset.sum_congr rfl fun j _ => h j).trans ?_)
    rw [← map_sum, sum_coord_smulRight]
  · have h (j) : L ((c.coord j).smulRight (z (c j))) =
        b (ε.smulRight (z (c j))) ((c.coord j).smulRight e) := by
      rw [← hL]
      exact congrArg L (LinearMap.ext fun v => by simp [hε])
    exact ((LinearMap.sum_apply _ _ z).trans ((Finset.sum_congr rfl fun j _ => (h j).symm).trans
      ((map_sum L _ _).symm.trans (congrArg L (sum_coord_smulRight c z))))).symm

end SuperCommAlgebra

end
