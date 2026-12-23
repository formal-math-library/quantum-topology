/-
Antisymmetrised products of two-forms over a pairing.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Perm

/-!
# Antisymmetrised products of two-forms over a pairing

A pairing of a finite set `H` with one chosen element of each pair, and a bilinear form for each
chosen element, give an alternating form in vectors indexed by `H`.  It vanishes when a combination
of the vectors is killed by all forms, is linear in each form, and splits off the factors of two
pairs when these two see exactly four of the vectors and the others see none of them.

## Main definitions

* `Manifold3.KKT.edgeForm`: the alternating form.
* `Manifold3.KKT.fourValue`: the product of two forms on four vectors, antisymmetrised.

## Main results

* `Manifold3.KKT.edgeForm_eq_zero_of_comb`
* `Manifold3.KKT.edgeForm_sum`
* `Manifold3.KKT.edgeForm_split_two`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Manifold3.KKT

variable {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M] [Module ℝ M]
  {p : H → H} {T : Finset H}

omit [Fintype H] [DecidableEq H] in
/-- Every element belongs to exactly one chosen pair. -/
theorem exists_chosen (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (a : H) :
    ∃ h₀ ∈ T, (a = h₀ ∧ p h₀ ≠ a ∨ a = p h₀ ∧ h₀ ≠ a) ∧ ∀ h ∈ T, h ≠ h₀ → h ≠ a ∧ p h ≠ a := by
  by_cases haT : a ∈ T
  · exact ⟨a, haT, Or.inl ⟨rfl, fun e => (hT a).1 haT (by rwa [e])⟩,
      fun h hh hne => ⟨hne, fun e => (hT h).1 hh (by rwa [e])⟩⟩
  · have hpa : p a ∈ T := (hT _).2 (by rwa [hp a])
    exact ⟨p a, hpa, Or.inr ⟨(hp a).symm, fun e => haT (by rwa [e] at hpa)⟩,
      fun h hh hne => ⟨fun e => haT (by rwa [← e]), fun e => hne (by rw [← e, hp h])⟩⟩

/-- The product over the chosen pairs of the forms on the vectors of the pairs. -/
def edgeProduct (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) : MultilinearMap ℝ (fun _ : H => M) ℝ :=
  MultilinearMap.mk' (fun w => ∏ h ∈ T, β h (w h) (w (p h)))
    (fun w a x x' => by
      obtain ⟨h₀, hh₀, ha, hrest⟩ := exists_chosen hp hT a
      have hsplit : ∀ z, ∏ h ∈ T, β h (Function.update w a z h) (Function.update w a z (p h)) =
          β h₀ (Function.update w a z h₀) (Function.update w a z (p h₀)) *
            ∏ h ∈ T.erase h₀, β h (w h) (w (p h)) := fun z => by
        rw [← Finset.mul_prod_erase _ _ hh₀]
        congr 1
        refine Finset.prod_congr rfl fun h hh => ?_
        obtain ⟨hne, hhT⟩ := Finset.mem_erase.1 hh
        rw [Function.update_of_ne (hrest h hhT hne).1, Function.update_of_ne (hrest h hhT hne).2]
      rw [hsplit, hsplit, hsplit, ← add_mul]
      congr 1
      rcases ha with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;>
        simp [Function.update_of_ne hne])
    (fun w a c x => by
      obtain ⟨h₀, hh₀, ha, hrest⟩ := exists_chosen hp hT a
      have hsplit : ∀ z, ∏ h ∈ T, β h (Function.update w a z h) (Function.update w a z (p h)) =
          β h₀ (Function.update w a z h₀) (Function.update w a z (p h₀)) *
            ∏ h ∈ T.erase h₀, β h (w h) (w (p h)) := fun z => by
        rw [← Finset.mul_prod_erase _ _ hh₀]
        congr 1
        refine Finset.prod_congr rfl fun h hh => ?_
        obtain ⟨hne, hhT⟩ := Finset.mem_erase.1 hh
        rw [Function.update_of_ne (hrest h hhT hne).1, Function.update_of_ne (hrest h hhT hne).2]
      rw [hsplit, hsplit, smul_eq_mul, ← mul_assoc]
      congr 1
      rcases ha with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;>
        simp [Function.update_of_ne hne])

/-- The antisymmetrised product of the forms over the pairs. -/
def edgeForm (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) : M [⋀^H]→ₗ[ℝ] ℝ :=
  MultilinearMap.alternatization (edgeProduct hp hT β)

variable (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

/-- The value of the antisymmetrised product. -/
theorem edgeForm_apply (β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (w : H → M) :
    edgeForm hp hT β w = ∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ h ∈ T, β h (w (σ h)) (w (σ (p h))) := by
  rw [edgeForm, MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [edgeProduct, Units.smul_def]

/-- Only the values of the forms on the vectors matter. -/
theorem edgeForm_congr {M' : Type*} [AddCommGroup M'] [Module ℝ M']
    {β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {β' : H → M' →ₗ[ℝ] M' →ₗ[ℝ] ℝ} {w : H → M} {w' : H → M'}
    (hβ : ∀ h ∈ T, ∀ a b, β h (w a) (w b) = β' h (w' a) (w' b)) :
    edgeForm hp hT β w = edgeForm hp hT β' w' := by
  simp only [edgeForm_apply]
  exact Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
    (Finset.prod_congr rfl fun h hh => hβ h hh _ _)

/-- The product of pulled-back forms is the pull-back of the product. -/
theorem edgeForm_comp {M' : Type*} [AddCommGroup M'] [Module ℝ M'] (g : M' →ₗ[ℝ] M)
    (β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (w : H → M') :
    edgeForm hp hT (fun h => (β h).compl₁₂ g g) w = edgeForm hp hT β (g ∘ w) :=
  edgeForm_congr hp hT fun _ _ _ _ => rfl

/-- The product vanishes if one of the vectors is killed by all forms. -/
theorem edgeForm_update_eq_zero (β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (w : H → M) (a : H) {v : M}
    (hl : ∀ h ∈ T, ∀ x, β h v x = 0) (hr : ∀ h ∈ T, ∀ x, β h x v = 0) :
    edgeForm hp hT β (Function.update w a v) = 0 := by
  rw [edgeForm_apply]
  refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
  by_cases hmem : σ⁻¹ a ∈ T
  · exact Finset.prod_eq_zero hmem (by simpa using hl _ hmem _)
  · have hmem' : p (σ⁻¹ a) ∈ T := (hT _).2 (by rwa [hp])
    refine Finset.prod_eq_zero hmem' ?_
    rw [hp, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Function.update_self]
    exact hr _ hmem' _

/-- The product vanishes if a combination of the vectors is killed by all forms. -/
theorem edgeForm_eq_zero_of_comb (β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (w : H → M) (c : H → ℝ) {a : H}
    (ha : c a ≠ 0) (hl : ∀ h ∈ T, ∀ x, β h (∑ b, c b • w b) x = 0)
    (hr : ∀ h ∈ T, ∀ x, β h x (∑ b, c b • w b) = 0) : edgeForm hp hT β w = 0 := by
  have h0 := edgeForm_update_eq_zero hp hT β w a hl hr
  rw [AlternatingMap.map_update_sum, Finset.sum_eq_single a, AlternatingMap.map_update_smul,
    Function.update_eq_self, smul_eq_mul] at h0
  · exact (mul_eq_zero.1 h0).resolve_left ha
  · intro b _ hb
    rw [AlternatingMap.map_update_smul, (edgeForm hp hT β).map_update_self _ (Ne.symm hb),
      smul_zero]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The product of sums of forms is the sum of the products over the choices of summands. -/
theorem edgeForm_sum {C : Type*} [Fintype C] (β : H → C → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (w : H → M) :
    edgeForm hp hT (fun h => ∑ c, β h c) w =
      ∑ χ ∈ Fintype.piFinset fun _ : T => (Finset.univ : Finset C), ∑ σ : Equiv.Perm H,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h : T, β h.1 (χ h) (w (σ h.1)) (w (σ (p h.1))) := by
  rw [edgeForm_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  rw [← Finset.prod_coe_sort T]
  simp only [LinearMap.coe_sum, Finset.sum_apply]
  exact Finset.prod_univ_sum (fun _ : T => (Finset.univ : Finset C))
    fun (h : T) c => β h.1 c (w (σ h.1)) (w (σ (p h.1)))

/-- The product of two bilinear forms on four vectors, antisymmetrised. -/
def fourValue {P : Type*} [AddCommGroup P] [Module ℝ P] (α β : P →ₗ[ℝ] P →ₗ[ℝ] ℝ)
    (Y : Fin 4 → P) : ℝ :=
  ∑ π : Equiv.Perm (Fin 4), ((Equiv.Perm.sign π : ℤ) : ℝ) *
    (α (Y (π 0)) (Y (π 1)) * β (Y (π 2)) (Y (π 3)))

/-- The antisymmetrised product of two forms does not see their order. -/
theorem fourValue_comm {P : Type*} [AddCommGroup P] [Module ℝ P] (α β : P →ₗ[ℝ] P →ₗ[ℝ] ℝ)
    (Y : Fin 4 → P) : fourValue α β Y = fourValue β α Y := by
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) = 1 := by decide
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3)) _ _
    fun π => ?_
  simp only [Equiv.coe_mulRight, map_mul, hsign, mul_one, Equiv.Perm.mul_apply]
  rw [show (Equiv.swap (0 : Fin 4) 2) ((Equiv.swap (1 : Fin 4) 3) 0) = 2 by decide,
    show (Equiv.swap (0 : Fin 4) 2) ((Equiv.swap (1 : Fin 4) 3) 1) = 3 by decide,
    show (Equiv.swap (0 : Fin 4) 2) ((Equiv.swap (1 : Fin 4) 3) 2) = 0 by decide,
    show (Equiv.swap (0 : Fin 4) 2) ((Equiv.swap (1 : Fin 4) 3) 3) = 1 by decide]
  ring

/-- The part of a product left by the permutations that send four given places to four others. -/
def splitCoefficient (p : H → H) (U : Finset H) (q b : Fin 4 ↪ H)
    (γ : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (e : H → M) : ℝ :=
  ∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm H => ∀ k, σ (q k) = b k,
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ U, γ h (e (σ h)) (e (σ (p h)))

include hp hT in
/-- If two factors see only the vectors at four places and the others none of these, the product
is the antisymmetrised product of the two on the four vectors times a number that depends neither
on the two nor on the four vectors. -/
theorem edgeForm_split_two {U : Finset H} {f g : H} (hfg : f ≠ g) (hfU : f ∉ U) (hgU : g ∉ U)
    (hTU : T = insert f (insert g U)) (q : Fin 4 ↪ H) (hq0 : q 0 = f) (hq1 : q 1 = p f)
    (hq2 : q 2 = g) (hq3 : q 3 = p g) (b : Fin 4 ↪ H) (β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (w e : H → M)
    (hw : ∀ c, c ∉ Set.range b → w c = e c)
    (hout : ∀ h, h = f ∨ h = g → ∀ c, c ∉ Set.range b → ∀ x,
      β h (w c) x = 0 ∧ β h x (w c) = 0) :
    ∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ T, β h (w (σ h)) (w (σ (p h))) =
      fourValue (β f) (β g) (w ∘ b) * splitCoefficient p U q b β e := by
  set G : Equiv.Perm H → ℝ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ h ∈ T, β h (w (σ h)) (w (σ (p h))) with hG
  have hterm : ∀ σ, G σ = ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (β f (w (σ (q 0))) (w (σ (q 1))) * β g (w (σ (q 2))) (w (σ (q 3))) *
        ∏ h ∈ U, β h (w (σ h)) (w (σ (p h)))) := fun σ => by
    simp only [hG, hTU, hq0, hq1, hq2, hq3]
    rw [Finset.prod_insert (by simp [hfg, hfU]), Finset.prod_insert hgU]
    ring
  set S : Finset (Equiv.Perm H) := Finset.univ.filter fun σ => ∀ k, σ (q k) = b k with hS
  have hnz : ∀ σ, G σ ≠ 0 → ∀ k, σ (q k) ∈ Set.range b := by
    intro σ hσ k
    by_contra hk
    refine hσ ?_
    rw [hterm]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
    fin_cases k
    · exact mul_eq_zero_of_left (hout f (Or.inl rfl) _ hk _).1 _
    · exact mul_eq_zero_of_left (hout f (Or.inl rfl) _ hk _).2 _
    · exact mul_eq_zero_of_right _ (hout g (Or.inr rfl) _ hk _).1
    · exact mul_eq_zero_of_right _ (hout g (Or.inr rfl) _ hk _).2
  have hU : ∀ h ∈ U, (∀ k, h ≠ q k) ∧ ∀ k, p h ≠ q k := by
    intro h hh
    have hne1 : h ≠ f := fun e => hfU (e ▸ hh)
    have hne2 : h ≠ g := fun e => hgU (e ▸ hh)
    have hfT : f ∈ T := by simp [hTU]
    have hgT : g ∈ T := by simp [hTU]
    have hhT : h ∈ T := by simp [hTU, hh]
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k
    · simpa [hq0] using hne1
    · simpa [hq1] using fun e : h = p f => (hT f).1 hfT (e ▸ hhT)
    · simpa [hq2] using hne2
    · simpa [hq3] using fun e : h = p g => (hT g).1 hgT (e ▸ hhT)
    · simpa [hq0] using fun e : p h = f => (hT h).1 hhT (e ▸ hfT)
    · simpa [hq1] using hp.injective.ne hne1
    · simpa [hq2] using fun e : p h = g => (hT h).1 hhT (e ▸ hgT)
    · simpa [hq3] using hp.injective.ne hne2
  -- a nonzero term is a renaming of the four places after one that sends `q` to `b`
  have hmove : ∀ (π : Equiv.Perm (Fin 4)) (σ : Equiv.Perm H), σ ∈ S →
      G (π.viaFintypeEmbedding b * σ) = ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (β f (w (b (π 0))) (w (b (π 1))) * β g (w (b (π 2))) (w (b (π 3)))) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ U, β h (e (σ h)) (e (σ (p h)))) := by
    intro π σ hσ
    replace hσ : ∀ k, σ (q k) = b k := (Finset.mem_filter.1 hσ).2
    have hoff : ∀ x, (∀ k, x ≠ q k) → σ x ∉ Set.range b := fun x hx ⟨k, hk⟩ =>
      hx k (σ.injective (by rw [hσ k, hk]))
    rw [hterm]
    simp only [Equiv.Perm.mul_apply, hσ, Equiv.Perm.viaFintypeEmbedding_apply_image]
    have e1 : ∏ h ∈ U, β h (w (π.viaFintypeEmbedding b (σ h))) (w (π.viaFintypeEmbedding b (σ (p h)))) =
        ∏ h ∈ U, β h (e (σ h)) (e (σ (p h))) := Finset.prod_congr rfl fun h hh => by
      rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (hoff _ (hU h hh).1),
        Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (hoff _ (hU h hh).2),
        hw _ (hoff _ (hU h hh).1), hw _ (hoff _ (hU h hh).2)]
    rw [e1, map_mul]
    have hs : Equiv.Perm.sign (π.viaFintypeEmbedding b) = Equiv.Perm.sign π :=
      Equiv.Perm.viaFintypeEmbedding_sign π b
    rw [hs]
    push_cast
    ring
  unfold fourValue splitCoefficient
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.1.viaFintypeEmbedding b * x.2)
    (fun x _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨π, σ⟩ hm _ ⟨π', σ'⟩ hm' _ he
    have hσ := (Finset.mem_filter.1 (Finset.mem_product.1 hm).2).2
    have hσ' := (Finset.mem_filter.1 (Finset.mem_product.1 hm').2).2
    have hπ : π = π' := by
      refine Equiv.ext fun k => b.injective ?_
      have := congrArg (fun τ : Equiv.Perm H => τ (q k)) he
      simp only [Equiv.Perm.mul_apply] at this hσ hσ' ⊢
      rwa [hσ k, hσ' k, Equiv.Perm.viaFintypeEmbedding_apply_image,
        Equiv.Perm.viaFintypeEmbedding_apply_image] at this
    subst hπ
    exact congrArg (Prod.mk π) (mul_left_cancel he)
  · intro σ _ hσ
    choose j hj using hnz σ hσ
    have hj' : Function.Injective j := fun k l e =>
      q.injective (σ.injective (by rw [← hj k, ← hj l, e]))
    set π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective j (Finite.injective_iff_bijective.1 hj') with hπ
    have hmem : (π.viaFintypeEmbedding b)⁻¹ * σ ∈ S := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k => ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
        Equiv.Perm.viaFintypeEmbedding_apply_image, hπ, Equiv.ofBijective_apply, hj]
    have hval := hmove π _ hmem
    rw [mul_inv_cancel_left] at hval
    refine ⟨(π, (π.viaFintypeEmbedding b)⁻¹ * σ),
      Finset.mem_product.2 ⟨Finset.mem_univ _, hmem⟩, ?_, by simp⟩
    exact fun e0 => hσ ((show G σ = _ from hval).trans e0)
  · rintro ⟨π, σ⟩ hm _
    exact (hmove π σ (Finset.mem_product.1 hm).2).symm

end Manifold3.KKT

end
