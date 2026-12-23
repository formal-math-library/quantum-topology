/-
Operators that descend along a projection, by functions and generators.
-/
import Canon.MatrixFactorization.Equivariant.FibreOperator

/-!
# Operators over the target of a projection

An operator is linear over the forms of the target of a projection exactly if it is linear over its
functions and commutes, up to the sign of its parity, with the odd generators of its copies.

## Main results

* `MatrixFactorization.BorelSpace.Projection.isFibreOperator_iff_commutes`
-/

noncomputable section

namespace MatrixFactorization

open BorelSpace

/-- Every scalar form is a sum of products of functions and generators. -/
theorem Forms.induction_scalarForm {I Z : Type*} [LinearOrder I] [Fintype I] {R : Subalgebra ℂ (Z → ℂ)}
    {P : (Finset I → Z → ℂ) → Prop} (add : ∀ α β, P α → P β → P (α + β))
    (smul : ∀ (c : ℂ) α, P α → P (c • α)) (function : ∀ f ∈ R, P (single ∅ f))
    (generator : ∀ a α, P α → P (ext a α)) {α : Finset I → Z → ℂ} (hα : ∀ T, α T ∈ R) : P α := by
  have h1 : ∀ (T : Finset I), ∀ f ∈ R, P (single T f) := fun T f hf => by
    induction T using Finset.induction_on with
    | empty => exact function f hf
    | insert a T ha ih =>
      have h2 := smul (shuffle {a} T) _ (generator a _ ih)
      rw [ext_single, if_neg ha, ← Finset.insert_eq] at h2
      convert h2 using 1
      funext U z
      by_cases hU : U = insert a T
      · subst hU
        simp only [single_apply_self, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, shuffle, ← mul_pow]
        simp
      · simp [single_apply_ne hU]
  rw [← sum_single α]
  refine Finset.sum_induction _ P add ?_ fun T _ => h1 T _ (hα T)
  convert function 0 R.zero_mem using 1
  funext T
  rw [single, ite_self]
  rfl

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace.Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} {P : Projection S' S}
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W}
  {ρ' : Representation ℂ (EquivGroup G n (ℓ + 1)) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}
  {Q : (Finset (Root n (ℓ + 1)) → S'.Point → W) → Finset (Root n (ℓ + 1)) → S'.Point → W'}

/-- `MatrixFactorization.BorelSpace.Projection.IsFibreOperator` names the equivariant operators of
degree and parity `p` on the cochains of the source that are linear over the functions of the target
and commute, with the sign `(-1) ^ p`, with the generators of the copies of the target. -/
theorem isFibreOperator_iff_commutes : P.IsFibreOperator ρ ρ' σ σ' p Q ↔
    (∀ x ∈ S'.cochains W, Q x ∈ S'.cochains W') ∧
    (∀ x ∈ S'.cochains W, ∀ y ∈ S'.cochains W, Q (x + y) = Q x + Q y) ∧
    (∀ f ∈ S.ring, ∀ x ∈ S'.cochains W, Q (fun T z => f (P.toFun z) • x T z) =
      fun T z => f (P.toFun z) • Q x T z) ∧
    (∀ a, ∀ x ∈ S'.cochains W, Q (Forms.ext (Root.mapCopy P.copies a) x) =
      (-1 : ℂ) ^ p • Forms.ext (Root.mapCopy P.copies a) (Q x)) ∧
    (∀ s, ∀ x ∈ S'.cochains W,
      Q (S'.formRep ρ s x) = (s.2.2.2 : ℂ) ^ p • S'.formRep ρ' s (Q x)) ∧
    ∀ x ∈ S'.cochains W,
      Forms.totalSign σ' (Q x) = (-1 : ℂ) ^ p • Q (Forms.totalSign σ x) := by
  have he := Root.mapCopy_strictMono (n := n) P.copies
  have hc : ∀ α : Finset (Root n ℓ) → S.Point → ℂ, P.toMorphism.comap α = P.comap α :=
    fun α => by rw [← P.toMap_eq_toMorphism]
  have hf : ∀ (f : S.Point → ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
      (x : Finset (Root n (ℓ + 1)) → S'.Point → V),
      Forms.scalarMul (P.comap (Forms.single ∅ f)) x = fun T z => f (P.toFun z) • x T z :=
    fun f V _ _ x => by
      rw [Morphism.comap, Forms.comap_single, Finset.map_empty, Forms.single_empty_scalarMul]
  have hg : ∀ (a : Root n ℓ) (α : Finset (Root n ℓ) → S.Point → ℂ) {V : Type} [AddCommGroup V]
      [Module ℂ V] (x : Finset (Root n (ℓ + 1)) → S'.Point → V),
      Forms.scalarMul (P.comap (Forms.ext a α)) x =
        Forms.ext (Root.mapCopy P.copies a) (Forms.scalarMul (P.comap α) x) :=
    fun a α V _ _ x => by
      rw [Morphism.comap, Forms.comap_ext P.toFun he, Forms.scalarMul, Forms.ext_mul]
  have hs : ∀ (c : ℂ) (α : Finset (Root n ℓ) → S.Point → ℂ), P.comap (c • α) = c • P.comap α :=
    fun c α => by
      simp only [Morphism.comap, Forms.comap, Finset.smul_sum]
      refine Finset.sum_congr rfl fun U _ => funext fun T => ?_
      rw [Pi.smul_apply (i := T)]
      by_cases h : T = U.map (Root.mapCopy P.copies)
      · rw [h, Forms.single_apply_self, Forms.single_apply_self]
        rfl
      · rw [Forms.single_apply_ne h, Forms.single_apply_ne h, smul_zero]
  have hm : ∀ (c : ℂ) (α : Finset (Root n ℓ) → S.Point → ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
      (x : Finset (Root n (ℓ + 1)) → S'.Point → V),
      Forms.scalarMul (P.comap (c • α)) x = c • Forms.scalarMul (P.comap α) x :=
    fun c α V _ _ x => by rw [hs, Forms.scalarMul, Forms.smul_const_mul]
  have ht : ∀ f : S.Point → ℂ, Forms.parityTwist p (Forms.single (∅ : Finset (Root n ℓ)) f) =
      Forms.single ∅ f := fun f => by
    funext T z
    rcases eq_or_ne T ∅ with rfl | hT
    · simp [Forms.parityTwist]
    · simp [Forms.parityTwist, Forms.single_apply_ne hT]
  have ht' : ∀ (a : Root n ℓ) (α : Finset (Root n ℓ) → S.Point → ℂ),
      Forms.parityTwist p (Forms.ext a α) =
        (-1 : ℂ) ^ p • Forms.ext a (Forms.parityTwist p α) := fun a α => by
    funext T z
    simp only [Forms.parityTwist, Pi.smul_apply, Forms.ext_apply]
    split_ifs with h
    · rw [← Finset.card_erase_add_one h, pow_succ]
      simp only [smul_eq_mul]
      ring
    · simp
  constructor
  · intro h
    refine ⟨h.mem, fun x hx y hy => h.add x y hx hy, fun f hfS x hx => ?_, fun a x hx => ?_,
      h.weight, h.parity⟩
    · have h1 := h.linear _ (single_mem_cochains ∅ (regularMaps_complex.2 hfS)) x hx
      rwa [ht, hc, hf, hf] at h1
    · have h1 := h.linear _ (ext_mem_cochains a (const_mem_cochains (S := S) (1 : ℂ))) x hx
      rw [ht', ht, hc, hc, hg, hf, hm, hg, hf] at h1
      simpa only [one_smul] using h1
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, fun x y hx hy => h2 x hx y hy, fun c x hx => h3 _ (S.ring.algebraMap_mem c) x hx,
      h5, h6, fun α hα x hx => ?_⟩
    rw [hc, hc]
    refine (Forms.induction_scalarForm (R := S.ring) (P := fun α => α ∈ S.cochains ℂ ∧
      ∀ x ∈ S'.cochains W, Q (Forms.scalarMul (P.comap α) x) =
        Forms.scalarMul (P.comap (Forms.parityTwist p α)) (Q x))
      (fun α β hα hβ => ⟨add_mem hα.1 hβ.1, fun x hx => ?_⟩)
      (fun c α hα => ⟨Submodule.smul_mem _ c hα.1, fun x hx => ?_⟩)
      (fun f hfS => ⟨single_mem_cochains ∅ (regularMaps_complex.2 hfS), fun x hx => ?_⟩)
      (fun a α hα => ⟨ext_mem_cochains a hα.1, fun x hx => ?_⟩)
      fun T => regularMaps_complex.1 (hα T)).2 x hx
    · have h7 : Forms.parityTwist p (α + β) = Forms.parityTwist p α + Forms.parityTwist p β := by
        funext T z
        simp [Forms.parityTwist, mul_add]
      rw [h7, Morphism.comap, Morphism.comap, Forms.comap_add, Forms.comap_add, Forms.scalarMul,
        Forms.scalarMul, Forms.add_mul, Forms.add_mul]
      exact (h2 _ (scalarMul_mem_cochains (P.comap_mem_cochains hα.1) hx) _
        (scalarMul_mem_cochains (P.comap_mem_cochains hβ.1) hx)).trans
          (congrArg₂ _ (hα.2 x hx) (hβ.2 x hx))
    · have h7 : Forms.parityTwist p (c • α) = c • Forms.parityTwist p α := by
        funext T z
        simp [Forms.parityTwist, mul_left_comm]
      rw [h7, hm, hm, ← hα.2 x hx]
      exact h3 _ (S.ring.algebraMap_mem c) _
        (scalarMul_mem_cochains (P.comap_mem_cochains hα.1) hx)
    · rw [ht, hf, hf]
      exact h3 f hfS x hx
    · rw [ht', hg, h4 a _ (scalarMul_mem_cochains (P.comap_mem_cochains hα.1) hx), hα.2 x hx, hm,
        hg]

end BorelSpace.Projection

end MatrixFactorization

end
