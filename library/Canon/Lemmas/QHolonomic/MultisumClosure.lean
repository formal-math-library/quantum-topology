/-
Closure properties of multisums of `q`-proper functions.
-/
import Canon.Lemmas.QHolonomic.ProperSum

/-!
# Closure properties of multisums of `q`-proper functions

The class `QHolonomic.IsQMultisum` is closed under affine substitutions of the variables, products,
constant multiples and finite sums.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `QHolonomic.IsQMultisum.comp_affine`, `QHolonomic.IsQMultisum.comp_aff`;
* `QHolonomic.IsQMultisum.mul`, `QHolonomic.IsQMultisum.add`, `QHolonomic.isQMultisum_sum`.
-/

noncomputable section

open Finset

namespace QHolonomic

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι']
  [DecidableEq ι'] {v : Kˣ}

/-- A `q`-proper function composed with a family of affine forms is `q`-proper. -/
theorem IsQProper.comp_aff {F : (ι → ℤ) → K} (hF : IsQProper v F) {g : ι → (ι' → ℤ) → ℤ}
    (hg : ∀ i, IsAff (g i)) : IsQProper v (fun y => F fun i => g i y) := by
  choose ℓ t h using hg
  have h1 := hF.comp_affine (AddMonoidHom.pi ℓ) t
  have h2 : (fun y : ι' → ℤ => F fun i => g i y) = fun y => F (AddMonoidHom.pi ℓ y + t) := by
    funext y
    congr 1
    funext i
    simp [h]
  rwa [h2]

omit [Fintype ι] [DecidableEq ι] in
/-- An affine form composed with a family of affine forms is an affine form. -/
theorem IsAff.comp_aff {f : (ι → ℤ) → ℤ} (hf : IsAff f) {α : Type*} {g : ι → (α → ℤ) → ℤ}
    (hg : ∀ i, IsAff (g i)) : IsAff (fun y => f fun i => g i y) := by
  choose ℓ t h using hg
  obtain ⟨L, c, hL⟩ := hf
  refine ⟨L.comp (AddMonoidHom.pi ℓ), L t + c, fun y => ?_⟩
  have h2 : (fun i => g i y) = AddMonoidHom.pi ℓ y + t := by
    funext i
    simp [h]
  simp only [hL, h2, map_add, AddMonoidHom.comp_apply]
  ring

/-- A multisum composed with a family of affine forms is a multisum. -/
theorem IsQMultisum.comp_aff {F : (ι → ℤ) → K} (hF : IsQMultisum v F)
    {g : ι → (ι' → ℤ) → ℤ} (hg : ∀ i, IsAff (g i)) :
    IsQMultisum v (fun y => F fun i => g i y) := by
  obtain ⟨κ, _, _, Ψ, hΨ, hfin, hFΨ⟩ := hF
  let G : ι ⊕ κ → (ι' ⊕ κ → ℤ) → ℤ :=
    Sum.elim (fun i z => g i (z ∘ Sum.inl)) fun k z => z (Sum.inr k)
  have hG : ∀ i, IsAff (G i) := by
    rintro (i | k)
    · exact (hg i).comp_aff fun j => isAff_coord (Sum.inl j)
    · exact isAff_coord _
  have hval : ∀ (y : ι' → ℤ) (k : κ → ℤ), (fun i => G i (Sum.elim y k)) =
      (Sum.elim (fun i => g i y) k : ι ⊕ κ → ℤ) := by
    intro y k
    funext i
    rcases i with i | i <;> rfl
  refine ⟨κ, inferInstance, inferInstance, fun z => Ψ fun i => G i z, hΨ.comp_aff hG,
    fun y => ?_, fun y => ?_⟩
  · simp only [hval]
    exact hfin _
  · simp only [hval]
    exact hFΨ _

/-- A multisum composed with an affine map of lattices is a multisum. -/
theorem IsQMultisum.comp_affine {F : (ι → ℤ) → K} (hF : IsQMultisum v F)
    (A : (ι' → ℤ) →+ (ι → ℤ)) (t : ι → ℤ) : IsQMultisum v (fun y => F (A y + t)) :=
  hF.comp_aff (g := fun i y => (A y + t) i)
    fun i => ⟨(Pi.evalAddMonoidHom (fun _ : ι => ℤ) i).comp A, t i, fun _ => rfl⟩

/-- The product of two multisums is a multisum. -/
theorem IsQMultisum.mul {F G : (ι → ℤ) → K} (hF : IsQMultisum v F) (hG : IsQMultisum v G) :
    IsQMultisum v (fun x => F x * G x) := by
  obtain ⟨κ₁, _, _, Ψ₁, hΨ₁, hfin₁, hF⟩ := hF
  obtain ⟨κ₂, _, _, Ψ₂, hΨ₂, hfin₂, hG⟩ := hG
  let Ψ : (ι ⊕ (κ₁ ⊕ κ₂) → ℤ) → K := fun z =>
    Ψ₁ (z ∘ Sum.map id Sum.inl) * Ψ₂ (z ∘ Sum.map id Sum.inr)
  have hval : ∀ (x : ι → ℤ) (k₁ : κ₁ → ℤ) (k₂ : κ₂ → ℤ),
      Ψ (Sum.elim x (Sum.elim k₁ k₂)) = Ψ₁ (Sum.elim x k₁) * Ψ₂ (Sum.elim x k₂) := by
    intro x k₁ k₂
    simp only [Ψ, Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hfin : ∀ x : ι → ℤ,
      (Function.support fun k : κ₁ ⊕ κ₂ → ℤ => Ψ (Sum.elim x k)).Finite := by
    intro x
    refine finite_support_sumElim _ _ (hfin₁ x) (fun a k ha => ?_) (fun a => ?_)
    · rw [Function.mem_support, not_not] at ha
      rw [hval, ha, zero_mul]
    · refine (hfin₂ x).subset fun k hk => ?_
      rw [Function.mem_support, hval] at hk
      exact right_ne_zero_of_mul hk
  refine ⟨κ₁ ⊕ κ₂, inferInstance, inferInstance, Ψ,
    (hΨ₁.comp_reindex _).mul (hΨ₂.comp_reindex _), hfin, fun x => ?_⟩
  rw [finsum_sumElim _ (hfin x)]
  change F x * G x = _
  rw [hF, hG]
  simp only [hval]
  rw [finsum_mul' _ _ (hfin₁ x)]
  exact finsum_congr fun a => mul_finsum' _ _ (hfin₂ x)

/-- The sum of two multisums is a multisum. -/
theorem IsQMultisum.add (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {F G : (ι → ℤ) → K}
    (hF : IsQMultisum v F) (hG : IsQMultisum v G) : IsQMultisum v (fun x => F x + G x) := by
  classical
  obtain ⟨κ₁, _, _, Ψ₁, hΨ₁, hfin₁, hF⟩ := hF
  obtain ⟨κ₂, _, _, Ψ₂, hΨ₂, hfin₂, hG⟩ := hG
  let δ₁ : (ι ⊕ (κ₁ ⊕ κ₂) → ℤ) → K := ∏ k : κ₁, fun z => kron K (z (Sum.inr (Sum.inl k)))
  let δ₂ : (ι ⊕ (κ₁ ⊕ κ₂) → ℤ) → K := ∏ k : κ₂, fun z => kron K (z (Sum.inr (Sum.inr k)))
  have hδ₁ : IsQProper v δ₁ :=
    isQProper_prod _ _ fun k _ => (isQProperOne_kron v hv).comp_aff (isAff_coord _)
  have hδ₂ : IsQProper v δ₂ :=
    isQProper_prod _ _ fun k _ => (isQProperOne_kron v hv).comp_aff (isAff_coord _)
  let Φ : (ι ⊕ (κ₁ ⊕ κ₂) → ℤ) → K :=
    (fun z => Ψ₁ (z ∘ Sum.map id Sum.inl)) * δ₂ + (fun z => Ψ₂ (z ∘ Sum.map id Sum.inr)) * δ₁
  have hkron : ∀ {κ : Type} [Fintype κ] (k : κ → ℤ),
      (∏ i, kron K (k i)) = if k = 0 then 1 else 0 := by
    intro κ _ k
    split_ifs with h
    · simp [h, kron]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact prod_eq_zero (mem_univ i) (by simpa [kron] using hi)
  have hval : ∀ (x : ι → ℤ) (k₁ : κ₁ → ℤ) (k₂ : κ₂ → ℤ),
      Φ (Sum.elim x (Sum.elim k₁ k₂)) = (if k₂ = 0 then Ψ₁ (Sum.elim x k₁) else 0) +
        if k₁ = 0 then Ψ₂ (Sum.elim x k₂) else 0 := by
    intro x k₁ k₂
    simp only [Φ, δ₁, δ₂, Pi.add_apply, Pi.mul_apply, Finset.prod_apply, Sum.elim_inr,
      Sum.elim_inl, hkron, Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inl,
      Sum.elim_comp_inr, mul_ite, mul_one, mul_zero]
  have hfin : ∀ x : ι → ℤ,
      (Function.support fun k : κ₁ ⊕ κ₂ → ℤ => Φ (Sum.elim x k)).Finite := by
    intro x
    refine finite_support_sumElim _ ((Function.support fun k => Ψ₁ (Sum.elim x k)) ∪ {0})
      ((hfin₁ x).union (Set.finite_singleton _)) (fun a k ha => ?_) (fun a => ?_)
    · rw [Set.mem_union, not_or, Function.mem_support, not_not, Set.mem_singleton_iff] at ha
      simp [hval, ha.1, ha.2]
    · refine ((hfin₂ x).union (Set.finite_singleton 0)).subset fun k hk => ?_
      rw [Function.mem_support, hval] at hk
      by_contra hcon
      rw [Set.mem_union, not_or, Function.mem_support, not_not, Set.mem_singleton_iff] at hcon
      simp [hcon.1, hcon.2] at hk
  refine ⟨κ₁ ⊕ κ₂, inferInstance, inferInstance, Φ,
    ((hΨ₁.comp_reindex _).mul hδ₂).add ((hΨ₂.comp_reindex _).mul hδ₁), hfin, fun x => ?_⟩
  rw [finsum_sumElim _ (hfin x)]
  change F x + G x = _
  rw [hF, hG]
  simp only [hval]
  have h1 : ∀ a : κ₁ → ℤ, ∑ᶠ k : κ₂ → ℤ,
      ((if k = 0 then Ψ₁ (Sum.elim x a) else 0) + if a = 0 then Ψ₂ (Sum.elim x k) else 0) =
      Ψ₁ (Sum.elim x a) + if a = 0 then ∑ᶠ k, Ψ₂ (Sum.elim x k) else 0 := by
    intro a
    have hf1 : (Function.support fun k : κ₂ → ℤ =>
        if k = 0 then Ψ₁ (Sum.elim x a) else 0).Finite :=
      (Set.finite_singleton (0 : κ₂ → ℤ)).subset fun k hk => by
        by_contra hk0
        simp only [Set.mem_singleton_iff] at hk0
        simp [hk0] at hk
    have hf2 : (Function.support fun k : κ₂ → ℤ =>
        if a = 0 then Ψ₂ (Sum.elim x k) else 0).Finite :=
      (hfin₂ x).subset fun k hk => by
        simp only [Function.mem_support] at hk ⊢
        intro h0
        simp [h0] at hk
    rw [finsum_add_distrib hf1 hf2, finsum_eq_single _ (0 : κ₂ → ℤ) fun k hk => if_neg hk,
      if_pos rfl]
    split_ifs
    · rfl
    · rw [finsum_zero]
  simp only [h1]
  rw [finsum_add_distrib (hfin₁ x) ((Set.finite_singleton (0 : κ₁ → ℤ)).subset fun a ha => by
      by_contra ha0
      simp only [Set.mem_singleton_iff] at ha0
      simp [ha0] at ha),
    finsum_eq_single (fun a : κ₁ → ℤ => if a = 0 then ∑ᶠ k, Ψ₂ (Sum.elim x k) else 0) 0
      fun a ha => if_neg ha]
  simp

/-- A constant multiple of a multisum is a multisum. -/
theorem IsQMultisum.const_mul {F : (ι → ℤ) → K} (r : K) (hF : IsQMultisum v F) :
    IsQMultisum v (fun x => r * F x) :=
  (isQProper_const v r).isQMultisum.mul hF

/-- A finite sum of multisums is a multisum. -/
theorem isQMultisum_sum (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {α : Type*} (s : Finset α)
    (F : α → (ι → ℤ) → K) (h : ∀ i ∈ s, IsQMultisum v (F i)) :
    IsQMultisum v (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (isQProper_zero v).isQMultisum
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add hv (ih fun j hj => h j (mem_insert_of_mem hj))

end QHolonomic

end
