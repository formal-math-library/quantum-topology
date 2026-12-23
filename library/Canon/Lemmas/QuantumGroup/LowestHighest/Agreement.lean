/-
The canonical basis of the idempotented quantum group is the one constructed by Lusztig.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Expansion
import Canon.Lemmas.QuantumGroup.LowestHighest.Faithful

/-!
# The canonical basis of `U̇` and the tensor products of lowest and highest weight modules

Lusztig constructs the element `b ♦ b''` of `U̇ 1_ζ`, for two members `b` and `b''` of the canonical
basis of `f`, as the element of the integral form that sends the vector `ξ ⊗ η` to the member of the
canonical basis attached to `b` and `b''`, in every tensor product of a lowest weight module of
lowest weight `-n` and a highest weight module of highest weight `n'` with `n' - n = ζ`.

## Main results

* `QuantumGroup.LowestHighest.mem_canonicalBasis_iff`: the set `AUdot.canonicalBasis` consists of
  these elements.
-/

open scoped TensorProduct Pointwise

namespace QuantumGroup

namespace LowestHighest

open _root_.Crystal (regularAtZero evalZero IsOrthonormalAtZero)
open LusztigAlgebraB Udot Udot.TensorRep

variable {I : Type*} (C : CartanDatum I)

/-- The tensors `q (b ξ ⊗ b' η)` are congruent to `0` modulo `q`. -/
theorem remainder_le (n n' : I → ℕ) {z : Space C n n'} (hz : z ∈ remainder C n n') :
    z ∈ (RatFunc.X : RatFunc ℚ) • lattice C n n' := by
  unfold remainder at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b, hb, b', hb', rfl⟩ := hz
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.subset_span ⟨b, hb, b', hb', rfl⟩)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : RatFunc ℚ) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ (⟨_, mem_regularAtZero_of_mem_adjoin_X c.2⟩ : regularAtZero) hx

variable {X : Type*} [AddCommGroup X] (α : I → X) (h : I → X →+ ℤ) (lam : X)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- An element of the integral form that sends every vector `ξ ⊗ η` to a vector fixed by the bar map
is fixed by the bar involution. -/
theorem barFrom_eq_of_forall {mu : X} {u : AUdot.Hom C α h lam mu}
    (hu : ∀ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) →
      bar C n n' (onVac C n n' h α hα lam u.1.1) = onVac C n n' h α hα lam u.1.1) :
    barFrom C α h lam u.1.1 = u.1.1 := by
  have h1 : toTensor C α h hα lam (barFrom C α h lam u.1.1 - u.1.1) = 0 := by
    refine eq_zero_of_forall_toSpace_eq_zero C h lam fun n n' hn => ?_
    have h2 := hu n n' hn
    rw [bar_onVac C n n' α h hα hn, ← sub_eq_zero, ← map_sub] at h2
    exact h2
  obtain ⟨c, -, h3⟩ := exists_fromTensor_eq C α h lam u
  rw [← h3, barFrom_fromTensor_linearCombination, ← map_sub, ← map_sub] at h1
  have h4 := eq_zero_of_toTensor_fromTensor_eq_zero C α h lam hα h1
  rw [← h3, barFrom_fromTensor_linearCombination, ← sub_eq_zero, ← map_sub, ← map_sub, h4, map_zero]

/-- A pair is not below a pair that is equal to or below it. -/
theorem not_isBelow_of_isBelow_or_eq {r p : BasisPair C} (hr : r = p ∨ IsBelow C r p) :
    ¬ IsBelow C p r := fun hp => by
  rcases hr with rfl | hr
  exacts [hp.degree_lt.ne rfl, hp.degree_lt.not_gt hr.degree_lt]

/-- If a bar-invariant element `u` of the integral form sends `1 ⊗ 1` to a vector congruent to
`b ⊗ b'` modulo `q`, it is `b⁺ b'⁻ 1_lam` plus a combination of the products of lower pairs. -/
theorem exists_coeff_of_toTensor_sub_mem {mu : X} {u : AUdot.Hom C α h lam mu} {p : BasisPair C}
    (hu : barFrom C α h lam u.1.1 = u.1.1)
    (ht : toTensor C α h hα lam u.1.1 - pairTensor C p ∈ (RatFunc.X : RatFunc ℚ) • limitLattice C) :
    ∃ c : BasisPair C →₀ RatFunc ℚ,
      fromTensor C α h lam (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c) = u.1.1 ∧
        c p = 1 ∧ ∀ r ∈ c.support, r = p ∨ IsBelow C r p := by
  classical
  obtain ⟨c, hc, h1⟩ := exists_fromTensor_eq C α h lam u
  rw [← h1] at hu ht
  have h2 : Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) (Finsupp.single p 1) =
      pairTensor C p := by
    rw [Finsupp.linearCombination_single, one_smul]
  rw [← h2] at ht
  have h3 : ∀ r, (Finsupp.single p (1 : RatFunc ℚ)) r = if p = r then 1 else 0 := fun r =>
    Finsupp.single_apply
  have key : ∀ r, (∀ s ∈ c.support, ¬ IsBelow C r s) → c r = if p = r then 1 else 0 := by
    intro r hr
    rw [← h3]
    refine coeff_eq_of_forall_not_isBelow C α h lam hα hc (ratFuncBar_coeff_eq C α h lam hα hu)
      (fun r => ?_) (fun r => ?_) ht hr
    · rw [h3]
      split_ifs
      exacts [one_mem _, zero_mem _]
    · rw [h3]
      split_ifs
      exacts [map_one _, map_zero _]
  have h4 : ∀ r ∈ c.support, r = p ∨ IsBelow C r p := fun r hr => by
    obtain ⟨s, hs, h5, h6⟩ := exists_maximal C hr
    have h7 := key s h6
    split_ifs at h7 with h8
    · rwa [h8]
    · exact absurd h7 (Finsupp.mem_support_iff.1 hs)
  refine ⟨c, h1, ?_, h4⟩
  rw [key p fun s hs => not_isBelow_of_isBelow_or_eq C (h4 s hs), if_pos rfl]

/-- An element of weight `ν` of `f` is the class of a combination of words of length the height of
`ν`. -/
theorem exists_mk_eq_of_mem_weightSpace {ν : I →₀ ℕ} {b : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.weightSpace C ν) :
    ∃ x ∈ Submodule.span (RatFunc ℚ)
        {a | ∃ w : List I, w.length = ν.degree ∧ a = LusztigFree.word w},
      mk C x = b := by
  refine weightSpace_induction C (P := fun b => ∃ x ∈ Submodule.span (RatFunc ℚ)
    {a | ∃ w : List I, w.length = ν.degree ∧ a = LusztigFree.word w}, mk C x = b)
    (fun w hw => ⟨_, Submodule.subset_span ⟨w, ?_, rfl⟩, rfl⟩) ⟨0, zero_mem _, map_zero _⟩ ?_ ?_ hb
  · rw [← hw, LusztigFree.degree_weight]
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, add_mem hx hy, map_add _ _ _⟩
  · rintro a _ ⟨x, hx, rfl⟩
    exact ⟨a • x, Submodule.smul_mem _ a hx, map_smul _ _ _⟩

/-- A submodule of `U̇ 1_lam` that contains the products `x⁺ y⁻ 1_lam` of words of weights `ν` and
`ν'` contains these products for all elements of these weights. -/
theorem fromTensor_tmul_mem {ν ν' : I →₀ ℕ}
    {S : Submodule (RatFunc ℚ) (UdotOver.From C α h (RatFunc ℚ) indeterminate lam)}
    (hS : ∀ w w' : List I, LusztigFree.weight w = ν → LusztigFree.weight w' = ν' →
      plusMinus C α h lam (LusztigFree.word w) (LusztigFree.word w') ∈ S)
    {a b : LusztigAlgebraB C} (ha : a ∈ LusztigAlgebraB.weightSpace C ν)
    (hb : b ∈ LusztigAlgebraB.weightSpace C ν') :
    fromTensor C α h lam (a ⊗ₜ[RatFunc ℚ] b) ∈ S := by
  refine weightSpace_induction C (P := fun a => fromTensor C α h lam (a ⊗ₜ[RatFunc ℚ] b) ∈ S)
    (fun w hw => ?_) ?_ ?_ ?_ ha
  · refine weightSpace_induction C (P := fun b => fromTensor C α h lam
      (mk C (LusztigFree.word w) ⊗ₜ[RatFunc ℚ] b) ∈ S) (fun w' hw' => ?_) ?_ ?_ ?_ hb
    · exact (fromTensor_mk_tmul_mk C α h lam _ _).symm ▸ hS w w' hw hw'
    · rw [TensorProduct.tmul_zero, map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [TensorProduct.tmul_add, map_add]
      exact add_mem hx hy
    · intro c x hx
      rw [TensorProduct.tmul_smul, map_smul]
      exact Submodule.smul_mem _ c hx
  · rw [TensorProduct.zero_tmul, map_zero]
    exact zero_mem _
  · intro x y hx hy
    rw [TensorProduct.add_tmul, map_add]
    exact add_mem hx hy
  · intro c x hx
    rw [← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ c hx

/-- **The members of the canonical basis of `U̇`**: a bar-invariant element of the integral form
that sends `1 ⊗ 1` to a vector congruent to `b ⊗ b'` modulo `q` lies in the canonical basis. -/
theorem mem_canonicalBasis_of_toTensor_sub_mem {mu : X} {u : AUdot.Hom C α h lam mu}
    {p : BasisPair C} (hu : barFrom C α h lam u.1.1 = u.1.1)
    (ht : toTensor C α h hα lam u.1.1 - pairTensor C p ∈ (RatFunc.X : RatFunc ℚ) • limitLattice C) :
    u ∈ AUdot.canonicalBasis C α h lam mu := by
  classical
  have h1 : IsOnePlusExpansion (Udot.form C α h lam mu u.1 u.1) := by
    have h2 := (orthonormalAtZero_tensorForm C).form_self_of_sub_mem ht
    refine isOnePlusExpansion_of_mem_integerExpansion
      (form_mem_integerExpansion C α h lam hα u u) ?_ ?_
    · rw [Udot.form_eq_lusztigForm hα]
      exact h2.1
    · rw [Udot.form_eq_lusztigForm hα]
      exact h2.2
  obtain ⟨x, hx, hbx⟩ := exists_mk_eq_of_mem_weightSpace C (mem_weightSpace_degreeOf C p.1)
  obtain ⟨y, hy, hby⟩ := exists_mk_eq_of_mem_weightSpace C (mem_weightSpace_degreeOf C p.2)
  refine ⟨hα, Subtype.ext hu, h1, _, _, x, y, hx, hy, hbx ▸ p.1.2, hby ▸ p.2.2, ?_⟩
  obtain ⟨c, hc, hcp, hlow⟩ := exists_coeff_of_toTensor_sub_mem C α h lam hα hu ht
  have h2 : plusMinus C α h lam x y = fromTensor C α h lam (pairTensor C p) := by
    rw [← fromTensor_mk_tmul_mk, hbx, hby]
    rfl
  rw [h2, ← hc, ← Finsupp.single_add_erase p c, hcp, map_add, Finsupp.linearCombination_single,
    one_smul, map_add, add_sub_cancel_left, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine sum_mem fun r hr => ?_
  rw [Finsupp.support_erase, Finset.mem_erase] at hr
  obtain ⟨κ, hκ, h3, h4⟩ := (hlow r hr.2).resolve_left hr.1
  have h5 : 0 < κ.degree := Nat.pos_of_ne_zero fun h0 => hκ ((Finsupp.degree_eq_zero_iff κ).1 h0)
  rw [map_smul]
  refine Submodule.smul_mem _ _ (fromTensor_tmul_mem C α h lam (fun w w' hw hw' => ?_)
    (mem_weightSpace_degreeOf C r.1) (mem_weightSpace_degreeOf C r.2))
  refine Submodule.subset_span ⟨w, w', ?_, ?_, rfl⟩
  · rw [← LusztigFree.degree_weight, hw, ← h3, map_add]
    exact Nat.lt_add_of_pos_right h5
  · rw [← LusztigFree.degree_weight, hw', ← h4, map_add]
    exact Nat.lt_add_of_pos_right h5

/-- If an element `u` of the integral form sends every vector `ξ ⊗ η` to the member of the canonical
basis attached to `b` and `b'`, then `u (1 ⊗ 1)` is congruent to `b ⊗ b'` modulo `q`. -/
theorem toTensor_sub_mem_of_forall {mu : X} {u : AUdot.Hom C α h lam mu} {p : BasisPair C}
    (hu : ∀ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) →
      IsCanonicalElement C n n' (p.1 : LusztigAlgebraB C) p.2 (onVac C n n' h α hα lam u.1.1)) :
    toTensor C α h hα lam u.1.1 - pairTensor C p ∈ (RatFunc.X : RatFunc ℚ) • limitLattice C := by
  refine mem_X_smul_limitLattice C h lam fun n n' hn => ?_
  have h1 := sub_mem (remainder_le C n n' (hu n n' hn).sub_mem)
    (toSpace_tmul_sub_mem C n n' p.1.2 p.2.2)
  rw [sub_sub_sub_cancel_right] at h1
  rw [map_sub]
  exact h1

/-- **Lusztig's construction of the canonical basis of `U̇`**: an element of the integral form lies
in the canonical basis exactly when there are two members `b` and `b'` of the canonical basis of `f`
such that it sends every vector `ξ ⊗ η` to the member of the canonical basis of the tensor product
attached to `b` and `b'`. -/
theorem mem_canonicalBasis_iff {mu : X} (u : AUdot.Hom C α h lam mu) :
    u ∈ AUdot.canonicalBasis C α h lam mu ↔
      ∃ b ∈ LusztigAlgebraB.canonicalBasis C, ∃ b' ∈ LusztigAlgebraB.canonicalBasis C,
        ∀ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) →
          IsCanonicalElement C n n' b b' (onVac C n n' h α hα lam u.1.1) := by
  refine ⟨fun hu => exists_isCanonicalElement C α h hu, ?_⟩
  rintro ⟨b, hb, b', hb', hu⟩
  exact mem_canonicalBasis_of_toTensor_sub_mem C α h lam hα
    (barFrom_eq_of_forall C α h lam hα fun n n' hn => (hu n n' hn).bar_eq)
    (toTensor_sub_mem_of_forall C α h lam hα (p := (⟨b, hb⟩, ⟨b', hb'⟩)) hu)

end LowestHighest

end QuantumGroup
