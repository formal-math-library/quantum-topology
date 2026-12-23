import Canon.Lemmas.QuantumAffine.ScreeningDominant
import Canon.Lemmas.RootSystem.FiniteType

/-!
# The common kernel of the screening operators

In finite type a subgroup of the common kernel of the screening operators that has, for each
dominant monomial, an element with that monomial plus monomials of lower weight is the whole
kernel: there are finitely many dominant weights below any weight, and the highest monomials of an
element of the kernel are dominant.

## Main statements

* `QuantumGroup.QuantumAffine.mem_of_screeningOperator_eq_zero`.
-/

open AddMonoidAlgebra

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- In finite type finitely many dominant weights lie below a weight. -/
theorem IsFiniteType.finite_dominant_below (hC : C.IsFiniteType) (μ : I → ℤ) :
    {w : I → ℤ | 0 ≤ w ∧ ∃ β, 0 ≤ β ∧ w + C.toWeight β = μ}.Finite := by
  refine (((hC.finite_setOf_rootNorm_le μ 0).image fun β => μ - C.toWeight β)).subset ?_
  rintro w ⟨hw, β, hβ, rfl⟩
  refine ⟨β, ?_, add_sub_cancel_right w (C.toWeight β)⟩
  have h1 := C.form_nonneg hβ hw
  have h2 := hC.rootNorm_nonneg β
  rw [Set.mem_ofPred_eq, C.form_add_right]
  change _ ≤ 2 * (C.form β w + C.rootNorm β) + 0
  omega

end QuantumGroup.CartanDatum

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **The common kernel of the screening operators** is any of its subgroups that has elements
with every dominant monomial as highest term. -/
theorem mem_of_screeningOperator_eq_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {H : AddSubgroup (QCharacterRing I)} (hker : ∀ Q ∈ H, ∀ i, screeningOperator C q i Q = 0)
    (htop : ∀ m : I × ℂˣ →₀ ℤ, IsDominant m → ∃ Q ∈ H, Q.coeff m = 1 ∧ ∀ r ≠ m, Q.coeff r ≠ 0 →
      ∃ β, 0 ≤ β ∧ β ≠ 0 ∧ monomialWeight r + C.toWeight β = monomialWeight m)
    {P : QCharacterRing I} (hP : ∀ i, screeningOperator C q i P = 0) : P ∈ H := by
  classical
  let le : (I → ℤ) → (I → ℤ) → Prop := fun a b => ∃ β, 0 ≤ β ∧ a + C.toWeight β = b
  have htrans : ∀ {a b c}, le a b → le b c → le a c := fun {a b c} ⟨β, hβ, h⟩ ⟨γ, hγ, h'⟩ =>
    ⟨β + γ, add_nonneg hβ hγ, by rw [C.toWeight_add, ← add_assoc, h, h']⟩
  have hanti : ∀ {a b}, le a b → le b a → a = b := fun {a b} ⟨β, hβ, h⟩ ⟨γ, hγ, h'⟩ => by
    have h0 : C.toWeight (β + γ) = C.toWeight 0 := by
      rw [C.toWeight_add, C.toWeight_zero]
      refine add_left_cancel (a := a) ?_
      rw [← add_assoc, h, h', add_zero]
    have : β = 0 := by
      have h1 := hC.toWeight_injective h0
      funext j
      have := congrFun h1 j
      have := hβ j
      have := hγ j
      simp only [Pi.add_apply, Pi.zero_apply] at *
      omega
    rw [← h, this, C.toWeight_zero, add_zero]
  let G : QCharacterRing I → Set (I → ℤ) := fun P =>
    {w | 0 ≤ w ∧ ∃ m ∈ P.coeff.support, le w (monomialWeight m)}
  have hG : ∀ P, (G P).Finite := fun P => by
    refine (P.coeff.support.finite_toSet.biUnion fun m _ =>
      hC.finite_dominant_below (monomialWeight m)).subset ?_
    rintro w ⟨hw, m, hm, hle⟩
    exact Set.mem_biUnion hm ⟨hw, hle⟩
  induction hn : (G P).ncard using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  rcases eq_or_ne P 0 with rfl | hP0
  · exact zero_mem H
  -- a monomial of maximal weight
  let lt : (I → ℤ) → (I → ℤ) → Prop := fun a b => le a b ∧ a ≠ b
  obtain ⟨m₀, hm₀, hmax⟩ : ∃ m₀ ∈ P.coeff.support, ∀ m ∈ P.coeff.support,
      le (monomialWeight m₀) (monomialWeight m) → monomialWeight m = monomialWeight m₀ := by
    let W := P.coeff.support.image monomialWeight
    let above : W → W → Prop := fun a b => lt b.1 a.1
    have : IsTrans W above := ⟨fun a b c h h' => ⟨htrans h'.1 h.1, fun he => h.2
      (hanti h.1 (he ▸ h'.1))⟩⟩
    have : Std.Irrefl above := ⟨fun a h => h.2 rfl⟩
    have hne : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => hP0
      (AddMonoidAlgebra.ext h)
    obtain ⟨m, hm⟩ := hne
    obtain ⟨⟨w, hw⟩, -, hwmax⟩ := (Finite.wellFounded_of_trans_of_irrefl above).has_min Set.univ
      ⟨⟨monomialWeight m, Finset.mem_image_of_mem _ hm⟩, trivial⟩
    obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨m₀, hm₀, fun r hr hle => by_contra fun hne =>
      hwmax ⟨monomialWeight r, Finset.mem_image_of_mem _ hr⟩ trivial ⟨hle, Ne.symm hne⟩⟩
  set T := P.coeff.support.filter fun m => monomialWeight m = monomialWeight m₀ with hT
  have hdom : ∀ m ∈ T, IsDominant m := by
    intro m hm
    obtain ⟨hm, hmw⟩ := Finset.mem_filter.1 hm
    rintro ⟨i, a⟩
    by_contra hneg
    obtain ⟨m', hm', j, hj, hw⟩ := exists_higher_monomial C q i hq (hP i)
      (Finsupp.mem_support_iff.1 hm) (not_le.1 hneg)
    have hj' : C.toWeight ((j : ℤ) • Pi.single i 1) = j • fun l => C.cartan l i := by
      rw [C.toWeight_smul, C.toWeight_single, natCast_zsmul]
      rfl
    have := hmax m' (Finsupp.mem_support_iff.2 hm') ⟨(j : ℤ) • Pi.single i 1,
      smul_nonneg (Int.natCast_nonneg j) (Pi.single_nonneg.2 zero_le_one),
      by rw [hj', ← hmw, hw]⟩
    rw [← hw, hmw, add_eq_left] at this
    have := congrFun this i
    simp [C.cartan_diag] at this
    omega
  choose! Q hQH hQ1 hQlow using htop
  set P' := P - ∑ m ∈ T, P.coeff m • Q m with hP'
  have hsum : ∑ m ∈ T, P.coeff m • Q m ∈ H :=
    sum_mem fun m hm => H.zsmul_mem (hQH m (hdom m hm)) _
  have hP'ker : ∀ i, screeningOperator C q i P' = 0 := fun i => by
    rw [map_sub, hP i, hker _ hsum i, sub_zero]
  -- the monomials of `P'` have weights below those of `P`, none equal to the maximal one
  have hsupp : ∀ r ∈ P'.coeff.support, monomialWeight r ≠ monomialWeight m₀ ∧
      (r ∈ P.coeff.support ∨ le (monomialWeight r) (monomialWeight m₀)) := by
    intro r hr
    rw [Finsupp.mem_support_iff, hP', coeff_sub, Finsupp.sub_apply, coeff_sum,
      Finsupp.finsetSum_apply] at hr
    simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hr
    by_cases hw : monomialWeight r = monomialWeight m₀
    · refine absurd ?_ hr
      have hoff : ∀ m ∈ T, m ≠ r → P.coeff m * (Q m).coeff r = 0 := by
        intro m hm hmr
        by_contra h0
        obtain ⟨β, hβ, hβ0, he⟩ := hQlow m (hdom m hm) r (Ne.symm hmr) (right_ne_zero_of_mul h0)
        rw [hw, (Finset.mem_filter.1 hm).2, add_eq_left] at he
        exact hβ0 (hC.toWeight_injective (he.trans C.toWeight_zero.symm))
      by_cases hrT : r ∈ T
      · rw [Finset.sum_eq_single r hoff fun h => absurd hrT h, hQ1 r (hdom r hrT), mul_one,
          sub_self]
      · rw [Finset.sum_eq_zero fun m hm => hoff m hm fun he => hrT (he ▸ hm), sub_zero]
        by_contra h0
        exact hrT (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, hw⟩)
    · refine ⟨hw, ?_⟩
      by_cases hrP : r ∈ P.coeff.support
      · exact .inl hrP
      · rw [Finsupp.notMem_support_iff.1 hrP, zero_sub, neg_ne_zero] at hr
        obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
        obtain ⟨β, hβ, -, he⟩ := hQlow m (hdom m hm) r (fun he => hrP
          (he ▸ (Finset.mem_filter.1 hm).1)) (right_ne_zero_of_mul hne)
        exact .inr ⟨β, hβ, he.trans (Finset.mem_filter.1 hm).2⟩
  have hlt : G P' ⊂ G P := by
    refine ⟨?_, fun hsub => ?_⟩
    · rintro w ⟨hw, r, hr, hle⟩
      rcases (hsupp r hr).2 with h | h
      · exact ⟨hw, r, h, hle⟩
      · exact ⟨hw, m₀, hm₀, htrans hle h⟩
    · have hw0 : monomialWeight m₀ ∈ G P := by
        refine ⟨?_, m₀, hm₀, 0, le_rfl, by rw [C.toWeight_zero, add_zero]⟩
        intro l
        have hm : ∀ a, 0 ≤ m₀ (l, a) := fun a =>
          hdom m₀ (Finset.mem_filter.2 ⟨hm₀, rfl⟩) (l, a)
        rw [monomialWeight, Finsupp.liftAddHom_apply, Finsupp.sum, Finset.sum_apply]
        refine Finset.sum_nonneg fun x _ => ?_
        rw [zmultiplesHom_apply, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_ne x.1 l with rfl | h
        · simpa using hm x.2
        · simp [Pi.single_eq_of_ne h.symm]
      obtain ⟨-, r, hr, hle⟩ := hsub hw0
      obtain ⟨hne, h | h⟩ := hsupp r hr
      · exact hne (hmax r h hle)
      · exact hne (hanti h hle)
  have hmem := ih _ (hn ▸ Set.ncard_lt_ncard hlt (hG P)) hP'ker rfl
  simpa [hP'] using add_mem hmem hsum

end QuantumGroup.QuantumAffine
