import Canon.Lemmas.Crystal.Global.Depth
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Uniqueness

/-!
# A positive basis is the canonical basis

A canonical basis up to signs that contains `1` and the divided powers and on which the products
are combinations with coefficients in `ℕ[q, q⁻¹]` is Lusztig's canonical basis itself.  A member
`G` of the canonical basis of nonzero weight differs from some `θ_i^(c) g`, with `g` a member of
smaller weight, by a combination of other members.  So `G` has coefficient `1` in this product,
and by positivity its sign in the positive basis is `+`.

## Main results

* `QuantumGroup.LusztigAlgebraB.neg_one_notMem_closure_X`: `-1 ∉ ℕ[q, q⁻¹]`.
* `QuantumGroup.LusztigAlgebraB.eq_canonicalBasis_of_positive`: the identification.
-/

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

/-- `-1` is not a combination of powers of `q` with natural coefficients: such a combination is
nonnegative at `q = 1`. -/
theorem neg_one_notMem_closure_X :
    (-1 : RatFunc ℚ) ∉ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹} := by
  intro h
  have key : ∀ x ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹},
      x.denom.eval 1 ≠ 0 ∧ 0 ≤ RatFunc.eval (RingHom.id ℚ) 1 x := by
    intro x hx
    induction hx using Subsemiring.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · simp
      · have hd : ((RatFunc.X : RatFunc ℚ)⁻¹).denom.eval 1 ≠ 0 := by
          intro h0
          have h1 := RatFunc.denom_inv_dvd (RatFunc.X_ne_zero (K := ℚ))
          rw [RatFunc.num_X] at h1
          have h2 := Polynomial.eval_dvd (x := (1 : ℚ)) h1
          simp [h0] at h2
        refine ⟨hd, ?_⟩
        have h3 := RatFunc.eval_mul (f := RingHom.id ℚ) (a := (1 : ℚ)) hd
          (y := RatFunc.X) (by simp)
        rw [inv_mul_cancel₀ RatFunc.X_ne_zero, RatFunc.eval_one, RatFunc.eval_X, mul_one] at h3
        rw [← h3]
        exact zero_le_one
    | zero => simp
    | one => simp
    | add y z _ _ hy hz =>
      refine ⟨fun h0 => ?_, ?_⟩
      · have h1 := Polynomial.eval_dvd (x := (1 : ℚ)) (RatFunc.denom_add_dvd y z)
        rw [h0, zero_dvd_iff, Polynomial.eval_mul] at h1
        exact mul_ne_zero hy.1 hz.1 h1
      · rw [RatFunc.eval_add (RingHom.id ℚ) 1 hy.1 hz.1]
        exact add_nonneg hy.2 hz.2
    | mul y z _ _ hy hz =>
      refine ⟨fun h0 => ?_, ?_⟩
      · have h1 := Polynomial.eval_dvd (x := (1 : ℚ)) (RatFunc.denom_mul_dvd y z)
        rw [h0, zero_dvd_iff, Polynomial.eval_mul] at h1
        exact mul_ne_zero hy.1 hz.1 h1
      · rw [RatFunc.eval_mul (RingHom.id ℚ) 1 hy.1 hz.1]
        exact mul_nonneg hy.2 hz.2
  have h1 := key 1 (one_mem _)
  have h2 := key _ h
  have h3 := RatFunc.eval_add (f := RingHom.id ℚ) (a := (1 : ℚ)) h2.1 h1.1
  rw [neg_add_cancel, RatFunc.eval_zero, RatFunc.eval_one] at h3
  linarith [h2.2]

variable {I : Type*} {C : CartanDatum I}

/-- **A positive basis is Lusztig's canonical basis.**  A canonical basis up to signs `B` that
contains `1` and the divided powers, and in which every product of two members is a combination
with coefficients in `ℕ[q, q⁻¹]`, is the canonical basis. -/
theorem eq_canonicalBasis_of_positive {B : Set (LusztigAlgebraB C)}
    (hB : IsCanonicalBasisUpToSign C B) (h1 : (1 : LusztigAlgebraB C) ∈ B)
    (hdp : ∀ (i : I) (n : ℕ), dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∈ B)
    (hpos : ∀ b ∈ B, ∀ b' ∈ B, ∃ c : B →₀ RatFunc ℚ,
      b * b' = c.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) ∧
        ∀ b'', c b'' ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) :
    B = canonicalBasis C := by
  classical
  have h := IntegrableModule.RootForm.loopOutput C
  have hf := globalInv C
  rw [canonicalBasis_eq_globalBasis h hf]
  have hgl := isCanonicalBasisUpToSign_globalBasis C
  obtain ⟨e, he⟩ := hgl.exists_equiv_eq_or_eq_neg hB
  have hsub : globalBasis C ⊆ B := by
    intro G hG
    obtain ⟨ξ, hξ⟩ := exists_mem_weightSpace_of_mem_globalBasis h hf hG
    induction hd : ξ.degree using Nat.strong_induction_on generalizing ξ G with
    | _ d ih =>
      by_cases h0 : ξ = 0
      · subst h0
        rwa [eq_one_of_mem_globalBasis_of_mem_weightSpace_zero hG hξ]
      obtain ⟨i, c, g, η, hc, hg, hgη, hηξ, hge, hF, hL⟩ :=
        exists_sub_mem_lowerForm h hf h0 hG hξ
      have hlt : η.degree < d := by
        rw [← hd, ← hηξ, map_add, Finsupp.degree_single]
        omega
      have hgB : g ∈ B := ih η.degree hlt hg η hgη rfl
      rcases he ⟨G, hG⟩ with hp | hn
      · have h2 := (e ⟨G, hG⟩).2
        rwa [hp] at h2
      exfalso
      obtain ⟨Gl, hGl, -, -, -, hGlF, hinj, hspan, -⟩ := exists_ladder h hf i ξ
      let j : lowerIndex C i ξ := ⟨(c, g), hc, hg, ⟨η, hηξ, hgη⟩, hge⟩
      have hGj : G = Gl j := eq_of_mk_eq_of_mem_globalBasis h hf hG (hGl j)
        ((Submodule.Quotient.eq _).mpr (by
          have h1 := sub_mem hF (hGlF j)
          rwa [sub_sub_sub_cancel_right] at h1))
      -- the product differs from `G` by a combination of other members
      set β : B := e ⟨G, hG⟩
      set v : B → LusztigAlgebraB C := fun b => (b : LusztigAlgebraB C)
      have hrest : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) c * g - G ∈ Submodule.span (RatFunc ℚ) (v '' {β}ᶜ) := by
        have h2 := hspan (c + 1) (by omega) _ hL
          (sub_mem hξ (lowerProduct_mem_weightSpace i ξ j))
        rw [← neg_sub]
        refine neg_mem (Submodule.span_le.mpr ?_ (Submodule.span_le_restrictScalars
          (laurentSubalgebra ℚ ℚ) (RatFunc ℚ) _ h2))
        rintro _ ⟨j', hj', rfl⟩
        have hne : j' ≠ j := by
          rintro rfl
          exact absurd hj' (by show ¬ c + 1 ≤ c; omega)
        have hne' : e ⟨Gl j', hGl j'⟩ ≠ β := fun heq =>
          hne (hinj ((congrArg Subtype.val (e.injective heq)).trans hGj))
        rcases he ⟨Gl j', hGl j'⟩ with hp' | hn'
        · exact Submodule.subset_span ⟨_, hne', hp'⟩
        · have hm := neg_mem (Submodule.subset_span (R := RatFunc ℚ)
            (Set.mem_image_of_mem v (a := ({β}ᶜ : Set B)) hne'))
          simp only [v, hn', neg_neg] at hm
          exact hm
      obtain ⟨l, hl, hlsum⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 hrest
      obtain ⟨k, hksum, hk⟩ := hpos _ (hdp i c) g hgB
      have hkl : Finsupp.linearCombination (RatFunc ℚ) v k =
          Finsupp.linearCombination (RatFunc ℚ) v (l - Finsupp.single β 1) := by
        rw [map_sub, Finsupp.linearCombination_single, one_smul, hlsum,
          Finsupp.linearCombination_apply, ← hksum]
        simp only [v, β, hn]
        rw [sub_neg_eq_add, sub_add_cancel]
      have heq : k = l - Finsupp.single β 1 := hB.2.2.2.linearIndependent hkl
      have hβ := hk β
      rw [heq, Finsupp.sub_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.1 fun hmem => hl hmem rfl, zero_sub] at hβ
      exact neg_one_notMem_closure_X hβ
  refine Set.Subset.antisymm (fun b hb => ?_) hsub
  rcases he (e.symm ⟨b, hb⟩) with hp | hn
  · rw [e.apply_symm_apply] at hp
    have h2 := (e.symm ⟨b, hb⟩).2
    rwa [← hp] at h2
  · rw [e.apply_symm_apply] at hn
    have hmem := hsub (e.symm ⟨b, hb⟩).2
    rw [← neg_eq_iff_eq_neg] at hn
    exact absurd (hn ▸ hmem) (hB.2.2.2.neg_notMem hb)

end LusztigAlgebraB

end QuantumGroup
