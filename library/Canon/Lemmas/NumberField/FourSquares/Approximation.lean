import Canon.Lemmas.NumberField.FourSquares.LocalNorms

/-!
# Simultaneous approximation at finitely many finite places

Elements of a number field can be prescribed at finitely many finite places up to any precision.
In particular classes modulo the local squares can be prescribed independently, so the index of an
intersection of subgroups containing them is the product of their indices.
-/

open IsDedekindDomain WithZero NumberField

namespace NumberField.LocalSquares

variable {K : Type*} [Field K] [NumberField K]

/-- Weak approximation at finitely many finite places. -/
theorem exists_approx (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → K)
    (n : HeightOneSpectrum (𝓞 K) → ℤ) :
    ∃ x : K, ∀ v ∈ S, v.valuation K (x - c v) < exp (n v) := by
  classical
  choose a b hb hab using fun v => IsFractionRing.div_surjective (A := 𝓞 K) (c v)
  set D := ∏ v ∈ S, b v with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => nonZeroDivisors.ne_zero (hb v)
  have hDK : algebraMap (𝓞 K) K D ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ K)).2 hD0
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
    (fun v => (log (v.valuation K (algebraMap _ K D)) + n v - 1).natAbs)
    (fun v _ => v.prime) (fun v _ w _ h h' => h (HeightOneSpectrum.ext h'))
    (fun v => a v * ∏ w ∈ S.erase v, b w)
  refine ⟨algebraMap _ K y / algebraMap _ K D, fun v hv => ?_⟩
  have h := hy v hv
  rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := K)] at h
  have hbv : algebraMap (𝓞 K) K (b v) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ K)).2 (nonZeroDivisors.ne_zero (hb v))
  have e : algebraMap _ K y / algebraMap _ K D - c v
      = algebraMap _ K (y - a v * ∏ w ∈ S.erase v, b w) / algebraMap _ K D := by
    rw [eq_div_iff hDK, sub_mul, div_mul_cancel₀ _ hDK, map_sub, map_mul, ← hab v, hD,
      ← Finset.mul_prod_erase _ _ hv, map_mul]
    field_simp
  rw [e, map_div₀, div_lt_iff₀ ((v.valuation K).pos_iff.2 hDK)]
  refine h.trans_lt ?_
  rw [← exp_log ((v.valuation K).ne_zero_iff.2 hDK), ← exp_add, exp_lt_exp, exp_log
    ((v.valuation K).ne_zero_iff.2 hDK)]
  omega

/-- A class modulo the local squares can be prescribed at finitely many places at once. -/
theorem exists_classes (S : Finset (HeightOneSpectrum (𝓞 K)))
    (c : HeightOneSpectrum (𝓞 K) → Kˣ) :
    ∃ x : Kˣ, ∀ v ∈ S, (c v)⁻¹ * x ∈ localSquares v := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨1, by simp⟩
  obtain ⟨x, hx⟩ := exists_approx S (fun v => (c v : K))
    (fun v => log (v.valuation K (c v : K) * v.valuation K 4))
  have key : ∀ v ∈ S, v.valuation K ((c v : K)⁻¹ * x - 1) < v.valuation K 4 := by
    intro v hv
    have h := hx v hv
    rw [exp_log (mul_ne_zero (by simp) (valuation_four_pos v).ne')] at h
    rw [show (c v : K)⁻¹ * x - 1 = (x - c v) / (c v : K) by field_simp, map_div₀,
      div_lt_iff₀' ((v.valuation K).pos_iff.2 (c v).ne_zero)]
    exact h
  have hx0 : x ≠ 0 := by
    intro h
    have := key v₀ hv₀
    rw [h, mul_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact (valuation_four_le_one v₀).not_gt this
  exact ⟨Units.mk0 x hx0, fun v hv => ⟨1, by simpa using key v hv⟩⟩

/-- Subgroups containing the local squares at distinct places are independent. -/
theorem index_iInf_eq_prod (S : Finset (HeightOneSpectrum (𝓞 K)))
    (H : HeightOneSpectrum (𝓞 K) → Subgroup Kˣ) (hH : ∀ v ∈ S, localSquares v ≤ H v) :
    (⨅ v ∈ S, H v).index = ∏ v ∈ S, (H v).index := by
  classical
  revert hH
  refine S.induction_on ?_ ?_
  · simp
  intro v T hv ih hH
  have hT := ih fun w hw => hH w (Finset.mem_insert_of_mem hw)
  rw [Finset.prod_insert hv, ← hT, Finset.iInf_insert]
  set I := ⨅ w ∈ T, H w
  have htop : H v ⊔ I = ⊤ := by
    rw [eq_top_iff]
    rintro u -
    obtain ⟨x, hx⟩ := exists_classes (insert v T) (fun w => if w = v then 1 else u)
    rw [show u = x * (x⁻¹ * u) by rw [mul_inv_cancel_left]]
    refine Subgroup.mul_mem_sup (hH v (Finset.mem_insert_self v T) ?_) ?_
    · simpa using hx v (Finset.mem_insert_self v T)
    · simp only [I, Subgroup.mem_iInf]
      intro w hw
      have hwv : w ≠ v := fun h => hv (h ▸ hw)
      have h := hx w (Finset.mem_insert_of_mem hw)
      simp only [if_neg hwv] at h
      simpa [mul_comm] using hH w (Finset.mem_insert_of_mem hw) (inv_mem h)
  rw [← Subgroup.relIndex_mul_index (inf_le_right : H v ⊓ I ≤ I), Subgroup.inf_relIndex_right,
    ← Subgroup.relIndex_sup_left (H := I) (K := H v), htop, Subgroup.relIndex_top_right]

end NumberField.LocalSquares
