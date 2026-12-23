/-
Almost orthonormal families and filtrations.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Norm
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Almost orthonormal families adapted to a filtration

Let `t` be a family in a space with a bilinear form over `ℚ(q)` whose Gram matrix is the identity
at `q = 0`, and let `D` be an increasing filtration with layers spanned by vectors `x` that are
orthogonal to the step below and of square length `1` at `q = 0`.  If every such `x` is, modulo
the step below, a combination of `t` over `ℤ[q, q⁻¹]` and also the one with conjugate
coefficients, then it is plus or minus a member modulo the step below, and the members in a step
span it.

## Main results

* `QuantumGroup.PositivityRoute.exists_mem_sub_mem`: the member belonging to such a vector.
* `QuantumGroup.PositivityRoute.le_span_filtration`: the members in a step span it.
* `QuantumGroup.PositivityRoute.mem_or_exists_sub_mem`: the members of a layer.
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

open Crystal (regularAtZero evalZero)

variable {ι V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  {B : V →ₗ[RatFunc ℚ] V →ₗ[RatFunc ℚ] RatFunc ℚ} {t : ι → V} {G : ι → ι → PowerSeries ℚ}

/-- The bilinear extension of a Gram matrix is the form on the combinations. -/
theorem bilinExtend_eq_algebraMap_of_gram
    (hG : ∀ a b, algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (B (t a) (t b)) =
      HahnSeries.ofPowerSeries ℤ ℚ (G a b)) (y z : ι →₀ RatFunc ℚ) :
    bilinExtend (fun a b => HahnSeries.ofPowerSeries ℤ ℚ (G a b)) y z =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (B (Finsupp.linearCombination (RatFunc ℚ) t y)
          (Finsupp.linearCombination (RatFunc ℚ) t z)) := by
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single i a =>
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single j b =>
      simp only [bilinExtend_single, Finsupp.linearCombination_single, map_smul,
        LinearMap.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def, hG]
      ring

/-- A family with an almost orthonormal Gram matrix is linearly independent. -/
theorem linearIndependent_of_gram
    (hG : ∀ a b, algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (B (t a) (t b)) =
      HahnSeries.ofPowerSeries ℤ ℚ (G a b))
    (hoff : ∀ a b, a ≠ b → PowerSeries.constantCoeff (G a b) = 0)
    (hdiag : ∀ a, PowerSeries.constantCoeff (G a a) = 1) : LinearIndependent (RatFunc ℚ) t :=
  linearIndependent_iff.2 fun y hy => eq_zero_of_bilinExtend_self hoff (fun a => (hdiag a).ge)
    (by rw [bilinExtend_eq_algebraMap_of_gram hG, hy, map_zero, map_zero])

/-- A vector orthogonal to a subspace spanned by members, of square length `1` at `q = 0`, that is
modulo the subspace a combination over `ℤ[q, q⁻¹]` and also the combination with the conjugate
coefficients, is plus or minus a member modulo the subspace. -/
theorem exists_mem_sub_mem
    (hG : ∀ a b, algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (B (t a) (t b)) =
      HahnSeries.ofPowerSeries ℤ ℚ (G a b))
    (hoff : ∀ a b, a ≠ b → PowerSeries.constantCoeff (G a b) = 0)
    (hdiag : ∀ a, PowerSeries.constantCoeff (G a a) = 1) {W : Submodule (RatFunc ℚ) V}
    (hW : W ≤ Submodule.span (RatFunc ℚ) (t '' {a | t a ∈ W})) {x : V}
    (horth : ∀ d ∈ W, B x d = 0) (hn : B x x ∈ regularAtZero) (hn1 : evalZero (B x x) = 1)
    {c : ι →₀ RatFunc ℚ} (hint : ∀ a, c a ∈ laurentSubalgebra ℤ ℚ)
    (hc : Finsupp.linearCombination (RatFunc ℚ) t c - x ∈ W)
    (hc' : Finsupp.linearCombination (RatFunc ℚ) t (c.mapRange ratFuncBar (map_zero ratFuncBar)) -
      x ∈ W) :
    ∃ a, x - t a ∈ W ∨ x + t a ∈ W := by
  classical
  let L := Finsupp.linearCombination (RatFunc ℚ) t
  let pf : ι → ι → LaurentSeries ℚ := fun a b => HahnSeries.ofPowerSeries ℤ ℚ (G a b)
  obtain ⟨u, hu, hLu⟩ := (Finsupp.mem_span_image_iff_linearCombination (RatFunc ℚ)).1 (hW hc)
  let y : ι →₀ RatFunc ℚ := c - u
  have hu0 : ∀ a, t a ∉ W → u a = 0 := fun a ha =>
    Finsupp.notMem_support_iff.1 fun h' => ha ((Finsupp.mem_supported _ u).1 hu h')
  have hLy : L y = x := by
    simp only [L, y, map_sub, hLu, sub_sub_cancel]
  have hd1 : ∀ a, (1 : ℚ) ≤ PowerSeries.constantCoeff (G a a) := fun a => (hdiag a).ge
  have hyy : bilinExtend pf y y = algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (B x x) := by
    rw [bilinExtend_eq_algebraMap_of_gram hG]
    exact congrArg _ (congrArg₂ (fun v w => B v w) hLy hLy)
  have hreg : ∀ a, y a ∈ regularAtZero := mem_regularAtZero_of_norm_one hoff hd1 hn hn1 hyy
  -- the sum of the squares of the values at zero
  have hsum : ∀ z : ι →₀ RatFunc ℚ, (∀ a, z a ∈ regularAtZero) → ∀ s : Finset ι, z.support ⊆ s →
      (bilinExtend pf z z).coeff 0 = ∑ a ∈ s, evalZero (z a) ^ 2 := by
    intro z hz s hs
    rw [exists_bilinExtend_self_eq_ofPowerSeries hoff z hz]
    simp only [hdiag, mul_one]
    refine Finset.sum_subset hs fun a _ ha => ?_
    rw [Finsupp.notMem_support_iff.1 ha, Crystal.evalZero_zero, zero_pow two_ne_zero]
  have hone : ∑ a ∈ y.support, evalZero (y a) ^ 2 = 1 := by
    rw [← hsum y hreg _ subset_rfl, hyy, coeff_zero_of_mem_regularAtZero hn, hn1]
  -- the values at zero vanish on the members in the subspace
  have hlow : ∀ a, t a ∈ W → evalZero (y a) = 0 := by
    intro a ha
    let e : ι →₀ RatFunc ℚ := Finsupp.single a 1
    have hea : L e = t a := by simp only [L, e, Finsupp.linearCombination_single, one_smul]
    have hye : bilinExtend pf y e = 0 := by
      rw [bilinExtend_eq_algebraMap_of_gram hG]
      refine (congrArg _ (congrArg₂ (fun v w => B v w) hLy hea)).trans ?_
      rw [horth _ ha, map_zero]
    choose p hp using fun b => exists_ofPowerSeries_eq_of_mem_regularAtZero (hreg b)
    have hp0 : ∀ b, PowerSeries.constantCoeff (p b) = evalZero (y b) := by
      intro b
      have h := coeff_zero_of_mem_regularAtZero (hreg b)
      rw [hp b] at h
      rw [← h, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (p b) 0, Nat.cast_zero]
    have h1 : bilinExtend pf y e =
        HahnSeries.ofPowerSeries ℤ ℚ (∑ b ∈ y.support, p b * G b a) := by
      rw [bilinExtend_apply, map_sum,
        show e.support = {a} from Finsupp.support_single a one_ne_zero]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_singleton, Finsupp.single_eq_same, mul_one, Algebra.smul_def, map_mul, hp b]
    have h2 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (∑ b ∈ y.support, p b * G b a) 0
    rw [← h1, hye, HahnSeries.coeff_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum,
      Finset.sum_eq_single a (fun b _ hb => by rw [map_mul, hoff b a hb, mul_zero])
        (fun ha' => by rw [map_mul, hp0, Finsupp.notMem_support_iff.1 ha', Crystal.evalZero_zero,
          zero_mul])] at h2
    rw [map_mul, hp0, hdiag, mul_one] at h2
    exact h2.symm
  -- away from the subspace the coordinates are fixed by the bar involution
  have hbar : ∀ a, t a ∉ W → ratFuncBar (c a) = c a := by
    intro a ha
    have h1 := sub_mem hc' hc
    rw [sub_sub_sub_cancel_right, ← map_sub] at h1
    obtain ⟨w, hw, hLw⟩ := (Finsupp.mem_span_image_iff_linearCombination (RatFunc ℚ)).1 (hW h1)
    have h2 : w = c.mapRange ratFuncBar (map_zero ratFuncBar) - c :=
      linearIndependent_of_gram hG hoff hdiag hLw
    have h3 : w a = 0 := Finsupp.notMem_support_iff.1 fun h' =>
      ha ((Finsupp.mem_supported _ w).1 hw h')
    rw [h2, Finsupp.sub_apply, Finsupp.mapRange_apply, sub_eq_zero] at h3
    exact h3
  -- away from the subspace the coordinates are integers
  have hint' : ∀ a, t a ∉ W → ∃ m : ℤ, c a = algebraMap ℚ (RatFunc ℚ) m ∧
      evalZero (y a) = m := by
    intro a ha
    have hya : y a = c a := by simp only [y, Finsupp.sub_apply, hu0 a ha, sub_zero]
    obtain ⟨r, hr⟩ := exists_rat_eq_of_mem_laurentSubalgebra
      (mem_laurentSubalgebra_rat_of_mem_int (hint a)) (hbar a ha) (hya ▸ hreg a)
    have h1 := mem_integerExpansion_of_mem_laurentSubalgebra (hint a)
    rw [hr] at h1
    obtain ⟨m, hm⟩ := (algebraMap_mem_integerExpansion_iff r).mp h1
    exact ⟨m, by rw [hr, hm], by rw [hya, hr, Crystal.evalZero_algebraMap, hm]⟩
  -- exactly one of them is nonzero
  obtain ⟨a, has, ha0⟩ : ∃ a ∈ y.support, evalZero (y a) ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [Finset.sum_eq_zero fun b hb => by rw [h0 b hb, zero_pow two_ne_zero]] at hone
    exact zero_ne_one hone
  have haW : t a ∉ W := fun h => ha0 (hlow a h)
  obtain ⟨m, hm, hm'⟩ := hint' a haW
  have hm0 : m ≠ 0 := fun e => ha0 (by rw [hm', e, Int.cast_zero])
  have hm1 : (1 : ℚ) ≤ (m : ℚ) ^ 2 := by
    have h : (1 : ℤ) ≤ m ^ 2 := by
      have h2 : 0 < m ^ 2 := by positivity
      omega
    exact_mod_cast h
  rw [← Finset.add_sum_erase _ _ has, hm'] at hone
  have hrest : ∑ b ∈ y.support.erase a, evalZero (y b) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun b _ => sq_nonneg _)
  have hzero : ∀ b, b ≠ a → t b ∉ W → c b = 0 := by
    intro b hb hbW
    obtain ⟨m', hm1', hm2'⟩ := hint' b hbW
    by_cases hbs : b ∈ y.support
    · have h := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 hrest b
        (Finset.mem_erase.2 ⟨hb, hbs⟩)
      rw [hm2', sq_eq_zero_iff] at h
      rw [hm1', h, map_zero]
    · have h := Finsupp.notMem_support_iff.1 hbs
      simpa [y, hu0 b hbW] using h
  have hrem : ∀ e : RatFunc ℚ, c a = e → x - e • t a ∈ W := by
    intro e he
    have h1 : L (c - Finsupp.single a e) ∈ W := by
      refine Submodule.span_le.2 (Set.image_subset_iff.2 fun b hb => hb) <|
        (Finsupp.mem_span_image_iff_linearCombination (R := RatFunc ℚ) (v := t)
          (s := {b | t b ∈ W})).2 ⟨c - Finsupp.single a e, ?_, rfl⟩
      refine (Finsupp.mem_supported _ _).2 fun b hb => ?_
      by_contra hbW
      refine Finsupp.mem_support_iff.1 hb ?_
      rw [Finsupp.sub_apply]
      by_cases hba : b = a
      · rw [hba, he, Finsupp.single_eq_same, sub_self]
      · rw [hzero b hba hbW, Finsupp.single_eq_of_ne hba, sub_zero]
    have h2 := sub_mem h1 hc
    simp only [L, map_sub, Finsupp.linearCombination_single] at h2
    rwa [sub_sub_sub_cancel_left] at h2
  have hsq : (m : ℚ) ^ 2 = 1 := by linarith
  refine ⟨a, ?_⟩
  rcases sq_eq_one_iff.mp hsq with h | h
  · left
    simpa using hrem 1 (by rw [hm, h, map_one])
  · right
    simpa using hrem (-1) (by rw [hm, h, map_neg, map_one])

variable (hG : ∀ a b, algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (B (t a) (t b)) =
      HahnSeries.ofPowerSeries ℤ ℚ (G a b))
  (hoff : ∀ a b, a ≠ b → PowerSeries.constantCoeff (G a b) = 0)
  (hdiag : ∀ a, PowerSeries.constantCoeff (G a a) = 1)
  {D : ℕ → Submodule (RatFunc ℚ) V} {K : ℕ → Set V}
  (hD0 : D 0 = ⊥) (hmono : ∀ m, D m ≤ D (m + 1))
  (hsucc : ∀ m, D (m + 1) ≤ D m ⊔ Submodule.span (RatFunc ℚ) (K m))
  (hK : ∀ m, K m ⊆ D (m + 1))
  (horth : ∀ m, ∀ x ∈ K m, ∀ d ∈ D m, B x d = 0)
  (hnorm : ∀ m, ∀ x ∈ K m, B x x ∈ regularAtZero ∧ evalZero (B x x) = 1)
  (hlift : ∀ m, ∀ x ∈ K m, ∃ c : ι →₀ RatFunc ℚ, (∀ a, c a ∈ laurentSubalgebra ℤ ℚ) ∧
    Finsupp.linearCombination (RatFunc ℚ) t c - x ∈ D m ∧
    Finsupp.linearCombination (RatFunc ℚ) t (c.mapRange ratFuncBar (map_zero ratFuncBar)) - x ∈
      D m)

include hG hoff hdiag hD0 hmono hsucc hK horth hnorm hlift

/-- The members in a step of the filtration span it. -/
theorem le_span_filtration (m : ℕ) :
    D m ≤ Submodule.span (RatFunc ℚ) (t '' {a | t a ∈ D m}) := by
  induction m with
  | zero => exact le_of_eq_of_le hD0 bot_le
  | succ m ih =>
    have hsub : D m ≤ Submodule.span (RatFunc ℚ) (t '' {a | t a ∈ D (m + 1)}) :=
      ih.trans (Submodule.span_mono (Set.image_mono fun a ha => hmono m ha))
    refine (hsucc m).trans (sup_le hsub (Submodule.span_le.2 fun x hx => ?_))
    obtain ⟨c, hint, hc, hc'⟩ := hlift m x hx
    obtain ⟨a, h | h⟩ := exists_mem_sub_mem hG hoff hdiag ih (horth m x hx) (hnorm m x hx).1
      (hnorm m x hx).2 hint hc hc'
    · have ha : t a ∈ D (m + 1) := by
        have := sub_mem (hK m hx) (hmono m h)
        rwa [sub_sub_cancel] at this
      have h1 : x - t a + t a ∈ Submodule.span (RatFunc ℚ) (t '' {a | t a ∈ D (m + 1)}) :=
        add_mem (hsub h) (Submodule.subset_span ⟨a, ha, rfl⟩)
      rwa [sub_add_cancel] at h1
    · have ha : t a ∈ D (m + 1) := by
        have := sub_mem (hmono m h) (hK m hx)
        rwa [add_sub_cancel_left] at this
      have h1 : x + t a - t a ∈ Submodule.span (RatFunc ℚ) (t '' {a | t a ∈ D (m + 1)}) :=
        sub_mem (hsub h) (Submodule.subset_span ⟨a, ha, rfl⟩)
      rwa [add_sub_cancel_right] at h1

/-- A member in a step lies in the step below or is plus or minus a vector of the layer modulo the
step below. -/
theorem mem_or_exists_sub_mem (m : ℕ) {a : ι} (ha : t a ∈ D (m + 1)) :
    t a ∈ D m ∨ ∃ x ∈ K m, t a - x ∈ D m ∨ t a + x ∈ D m := by
  let S : Set ι := {b | t b ∈ D m ∨ ∃ x ∈ K m, t b - x ∈ D m ∨ t b + x ∈ D m}
  have hle := le_span_filtration hG hoff hdiag hD0 hmono hsucc hK horth hnorm hlift m
  have hlow : D m ≤ Submodule.span (RatFunc ℚ) (t '' S) :=
    hle.trans (Submodule.span_mono (Set.image_mono fun b hb => Or.inl hb))
  have hS : D (m + 1) ≤ Submodule.span (RatFunc ℚ) (t '' S) := by
    refine (hsucc m).trans (sup_le hlow (Submodule.span_le.2 fun x hx => ?_))
    obtain ⟨c, hint, hc, hc'⟩ := hlift m x hx
    obtain ⟨b, h | h⟩ := exists_mem_sub_mem hG hoff hdiag hle (horth m x hx) (hnorm m x hx).1
      (hnorm m x hx).2 hint hc hc'
    · have hb : b ∈ S := Or.inr ⟨x, hx, Or.inl (by rw [← neg_sub]; exact neg_mem h)⟩
      have h1 : x - t b + t b ∈ Submodule.span (RatFunc ℚ) (t '' S) :=
        add_mem (hlow h) (Submodule.subset_span ⟨b, hb, rfl⟩)
      rwa [sub_add_cancel] at h1
    · have hb : b ∈ S := Or.inr ⟨x, hx, Or.inr (by rwa [add_comm])⟩
      have h1 : x + t b - t b ∈ Submodule.span (RatFunc ℚ) (t '' S) :=
        sub_mem (hlow h) (Submodule.subset_span ⟨b, hb, rfl⟩)
      rwa [add_sub_cancel_right] at h1
  by_contra hna
  exact (linearIndependent_of_gram hG hoff hdiag).notMem_span_image (x := a) (s := S) hna (hS ha)

end PositivityRoute

end QuantumGroup
