/-
Products and translates of regular functions.
-/
import Canon.Lemmas.QuantumGroup.GTL.RegularProduct

/-!
# Products and translates of regular functions

The product of two functions regular at infinity is regular, with the sum of the residues, and so is
a translate.  The regularised products and the monodromy are multiplicative and commute with
translations.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] {ξ ξ' : ℂ → R} {a a' : R}
  {P P' : Finset ℂ} {η : ℂ}

/-- A translate of a regular function is regular. -/
theorem IsRegular.comp_sub_const (h : IsRegular ξ a P) (s : ℂ) :
    IsRegular (fun u => ξ (u - s)) a (P.image (· + s)) := by
  obtain ⟨φ, hφ, h0, hd, L, hL⟩ := h.atInfty
  set m : ℂ → ℂ := fun t => t / (1 - s * t)
  have hm : AnalyticAt ℂ m 0 := analyticAt_id.div (by fun_prop) (by simp)
  have hm0 : m 0 = 0 := by simp [m]
  have hm1 : HasDerivAt m 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).fun_div
      (((hasDerivAt_id (0 : ℂ)).const_mul s).const_sub 1) (by simp)
  refine ⟨fun u hu => (h.analytic (u - s) fun hP => hu (mem_image.2 ⟨_, hP, sub_add_cancel u s⟩)
    ).comp_of_eq (f := fun u => u - s) (by fun_prop) rfl, fun t => φ (m t),
    hφ.comp_of_eq hm hm0, by simp [hm0, h0], ?_, max (L + ‖s‖) 0, fun u hu => ?_⟩
  · have := HasDerivAt.scomp (0 : ℂ) (hm0.symm ▸ hd) hm1
    simpa [Function.comp_def] using this
  · rw [max_lt_iff] at hu
    rw [hL (u - s) (by linarith [norm_sub_norm_le u s])]
    have hu0 : u ≠ 0 := norm_pos_iff.1 hu.2
    congr 1
    simp only [m]
    field_simp

/-- The product of two regular functions is regular. -/
theorem IsRegular.mul (h : IsRegular ξ a P) (h' : IsRegular ξ' a' P') :
    IsRegular (fun u => ξ u * ξ' u) (a + a') (P ∪ P') := by
  obtain ⟨φ, hφ, h0, hd, L, hL⟩ := h.atInfty
  obtain ⟨φ', hφ', h0', hd', L', hL'⟩ := h'.atInfty
  refine ⟨fun u hu => (h.analytic u fun hP => hu (mem_union_left _ hP)).mul
    (h'.analytic u fun hP => hu (mem_union_right _ hP)), fun t => φ t * φ' t, hφ.mul hφ',
    by simp [h0, h0'], ?_, max L L', fun u hu => ?_⟩
  · simpa [h0, h0'] using hd.fun_mul hd'
  · rw [max_lt_iff] at hu
    rw [hL u hu.1, hL' u hu.2]

/-- The regularised product of a translate. -/
theorem regProd_comp_sub_const (ξ : ℂ → R) (a : R) (η s u : ℂ) :
    regProd η (fun z => ξ (z - s)) a u = regProd η ξ a (u - s) := by
  simp only [regProd, regPartial, add_sub_right_comm]

omit [NormedAlgebra ℂ R] in
/-- The window of a translate. -/
theorem window_comp_sub_const (ξ : ℂ → R) (N : ℕ) (s u : ℂ) :
    window (fun z => ξ (z - s)) N u = window ξ N (u - s) := by
  simp only [window, add_sub_right_comm]

omit [NormedAlgebra ℂ R] in
/-- Points regular for a union are regular for both sets, translated back. -/
theorem mem_regSet_of_union {Q : Finset ℂ} {s u : ℂ}
    (hu : u ∈ regSet η (P.image (· + s) ∪ Q)) : u - s ∈ regSet η P ∧ u ∈ regSet η Q :=
  ⟨fun n hn => hu n (mem_union_left _ (mem_image.2 ⟨_, hn, by ring⟩)),
    fun n hn => hu n (mem_union_right _ hn)⟩

omit [NormedAlgebra ℂ R] in
/-- Points congruent to no element of a union are so for both sets, translated back. -/
theorem mem_perSet_of_union {Q : Finset ℂ} {s u : ℂ}
    (hu : u ∈ perSet (P.image (· + s) ∪ Q)) : u - s ∈ perSet P ∧ u ∈ perSet Q :=
  ⟨fun p hp n e => hu (p + s) (mem_union_left _ (mem_image_of_mem _ hp)) n
      (by linear_combination e),
    fun p hp => hu p (mem_union_right _ hp)⟩

variable [CompleteSpace R]

/-- The regularised product of a product. -/
theorem IsRegular.regProd_mul (h : IsRegular ξ a P) (h' : IsRegular ξ' a' P')
    (hη : η = 1 ∨ η = -1) {u : ℂ} (hu : u ∈ regSet η P) (hu' : u ∈ regSet η P') :
    regProd η (fun z => ξ z * ξ' z) (a + a') u = regProd η ξ a u * regProd η ξ' a' u := by
  refine Tendsto.limUnder_eq (((h.tendsto_regProd hη hu).mul
    (h'.tendsto_regProd hη hu')).congr fun N => ?_)
  simp only [regPartial, smul_add, cexp_add, prod_mul_distrib]
  ring

/-- The monodromy of a product. -/
theorem IsRegular.monodromy_mul (h : IsRegular ξ a P) (h' : IsRegular ξ' a' P') {u : ℂ}
    (hu : u ∈ perSet P) (hu' : u ∈ perSet P') :
    monodromy (fun z => ξ z * ξ' z) u = monodromy ξ u * monodromy ξ' u :=
  Tendsto.limUnder_eq (((h.tendsto_monodromy hu).mul (h'.tendsto_monodromy hu')).congr fun N => by
    simp only [window, prod_mul_distrib])

omit [CompleteSpace R] in
/-- The regularised product depends only on the values at the translates. -/
theorem regProd_congr {u : ℂ} (hu : u ∈ regSet η P) (he : ∀ z ∉ P, ξ z = ξ' z) :
    regProd η ξ a u = regProd η ξ' a u := by
  unfold regProd
  congr 1
  funext N
  simp only [regPartial]
  congr 1
  exact prod_congr rfl fun n _ => he _ (hu n)

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
/-- The monodromy depends only on the values at the translates. -/
theorem monodromy_congr {u : ℂ} (hu : u ∈ perSet P) (he : ∀ z ∉ P, ξ z = ξ' z) :
    monodromy ξ u = monodromy ξ' u := by
  unfold monodromy
  congr 1
  funext N
  refine prod_congr rfl fun k _ => he _ ?_
  simpa using add_intCast_notMem_of_mem_perSet hu ((k : ℤ) - N)

end QuantumGroup.GTL
