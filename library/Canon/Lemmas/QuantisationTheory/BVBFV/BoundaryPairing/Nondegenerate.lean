/-
The pairing of a state with a test state of its principal part is not zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.TestStates

/-!
# The pairing is nondegenerate

For fields with disjoint supports every permutation of the fields gives the same term in the
pairing with their test state, so the pairing is a nonzero multiple of the value of the state on
the fields.

## Main results

* `QuantisationTheory.BVBFV.blockPart_eq_self`
* `QuantisationTheory.BVBFV.pairingSign_mul_gathering_comp_perm`
* `QuantisationTheory.BVBFV.kernelsProduct_testKernel`
* `QuantisationTheory.BVBFV.coeff_pairing_testState`
* `QuantisationTheory.BVBFV.exists_pairing_ne_zero`
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ}

/-- A form with the scaling of the multidegree `deg` is its part of that multidegree. -/
theorem blockPart_eq_self {D : ℕ} {deg : Fin k → ℕ} {a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ}
    (ha : ∀ (c : Fin k → ℝ) (v : Fin D → PowerVector n k),
      a (fun i r => c r • v i r) = (∏ r, c r ^ deg r) * a v) :
    blockPart deg a = a := by
  classical
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hexp : a v = ∑ g : Fin D → Fin k, a fun i => blockProjection (g i) (v i) := by
    have hv : v = fun i => ∑ r, blockProjection r (v i) := funext fun i => by
      simp only [blockProjection_apply]
      exact (Finset.univ_sum_single (v i)).symm
    conv_lhs => rw [hv]
    exact a.toMultilinearMap.map_sum fun i r => blockProjection r (v i)
  rw [blockPart_apply, hexp]
  refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
  rw [mem_blockChoices, not_forall] at hg
  obtain ⟨r, hr⟩ := hg
  set c : Fin k → ℝ := Function.update (fun _ => 1) r 2
  have h1 : (fun i s => c s • blockProjection (g i) (v i) s) =
      fun i => c (g i) • blockProjection (g i) (v i) := funext fun i => funext fun s => by
    rw [Pi.smul_apply, blockProjection_apply]
    by_cases hs : s = g i
    · subst hs; rfl
    · simp [hs]
  have h2 : ∏ i, c (g i) = (2 : ℝ) ^ (Finset.univ.filter fun i => g i = r).card := by
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : g i = r <;> simp [c, hi]
  have h3 : ∏ s, c s ^ deg s = (2 : ℝ) ^ deg r := by
    rw [Finset.prod_eq_single r (fun s _ hs => by simp [c, hs]) (by simp)]
    simp [c]
  have h := ha c fun i => blockProjection (g i) (v i)
  rw [h1, show a (fun i => c (g i) • blockProjection (g i) (v i)) =
    (∏ i, c (g i)) * a (fun i => blockProjection (g i) (v i)) from
      a.toMultilinearMap.map_smul_univ _ _, h2, h3] at h
  rcases mul_eq_mul_right_iff.1 h with h4 | h4
  · exact absurd (Nat.pow_right_injective le_rfl (by exact_mod_cast h4)) hr
  · exact h4

/-- **The sign of Wick's rule with that of gathering** is the same for permuted fields. -/
theorem pairingSign_mul_gathering_comp_perm (b : Fin k → Bool) (q : Fin k → Fin (n + 1))
    (π : Equiv.Perm (Fin k)) :
    pairingSign n (fun a => b (π a)) (fun a => q (π a)) *
        (-1) ^ gatheringExponent n (fun a => q (π a)) =
      pairingSign n b q * (-1) ^ gatheringExponent n q := by
  let f : Fin k → ℤ := fun a => pairingParity n (b a) (q a) * (1 + (q a : ℕ)) +
    (if b a then (n : ℤ) else 0) + (q a : ℕ) * ((n : ℤ) - (q a : ℕ))
  let h : Fin k → Fin k → ℤ := fun a a' => pairingParity n (b a) (q a) * pairingParity n (b a') (q a') +
    ((n : ℤ) - (q a : ℕ)) * (q a' : ℕ) + (q a : ℕ) * ((n : ℤ) - (q a' : ℕ))
  have key : ∀ σ : Equiv.Perm (Fin k),
      pairingSign n (fun a => b (σ a)) (fun a => q (σ a)) *
          (-1) ^ gatheringExponent n (fun a => q (σ a)) =
        ((((∑ a, f (σ a)) +
          ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), h (σ a) (σ a')).negOnePow : ℤˣ) :
            ℤ) := fun σ => by
    simp only [pairingSign, interleavingSign]
    rw [← Int.cast_negOnePow_natCast]
    simp only [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 3
    have hle : ∀ a, ((n - (q (σ a) : ℕ) : ℕ) : ℤ) = (n : ℤ) - (q (σ a) : ℕ) := fun a =>
      Nat.cast_sub (Nat.lt_succ_iff.1 (q (σ a)).isLt)
    simp only [gatheringExponent, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hle, f, h,
      Finset.sum_add_distrib]
    ring
  have hid := key 1
  simp only [Equiv.Perm.coe_one, id_eq] at hid
  rw [key π, hid, Equiv.sum_comp π f, sum_lt_comp_perm h (fun a a' => by simp only [h]; ring) π]

/-- The sign of Wick's rule is not zero. -/
theorem pairingSign_ne_zero (b : Fin k → Bool) (q : Fin k → Fin (n + 1)) :
    pairingSign n b q ≠ 0 :=
  mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) (Int.cast_ne_zero.2 (Units.ne_zero _))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N}

omit [IsManifold (𝓡 n) ∞ N] in
/-- Fields at their points scale with their degrees. -/
theorem wedgeValue_fieldFactors_scale {q : Fin k → ℕ}
    (β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ) (y : Fin k → N)
    (c : Fin k → ℝ) {m : ℕ} (v : Fin m → PowerVector n k) :
    wedgeValue (fieldFactors β y) (fun i r => c r • v i r) =
      (∏ r, c r ^ q r) * wedgeValue (fieldFactors β y) v := by
  show wedgeValue (fieldFactors β y) (blockScale c ∘ v) = _
  let L := List.finRange k
  let f : Fin k → HomForm (PowerVector n k) := fun a => ⟨q a,
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a)]→L[ℝ] ℝ from β a (y a)).compContinuousLinearMap
      (ContinuousLinearMap.proj a)⟩
  have hfac : fieldFactors β y = L.map f := List.ofFn_eq_map
  rw [hfac, ← _root_.BVBFV.wedgeValue_map_comp, List.map_map]
  have hmap : L.map ((fun a => a.comp (blockScale c)) ∘ f) = L.map fun a =>
      (⟨q a, (c a ^ q a) • (f a).2⟩ : HomForm (PowerVector n k)) :=
    List.map_congr_left fun a _ => by
      refine congrArg (Sigma.mk (q a)) ?_
      refine ((isBlockForm_proj a (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a)]→L[ℝ] ℝ from
        β a (y a))) c).trans ?_
      rw [Finset.prod_eq_single a (fun s _ hs => by simp [hs]) (by simp), Pi.single_eq_same]
  have hsmul := _root_.BVBFV.wedgeValue_map_smul L (d := q) (fun a => c a ^ q a)
    (fun a => (f a).2) [] v
  simp only [List.append_nil] at hsmul
  rw [hmap, hsmul, show (L.map fun a => c a ^ q a).prod = ∏ r, c r ^ q r by
    rw [← List.ofFn_eq_map, List.prod_ofFn]]

/-- **The product of a kernel with a combination of products of permuted fields.** -/
theorem kernelsProduct_testKernel {b : Fin k → Bool} {i : Fin k → ι} {q : Fin k → Fin (n + 1)}
    (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))) {J : ℕ}
    (π : Fin J → Equiv.Perm (Fin k)) {b' : Fin k → Bool} {q' : Fin k → Fin (n + 1)} {C : Fin J → ℂ}
    (hC : ∀ j, C j ≠ 0 → b' = (fun a => b (π j a)) ∧ q' = fun a => q (π j a))
    (κ : ComplexKernel n N k) (x : Fin 0 → Empty) (y : Fin k → N)
    (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    kernelsProduct κ (combinedKernel (fun _ => ∑ a, (q a : ℕ)) (fun j => permutedForm β (π j))
        aPartᶜ (fun a => !b' a) (fun r => n - ((q' r).rev : ℕ)) C) x y v =
      (-1) ^ ((k * n - ∑ a, (q a : ℕ)) * ∑ a, (q a : ℕ)) * ∑ j, C j *
        kernelPairing (fieldFactors fun a => (β (π j a)).1) κ x y v := by
  classical
  set Q := ∑ a, (q a : ℕ)
  set deg : Fin k → ℕ := fun r => n - ((q' r).rev : ℕ)
  have hdeg : deg = fun r => (q' r : ℕ) := funext fun r => by
    have := (q' r).isLt
    simp only [deg, Fin.val_rev]
    omega
  have hQ : ∀ j, C j ≠ 0 → ∑ r, deg r = Q := fun j hj => by
    rw [hdeg, (hC j hj).2]
    exact Equiv.sum_comp (π j) fun a => (q a : ℕ)
  -- one part of the kernel against one product of permuted fields
  have hone : ∀ j, C j ≠ 0 → ∀ t : PowerVector n k [⋀^Fin κ.1]→L[ℝ] ℝ,
      partsIndicator aPartᶜ (fun a => !b' a) y *
          wedgeValue [(⟨Q, blockPart deg (permutedForm β (π j) y)⟩ : HomForm (PowerVector n k)),
            ⟨κ.1, t⟩] (fun r => (v r).2) =
        wedgeValue (fieldFactors (fun a => (β (π j a)).1) y ++
          [(⟨κ.1, t⟩ : HomForm (PowerVector n k))]) fun r => (v r).2 := fun j hj t => by
    obtain ⟨hb', hq'⟩ := hC j hj
    have hd : degreeSum (fieldFactors (fun a => (β (π j a)).1) y) = Q :=
      (degreeSum_ofFn _).trans (Equiv.sum_comp (π j) fun a => (q a : ℕ))
    have hself : blockPart deg (permutedForm β (π j) y) = permutedForm β (π j) y := by
      refine blockPart_eq_self fun c w => ?_
      simp only [permutedForm, wedgeForm_apply]
      rw [wedgeValue_fieldFactors_scale, hdeg, hq']
      rfl
    have happ := wedgeValue_append_wedgeForm (fieldFactors (fun a => (β (π j a)).1) y) hd
      [(⟨κ.1, t⟩ : HomForm (PowerVector n k))] fun r => (v r).2
    simp only [List.cons_append, List.nil_append] at happ
    rw [hself, wedgeValue_swap, partsIndicator_compl]
    erw [happ]
    rw [wedgeValue_kernel_left, hd, ← mul_left_comm]
    have h := partsIndicator_mul_wedgeValue (b := b') (β := fun a => (β (π j a)).1)
      (fun a z hz => (β (π j a)).2.2 z (by rw [hb'] at hz; exact hz)) y
      [(⟨κ.1, t⟩ : HomForm (PowerVector n k))] fun r => (v r).2
    rw [wedgeValue_kernel_left, hd, ← mul_left_comm] at h
    simpa [mul_comm] using h
  have hpart : ∀ (s : Fin J → ℝ), (∀ j, C j = 0 → s j = 0) →
      ∀ t : PowerVector n k [⋀^Fin κ.1]→L[ℝ] ℝ,
      wedgeValue [(⟨∑ r, deg r, combinedPart (fun _ => Q) (fun j => permutedForm β (π j)) aPartᶜ
          (fun a => !b' a) deg s y⟩ : HomForm (PowerVector n k)), ⟨κ.1, t⟩] (fun r => (v r).2) =
        ∑ j, s j * wedgeValue (fieldFactors (fun a => (β (π j a)).1) y ++
          [(⟨κ.1, t⟩ : HomForm (PowerVector n k))]) fun r => (v r).2 := fun s hs t => by
    refine (wedgeValue_combinedPart _ _ _ _ _ s y [] [⟨κ.1, t⟩] _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : C j = 0
    · simp [hs j hj]
    · rw [mul_left_comm]
      exact congrArg (s j * ·) (hone j hj t)
  -- the fields in front of the other kernel, and behind it
  let A : Fin J → ℂ := fun j =>
    (wedgeValue (fieldFactors (fun a => (β (π j a)).1) y ++
        [(⟨κ.1, κ.2.1 y⟩ : HomForm (PowerVector n k))]) (fun r => (v r).2) : ℂ) +
      Complex.I * (wedgeValue (fieldFactors (fun a => (β (π j a)).1) y ++
        [(⟨κ.1, κ.2.2 y⟩ : HomForm (PowerVector n k))]) fun r => (v r).2 : ℂ)
  have hA : ∀ j, A j = (-1 : ℂ) ^ (κ.1 * Q) *
      kernelPairing (fieldFactors fun a => (β (π j a)).1) κ x y v := fun j => by
    rw [kernelPairing_eq_append, show degreeSum (fieldFactors (fun a => (β (π j a)).1) y) = Q from
      (degreeSum_ofFn _).trans (Equiv.sum_comp (π j) fun a => (q a : ℕ)), ← mul_assoc, ← mul_pow]
    simp [A]
  rw [kernelsProduct_comm]
  have hswap : kernelsProduct (combinedKernel (fun _ => Q) (fun j => permutedForm β (π j))
      aPartᶜ (fun a => !b' a) deg C) κ x y v = (leftSign n deg : ℂ) * ∑ j, C j * A j := by
    simp only [kernelsProduct, kernelPairing, combinedKernel,
      hpart (fun j => leftSign n deg * (C j).re) (fun j hj => by simp [hj]),
      hpart (fun j => leftSign n deg * (C j).im) (fun j hj => by simp [hj]), A]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← Complex.re_add_im (C j)]
    ring
  rw [hswap]
  by_cases hC0 : ∀ j, C j = 0
  · simp [hC0]
  obtain ⟨j₀, hj₀⟩ := not_forall.1 hC0
  rw [show (combinedKernel (fun _ => Q) (fun j => permutedForm β (π j)) aPartᶜ
    (fun a => !b' a) deg C).1 = Q from hQ j₀ hj₀]
  by_cases hk : κ.1 + Q = k * n
  · have hsign : (leftSign n deg : ℂ) = (-1) ^ (κ.1 * Q) := by
      have hc : ∑ r, (n - deg r) = κ.1 := by
        have h := hQ j₀ hj₀
        rw [Finset.sum_tsub_distrib _ fun r _ => by simp only [deg]; omega, h]
        simp
        omega
      simp [leftSign, hQ j₀ hj₀, hc, mul_comm]
    simp only [hA]
    have h1 : (-1 : ℂ) ^ (κ.1 * Q) * (-1) ^ (κ.1 * Q) = 1 := by rw [← mul_pow]; norm_num
    rw [hsign, show k * n - Q = κ.1 by omega]
    generalize (-1 : ℂ) ^ (κ.1 * Q) = sg at h1 ⊢
    rw [← mul_assoc, h1, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · have hA0 : ∀ j, A j = 0 := fun j => by
      have h : ∀ t : PowerVector n k [⋀^Fin κ.1]→L[ℝ] ℝ,
          wedgeValue (fieldFactors (fun a => (β (π j a)).1) y ++
            [(⟨κ.1, t⟩ : HomForm (PowerVector n k))]) (fun r => (v r).2) = 0 := fun t =>
        wedgeValue_of_degreeSum_ne (fun he => hk (by
          rw [degreeSum_fieldFactors_append] at he
          rw [show ∑ a, (oneLetter (b (π j a)) (i (π j a)) (q (π j a))).2.2 = Q from
            Equiv.sum_comp (π j) fun a => (q a : ℕ)] at he
          simp only [zero_mul, zero_add] at he
          omega)) _
      simp [A, h]
    have hz : ∀ j, kernelPairing (fieldFactors fun a => (β (π j a)).1) κ x y v = 0 := fun j => by
      simpa [hA0 j] using (hA j).symm
    simp [hz, hA0]

variable [T2Space N] [CompactSpace N]

/-- **The pairing of a state with a test state** of fields with disjoint supports is the value of
the state on the fields, times the weight and the signs of Wick's rule, of gathering the fields
and of the two kernels. -/
theorem coeff_pairing_testState [Fintype ι] (hn : 1 ≤ n) (hA : IsClopen aPart)
    {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) {b : Fin k → Bool} {i : Fin k → ι}
    {q : Fin k → Fin (n + 1)} (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a)))
    (hβ : ∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) {z : ℕ → LaurentSeries ℂ}
    (hpair : IsDegreePairing aPart oN F (testState oN b i β) z) (e₁ : ℤ) :
    (z k).coeff (e₁ + k) = (Complex.I * (-1) ^ (n + 1)) ^ k *
      (pairingSign n b q * (-1) ^ gatheringExponent n q *
        (-1) ^ ((k * n - ∑ a, (q a : ℕ)) * ∑ a, (q a : ℕ))) *
      (F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩)).coeff e₁ := by
  classical
  set w : Fin k → (boundarySpace n N ι aPart).Point := fun a =>
    ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩
  obtain ⟨κ, κ', hk, -, hz⟩ := hpair k
  have hμ := isPrincipalKernel_testState oN hn hA β
  let P := Fintype.equivFin (Equiv.Perm (Fin k))
  set Q := ∑ a, (q a : ℕ)
  set sgn : ℂ := (-1) ^ ((k * n - Q) * Q) with hsgn
  let W : Equiv.Perm (Fin k) → ℂ := fun π =>
    pairingSign n (fun a => b (π a)) (fun a => q (π a)) * sgn *
      (permutationSign n b q π * (-1) ^ gatheringExponent n (fun a => q (π a)))
  let KP : Equiv.Perm (Fin k) → ℤ → (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun π e =>
    kernelPairing (fieldFactors fun a => (β (π a)).1)
      (κ (fun a => b (π a)) (fun a => i (π a)) (fun a => q (π a)) e)
  have hint : ∀ π e, IsConfigurationIntegrable (emptyOrientation n) oN (KP π e) ∧
      configurationIntegral (emptyOrientation n) oN (KP π e) =
        permutationSign n b q π * (F (List.ofFn w)).coeff e := fun π e => by
    obtain ⟨hi, hv⟩ := (hk (fun a => b (π a)) (fun a => i (π a)) (fun a => q (π a)) e).1.2.2.2
      fun a => β (π a)
    refine ⟨hi, (hv fun a a' haa y => hβ _ _ (π.injective.ne haa) y).symm.trans ?_⟩
    have hperm := apply_ofFn_eq_permutation F (fun pre post x y => hF.1.2.2 pre post x y)
      (fun a => w (π a)) π
    rw [show (fun a => w (π (π.symm a))) = w from funext fun a => by rw [Equiv.apply_symm_apply]]
      at hperm
    refine (congrArg (fun l => HahnSeries.coeff l e) hperm).trans ?_
    rw [← map_intCast (HahnSeries.C (Γ := ℤ)), HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      smul_eq_mul]
    refine congrArg (· * _) (congrArg (fun u : ℤˣ => (((u : ℤ)) : ℂ)) ?_)
    exact negOnePow_permutationExponent_congr π fun a =>
      (cast_degree_eq_pairingParity (b (π a)) (q (π a))).1
  -- the integrand in one order of the two series
  have hI : ∀ (i' : Fin k → ι) (e e' : ℤ),
      configurationIntegral (emptyOrientation n) oN (fun x y v =>
        ∑ b' : Fin k → Bool, ∑ q' : Fin k → Fin (n + 1),
          pairingSign n b' q' * kernelsProduct (κ b' i' q' e) (κ' b' i' q' e') x y v) =
      ∑ π : Equiv.Perm (Fin k), (if e' = 0 ∧ i' = (fun a => i (π a)) then W π else 0) *
        (permutationSign n b q π * (F (List.ofFn w)).coeff e) := fun i' e e' => by
    let Φ : (Fin 0 → Empty) → (Fin k → N) →
        (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun x y v =>
      ∑ π : Equiv.Perm (Fin k),
        (if e' = 0 ∧ i' = (fun a => i (π a)) then W π else 0) * KP π e x y v
    have hint' : ∀ π : Equiv.Perm (Fin k), IsConfigurationIntegrable (emptyOrientation n) oN
        (fun x y v => (if e' = 0 ∧ i' = (fun a => i (π a)) then W π else 0) * KP π e x y v) :=
      fun π => Supplements.isConfigurationIntegrable_const_mul _ (hint π e).1
    have hΦ : ∀ (x : Fin 0 → Empty) (y : Fin k → N), Injective y →
        ∀ v, (∑ b' : Fin k → Bool, ∑ q' : Fin k → Fin (n + 1),
          pairingSign n b' q' * kernelsProduct (κ b' i' q' e) (κ' b' i' q' e') x y v) = Φ x y v := by
      intro x y hy v
      have hstep : ∀ b' q', pairingSign n b' q' *
          kernelsProduct (κ b' i' q' e) (κ' b' i' q' e') x y v =
          ∑ π : Equiv.Perm (Fin k), if b' = (fun a => b (π a)) ∧ q' = (fun a => q (π a)) then
            (if e' = 0 ∧ i' = (fun a => i (π a)) then W π else 0) * KP π e x y v else 0 := by
        intro b' q'
        rw [PrincipalKernel.kernelsProduct_eq_of_injective hA (hk b' i' q' e).1 (hk b' i' q' e).1
          (hk b' i' q' e').2 (hμ b' i' q' e') x hy v,
          kernelsProduct_testKernel β (fun j => P.symm j) (fun j hj => by
            unfold testCoefficient at hj
            split_ifs at hj with hm
            · exact ⟨hm.2.1, hm.2.2.2⟩
            · exact absurd rfl hj) _ x y v,
          Finset.mul_sum, Finset.mul_sum, ← P.symm.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hm : b' = (fun a => b (P.symm j a)) ∧ q' = fun a => q (P.symm j a)
        · rw [if_pos hm]
          obtain ⟨rfl, rfl⟩ := hm
          by_cases hm' : e' = 0 ∧ i' = fun a => i (P.symm j a)
          · obtain ⟨rfl, rfl⟩ := hm'
            rw [if_pos ⟨rfl, rfl⟩, testCoefficient, if_pos ⟨rfl, rfl, rfl, rfl⟩]
            simp only [W, KP, hsgn]
            ring
          · rw [if_neg hm', testCoefficient, if_neg fun h => hm' ⟨h.1, h.2.2.1⟩]
            ring
        · rw [if_neg hm, testCoefficient, if_neg fun h => hm ⟨h.2.1, h.2.2.2⟩]
          ring
      simp only [hstep]
      rw [Finset.sum_comm_cycle]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_eq_single (fun a => b (π a))]
      · rw [Finset.sum_eq_single (fun a => q (π a))]
        · simp
        · exact fun q' _ hq' => if_neg fun h => hq' h.2
        · exact fun h => absurd (Finset.mem_univ _) h
      · exact fun b' _ hb' => Finset.sum_eq_zero fun q' _ => if_neg fun h => hb' h.1
      · exact fun h => absurd (Finset.mem_univ _) h
    calc configurationIntegral (emptyOrientation n) oN _
        = configurationIntegral (emptyOrientation n) oN Φ :=
          (configurationIntegral_congr fun x y _ hy _ v => hΦ x y hy v).2
      _ = ∑ π : Equiv.Perm (Fin k), configurationIntegral (emptyOrientation n) oN fun x y v =>
          (if e' = 0 ∧ i' = (fun a => i (π a)) then W π else 0) * KP π e x y v :=
          (configurationIntegral_finsetSum _ _ fun π _ => hint' π).2
      _ = _ := Finset.sum_congr rfl fun π _ =>
          (Supplements.configurationIntegral_const_mul _ _).trans (congrArg _ (hint π e).2)
  set K : ℂ := pairingSign n b q * (-1) ^ gatheringExponent n q * sgn
  have hW : ∀ π, W π * permutationSign n b q π = K := fun π => by
    have hsq : permutationSign n b q π * permutationSign n b q π = 1 := by
      rw [permutationSign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    simp only [W, K, ← pairingSign_mul_gathering_comp_perm b q π]
    linear_combination (pairingSign n (fun a => b (π a)) (fun a => q (π a)) * sgn *
      (-1) ^ gatheringExponent n (fun a => q (π a))) * hsq
  have hsum : ∑ i' : Fin k → ι, ∑ᶠ e₂ : ℤ, configurationIntegral (emptyOrientation n) oN
        (fun x y v => ∑ b' : Fin k → Bool, ∑ q' : Fin k → Fin (n + 1), pairingSign n b' q' *
          kernelsProduct (κ b' i' q' e₂) (κ' b' i' q' (e₁ + k - e₂ - k)) x y v) =
      (k.factorial : ℂ) * (K * (F (List.ofFn w)).coeff e₁) := by
    simp only [hI]
    have hone : ∀ i' : Fin k → ι, ∑ᶠ e₂ : ℤ, ∑ π : Equiv.Perm (Fin k),
        (if e₁ + k - e₂ - k = 0 ∧ i' = (fun a => i (π a)) then W π else 0) *
          (permutationSign n b q π * (F (List.ofFn w)).coeff e₂) =
        ∑ π : Equiv.Perm (Fin k), (if i' = (fun a => i (π a)) then
          K * (F (List.ofFn w)).coeff e₁ else 0) := fun i' => by
      rw [finsum_eq_single _ e₁ fun e₂ he₂ => Finset.sum_eq_zero fun π _ => by
        rw [if_neg fun h => he₂ (by omega), zero_mul]]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hi : i' = fun a => i (π a)
      · rw [if_pos ⟨by omega, hi⟩, if_pos hi, ← mul_assoc, hW]
      · rw [if_neg fun h => hi h.2, if_neg hi, zero_mul]
    rw [Finset.sum_congr rfl fun i' _ => hone i', Finset.sum_comm]
    simp [Fintype.card_perm]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [hz, hsum, ← mul_assoc, div_mul_cancel₀ _ hk0, ← mul_assoc]

/-- **A state is paired nontrivially** with a test state of fields of its principal part. -/
theorem exists_pairing_ne_zero [Fintype ι] (hn : 1 ≤ n) (hA : IsClopen aPart)
    {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) {b : Fin k → Bool} {i : Fin k → ι}
    {q : Fin k → Fin (n + 1)} (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a)))
    (hβ : ∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0)
    (hne : F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩) ≠ 0) :
    ∃ G ∈ stateSpace ι aPartᶜ Empty Empty.elim oN, ∃ z, z k ≠ 0 ∧
      IsDegreePairing aPart oN F G z := by
  refine ⟨testState oN b i β, testState_mem_stateSpace oN hn hA b i β, ?_⟩
  obtain ⟨z, hpair⟩ := exists_isDegreePairing hA hF (testState_mem_stateSpace oN hn hA b i β)
  refine ⟨z, fun hz => hne (HahnSeries.ext (funext fun e => ?_)), hpair⟩
  have h := coeff_pairing_testState hn hA hF β hβ hpair e
  rw [hz, HahnSeries.coeff_zero] at h
  refine ((mul_eq_zero.1 h.symm).resolve_left ?_).trans HahnSeries.coeff_zero.symm
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero
    (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))) (mul_ne_zero (mul_ne_zero
      (pairingSign_ne_zero b q) (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
      (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))

end QuantisationTheory.BVBFV

end
