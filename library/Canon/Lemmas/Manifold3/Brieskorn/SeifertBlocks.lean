/-
Brieskorn manifolds have Seifert blocks.
-/
import Canon.Lemmas.Manifold3.Brieskorn.Torus

/-!
# Brieskorn manifolds have Seifert blocks

For pairwise coprime exponents `p i ≥ 2` the link of `z₀^p₀ + z₁^p₁ + z₂^p₂ = 0`, with the
orientation of a link, has Seifert blocks of the multiplicities `p i` and slopes `α i / p i` of
sum `-1 / (p₀ p₁ p₂)`.

## Main results

* `Manifold3.exists_seifertBlocks_of_isBrieskornManifold`
* `Manifold3.IsBrieskornManifold.compactSpace`, `Manifold3.IsBrieskornManifold.t2Space`
-/

open scoped Manifold ContDiff Topology
open Module Complex Set Filter Function Metric
open Manifold3.SeifertBlocks (flatten unflatten flatCircle domain ring)

noncomputable section

namespace Manifold3

variable {p : Fin 3 → ℕ} {u : Fin 3 → ℤ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A Brieskorn manifold is compact: its image is closed in the unit sphere. -/
theorem IsBrieskornManifold.compactSpace (h : IsBrieskornManifold p M o) : CompactSpace M := by
  obtain ⟨-, F, hF, hrange, -⟩ := h
  have hclosed : IsClosed (brieskornLink p) :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  have hc : IsCompact (brieskornLink p) :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 3)) 1).of_isClosed_subset hclosed fun z hz => by
      simpa using hz.1
  rw [← hrange, ← image_univ] at hc
  exact ⟨hF.isEmbedding.isInducing.isCompact_iff.2 hc⟩

/-- A Brieskorn manifold is Hausdorff. -/
theorem IsBrieskornManifold.t2Space (h : IsBrieskornManifold p M o) : T2Space M := by
  obtain ⟨-, F, hF, -, -⟩ := h
  exact hF.isEmbedding.t2Space

/-- Two circles around ends with a common point. -/
theorem ring_eq_ring {i j : Fin 3} {s s' χ χ' : ℝ} (h : ring i s χ = ring j s' χ') :
    i = j ∧ s = s' ∧ ∃ l : ℤ, χ - χ' = l * (2 * Real.pi) := by
  have hn : ∀ (k : Fin 3) (v ψ : ℝ), SeifertBlocks.NearEnd k (ring k v ψ) := by
    intro k v ψ
    obtain ⟨hR, -⟩ := SeifertBlocks.outerRadius_mem v
    obtain ⟨hρ, -⟩ := SeifertBlocks.innerRadius_mem v
    fin_cases k <;> simp [SeifertBlocks.NearEnd, ring, Complex.norm_exp, abs_of_pos hρ, abs_of_pos
      (show 0 < SeifertBlocks.outerRadius v by linarith), SeifertBlocks.eight_mul_innerRadius_sq_lt,
      SeifertBlocks.lt_seven_mul_outerRadius_sq]
  obtain rfl : i = j := by
    have h' := hn j s' χ'
    rw [← h] at h'
    exact (hn i s χ).eq h'
  refine ⟨rfl, ?_⟩
  have key : ∀ {R : ℝ → ℝ}, (∀ v, 0 < R v) → Injective R → ∀ {ε : ℤ}, ε ^ 2 = 1 →
      (R s : ℂ) * cexp ((ε : ℂ) * (χ : ℂ) * I) = (R s' : ℂ) * cexp ((ε : ℂ) * (χ' : ℂ) * I) →
        s = s' ∧ ∃ l : ℤ, χ - χ' = l * (2 * Real.pi) := by
    intro R hR hinj ε hε he
    have h1 := congrArg (‖·‖) he
    simp [abs_of_pos (hR _), Complex.norm_exp] at h1
    obtain rfl := hinj h1
    refine ⟨rfl, ?_⟩
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (ofReal_ne_zero.2 (hR s).ne') he)
    refine ⟨ε * m, ?_⟩
    have h2 := congrArg Complex.im hm
    simp at h2
    have hε' : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast hε
    push_cast
    linear_combination (ε : ℝ) * h2 - (χ - χ') * hε'
  have hi : ∀ v, 0 < SeifertBlocks.innerRadius v := fun v => (SeifertBlocks.innerRadius_mem v).1
  have hi' := SeifertBlocks.strictMono_innerRadius.injective
  fin_cases i <;> simp [ring] at h
  · exact key (fun v => lt_trans (by norm_num) (SeifertBlocks.outerRadius_mem v).1)
      SeifertBlocks.strictAnti_outerRadius.injective (ε := 1) (by norm_num) (by simpa using h)
  · exact key hi hi' (ε := -1) (by norm_num) (by simpa using h)
  · exact key hi hi' (ε := -1) (by norm_num) (by simpa using h)

variable [Nonempty M] {F : M → EuclideanSpace ℂ (Fin 3)} (hu : ∑ i, u i * brieskornWeight p i = 1)
  (hp : ∀ i, 2 ≤ p i)
  (hrange : range F = brieskornLink p)

include hp in
omit [TopologicalSpace M] [Nonempty M] in
/-- The exponents are positive. -/
theorem exponent_pos (i : Fin 3) : 0 < p i := by linarith [hp i]

include hu hp hrange in
omit [TopologicalSpace M] in
/-- A core is off the coordinates and off the other cores. -/
theorem coreMap_lift_ne {i : Fin 3} (t : ℝ) {z : EuclideanSpace ℂ (Fin 3)} (hz : z ∈ surfaceCone p)
    (hzi : z i ≠ 0) :
    brieskornLift p F (coreMap p u i (t, 0)) ≠ brieskornLift p F z := by
  intro h
  obtain ⟨r, hr⟩ := (brieskornLift_eq_iff (exponent_pos hp) hrange
    (coreMap_mem hu (exponent_pos hp) (x := (t, (0 : ℂ))) ⟨mem_univ _, mem_ball_self one_pos⟩)
      hz).1 h
  exact hzi (by rw [hr]; simp)

include hu hp hrange in
omit [TopologicalSpace M] in
/-- Two points of one core. -/
theorem coreMap_lift_eq_iff (i : Fin 3) (t t' : ℝ) :
    brieskornLift p F (coreMap p u i (t, 0)) = brieskornLift p F (coreMap p u i (t', 0)) ↔
      ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  have hp0 := exponent_pos hp
  have hc : ∀ s : ℝ, coreCoord p i (s, 0) = 0 := fun s => by
    simp [coreCoord, zero_pow (hp0 i).ne']
  have hmem : ∀ s : ℝ, ((s, 0) : ℝ × ℂ) ∈ coreDomain := fun s =>
    ⟨mem_univ _, mem_ball_self one_pos⟩
  rw [brieskornLift_eq_iff hp0 hrange (coreMap_mem hu hp0 (hmem t)) (coreMap_mem hu hp0 (hmem t'))]
  have hj : ∀ (r : ℝ) (j : Fin 3), weightScale (brieskornWeight p) (r : ℂ)
      (coreMap p u i (t, 0)) j = cexp ((brieskornWeight p j : ℂ) * r +
        -(coreTwist p u i j : ℂ) * t * I) * ((if i = j then 0 else 1) * endFactor p u i j 0) := by
    intro r j
    simp [hc, Complex.exp_add, mul_assoc]
  constructor
  · rintro ⟨r, hr⟩
    have hm : ∀ j, i ≠ j → ∃ m : ℤ, (coreTwist p u i j : ℝ) * (t - t') = m * (2 * Real.pi) := by
      intro j hij
      have h := congrArg (fun z : (EuclideanSpace ℂ (Fin 3)) => z j) hr
      simp only [hj, coreMap_apply, hc, if_neg hij, mul_one, one_mul] at h
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (mul_right_cancel₀ (endFactor_ne_zero i j (by simp)) h)
      refine ⟨m, ?_⟩
      have := congrArg Complex.im hm
      simp at this
      linear_combination this
    have h1 : i ≠ i + 1 := (show ∀ k : Fin 3, k ≠ k + 1 by decide) i
    have h2 : i ≠ i + 2 := (show ∀ k : Fin 3, k ≠ k + 2 by decide) i
    obtain ⟨m, hm1⟩ := hm _ h1
    obtain ⟨n, hm2⟩ := hm _ h2
    rw [(coreTwist_succ hu hp0 i).1] at hm1
    rw [(coreTwist_succ hu hp0 i).2] at hm2
    push_cast at hm1 hm2
    refine ⟨(u i * p (i + 1) + u (i + 1) * p i) * m + u (i + 2) * p i * n, ?_⟩
    have hu' := congrArg (Int.cast : ℤ → ℝ) hu
    revert hm1 hm2 hu'
    fin_cases i <;> simp [Fin.sum_univ_three, brieskornWeight] <;> intro hm1 hm2 hu'
    · linear_combination ((u 0 : ℝ) * p 1 + u 1 * p 0) * hm1 + ((u 2 : ℝ) * p 0) * hm2 -
        (t - t') * hu'
    · linear_combination ((u 1 : ℝ) * p 2 + u 2 * p 1) * hm1 + ((u 0 : ℝ) * p 1) * hm2 -
        (t - t') * hu'
    · linear_combination ((u 2 : ℝ) * p 0 + u 0 * p 2) * hm1 + ((u 1 : ℝ) * p 2) * hm2 -
        (t - t') * hu'
  · rintro ⟨k, hk⟩
    refine ⟨0, ?_⟩
    ext j
    rw [hj, coreMap_apply, hc, map_zero, mul_assoc]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨coreTwist p u i j * k, ?_⟩
    have hk' := congrArg (Complex.ofReal : ℝ → ℂ) hk
    push_cast at hk' ⊢
    linear_combination ((coreTwist p u i j : ℂ) * I) * hk'

include hu hp hrange in
omit [TopologicalSpace M] in
/-- Every point is in the coordinates or on a core. -/
theorem exists_eq_sectionPoint_or_core (hinj : Injective F) (x : M) :
    (∃ y ∈ sectionDomain, sectionPoint p u F y = x) ∨
      ∃ i t, brieskornLift p F (coreMap p u i (t, 0)) = x := by
  have hp0 := exponent_pos hp
  have hz : F x ∈ brieskornLink p := hrange ▸ mem_range_self x
  have hz' : F x ∈ surfaceCone p := ⟨fun h => by simpa [h] using hz.1, hz.2⟩
  set z := F x with hzdef
  have hfin : ∀ {v : EuclideanSpace ℂ (Fin 3)} (L : ℂ), v ∈ surfaceCone p → weightScale
      (brieskornWeight p) L v = z →
      brieskornLift p F (weightScale (brieskornWeight p) ((L.im : ℂ) * I) v) = x := by
    intro v L hv he
    rw [← brieskornLift_map hp0 hrange hinj x, ← hzdef, brieskornLift_eq_iff hp0 hrange
      (weightScale_mem_surfaceCone _ hv) hz']
    exact ⟨L.re, by rw [weightScale_weightScale, Complex.re_add_im, he]⟩
  by_cases hall : ∀ j, z j ≠ 0
  · left
    set ζ := -(z 1 ^ p 1) / z 0 ^ p 0
    have h0 : z 0 ^ p 0 ≠ 0 := pow_ne_zero _ (hall 0)
    have hsum := hz.2
    rw [Fin.sum_univ_three] at hsum
    have hζ1 : 1 - ζ = -(z 2 ^ p 2) / z 0 ^ p 0 := by
      simp only [ζ]
      field_simp
      linear_combination hsum
    have hζ : ζ ∈ ({0, 1}ᶜ : Set ℂ) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (hall 1))) h0, fun h => ?_⟩
      exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (hall 2))) h0 (by rw [← hζ1, h, sub_self])
    set σ := brieskornSection p u ζ
    set q : Fin 3 → ℂ := fun j => z j / σ j
    have hq : ∀ j, q j ≠ 0 := fun j => div_ne_zero (hall j) (brieskornSection_ne_zero hζ j)
    have hpow : ∀ j, q j ^ p j = q 0 ^ p 0 := by
      intro j
      have hS : ∀ k, σ k ^ p k ≠ 0 := fun k => pow_ne_zero _ (brieskornSection_ne_zero hζ k)
      rw [div_pow, div_pow, div_eq_div_iff (hS j) (hS 0), brieskornSection_pow hu hp0 hζ,
        brieskornSection_pow hu hp0 hζ]
      fin_cases j
      · simp
      · simp only [ζ]
        simp
        field_simp
      · simp
        rw [hζ1]
        field_simp
    set E := ∏ j, q j ^ u j
    have hE : ∀ k, E ^ brieskornWeight p k = q k := by
      intro k
      have hsw : ∀ j, q j ^ brieskornWeight p k = q k ^ brieskornWeight p j := by
        intro j
        rcases eq_or_ne j k with rfl | hjk
        · rfl
        obtain ⟨l, hl⟩ : ∃ l : ℕ, brieskornWeight p k = p j * l ∧
            brieskornWeight p j = p k * l := by
          have hnext : ∀ l : Fin 3, l + 1 + 1 = l + 2 ∧ l + 1 + 2 = l :=
            (show ∀ l : Fin 3, l + 1 + 1 = l + 2 ∧ l + 1 + 2 = l by decide)
          obtain rfl | rfl : k = j + 1 ∨ j = k + 1 := by
            clear! x z; revert hjk; revert j k; decide
          · refine ⟨p (j + 2), ?_, ?_⟩ <;>
              simp [brieskornWeight, (hnext j).1, (hnext j).2, mul_comm]
          · refine ⟨p (k + 2), ?_, ?_⟩ <;>
              simp [brieskornWeight, (hnext k).1, (hnext k).2, mul_comm]
        rw [hl.1, hl.2, pow_mul, pow_mul, hpow j, hpow k]
      rw [← Finset.prod_pow, show q k = q k ^ (∑ j, u j * (brieskornWeight p j : ℤ)) by
        rw [hu, zpow_one]]
      have hsum' : ∏ j, q k ^ (u j * (brieskornWeight p j : ℤ)) =
          q k ^ (∑ j, u j * (brieskornWeight p j : ℤ)) := by
        simp only [Fin.prod_univ_three, Fin.sum_univ_three, ← zpow_add₀ (hq k)]
      rw [← hsum']
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_comm, zpow_mul, zpow_natCast, ← hsw j, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
        ← zpow_mul, mul_comm]
    have hE0 : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hq j)
    refine ⟨((Complex.log E).im, ζ), ⟨mem_univ _, hζ⟩, hfin _ ⟨fun h => ?_,
      sum_brieskornSection_pow hu hp0 hζ⟩ ?_⟩
    · exact brieskornSection_ne_zero hζ 0 (by rw [h]; rfl)
    ext j
    rw [weightScale_apply, Complex.exp_nat_mul, Complex.exp_log hE0, hE]
    exact div_mul_cancel₀ _ (brieskornSection_ne_zero hζ j)
  · right
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    refine ⟨i, ?_⟩
    set R := fun j => endFactor p u i j 0
    have hR : ∀ j, R j ≠ 0 := fun j => endFactor_ne_zero i j (by simp)
    set j := i + 1
    set k := i + 2
    have hij : i ≠ j := (show ∀ l : Fin 3, l ≠ l + 1 by decide) i
    have hik : i ≠ k := (show ∀ l : Fin 3, l ≠ l + 2 by decide) i
    have hc : ∀ s : ℝ, coreCoord p i (s, 0) = 0 := fun s => by
      simp [coreCoord, zero_pow (hp0 i).ne']
    have hv := coreMap_mem hu hp0 (i := i) (x := ((0 : ℝ), (0 : ℂ)))
      ⟨mem_univ _, mem_ball_self one_pos⟩
    have hcov : ∀ l, l = i ∨ l = j ∨ l = k :=
      (show ∀ i l : Fin 3, l = i ∨ l = i + 1 ∨ l = i + 2 by decide) i
    have hsum3 : ∀ f : Fin 3 → ℂ, ∑ l, f l = f i + f j + f k := by
      intro f; simp only [j, k, Fin.sum_univ_three]; fin_cases i <;> simp <;> ring
    have hRsum : R j ^ p j + R k ^ p k = 0 := by
      have := hv.2
      rw [hsum3] at this
      simpa [hc, hij, hik, zero_pow (hp0 i).ne', R] using this
    have hzsum : z j ^ p j + z k ^ p k = 0 := by
      have := hz.2
      rw [hsum3, hi, zero_pow (hp0 i).ne'] at this
      simpa using this
    have hzj : z j ≠ 0 := by
      intro h
      rw [h, zero_pow (hp0 j).ne', zero_add, pow_eq_zero_iff (hp0 k).ne'] at hzsum
      refine hz'.1 (PiLp.ext fun l => ?_)
      show z l = 0
      rcases hcov l with rfl | rfl | rfl <;> assumption
    set a := z j / R j
    set b := z k / R k
    have hab : a ^ p j = b ^ p k := by
      have : z k ≠ 0 := fun h => by
        rw [h, zero_pow (hp0 k).ne', add_zero, pow_eq_zero_iff (hp0 j).ne'] at hzsum
        exact hzj hzsum
      rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ (hR j)) (pow_ne_zero _ (hR k))]
      linear_combination z j ^ p j * hRsum - R j ^ p j * hzsum
    have ha : a ≠ 0 := div_ne_zero hzj (hR j)
    have hb : b ≠ 0 := fun h => by
      rw [h, zero_pow (hp0 k).ne'] at hab
      exact pow_ne_zero _ ha hab
    -- a Bezout relation of the two other exponents
    obtain ⟨c, d, hcd⟩ : ∃ c d : ℤ, c * p k + d * p j = 1 := by
      refine ⟨u i * p j + u j * p i, u k * p i, ?_⟩
      simp only [j, k, Fin.sum_univ_three, brieskornWeight] at hu ⊢
      fin_cases i <;> simp at hu ⊢ <;> linear_combination hu
    set E := a ^ c * b ^ d
    have hE0 : E ≠ 0 := mul_ne_zero (zpow_ne_zero _ ha) (zpow_ne_zero _ hb)
    have hsw : (a : ℂ) ^ (p j : ℤ) = b ^ (p k : ℤ) := by simpa only [zpow_natCast] using hab
    have hEk : E ^ p k = a := by
      rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm d, zpow_mul b, ← hsw,
        ← zpow_mul, ← zpow_add₀ ha, mul_comm (p j : ℤ), hcd, zpow_one]
    have hEj : E ^ p j = b := by
      rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm c, zpow_mul a, hsw,
        ← zpow_mul, ← zpow_add₀ hb, mul_comm (p k : ℤ), hcd, zpow_one]
    have hpi : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp0 i).ne'
    set L := Complex.log E / (p i : ℂ) with hL
    refine ⟨-(Complex.log E).im, ?_⟩
    have hshift : coreMap p u i (-(Complex.log E).im, 0) =
        weightScale (brieskornWeight p) ((L.im : ℂ) * I) (coreMap p u i (0, 0)) := by
      have hLi : (L.im : ℂ) * p i = (Complex.log E).im := by
        rw [hL]
        norm_num [Complex.div_natCast_im]
        field_simp
      ext l
      rcases eq_or_ne i l with rfl | hil
      · simp [hc]
      · simp only [weightScale_apply, coreMap_apply, hc, if_neg hil, ofReal_zero, mul_zero,
          zero_mul, Complex.exp_zero, mul_one, one_mul]
        congr 1
        congr 1
        have htw : (coreTwist p u i l : ℂ) * p i = brieskornWeight p l := by
          have hPl : (brieskornWeight p i : ℂ) * p i = brieskornWeight p l * p l := by
            exact_mod_cast (brieskornWeight_mul p i).trans (brieskornWeight_mul p l).symm
          have := congrArg (Int.cast : ℤ → ℂ) (coreTwist_mul hu i l)
          rw [if_neg hil] at this
          push_cast at this
          exact mul_right_cancel₀ (Nat.cast_ne_zero.2 (hp0 l).ne')
            (by linear_combination (p i : ℂ) * this + hPl)
        push_cast
        rw [← htw, ← hLi]
        ring
    rw [hshift]
    refine hfin L hv ?_
    ext l
    simp only [weightScale_apply, coreMap_apply, hc, map_zero, ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul]
    have hW : brieskornWeight p j = p k * p i ∧ brieskornWeight p k = p i * p j := by
      simp only [j, k, brieskornWeight, add_assoc]
      fin_cases i <;> exact ⟨rfl, rfl⟩
    rcases hcov l with rfl | rfl | rfl
    · simp [hi]
    · rw [if_neg hij, one_mul, hW.1, show ((p k * p i : ℕ) : ℂ) * L = (p k : ℂ) * Complex.log E by
        rw [hL]; push_cast; field_simp, Complex.exp_nat_mul, Complex.exp_log hE0, hEk]
      exact div_mul_cancel₀ _ (hR j)
    · rw [if_neg hik, one_mul, hW.2, show ((p i * p j : ℕ) : ℂ) * L = (p j : ℂ) * Complex.log E by
        rw [hL]; push_cast; field_simp, Complex.exp_nat_mul, Complex.exp_log hE0, hEj]
      exact div_mul_cancel₀ _ (hR k)

variable (hF : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F)
  (hor : IsLinkOrientationAlong p F o)

omit [TopologicalSpace M] [Nonempty M] in
/-- The pants are connected. -/
theorem isPreconnected_domain {β : Fin 3 → ℤ} (hβ : ∀ i, 0 < β i) : IsPreconnected domain := by
  have h := SeifertBlocks.bijOn_flatten hβ
  have himg : unflatten β '' {0, 1}ᶜ = domain := by
    rw [← h.image_eq]
    exact (SeifertBlocks.injOn_flatten hβ).leftInvOn_invFunOn.image_image
  rw [← himg]
  exact (((toFinite _).countable.isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])).isPreconnected).image _
      (SeifertBlocks.contDiffOn_unflatten hβ).continuousOn

include hu hp hrange hF hor in
/-- The pants of the manifold are positive. -/
theorem preservesAt_pants {x : ℝ × ℂ} (hx : x ∈ (univ : Set ℝ) ×ˢ domain) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o
      (fun y => sectionPoint p u F (y.1, flatten (fun j => (p j : ℤ)) y.2)) x := by
  have hp0 := exponent_pos hp
  have hβ := multiplicity_pos hp0
  set β : Fin 3 → ℤ := fun j => (p j : ℤ)
  set g : ℝ × ℂ → ℝ × ℂ := fun y => (y.1, flatten β y.2)
  have hgmem : ∀ {y : ℝ × ℂ}, y.2 ∈ domain → g y ∈ sectionDomain := fun hy =>
    ⟨mem_univ _, (SeifertBlocks.bijOn_flatten hβ).mapsTo hy⟩
  have hgd : ∀ {y : ℝ × ℂ}, y.2 ∈ domain → ContDiffAt ℝ ∞ g y := fun {y} hy =>
    contDiffAt_fst.prodMk ((SeifertBlocks.contDiffAt_flatten hβ hy).comp y contDiffAt_snd)
  have hbij : ∀ y ∈ (univ : Set ℝ) ×ˢ domain,
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (sectionPoint p u F ∘ g) y) := by
    rintro ⟨φ, w⟩ ⟨-, hw⟩
    have hder : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ (flatten β) w).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (φ, w) :=
      hasFDerivAt_fst.prodMk (((SeifertBlocks.contDiffAt_flatten hβ hw).differentiableAt
        (by simp)).hasFDerivAt.comp (φ, w) hasFDerivAt_snd)
    have hinj : Injective (fderiv ℝ g (φ, w)) := by
      rw [hder.fderiv]
      intro a b hab
      exact Prod.ext (congrArg Prod.fst hab :)
        ((SeifertBlocks.bijective_fderiv_flatten hβ hw).1 (congrArg Prod.snd hab :))
    rw [mfderiv_comp (f := g) (g := sectionPoint p u F) (φ, w) ((contMDiffAt_sectionPoint hu hp0
      hrange hF (hgmem hw)).mdifferentiableAt (by simp))
      hder.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
    exact (SurgeryData.bijective_mfderiv_of_preservesAt
      (preservesAt_sectionVector hu hp0 hrange hF hor (hgmem hw))).comp ⟨hinj,
        (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ g (φ, w) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ))).1 hinj⟩
  have hI : Complex.I ∈ domain := by
    refine ⟨mem_ball_zero_iff.2 (by simp), ?_⟩
    rintro (h | h)
    · exact Complex.I_ne_zero h
    · exact absurd (congrArg Complex.im h) (by simp)
  have hfar : ∀ i, ¬SeifertBlocks.NearEnd i Complex.I := by
    have h : ‖Complex.I - ((3 / 4 : ℝ) : ℂ)‖ ^ 2 = 25 / 16 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      norm_num
    simp only [SeifertBlocks.NearEnd, Fin.forall_fin_succ, Fin.forall_fin_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val, and_true, not_lt, h,
      Complex.norm_I]
    norm_num
  let S : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℂ)
  have hS : ∀ q : ℝ × ℂ, S q = (q.1, ((4 / 3 : ℝ) : ℂ) * q.2) := fun q =>
    Prod.ext rfl Complex.real_smul
  have hev : S =ᶠ[𝓝 ((0 : ℝ), Complex.I)] g := by
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ), Complex.I)).eventually
      (SeifertBlocks.flatten_eventuallyEq hβ hI hfar)] with q hq
    rw [hS]
    exact Prod.ext rfl hq.symm
  have h0 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o
      (sectionPoint p u F ∘ g) ((0 : ℝ), Complex.I) := by
    have hSI : S (0, Complex.I) ∈ sectionDomain := hev.self_of_nhds ▸ hgmem hI
    refine ((preservesAt_sectionVector hu hp0 hrange hF hor hSI).comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      ((contMDiffAt_sectionPoint hu hp0 hrange hF hSI).mdifferentiableAt (by simp))
      S.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq
        (hev.fun_comp (sectionPoint p u F))
    rw [S.fderiv]
    change 0 < LinearMap.det (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      ((4 / 3 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
    rw [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
    positivity
  exact Manifold.Orientation.PreservesAt.of_isPreconnected
    (isPreconnected_univ.prod (isPreconnected_domain hβ))
    (fun y hy => ((contMDiffAt_sectionPoint hu hp0 hrange hF (hgmem hy.2)).comp y
      (hgd hy.2).contMDiffAt).of_le (by simp))
    hbij ⟨mem_univ _, hI⟩ h0 hx

include hu hp hrange hF hor in
/-- **The Seifert blocks of a Brieskorn manifold.** -/
theorem nonempty_seifertBlocks : Nonempty (SeifertBlocks o (fun i => -u i) (fun i => (p i : ℤ))
    (fun i => -endExponent p u i i) fun i => -(brieskornWeight p i : ℤ)) := by
  have hp0 := exponent_pos hp
  have hβ := multiplicity_pos hp0
  set β : Fin 3 → ℤ := fun j => (p j : ℤ)
  have hdet : ∀ i, -u i * -(brieskornWeight p i : ℤ) - (p i : ℤ) * -endExponent p u i i = 1 := by
    intro i
    have := endExponent_mul hu i i
    rw [if_pos rfl] at this
    linear_combination this
  have hcore : ∀ i t, torusMap p u F i (t, 0) = brieskornLift p F (coreMap p u i (t, 0)) :=
    fun i t => if_pos rfl
  have hflat : ∀ {z : ℂ}, z ∈ domain → ∀ φ : ℝ, ((φ, flatten β z) : ℝ × ℂ) ∈ sectionDomain :=
    fun hz φ => ⟨mem_univ _, (SeifertBlocks.bijOn_flatten hβ).mapsTo hz⟩
  have hne : ∀ (i : Fin 3) (t : ℝ) {y : ℝ × ℂ}, y ∈ sectionDomain →
      torusMap p u F i (t, 0) ≠ sectionPoint p u F y := fun i t y hy => by
    rw [hcore]
    exact coreMap_lift_ne hu hp hrange t (sectionVector_mem hu hp0 hy)
      (sectionVector_apply_ne_zero hy i)
  have hlog : ∀ w : ℂ, w ≠ 0 → ∀ i t, torusMap p u F i (t, w) =
      sectionPoint p u F (torusGlue p u i (t, Complex.log w)) := fun w hw i t => if_neg hw
  refine ⟨{
    pants := fun y => sectionPoint p u F (y.1, flatten β y.2)
    torus := torusMap p u F
    det := hdet
    contMDiffOn_pants := fun y hy =>
      ((contMDiffAt_sectionPoint hu hp0 hrange hF (hflat hy.2 y.1)).comp y
        (contDiffAt_fst.prodMk ((SeifertBlocks.contDiffAt_flatten hβ hy.2).comp y
          contDiffAt_snd)).contMDiffAt).contMDiffWithinAt
    preservesAt_pants := fun y hy => preservesAt_pants hu hp hrange hF hor hy
    pants_eq_iff := fun φ φ' z z' hz hz' => by
      rw [sectionPoint_eq_iff hu hp0 hrange (hflat hz φ) (hflat hz' φ'),
        (SeifertBlocks.injOn_flatten hβ).eq_iff hz hz']
    contMDiff_torus := contMDiff_torusMap hu hp0 hrange hF
    preserves_torus := fun i => preserves_torusMap hu hp0 hrange hF hor i (hp i)
    torus_eq_iff := ?_
    torus_exp := fun i t s θ => ?_
    torus_zero_ne := fun i t φ z hz => hne i t (hflat hz φ)
    cover := fun x => ?_ }⟩
  · intro i j t t' w w'
    rcases eq_or_ne w 0 with rfl | hw <;> rcases eq_or_ne w' 0 with rfl | hw'
    · rw [hcore, hcore]
      refine ⟨fun h => ?_, ?_⟩
      · obtain rfl : i = j := by
          by_contra hij
          refine coreMap_lift_ne hu hp hrange t
            (coreMap_mem hu hp0 (x := (t', (0 : ℂ))) ⟨mem_univ _, mem_ball_self one_pos⟩) ?_ h
          exact coreMap_ne_zero j (by simp [coreCoord, zero_pow (hp0 j).ne']) (Ne.symm hij)
        exact ⟨rfl, rfl, (coreMap_lift_eq_iff hu hp hrange i t t').1 h⟩
      · rintro ⟨rfl, -, h⟩
        exact (coreMap_lift_eq_iff hu hp hrange i t t').2 h
    · rw [hlog w' hw' j t']
      exact iff_of_false (hne i t (torusGlue_mem hp0 j _)) fun h => hw' h.2.1.symm
    · rw [hlog w hw i t]
      exact iff_of_false (hne j t' (torusGlue_mem hp0 i _)).symm fun h => hw h.2.1
    · rw [hlog w hw i t, hlog w' hw' j t', sectionPoint_eq_iff hu hp0 hrange
        (torusGlue_mem hp0 i _) (torusGlue_mem hp0 j _)]
      constructor
      · rintro ⟨hz, k, hk⟩
        have hr := congrArg (unflatten β) hz
        simp only [torusGlue, β, SeifertBlocks.unflatten_flatCircle hβ] at hr
        obtain ⟨rfl, hre, l, hl⟩ := ring_eq_ring hr
        simp only [torusGlue] at hk
        have hd := congrArg (Int.cast : ℤ → ℝ) (hdet i)
        push_cast at hd hk hl
        refine ⟨rfl, ?_, -u i * l - (p i : ℤ) * k, ?_⟩
        · rw [← Complex.exp_log hw, ← Complex.exp_log hw', Complex.exp_eq_exp_iff_exists_int]
          refine ⟨-(brieskornWeight p i : ℤ) * k - (-endExponent p u i i) * l,
            Complex.ext (by simpa using hre) ?_⟩
          simp
          linear_combination -(brieskornWeight p i : ℝ) * hk + (endExponent p u i i : ℝ) * hl -
            ((Complex.log w).im - (Complex.log w').im) * hd
        · push_cast
          linear_combination (-(u i : ℝ)) * hl - (p i : ℝ) * hk - (t - t') * hd
      · rintro ⟨rfl, rfl, k, hk⟩
        refine ⟨?_, -endExponent p u i i * k, ?_⟩
        · simp only [torusGlue]
          conv_rhs => rw [← flatCircle_add_int β i (Complex.log w).re _
            (-(brieskornWeight p i : ℤ) * k)]
          congr 1
          push_cast
          linear_combination -(brieskornWeight p i : ℝ) * hk
        · simp only [torusGlue]
          push_cast
          linear_combination -(endExponent p u i i : ℝ) * hk
  · rw [torusMap_exp hu hp0 hrange i t]
    simp [torusGlue, SeifertBlocks.flatten_ring, β]
  · rcases exists_eq_sectionPoint_or_core hu hp hrange hF.isEmbedding.injective x with
      ⟨y, hy, rfl⟩ | ⟨i, t, rfl⟩
    · obtain ⟨hd, he⟩ := SeifertBlocks.flatten_unflatten hβ hy.2
      exact Or.inl ⟨y.1, _, hd, by rw [he]⟩
    · exact Or.inr ⟨i, t, hcore i t⟩

omit [Nonempty M] in
/-- **A Brieskorn manifold of pairwise coprime exponents has Seifert blocks of their
multiplicities, with slopes of sum `-1` over their product.** -/
theorem exists_seifertBlocks_of_isBrieskornManifold (h : IsBrieskornManifold p M o)
    (hp : ∀ i, 2 ≤ p i) (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j)) :
    ∃ α a b : Fin 3 → ℤ, Nonempty (SeifertBlocks o α (fun i => (p i : ℤ)) a b) ∧
      ∑ i, (α i : ℚ) / p i = -1 / (∏ i, p i : ℕ) := by
  obtain ⟨u, hu⟩ := exists_sum_mul_brieskornWeight hcop
  obtain ⟨-, F, hF, hrange, hor⟩ := h
  have hp0 : ∀ i, 0 < p i := fun i => by linarith [hp i]
  have : Nonempty M := by
    have hx : ((0 : ℝ), Complex.I) ∈ (sectionDomain : Set (ℝ × ℂ)) :=
      ⟨mem_univ _, by simp [Complex.ext_iff]⟩
    have hz := sectionVector_mem hu hp0 hx
    have h : weightNormalize (brieskornWeight p) (sectionVector p u (0, Complex.I)) ∈
        brieskornLink p :=
      ⟨norm_weightNormalize (brieskornWeight_pos hp0) hz.1,
        (weightScale_mem_surfaceCone _ hz).2⟩
    rw [← hrange] at h
    exact ⟨h.choose⟩
  refine ⟨_, _, _, nonempty_seifertBlocks hu hp hrange hF hor, ?_⟩
  have hu' := congrArg (Int.cast : ℤ → ℚ) hu
  have h0 : ∀ i, (p i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp0 i).ne'
  have := h0 0; have := h0 1; have := h0 2
  simp [Fin.sum_univ_three, brieskornWeight, Fin.prod_univ_three] at hu' ⊢
  field_simp
  linear_combination -hu'

end Manifold3
