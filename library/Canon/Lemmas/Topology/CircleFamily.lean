import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Families of injective self-maps of the circle

A continuous family of injective self-maps of the circle is lifted by increasing maps of the line
after composition with the identity or with inversion, when the parameters times the line form a
simply connected space. The straight line between such a lift and the identity deforms a family
indexed by the line through bijections. Conversely an increasing family of maps of the line that
commute with the period covers a homeomorphism of the product with the circle.

* `Circle.exists_strictMono_liftFamily`: the lift.
* `Circle.exists_signed_liftFamily`: the lift without inversion, monotone up to a sign.
* `Circle.exists_int_of_exp_eq_exp`: two lifts differ by a multiple of the period.
* `Circle.exists_homeomorph_prod`: the homeomorphism covered by an increasing family.
* `Circle.exists_bijective_deformation`: the deformation.
-/

open Set Function

namespace Circle

variable {F : ℝ → ℝ}

/-- A continuous lift of an injective self-map of the circle moves by one period up or down. -/
theorem eq_one_or_neg_one_of_injective (hF : Continuous F) {k : ℤ}
    (hk : ∀ x, F (x + 2 * Real.pi) = F x + k * (2 * Real.pi))
    (hinj : ∀ x y, Circle.exp (F x) = Circle.exp (F y) → Circle.exp x = Circle.exp y) :
    k = 1 ∨ k = -1 := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the lift is injective on half open periods, also modulo the period
  have hI : ∀ x ∈ Ico (0 : ℝ) (2 * Real.pi), ∀ y ∈ Ico (0 : ℝ) (2 * Real.pi),
      Circle.exp (F x) = Circle.exp (F y) → x = y := by
    intro x hx y hy h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj x y h)
    have h1 : (m : ℝ) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h2 : (-1 : ℝ) < m := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    obtain rfl : m = 0 := by omega
    simpa using hm
  by_contra hne
  rw [not_or] at hne
  have hmem : ∀ j : ℤ, (F 0 + j * (2 * Real.pi)) ∈ uIcc (F 0) (F (2 * Real.pi)) →
      j = 0 ∨ j = k := by
    intro j hj
    obtain ⟨y, hy, hFy⟩ := intermediate_value_uIcc hF.continuousOn hj
    rw [uIcc_of_le hpos.le] at hy
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · refine Or.inr ?_
      have h := hk 0
      rw [zero_add, hFy] at h
      exact_mod_cast mul_right_cancel₀ hpos.ne' (add_left_cancel h)
    · refine Or.inl ?_
      obtain rfl : y = 0 := hI y ⟨hy.1, hlt⟩ 0 ⟨le_rfl, hpos⟩
        (by rw [hFy, Circle.exp_eq_exp]; exact ⟨j, rfl⟩)
      have h0 : (j : ℝ) * (2 * Real.pi) = 0 := by linarith
      exact_mod_cast (mul_eq_zero.1 h0).resolve_right hpos.ne'
  have h2π : F (2 * Real.pi) = F 0 + k * (2 * Real.pi) := by simpa using hk 0
  rcases lt_trichotomy k 0 with h | rfl | h
  · have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
    have := hmem (-1) (by
      rw [uIcc_of_ge (by rw [h2π]; nlinarith), mem_Icc, h2π]
      push_cast
      constructor <;> nlinarith)
    omega
  · -- a periodic lift takes some value twice
    simp only [Int.cast_zero, zero_mul, add_zero] at h2π
    rcases lt_trichotomy (F Real.pi) (F 0) with h | h | h
    all_goals obtain ⟨c, hc⟩ : ∃ c, c = (F 0 + F Real.pi) / 2 := ⟨_, rfl⟩
    · obtain ⟨u, hu, huc⟩ := intermediate_value_Ioo' Real.pi_pos.le hF.continuousOn
        (show c ∈ Ioo (F Real.pi) (F 0) from ⟨by linarith, by linarith⟩)
      obtain ⟨v, hv, hvc⟩ := intermediate_value_Ioo (by linarith [Real.pi_pos] :
        Real.pi ≤ 2 * Real.pi) hF.continuousOn
        (show c ∈ Ioo (F Real.pi) (F (2 * Real.pi)) from ⟨by linarith, by linarith⟩)
      have := hI u ⟨hu.1.le, by linarith [hu.2, Real.pi_pos]⟩ v
        ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩ (by rw [huc, hvc])
      linarith [hu.2, hv.1]
    · have := hI Real.pi ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ 0 ⟨le_rfl, hpos⟩ (by rw [h])
      linarith [Real.pi_pos]
    · obtain ⟨u, hu, huc⟩ := intermediate_value_Ioo Real.pi_pos.le hF.continuousOn
        (show c ∈ Ioo (F 0) (F Real.pi) from ⟨by linarith, by linarith⟩)
      obtain ⟨v, hv, hvc⟩ := intermediate_value_Ioo' (by linarith [Real.pi_pos] :
        Real.pi ≤ 2 * Real.pi) hF.continuousOn
        (show c ∈ Ioo (F (2 * Real.pi)) (F Real.pi) from ⟨by linarith, by linarith⟩)
      have := hI u ⟨hu.1.le, by linarith [hu.2, Real.pi_pos]⟩ v
        ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩ (by rw [huc, hvc])
      linarith [hu.2, hv.1]
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have := hmem 1 (by
      rw [uIcc_of_le (by rw [h2π]; nlinarith), mem_Icc, h2π]
      push_cast
      constructor <;> nlinarith)
    omega

/-- A continuous lift of an injective self-map of the circle that moves by one period up is
strictly increasing. -/
theorem strictMono_of_injective (hF : Continuous F)
    (hk : ∀ x, F (x + 2 * Real.pi) = F x + 2 * Real.pi)
    (hinj : ∀ x y, Circle.exp (F x) = Circle.exp (F y) → Circle.exp x = Circle.exp y) :
    StrictMono F := by
  have hint : ∀ x, ∀ m : ℤ, F (x + m * (2 * Real.pi)) = F x + m * (2 * Real.pi) := fun x m => by
    have h : Periodic (fun y => F y - y) (2 * Real.pi) := fun y => by
      simp only [hk]
      ring
    have := h.int_mul m x
    linarith
  have hi : Injective F := by
    intro x y hxy
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 (hinj x y (by rw [hxy]))
    rw [hint] at hxy
    linarith
  rcases hF.strictMono_of_inj hi with h | h
  · exact h
  · have := h (show (0 : ℝ) < 0 + 2 * Real.pi by linarith [Real.pi_pos])
    linarith [hk 0, Real.pi_pos]

/-- A continuous family of injective self-maps of the circle, composed with the identity or with
inversion, has a lift by strictly increasing maps of the line that commute with the period. -/
theorem exists_strictMono_liftFamily {P : Type*} [TopologicalSpace P] [SimplyConnectedSpace (P × ℝ)]
    [LocallyPathConnectedSpace (P × ℝ)] {g : P × Circle → Circle} (hg : Continuous g)
    (hinj : ∀ t, Injective fun v => g (t, v)) :
    ∃ (J : Circle → Circle) (G : P × ℝ → ℝ), (J = id ∨ J = fun v => v⁻¹) ∧ Continuous G ∧
      (∀ t x, Circle.exp (G (t, x)) = g (t, J (Circle.exp x))) ∧
      (∀ t x, G (t, x + 2 * Real.pi) = G (t, x) + 2 * Real.pi) ∧
      ∀ t, StrictMono fun x => G (t, x) := by
  obtain ⟨p₀, -⟩ := (PathConnectedSpace.nonempty : Nonempty (P × ℝ)).some
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (g (p₀, Circle.exp 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun q : P × ℝ => g (q.1, Circle.exp q.2), hg.comp
      (continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd))⟩ : C(P × ℝ, Circle))
    (p₀, 0) e₀ he₀
  have hL' : ∀ q : P × ℝ, Circle.exp (L q) = g (q.1, Circle.exp q.2) := congrFun hL
  -- the displacement over a period is a constant integer
  let d : P × ℝ → ℝ := fun q => (L (q.1, q.2 + 2 * Real.pi) - L q) / (2 * Real.pi)
  have hd : ∀ q, ∃ m : ℤ, d q = m := fun q => by
    have h : Circle.exp (L (q.1, q.2 + 2 * Real.pi)) = Circle.exp (L q) := by
      rw [hL', hL', Circle.exp_add_two_pi]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exact ⟨m, by simp only [d]; rw [hm]; field_simp; ring⟩
  choose m hm using hd
  have hmc : Continuous m := by
    refine (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff).2 ?_
    refine Continuous.congr ?_ hm
    exact ((L.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
      L.continuous).div_const _
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ q, m q = k :=
    ⟨m (p₀, 0), fun q => PreconnectedSpace.constant inferInstance hmc⟩
  have hper : ∀ t x, L (t, x + 2 * Real.pi) = L (t, x) + k * (2 * Real.pi) := fun t x => by
    have h := hm (t, x)
    simp only [d, hk] at h
    rw [div_eq_iff (by positivity)] at h
    linarith
  have hLinj : ∀ t x y, Circle.exp (L (t, x)) = Circle.exp (L (t, y)) →
      Circle.exp x = Circle.exp y := fun t x y h => hinj t (by simpa [hL'] using h)
  rcases eq_one_or_neg_one_of_injective (F := fun x => L (p₀, x))
    (L.continuous.comp (Continuous.prodMk_right p₀)) (hper p₀) (hLinj p₀) with rfl | rfl
  · refine ⟨id, L, Or.inl rfl, L.continuous, fun t x => hL' (t, x),
      fun t x => by simpa using hper t x,
      fun t => strictMono_of_injective (L.continuous.comp (Continuous.prodMk_right t))
        (fun x => by simpa using hper t x) (hLinj t)⟩
  · have hneg : ∀ t x, L (t, -(x + 2 * Real.pi)) = L (t, -x) + 2 * Real.pi := fun t x => by
      have := hper t (-(x + 2 * Real.pi))
      rw [show -(x + 2 * Real.pi) + 2 * Real.pi = -x by ring] at this
      push_cast at this
      linarith
    have hc : Continuous fun q : P × ℝ => L (q.1, -q.2) :=
      L.continuous.comp (continuous_fst.prodMk continuous_snd.neg)
    refine ⟨fun v => v⁻¹, fun q => L (q.1, -q.2), Or.inr rfl, hc, fun t x => ?_, hneg,
      fun t => strictMono_of_injective (hc.comp (Continuous.prodMk_right t)) (hneg t)
        fun x y h => ?_⟩
    · rw [hL', Circle.exp_neg]
    · simpa [Circle.exp_neg] using hLinj t (-x) (-y) h

/-- A continuous family of injective self-maps of the circle has a lift that moves by one period
up or down and is strictly monotone in that direction. -/
theorem exists_signed_liftFamily {P : Type*} [TopologicalSpace P] [SimplyConnectedSpace (P × ℝ)]
    [LocallyPathConnectedSpace (P × ℝ)] {g : P × Circle → Circle} (hg : Continuous g)
    (hinj : ∀ t, Injective fun v => g (t, v)) :
    ∃ (d : ℤ) (l : P × ℝ → ℝ), (d = 1 ∨ d = -1) ∧ Continuous l ∧
      (∀ t x, Circle.exp (l (t, x)) = g (t, Circle.exp x)) ∧
      (∀ t x, l (t, x + 2 * Real.pi) = l (t, x) + d * (2 * Real.pi)) ∧
      ∀ t, StrictMono fun x => (d : ℝ) * l (t, x) := by
  obtain ⟨J, G, hJ, hGc, hGe, hGp, hGm⟩ := exists_strictMono_liftFamily hg hinj
  rcases hJ with rfl | rfl
  · exact ⟨1, G, Or.inl rfl, hGc, hGe, by simpa using hGp, by simpa using hGm⟩
  · refine ⟨-1, fun q => G (q.1, -q.2), Or.inr rfl,
      hGc.comp (continuous_fst.prodMk continuous_snd.neg), fun t x => by simp [hGe],
      fun t x => ?_, fun t x y hxy => ?_⟩
    · have h := hGp t (-(x + 2 * Real.pi))
      rw [show -(x + 2 * Real.pi) + 2 * Real.pi = -x by ring] at h
      push_cast
      linarith
    · simpa using hGm t (neg_lt_neg hxy)

/-- Two continuous lifts of one map of the line to the circle differ by a multiple of the
period. -/
theorem exists_int_of_exp_eq_exp {l l' : ℝ → ℝ} (hl : Continuous l) (hl' : Continuous l')
    (h : ∀ x, Circle.exp (l x) = Circle.exp (l' x)) :
    ∃ m : ℤ, ∀ x, l x = l' x + m * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h 0)
  refine ⟨m, congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hl
    (hl'.add continuous_const) (funext fun x => ?_) 0 hm)⟩
  simp only [Function.comp_apply]
  rw [h, Circle.exp_eq_exp]
  exact ⟨-m, by push_cast; ring⟩

/-- A continuous family of increasing maps of the line commuting with the period covers a
homeomorphism of the product with the circle that preserves the parameter. -/
theorem exists_homeomorph_prod {P : Type*} [TopologicalSpace P] [T2Space P]
    [CompactlyCoherentSpace (P × Circle)] {K : P × ℝ → ℝ} (hKc : Continuous K)
    (hKp : ∀ p x, K (p, x + 2 * Real.pi) = K (p, x) + 2 * Real.pi)
    (hKm : ∀ p, StrictMono fun x => K (p, x)) :
    ∃ H : P × Circle ≃ₜ P × Circle,
      (∀ p x, H (p, Circle.exp x) = (p, Circle.exp (K (p, x)))) ∧ ∀ q, (H q).1 = q.1 := by
  have hK : ∀ p x (m : ℤ), K (p, x + m * (2 * Real.pi)) = K (p, x) + m * (2 * Real.pi) := by
    intro p x m
    have h : Periodic (fun y => K (p, y) - y) (2 * Real.pi) := fun y => by
      simp only [hKp]
      ring
    have := h.int_mul m x
    linarith
  choose arg' harg' using Circle.exp_surjective
  let H : P × Circle → P × Circle := fun q => (q.1, Circle.exp (K (q.1, arg' q.2)))
  have hH : ∀ p x, H (p, Circle.exp x) = (p, Circle.exp (K (p, x))) := fun p x => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (harg' (Circle.exp x))
    refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨m, ?_⟩)
    simp only [hm, hK]
  have hHc : Continuous H := by
    have hq : IsOpenQuotientMap (Prod.map (id : P → P) Circle.exp) :=
      IsOpenQuotientMap.id.prodMap
        ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
    refine hq.continuous_comp_iff.1 ?_
    exact (continuous_fst.prodMk (Circle.exp.continuous.comp hKc)).congr fun q =>
      (hH q.1 q.2).symm
  have hbij : Bijective H := by
    refine ⟨fun q q' hqq => ?_, fun q => ?_⟩
    · obtain ⟨p, u⟩ := q
      obtain ⟨p', u'⟩ := q'
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      obtain ⟨y, rfl⟩ := Circle.exp_surjective u'
      simp only [hH, Prod.mk.injEq] at hqq
      obtain ⟨rfl, hxy⟩ := hqq
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hxy
      rw [← hK] at hm
      exact Prod.ext rfl (Circle.exp_eq_exp.2 ⟨m, (hKm p).injective hm⟩)
    · obtain ⟨p, u⟩ := q
      obtain ⟨y, rfl⟩ := Circle.exp_surjective u
      obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(y - K (p, 0)) / (2 * Real.pi)⌋ := ⟨_, rfl⟩
      have h1 := Int.floor_le ((y - K (p, 0)) / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one ((y - K (p, 0)) / (2 * Real.pi))
      rw [← hm, le_div_iff₀ (by positivity)] at h1
      rw [← hm, div_lt_iff₀ (by positivity)] at h2
      have ha := hK p 0 m
      have hb := hK p 0 (m + 1)
      push_cast at hb
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (f := fun x => K (p, x))
        (show 0 + (m : ℝ) * (2 * Real.pi) ≤ 0 + ((m : ℝ) + 1) * (2 * Real.pi) by
          nlinarith [Real.pi_pos])
        (hKc.comp (Continuous.prodMk_right _)).continuousOn
        (show y ∈ Icc _ _ from ⟨by rw [ha]; linarith, by rw [hb]; linarith⟩)
      exact ⟨(p, Circle.exp x), by rw [hH, show K (p, x) = y from hx]⟩
  have hproper : IsProperMap H := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hHc, fun C hC => ?_⟩
    refine ((hC.image continuous_fst).prod isCompact_univ).of_isClosed_subset
      (hC.isClosed.preimage hHc) fun q hq => ?_
    exact ⟨⟨H q, hq, rfl⟩, mem_univ _⟩
  exact ⟨(Equiv.ofBijective H hbij).toHomeomorphOfContinuousClosed hHc hproper.isClosedMap, hH,
    fun q => rfl⟩

/-- A continuous family `g` of injective self-maps of the circle indexed by the line is deformed
through bijections into the identity or inversion: there are `J`, one of the two, and bijections
`H (u, t, ·)` for `u ∈ [0, 1]` with `H (1, t, ·) = id` and `H (0, t, ·) = g (t, J ·)`. -/
theorem exists_bijective_deformation {g : ℝ × Circle → Circle} (hg : Continuous g)
    (hinj : ∀ t, Injective fun v => g (t, v)) :
    ∃ (J : Circle → Circle) (H : (ℝ × ℝ) × Circle → Circle), (J = id ∨ J = fun v => v⁻¹) ∧
      Continuous H ∧ (∀ t v, H ((1, t), v) = v) ∧ (∀ t v, H ((0, t), v) = g (t, J v)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Bijective fun v => H ((u, t), v) := by
  obtain ⟨J, G, hJ, hGc, hGe, hGp, hGm⟩ := exists_strictMono_liftFamily hg hinj
  let K : (ℝ × ℝ) × ℝ → ℝ := fun q => (1 - q.1.1) * G (q.1.2, q.2) + q.1.1 * q.2
  have hKc : Continuous K := by
    refine ((continuous_const.sub (continuous_fst.comp continuous_fst)).mul (hGc.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).add ?_
    exact (continuous_fst.comp continuous_fst).mul continuous_snd
  have hKp : ∀ p x (m : ℤ), K (p, x + m * (2 * Real.pi)) = K (p, x) + m * (2 * Real.pi) := by
    intro p x m
    have h : Periodic (fun y => K (p, y) - y) (2 * Real.pi) := fun y => by
      simp only [K, hGp]
      ring
    have := h.int_mul m x
    linarith
  have hKwd : ∀ p x y, Circle.exp x = Circle.exp y →
      Circle.exp (K (p, x)) = Circle.exp (K (p, y)) := by
    intro p x y h
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
    rw [hKp, Circle.exp_eq_exp]
    exact ⟨m, rfl⟩
  choose arg' harg' using Circle.exp_surjective
  let H : (ℝ × ℝ) × Circle → Circle := fun q => Circle.exp (K (q.1, arg' q.2))
  have hH : ∀ p x, H (p, Circle.exp x) = Circle.exp (K (p, x)) := fun p x =>
    hKwd p _ _ (harg' _)
  have hHc : Continuous H := by
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ × ℝ → ℝ × ℝ) Circle.exp) :=
      IsOpenQuotientMap.id.prodMap
        ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
    refine hq.continuous_comp_iff.1 ?_
    exact (Circle.exp.continuous.comp hKc).congr fun q => (hH q.1 q.2).symm
  refine ⟨J, H, hJ, hHc, fun t v => ?_, fun t v => ?_, fun u hu t => ⟨?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective v
    simp [hH, K]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective v
    simp [hH, K, hGe]
  all_goals
    have hmono : StrictMono fun x => K ((u, t), x) := fun x y hxy => by
      have h1 : G (t, x) < G (t, y) := hGm t hxy
      simp only [K]
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · simpa [← h0] using h1
      · nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hu.2)]
  · intro v w hvw
    obtain ⟨x, rfl⟩ := Circle.exp_surjective v
    obtain ⟨y, rfl⟩ := Circle.exp_surjective w
    simp only [hH] at hvw
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hvw
    rw [← hKp] at hm
    rw [hmono.injective hm, Circle.exp_eq_exp]
    exact ⟨m, rfl⟩
  · intro v
    obtain ⟨y, rfl⟩ := Circle.exp_surjective v
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(y - K ((u, t), 0)) / (2 * Real.pi)⌋ := ⟨_, rfl⟩
    have h1 := Int.floor_le ((y - K ((u, t), 0)) / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one ((y - K ((u, t), 0)) / (2 * Real.pi))
    rw [← hm, le_div_iff₀ (by positivity)] at h1
    rw [← hm, div_lt_iff₀ (by positivity)] at h2
    have ha := hKp (u, t) 0 m
    have hb := hKp (u, t) 0 (m + 1)
    push_cast at hb
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (f := fun x => K ((u, t), x))
      (show 0 + (m : ℝ) * (2 * Real.pi) ≤ 0 + ((m : ℝ) + 1) * (2 * Real.pi) by
        nlinarith [Real.pi_pos])
      (hKc.comp (Continuous.prodMk_right _)).continuousOn
      (show y ∈ Icc _ _ from ⟨by rw [ha]; linarith, by rw [hb]; linarith⟩)
    exact ⟨Circle.exp x, by simp only [hH]; rw [show K ((u, t), x) = y from hx]⟩

end Circle
