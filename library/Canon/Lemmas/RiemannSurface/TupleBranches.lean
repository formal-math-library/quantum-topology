/-
The branches of a continuous family of unordered tuples at an isolated point of coincidence.
-/
import Canon.Lemmas.SymmetricProduct.Orderings
import Canon.Lemmas.RiemannSurface.BranchedAtlas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Branches at a point of coincidence

Let `F` be a continuous family of unordered tuples on the disc whose points are distinct near `b`,
apart from `b` itself.  If `b` is inside, the points over the punctured neighbourhood fall in
finitely many branches, the cycles of the monodromy, each the image of a punctured disc under
`z ↦ b + z ^ m` and with a limit over `b`; if `b` is on the circle, the family is there a tuple of
continuous functions.

## Main results

* `SymmetricProductSpace.exists_branches`: the branches at an inner point.
* `SymmetricProductSpace.exists_branches_circle`: the branches at a point of the circle.
-/

open Complex Set Metric Filter Topology DiscBranchedCover
open scoped Real

noncomputable section

namespace SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-- The points lying on a family of tuples over a set. -/
def familyGraph (F : ℂ → SymmetricProductSpace S d) (s : Set ℂ) : Set (ℂ × S) :=
  {x | x.1 ∈ s ∧ x.2 ∈ points (F x.1)}

variable [T2Space S] {F : ℂ → SymmetricProductSpace S d}

/-- A function of a point of the graph which, near every base point, is given by the position in
a continuous ordering is continuous. -/
theorem continuousOn_label {s : Set ℂ} {lab : ℂ → S → ℕ}
    (h : ∀ w ∈ s, ∃ (W : Set ℂ) (T : ℂ → Fin d → S) (L : Fin d → ℕ), W ∈ 𝓝[s] w ∧
      ContinuousWithinAt T s w ∧ mk (T w) = F w ∧ Function.Injective (T w) ∧
      ∀ v ∈ W, mk (T v) = F v ∧ ∀ i, lab v (T v i) = L i) :
    ContinuousOn (fun x : ℂ × S => lab x.1 x.2) (familyGraph F s) := by
  rintro ⟨w, a⟩ ⟨hw, ha⟩
  obtain ⟨W, T, L, hW, hT, hTw, hinj, hlab⟩ := h w hw
  obtain ⟨i, hi⟩ := mem_points_mk.1 (show a ∈ points (mk (T w)) by rw [hTw]; exact ha)
  have hfst : Tendsto Prod.fst (𝓝[familyGraph F s] (w, a)) (𝓝[s] w) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_fst.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun x hx => hx.1⟩
  have hne : ∀ᶠ x in 𝓝[familyGraph F s] (w, a), ∀ j, j ≠ i → x.2 ≠ T x.1 j := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun x h => absurd hj h
    · have h1 : Tendsto (fun x : ℂ × S => (x.2, T x.1 j)) (𝓝[familyGraph F s] (w, a))
          (𝓝 (a, T w j)) := (continuousAt_snd.mono_left nhdsWithin_le_nhds).prodMk_nhds
        (((continuous_apply j).continuousAt.comp_continuousWithinAt hT).tendsto.comp hfst)
      have hne' : a ≠ T w j := fun e => hj (hinj (hi.trans e)).symm
      exact (h1.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne')).mono
        fun x hx _ e => hx e
  have hev : ∀ᶠ x in 𝓝[familyGraph F s] (w, a), lab x.1 x.2 = lab w a := by
    filter_upwards [hne, hfst.eventually hW, self_mem_nhdsWithin] with x hx hxW hxg
    obtain ⟨hmk, hl⟩ := hlab x.1 hxW
    obtain ⟨j, hj⟩ := mem_points_mk.1 (show x.2 ∈ points (mk (T x.1)) by rw [hmk]; exact hxg.2)
    obtain rfl : j = i := by_contra fun h => hx j h hj.symm
    rw [← hj, hl, ← hi, (hlab w (mem_of_mem_nhdsWithin hw hW)).2]
  exact (tendsto_const_nhds (x := lab w a)).congr' (hev.mono fun x hx => hx.symm)

omit [TopologicalSpace S] [T2Space S] in
/-- A function of a logarithm is a function of the point when it is periodic. -/
theorem apply_log_exp {α : Type*} {g : ℂ → α} {ζ : ℂ}
    (h : ∀ k : ℤ, g (ζ + k * (2 * π * I)) = g ζ) : g (log (exp ζ)) = g ζ := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero ζ))
  rw [hk, h]

variable {b : ℂ} {r : ℝ}

/-- **The branches at an inner point.** -/
theorem exists_branches (hr : 0 < r) (hF : ContinuousOn F (ball b r))
    (hn : ∀ w ∈ ball b r, w ≠ b → (points (F w)).Nodup) :
    ∃ (N : ℕ) (lab : ℂ → S → ℕ) (m : Fin N → ℕ) (φ : Fin N → ℂ → S),
      ContinuousOn (fun x : ℂ × S => lab x.1 x.2) (familyGraph F (ball b r \ {b})) ∧
      (∀ x ∈ familyGraph F (ball b r \ {b}), lab x.1 x.2 < N) ∧
      (∀ a, a ∈ points (F b) ↔ ∃ j, φ j 0 = a) ∧
      ∀ j, 0 < m j ∧ ContinuousOn (φ j) {z | ‖z‖ ^ m j < r} ∧
        InjOn (fun z => (b + z ^ m j, φ j z)) {z | ‖z‖ ^ m j < r} ∧
        (∀ z, z ≠ 0 → ‖z‖ ^ m j < r →
          φ j z ∈ points (F (b + z ^ m j)) ∧ lab (b + z ^ m j) (φ j z) = j) ∧
        ∀ x ∈ familyGraph F (ball b r \ {b}), lab x.1 x.2 = j →
          ∃ z, ‖z‖ ^ m j < r ∧ (b + z ^ m j, φ j z) = x := by
  classical
  set A : Set ℂ := {ζ | ζ.re < Real.log r}
  have hA : Convex ℝ A := convex_halfSpace_lt Complex.reLm.isLinear _
  have hAo : IsOpen A := isOpen_lt continuous_re continuous_const
  set q : ℂ → ℂ := fun ζ => b + exp ζ
  have hq : ∀ ζ ∈ A, q ζ ∈ ball b r ∧ q ζ ≠ b := fun ζ hζ => by
    refine ⟨?_, fun h => exp_ne_zero ζ (by simp [q] at h)⟩
    rw [mem_ball, dist_eq, add_sub_cancel_left, norm_exp]
    exact (Real.lt_log_iff_exp_lt hr).1 hζ
  obtain ⟨p₀, hp₀⟩ := mk_surjective (F (q ((Real.log r - 1 : ℝ) : ℂ)))
  obtain ⟨T, hTc, -, hT⟩ := exists_continuousOn_ordering hA
    (F := F ∘ q) (hF.comp (by fun_prop) fun ζ hζ => (hq ζ hζ).1)
    (fun ζ hζ => hn _ (hq ζ hζ).1 (hq ζ hζ).2)
    (show ((Real.log r - 1 : ℝ) : ℂ) ∈ A by simp [A]) hp₀
  have hTn : ∀ ζ ∈ A, Function.Injective (T ζ) := fun ζ hζ =>
    nodup_points_mk.1 (by rw [hT ζ hζ]; exact hn _ (hq ζ hζ).1 (hq ζ hζ).2)
  have hshift : ∀ ζ ∈ A, ∀ k : ℤ, ζ + k * (2 * π * I) ∈ A ∧
      q (ζ + k * (2 * π * I)) = q ζ := fun ζ hζ k => by
    refine ⟨by simpa [A] using hζ, ?_⟩
    simp only [q]
    rw [exp_eq_exp_iff_exists_int.2 ⟨k, rfl⟩]
  obtain ⟨σ, hσ⟩ := exists_perm_of_ordering hA.isPreconnected hTc
    (T' := fun ζ => T (ζ + 2 * π * I)) (hTc.comp (by fun_prop) fun ζ hζ => by
      simpa using (hshift ζ hζ 1).1) hTn fun ζ hζ => by
      obtain ⟨h1, h2⟩ := hshift ζ hζ 1
      rw [Int.cast_one, one_mul] at h1 h2
      rw [hT _ h1, hT ζ hζ, Function.comp_apply, Function.comp_apply, h2]
  have hpow : ∀ ζ ∈ A, ∀ (k : ℤ) (i : Fin d), T (ζ + k * (2 * π * I)) i = T ζ ((σ ^ k) i) := by
    intro ζ hζ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro i
      have h := congrFun (hσ _ (hshift ζ hζ n).1) i
      rw [Function.comp_apply, ih] at h
      rw [zpow_add_one, Equiv.Perm.mul_apply, ← h]
      push_cast
      ring_nf
    | pred n ih =>
      intro i
      have h := congrFun (hσ _ (hshift ζ hζ (-(n : ℤ) - 1)).1) (σ⁻¹ i)
      rw [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
      rw [← h, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, ← ih]
      push_cast
      ring_nf
  -- the limits over the point
  have hlA : A ∈ comap Complex.re atBot := preimage_mem_comap (Iio_mem_atBot _)
  have : (comap Complex.re atBot).NeBot := comap_neBot fun t ht =>
    let ⟨c, hc⟩ := Filter.nonempty_of_mem ht; ⟨(c : ℂ), by simpa using hc⟩
  have hlim : Tendsto (fun ζ => mk (T ζ)) (comap Complex.re atBot) (𝓝 (F b)) := by
    have hq0 : Tendsto q (comap Complex.re atBot) (𝓝 b) := by
      simpa [q] using tendsto_exp_comap_re_atBot.const_add b
    refine ((hF.continuousAt (ball_mem_nhds b hr)).tendsto.comp hq0).congr' ?_
    filter_upwards [hlA] with ζ hζ
    exact (hT ζ hζ).symm
  obtain ⟨p, hp, hpl⟩ := exists_tendsto_ordering hlA (fun t ht => by
    obtain ⟨t', ht', hsub⟩ := Filter.mem_comap.1 ht
    obtain ⟨c, hc⟩ := mem_atBot_sets.1 ht'
    exact ⟨{ζ | ζ.re < c}, preimage_mem_comap (Iio_mem_atBot c),
      fun ζ hζ => hsub (hc ζ.re (le_of_lt hζ)),
      (convex_halfSpace_lt Complex.reLm.isLinear c).isPreconnected⟩) hTc hlim
  have hpσ : ∀ (k : ℤ) i, p ((σ ^ k) i) = p i := fun k i => by
    have h1 : Tendsto (fun ζ : ℂ => ζ + k * (2 * π * I)) (comap Complex.re atBot)
        (comap Complex.re atBot) := by
      refine tendsto_comap_iff.2 (tendsto_comap.congr fun ζ => ?_)
      simp
    refine tendsto_nhds_unique (hpl _) (((hpl i).comp h1).congr' ?_)
    filter_upwards [hlA] with ζ hζ
    exact hpow ζ hζ k i
  -- the cycles
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  have : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let cyc : Fin d → Fin (Fintype.card Q) := fun i => e (Quotient.mk _ i)
  have hcyc : ∀ i i', cyc i = cyc i' ↔ ∃ k : ℤ, (σ ^ k) i = i' := fun i i' =>
    e.injective.eq_iff.trans Quotient.eq
  have hsurj : Function.Surjective cyc := fun j => by
    obtain ⟨i, hi⟩ := Quotient.exists_rep (e.symm j)
    exact ⟨i, by simp only [cyc, hi, Equiv.apply_symm_apply]⟩
  choose ι hι using hsurj
  set lab : ℂ → S → ℕ := fun w a =>
    if h : ∃ ζ i, ζ ∈ A ∧ q ζ = w ∧ T ζ i = a then (cyc h.choose_spec.choose : ℕ) else 0 with hlabdef
  have hlab : ∀ ζ ∈ A, ∀ i, lab (q ζ) (T ζ i) = cyc i := fun ζ hζ i => by
    have h : ∃ ζ' i', ζ' ∈ A ∧ q ζ' = q ζ ∧ T ζ' i' = T ζ i := ⟨ζ, i, hζ, rfl, rfl⟩
    simp only [hlabdef, dif_pos h]
    obtain ⟨h1, h2, h3⟩ := h.choose_spec.choose_spec
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (add_left_cancel (a := b) h2)
    have h4 := ((congrArg (fun z => T z _) hk).symm.trans h3)
    rw [hpow ζ hζ] at h4
    exact congrArg Fin.val ((hcyc _ _).2 ⟨k, hTn ζ hζ h4⟩)
  -- preimages and local ordering
  have hpre : ∀ x ∈ familyGraph F (ball b r \ {b}), ∃ ζ ∈ A, ∃ i, q ζ = x.1 ∧ T ζ i = x.2 := by
    rintro ⟨w, a⟩ ⟨⟨hw, hwb⟩, ha⟩
    have h0 : w - b ≠ 0 := sub_ne_zero.2 hwb
    have hqw : q (log (w - b)) = w := by simp [q, exp_log h0]
    have hζ : log (w - b) ∈ A := by
      show (log (w - b)).re < Real.log r
      rw [log_re]
      exact Real.log_lt_log (norm_pos_iff.2 h0) (by rwa [← dist_eq])
    obtain ⟨i, hi⟩ := mem_points_mk.1 (show a ∈ points (mk (T (log (w - b)))) by
      rw [hT _ hζ, Function.comp_apply, hqw]; exact ha)
    exact ⟨_, hζ, i, hqw, hi⟩
  -- the branches
  let m : Fin (Fintype.card Q) → ℕ := fun j => Function.minimalPeriod σ (ι j)
  have hm : ∀ j, 0 < m j := fun j => Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨orderOf σ, orderOf_pos σ, by
      show (σ : Fin d → Fin d)^[orderOf σ] (ι j) = ι j
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl⟩
  have hdvd : ∀ j (k : ℤ), (σ ^ k) (ι j) = ι j ↔ (m j : ℤ) ∣ k := by
    intro j k
    have hN : ∀ n : ℕ, (σ ^ (n : ℤ)) (ι j) = ι j ↔ (m j : ℤ) ∣ n := fun n => by
      rw [zpow_natCast, Int.natCast_dvd_natCast, ← Function.isPeriodicPt_iff_minimalPeriod_dvd,
        Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
    rcases k.eq_nat_or_neg with ⟨n, rfl | rfl⟩
    · exact hN n
    · rw [dvd_neg, ← hN, zpow_neg]
      exact Equiv.Perm.inv_eq_iff_eq.trans eq_comm
  let φ : Fin (Fintype.card Q) → ℂ → S := fun j z =>
    if z = 0 then p (ι j) else T (m j * log z) (ι j)
  have hmA : ∀ j (η : ℂ), ‖exp η‖ ^ m j < r → (m j : ℂ) * η ∈ A ∧
      q (m j * η) = b + exp η ^ m j := fun j η h => by
    refine ⟨?_, by simp [q, exp_nat_mul]⟩
    have h' : ‖exp ((m j : ℂ) * η)‖ < r := by rwa [exp_nat_mul, norm_pow]
    rw [norm_exp] at h'
    exact (Real.lt_log_iff_exp_lt hr).2 h'
  have hφexp : ∀ j (η : ℂ), (m j : ℂ) * η ∈ A → φ j (exp η) = T (m j * η) (ι j) := fun j η h => by
    simp only [φ, if_neg (exp_ne_zero η)]
    refine apply_log_exp (g := fun ζ => T (m j * ζ) (ι j)) fun k => ?_
    have h' : (m j : ℂ) * (η + k * (2 * π * I)) = m j * η + ((m j * k : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    show T (m j * (η + k * (2 * π * I))) (ι j) = T (m j * η) (ι j)
    rw [h', hpow _ h, (hdvd j _).2 (dvd_mul_right _ _)]
  refine ⟨Fintype.card Q, lab, m, φ, continuousOn_label fun w hw => ?_, fun x hx => ?_,
    fun a => ?_, fun j => ⟨hm j, fun z hz => ?_, fun z hz z' hz' he => ?_, fun z hz0 hzr => ?_,
      fun x hx hxj => ?_⟩⟩
  · -- near a point a logarithm depends continuously on it
    have h0 : w - b ≠ 0 := sub_ne_zero.2 hw.2
    have hz : log (w - b) ∈ A := by
      show (log (w - b)).re < Real.log r
      rw [log_re]
      exact Real.log_lt_log (norm_pos_iff.2 h0) (by rw [← dist_eq]; exact hw.1)
    set ζ₀ := log (w - b)
    -- the inverse of the exponential near `ζ₀`
    set L : ℂ → ℂ := fun v => ζ₀ + log ((v - b) / (w - b))
    have hL : ContinuousAt L w := by
      refine continuousAt_const.add (ContinuousAt.clog (by fun_prop) ?_)
      rw [div_self h0]
      exact one_mem_slitPlane
    have hL0 : L w = ζ₀ := by simp [L, div_self h0]
    have hqL : ∀ v, v ≠ b → q (L v) = v := fun v hv => by
      simp only [q, L, ζ₀]
      rw [exp_add, exp_log h0, exp_log (div_ne_zero (sub_ne_zero.2 hv) h0), mul_div_cancel₀ _ h0,
        add_sub_cancel]
    refine ⟨L ⁻¹' A ∩ {b}ᶜ, fun v => T (L v), fun i => cyc i, mem_nhdsWithin_of_mem_nhds
      (inter_mem (hL.preimage_mem_nhds (hAo.mem_nhds (by rwa [hL0])))
        (isOpen_compl_singleton.mem_nhds hw.2)), ?_, ?_, ?_, fun v hv => ?_⟩
    · exact (ContinuousAt.comp (g := T) (by rw [hL0]; exact hTc.continuousAt (hAo.mem_nhds hz))
        hL).continuousWithinAt
    · show mk (T (L w)) = F w
      rw [hL0, hT _ hz, Function.comp_apply, ← hL0, hqL w hw.2]
    · show Function.Injective (T (L w))
      rw [hL0]
      exact hTn _ hz
    · refine ⟨by rw [hT _ hv.1, Function.comp_apply, hqL v hv.2], fun i => ?_⟩
      have := hlab _ hv.1 i
      rwa [hqL v hv.2] at this
  · obtain ⟨ζ, hζ, i, h1, h2⟩ := hpre x hx
    rw [← h1, ← h2, hlab ζ hζ]
    exact (cyc i).2
  · rw [← hp, mem_points_mk]
    simp only [φ, if_true]
    refine ⟨fun ⟨i, hi⟩ => ⟨cyc i, ?_⟩, fun ⟨j, hj⟩ => ⟨ι j, hj⟩⟩
    obtain ⟨k, hk⟩ := (hcyc _ _).1 (hι (cyc i))
    rw [← hpσ k, hk, hi]
  · by_cases hz0 : z = 0
    · subst hz0
      refine ((continuousAt_iff_punctured_nhds).2 ?_).continuousWithinAt
      rw [← map_exp_comap_re_atBot, tendsto_map'_iff]
      simp only [φ, if_true]
      have h1 : Tendsto (fun η : ℂ => (m j : ℂ) * η) (comap Complex.re atBot)
          (comap Complex.re atBot) := by
        refine tendsto_comap_iff.2 ?_
        simp only [Function.comp_def, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
        exact tendsto_comap.const_mul_atBot (by exact_mod_cast hm j)
      refine ((hpl (ι j)).comp h1).congr' ?_
      filter_upwards [h1 hlA] with η hη
      exact (hφexp j η hη).symm
    · refine ContinuousAt.continuousWithinAt ?_
      have hzr : ‖exp (log z)‖ ^ m j < r := by rwa [exp_log hz0]
      have hA' := (hmA j _ hzr).1
      rw [← exp_log hz0, ContinuousAt]
      refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) (isOpenMap_exp.nhds_le _)
      rw [hφexp j _ hA']
      refine (((continuous_apply (ι j)).continuousAt.comp (hTc.continuousAt (hAo.mem_nhds hA'))).comp
        (f := fun η : ℂ => (m j : ℂ) * η) (by fun_prop)).congr' ?_
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (hAo.mem_nhds hA')] with η hη
      exact (hφexp j η hη).symm
  · simp only [Prod.mk.injEq, add_right_inj] at he
    by_cases h0 : z = 0
    · subst h0
      rw [zero_pow (hm j).ne', eq_comm, pow_eq_zero_iff (hm j).ne'] at he
      exact he.1.symm
    have h0' : z' ≠ 0 := fun h => h0 (by
      rw [h, zero_pow (hm j).ne', pow_eq_zero_iff (hm j).ne'] at he
      exact he.1)
    obtain ⟨η, rfl⟩ : ∃ η, exp η = z := ⟨_, exp_log h0⟩
    obtain ⟨η', rfl⟩ : ∃ η', exp η' = z' := ⟨_, exp_log h0'⟩
    obtain ⟨hA1, -⟩ := hmA j η hz
    obtain ⟨hA2, -⟩ := hmA j η' hz'
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1
      (show exp ((m j : ℂ) * η') = exp (m j * η) by rw [exp_nat_mul, exp_nat_mul, he.1])
    have h2 := he.2
    rw [hφexp j η hA1, hφexp j η' hA2, hk, hpow _ hA1] at h2
    obtain ⟨l, rfl⟩ := (hdvd j k).1 (hTn _ hA1 h2).symm
    refine (exp_eq_exp_iff_exists_int.2 ⟨l, ?_⟩).symm
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (hm j).ne') (hk.trans ?_)
    push_cast
    ring
  · obtain ⟨η, rfl⟩ : ∃ η, exp η = z := ⟨_, exp_log hz0⟩
    obtain ⟨hA1, hq1⟩ := hmA j η hzr
    rw [hφexp j η hA1, ← hq1, hlab _ hA1, hι]
    refine ⟨?_, rfl⟩
    rw [show F (q (m j * η)) = mk (T (m j * η)) from (hT _ hA1).symm, mem_points_mk]
    exact ⟨_, rfl⟩
  · obtain ⟨ζ, hζ, i, h1, h2⟩ := hpre x hx
    rw [← h1, ← h2, hlab ζ hζ] at hxj
    obtain ⟨k, hk⟩ := (hcyc _ _).1 ((hι j).trans (Fin.ext hxj).symm)
    obtain ⟨hsA, hsq⟩ := hshift ζ hζ k
    set η := (ζ + k * (2 * π * I)) / m j
    have hmη : (m j : ℂ) * η = ζ + k * (2 * π * I) :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (hm j).ne')
    have hpow' : b + exp η ^ m j = x.1 := by rw [← exp_nat_mul, hmη, ← h1, ← hsq]
    refine ⟨exp η, ?_, Prod.ext hpow' ?_⟩
    · have := hx.1.1
      rwa [← hpow', mem_ball, dist_eq, add_sub_cancel_left, norm_pow] at this
    · show φ j (exp η) = x.2
      rw [hφexp j η (by rwa [hmη]), hmη, hpow ζ hζ k, hk, h2]

/-- **The branches at a point of the circle.** -/
theorem exists_branches_circle (hb : ‖b‖ = 1) (hr : 0 < r)
    (hF : ContinuousOn F (ball b r ∩ closedBall 0 1))
    (hn : ∀ w ∈ ball b r ∩ closedBall 0 1, w ≠ b → (points (F w)).Nodup) :
    ∃ r' > 0, r' ≤ r ∧ ∃ (lab : ℂ → S → ℕ) (σ : Fin d → ℂ → S),
      ContinuousOn (fun x : ℂ × S => lab x.1 x.2)
        (familyGraph F ((ball b r' ∩ closedBall 0 1) \ {b})) ∧
      (∀ j, ContinuousOn (σ j) (ball b r' ∩ closedBall 0 1)) ∧
      (∀ w ∈ ball b r' ∩ closedBall 0 1, mk (fun j => σ j w) = F w) ∧
      ∀ w ∈ (ball b r' ∩ closedBall 0 1) \ {b}, ∀ j, lab w (σ j w) = j := by
  classical
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set A : Set ℂ := {ζ | ζ.re < Real.log ρ} ∩ ({ζ | 0 ≤ ζ.im} ∩ {ζ | ζ.im ≤ π})
  have hA : Convex ℝ A := (convex_halfSpace_lt Complex.reLm.isLinear _).inter
    ((convex_halfSpace_ge Complex.imLm.isLinear _).inter
      (convex_halfSpace_le Complex.imLm.isLinear _))
  set q : ℂ → ℂ := fun ζ => fromHalfPlane b (exp ζ)
  have hi : ∀ ζ ∈ A, 0 ≤ (exp ζ).im := fun ζ hζ => by
    rw [exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hζ.2.1 hζ.2.2)
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hdist : ∀ z : ℂ, 0 ≤ z.im → dist (fromHalfPlane b z) b ≤ 2 * ‖z‖ := fun z hz => by
    have h0 := I_add_ne_zero hz
    have h : fromHalfPlane b z - b = -(2 * b * z) / (I + z) := by
      rw [fromHalfPlane, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0]; ring
    have h1 : 1 ≤ ‖I + z‖ := le_trans (by simp; rw [abs_of_nonneg (by linarith)]; linarith)
      (abs_im_le_norm _)
    rw [dist_eq, h, norm_div, norm_neg, norm_mul, norm_mul, hb, Complex.norm_two, mul_one]
    exact div_le_self (by positivity) h1
  have hq : ∀ ζ ∈ A, q ζ ∈ ball b r ∩ closedBall 0 1 ∧ q ζ ≠ b := fun ζ hζ => by
    refine ⟨⟨mem_ball.2 ((hdist _ (hi ζ hζ)).trans_lt ?_),
      mem_closedBall_zero_iff.2 (norm_fromHalfPlane hb (hi ζ hζ)).1⟩, fun h => ?_⟩
    · rw [norm_exp]
      linarith [(Real.lt_log_iff_exp_lt hρ0).1 hζ.1, hρ]
    · have h' := (toHalfPlane_fromHalfPlane hb (I_add_ne_zero (hi ζ hζ))).2
      rw [show fromHalfPlane b (exp ζ) = b from h] at h'
      simp [toHalfPlane] at h'
      exact exp_ne_zero ζ h'.symm
  have hqc : ContinuousOn q A := fun ζ hζ =>
    ((analyticAt_fromHalfPlane (I_add_ne_zero (hi ζ hζ))).continuousAt.comp
      continuous_exp.continuousAt).continuousWithinAt
  obtain ⟨p₀, hp₀⟩ := mk_surjective (F (q ((Real.log ρ - 1 : ℝ) : ℂ)))
  have ha₀ : ((Real.log ρ - 1 : ℝ) : ℂ) ∈ A := ⟨by simp, by simp, by simp [Real.pi_pos.le]⟩
  obtain ⟨T, hTc, -, hT⟩ := exists_continuousOn_ordering hA (F := F ∘ q)
    (hF.comp hqc fun ζ hζ => (hq ζ hζ).1) (fun ζ hζ => hn _ (hq ζ hζ).1 (hq ζ hζ).2) ha₀ hp₀
  set l := comap Complex.re atBot ⊓ 𝓟 A
  have hlA : A ∈ l := mem_inf_of_right (mem_principal_self A)
  have hbasis : ∀ t ∈ l, ∃ c : ℝ, {ζ : ℂ | ζ.re < c} ∩ A ⊆ t := fun t ht => by
    obtain ⟨t₁, ht₁, hsub⟩ := Filter.mem_comap.1 (mem_inf_principal.1 ht)
    obtain ⟨c, hc⟩ := mem_atBot_sets.1 ht₁
    exact ⟨c, fun ζ hζ => hsub (hc ζ.re (le_of_lt hζ.1)) hζ.2⟩
  have : l.NeBot := forall_mem_nonempty_iff_neBot.1 fun t ht => by
    obtain ⟨c, hc⟩ := hbasis t ht
    refine ⟨((min c (Real.log ρ) - 1 : ℝ) : ℂ), hc ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      simp [Real.pi_pos.le] <;> linarith [min_le_left c (Real.log ρ), min_le_right c (Real.log ρ)]
  have hlim : Tendsto (fun ζ => mk (T ζ)) l (𝓝 (F b)) := by
    have hq0 : Tendsto q l (𝓝[ball b r ∩ closedBall 0 1] b) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_of_mem hlA fun ζ hζ => (hq ζ hζ).1⟩
      have h := (analyticAt_fromHalfPlane (c := b) (z := 0) (by simp)).continuousAt.tendsto.comp
        (tendsto_exp_comap_re_atBot.mono_left (inf_le_left : l ≤ _))
      simpa [fromHalfPlane, q, Function.comp_def] using h
    refine (((hF b ⟨mem_ball_self hr, mem_closedBall_zero_iff.2 hb.le⟩).tendsto).comp hq0).congr' ?_
    filter_upwards [hlA] with ζ hζ
    exact (hT ζ hζ).symm
  obtain ⟨p, hp, hpl⟩ := exists_tendsto_ordering hlA (fun t ht => by
    obtain ⟨c, hc⟩ := hbasis t ht
    exact ⟨_, inter_mem (mem_inf_of_left (preimage_mem_comap (Iio_mem_atBot c))) hlA, hc,
      ((convex_halfSpace_lt Complex.reLm.isLinear c).inter hA).isPreconnected⟩) hTc hlim
  -- a neighbourhood of the point in the disc
  have hM : ContinuousAt (toHalfPlane b) b :=
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
      (continuousAt_const.add continuousAt_id) (by simp [← two_mul, hb0])
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (hM.preimage_mem_nhds (ball_mem_nhds _ hρ0))
    ((continuous_const.add continuous_id).continuousAt.eventually_ne
      (show b + b ≠ 0 by simp [← two_mul, hb0])))
  set r' := min r₁ r
  have hW : ∀ w ∈ (ball b r' ∩ closedBall 0 1) \ {b},
      toHalfPlane b w ≠ 0 ∧ 0 ≤ (toHalfPlane b w).im ∧ log (toHalfPlane b w) ∈ A ∧
        q (log (toHalfPlane b w)) = w ∧ b + w ≠ 0 := by
    rintro w ⟨⟨hw, hwD⟩, hwb⟩
    obtain ⟨h1, h2 : b + w ≠ 0⟩ := hr₁' (ball_subset_ball (min_le_left _ _) hw)
    obtain ⟨-, h3⟩ := fromHalfPlane_toHalfPlane hb h2
    have h0 : toHalfPlane b w ≠ 0 := fun h => hwb (by
      rw [h] at h3
      simpa [fromHalfPlane] using h3.symm)
    have him : 0 ≤ (toHalfPlane b w).im := by
      rw [im_toHalfPlane hb]
      have := mem_closedBall_zero_iff.1 hwD
      exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
    refine ⟨h0, him, ⟨?_, ?_, ?_⟩, by simp [q, exp_log h0, h3], h2⟩
    · show (log (toHalfPlane b w)).re < Real.log ρ
      rw [log_re]
      refine Real.log_lt_log (norm_pos_iff.2 h0) ?_
      simpa [mem_ball, dist_eq, toHalfPlane] using h1
    · show 0 ≤ (log (toHalfPlane b w)).im
      rw [log_im]
      exact arg_nonneg_iff.2 him
    · show (log (toHalfPlane b w)).im ≤ π
      rw [log_im]
      exact arg_le_pi _
  set σ : Fin d → ℂ → S := fun j w => if w = b then p j else T (log (toHalfPlane b w)) j
  have hlog : ∀ w ∈ (ball b r' ∩ closedBall 0 1) \ {b}, ContinuousWithinAt
      (fun v => log (toHalfPlane b v)) ((ball b r' ∩ closedBall 0 1) \ {b}) w := fun w hw => by
    obtain ⟨h0, him, -, -, hne⟩ := hW w hw
    have hMw : ContinuousAt (toHalfPlane b) w :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) hne
    by_cases hs : toHalfPlane b w ∈ slitPlane
    · exact (hMw.clog hs).continuousWithinAt
    · obtain ⟨hre, him0⟩ : (toHalfPlane b w).re < 0 ∧ (toHalfPlane b w).im = 0 := by
        rw [mem_slitPlane_iff] at hs
        push Not at hs
        exact ⟨lt_of_le_of_ne hs.1 fun h => h0 (Complex.ext h hs.2), hs.2⟩
      exact (continuousWithinAt_log_of_re_neg_of_im_zero hre him0).comp hMw.continuousWithinAt
        fun v hv => (hW v hv).2.1
  have hσ : ∀ w ∈ (ball b r' ∩ closedBall 0 1) \ {b},
      (fun j => σ j w) = T (log (toHalfPlane b w)) := fun w hw => funext fun j => by
    simp only [σ, if_neg (show w ≠ b from hw.2)]
  have hmk : ∀ w ∈ (ball b r' ∩ closedBall 0 1) \ {b}, mk (fun j => σ j w) = F w ∧
      Function.Injective fun j => σ j w := fun w hw => by
    obtain ⟨-, -, hA', hq', -⟩ := hW w hw
    rw [hσ w hw]
    refine ⟨(hT _ hA').trans (congrArg F hq'), nodup_points_mk.1 ?_⟩
    rw [hT _ hA']
    exact hn _ (hq _ hA').1 (hq _ hA').2
  have hσc : ∀ j, ContinuousOn (σ j) (ball b r' ∩ closedBall 0 1) := fun j w hw => by
    by_cases hwb : w = b
    · subst hwb
      rw [← continuousWithinAt_sdiff_self]
      have hto : Tendsto (fun v => log (toHalfPlane w v))
          (𝓝[(ball w r' ∩ closedBall 0 1) \ {w}] w) l := by
        refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2
          (eventually_nhdsWithin_of_forall fun v hv => (hW v hv).2.2.1)⟩
        have h1 : Tendsto (fun v => ‖toHalfPlane w v‖) (𝓝[(ball w r' ∩ closedBall 0 1) \ {w}] w)
            (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_,
            eventually_nhdsWithin_of_forall fun v hv => norm_ne_zero_iff.2 (hW v hv).1⟩
          have := (hM.norm.tendsto).mono_left
            (nhdsWithin_le_nhds (s := (ball w r' ∩ closedBall 0 1) \ {w}))
          simpa [toHalfPlane] using this
        exact (Real.tendsto_log_nhdsNE_zero.comp h1).congr fun v => (log_re _).symm
      show Tendsto (σ j) (𝓝[(ball w r' ∩ closedBall 0 1) \ {w}] w) (𝓝 (σ j w))
      simp only [σ, if_true]
      refine ((hpl j).comp hto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [Function.comp_apply]
      exact (congrFun (hσ v hv) j).symm
    · have hw' : w ∈ (ball b r' ∩ closedBall 0 1) \ {b} := ⟨hw, hwb⟩
      have h1 : ContinuousWithinAt (fun v => T (log (toHalfPlane b v)) j)
          ((ball b r' ∩ closedBall 0 1) \ {b}) w :=
        (continuous_apply j).continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (g := T) (f := fun v => log (toHalfPlane b v))
            (hTc _ (hW w hw').2.2.1) (hlog w hw') fun v hv => (hW v hv).2.2.1)
      refine ((h1.congr (fun v hv => congrFun (hσ v hv) j) (congrFun (hσ w hw') j))
        ).mono_of_mem_nhdsWithin ?_
      exact inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hwb))
  set lab : ℂ → S → ℕ := fun w a => if h : ∃ j, σ j w = a then (h.choose : ℕ) else 0
  have hlab : ∀ w ∈ (ball b r' ∩ closedBall 0 1) \ {b}, ∀ j, lab w (σ j w) = j := fun w hw j => by
    have h : ∃ i, σ i w = σ j w := ⟨j, rfl⟩
    simp only [lab, dif_pos h]
    exact congrArg Fin.val ((hmk w hw).2 h.choose_spec)
  refine ⟨r', lt_min hr₁ hr, min_le_right _ _, lab, σ, continuousOn_label fun w hw => ?_, hσc,
    fun w hw => ?_, hlab⟩
  · exact ⟨_, fun v j => σ j v, fun j => j, self_mem_nhdsWithin,
      (continuousOn_pi.2 hσc w hw.1).mono sdiff_subset, (hmk w hw).1, (hmk w hw).2,
      fun v hv => ⟨(hmk v hv).1, hlab v hv⟩⟩
  · by_cases hwb : w = b
    · subst hwb
      simp only [σ, if_true]
      exact hp
    · exact (hmk w ⟨hw, hwb⟩).1

end SymmetricProductSpace

end
