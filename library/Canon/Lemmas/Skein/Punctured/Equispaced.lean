/-
Reparametrisation of a lifted curve with its wall points at equally spaced parameters.
-/
import Canon.Lemmas.Skein.Punctured.Arcs
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Data.Finset.Sort

/-!
# Wall points at equally spaced parameters

A lifted simple closed curve of the once-punctured torus which crosses the walls `x ∈ ℤ` and
`y ∈ ℤ` transversally has finitely many wall parameters in a period.  If there is one, the wall
parameters are the values of a strictly increasing sequence indexed by the integers, and a smooth
change of parameter which commutes with `t ↦ t + 1` moves them to the parameters `k / N`.

## Main results

* `Skein.Punctured.IsTransverse.finite_isWall`: finitely many wall parameters in a period.
* `Skein.Punctured.exists_strictMono_forall_add_eq`: the points of a discrete periodic subset of
  the line in increasing order.
* `Skein.Punctured.exists_contDiff_deriv_pos_apply_div`: a smooth increasing change of parameter
  with prescribed values at the parameters `k / N`.
* `Skein.Punctured.pClass_eq_of_range_eq`: the class of a curve depends on its image only.
* `Skein.Punctured.exists_equispaced`: a transverse curve without returning arcs which meets the
  walls can be put in normal position by a change of parameter.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Punctured

open Set Filter

/-! ### Wall parameters are isolated -/

/-- A differentiable function whose derivative does not vanish where the function takes an integer
value takes no integer value in a punctured neighbourhood of any point. -/
theorem eventually_not_exists_int_eq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : (∃ m : ℤ, f x = m) → f' ≠ 0) : ∀ᶠ s in 𝓝[≠] x, ¬ ∃ m : ℤ, f s = m := by
  by_cases hm : ∃ m : ℤ, f x = m
  · obtain ⟨m, hm'⟩ := hm
    have h1 : ∀ᶠ s in 𝓝[≠] x, f s ≠ m := hf.eventually_ne (h ⟨m, hm'⟩)
    have h2 : ∀ᶠ s in 𝓝[≠] x, |f s - m| < 1 := by
      have hc : ContinuousAt (fun s => |f s - m|) x :=
        (hf.continuousAt.sub continuousAt_const).abs
      have hx : |f x - m| < 1 := by rw [hm']; simp
      exact eventually_nhdsWithin_of_eventually_nhds (hc.eventually_lt continuousAt_const hx)
    filter_upwards [h1, h2] with s hs1 hs2
    rintro ⟨m', hm'⟩
    rw [hm'] at hs1 hs2
    have h3 : |m' - m| < 1 := by exact_mod_cast hs2
    have h4 : m' = m := by
      rw [Int.abs_lt_one_iff] at h3
      omega
    exact hs1 (by rw [h4])
  · have hopen : IsOpen (range ((↑) : ℤ → ℝ))ᶜ :=
      Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl
    have hx : f x ∈ (range ((↑) : ℤ → ℝ))ᶜ := fun ⟨m, hm'⟩ => hm ⟨m, hm'.symm⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (hf.continuousAt.eventually (hopen.mem_nhds hx))] with s hs
    rintro ⟨m, hm'⟩
    exact hs ⟨m, hm'.symm⟩

/-- Near any parameter, a curve transverse to the walls has no further wall parameter. -/
theorem IsTransverse.eventually_not_isWall {c : ℝ → ℝ × ℝ} (ht : IsTransverse c)
    (hd : Differentiable ℝ c) (x : ℝ) : ∀ᶠ s in 𝓝[≠] x, ¬ IsWall c s := by
  have hd1 : HasDerivAt (fun s => (c s).1) (deriv c x).1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt
  have hd2 : HasDerivAt (fun s => (c s).2) (deriv c x).2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt
  filter_upwards [eventually_not_exists_int_eq hd1 (ht x).1,
    eventually_not_exists_int_eq hd2 (ht x).2] with s h1 h2
  rintro (h | h)
  exacts [h1 h, h2 h]

/-- A curve transverse to the walls has finitely many wall parameters in a period. -/
theorem IsTransverse.finite_isWall {c : ℝ → ℝ × ℝ} (ht : IsTransverse c)
    (hd : Differentiable ℝ c) : {s : ℝ | s ∈ Ico (0 : ℝ) 1 ∧ IsWall c s}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact
    isCompact_Icc (fun s hs => Ico_subset_Icc_self hs.1)
  have h1 : ∃ᶠ s in 𝓝[≠] x, s ∈ {s : ℝ | s ∈ Ico (0 : ℝ) 1 ∧ IsWall c s} :=
    accPt_iff_frequently_nhdsNE.1 hx
  obtain ⟨s, hs, hs'⟩ := (h1.and_eventually (ht.eventually_not_isWall hd x)).exists
  exact hs' hs.2

/-! ### The wall parameters in increasing order -/

/-- If a property of real numbers is invariant under `s ↦ s + 1`, holds somewhere, and holds at
finitely many points of `[0, 1)`, `N` say, then the numbers with the property are the values of a
strictly increasing sequence `σ`, indexed by the integers, with `σ (k + N) = σ k + 1`. -/
theorem exists_strictMono_forall_add_eq {P : ℝ → Prop} (hP : ∀ s, P (s + 1) ↔ P s)
    (hfin : {s : ℝ | s ∈ Ico (0 : ℝ) 1 ∧ P s}.Finite) (hne : ∃ s, P s) :
    0 < hfin.toFinset.card ∧ ∃ σ : ℤ → ℝ, StrictMono σ ∧
      (∀ k, σ (k + hfin.toFinset.card) = σ k + 1) ∧ ∀ x, P x ↔ ∃ k, x = σ k := by
  have hp : Function.Periodic P 1 := fun s => propext (hP s)
  have hint : ∀ (s : ℝ) (q : ℤ), P (s + q) ↔ P s := fun s q => by
    have h := hp.int_mul q s
    rw [mul_one] at h
    exact iff_of_eq h
  have hfract : ∀ x, P x → Int.fract x ∈ Ico (0 : ℝ) 1 ∧ P (Int.fract x) := fun x hx => by
    refine ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, ?_⟩
    have h := (hint x (-⌊x⌋)).2 hx
    rwa [Int.cast_neg, ← sub_eq_add_neg] at h
  set S : Finset ℝ := hfin.toFinset with hS
  have hmem : ∀ y, y ∈ S ↔ y ∈ Ico (0 : ℝ) 1 ∧ P y := fun y => by
    rw [hS, Set.Finite.mem_toFinset]
    rfl
  set N : ℕ := S.card with hN
  -- the property holds at a point of `[0, 1)`
  have hNpos : 0 < N := by
    obtain ⟨x, hx⟩ := hne
    exact Finset.card_pos.2 ⟨Int.fract x, (hmem _).2 (hfract x hx)⟩
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hNpos.ne'
  -- the points of `[0, 1)` in increasing order
  set emb : Fin N ↪o ℝ := S.orderEmbOfFin rfl with hemb
  set e : ℕ → ℝ := fun i => if h : i < N then emb ⟨i, h⟩ else 0 with he
  have heS : ∀ i, i < N → e i ∈ Ico (0 : ℝ) 1 ∧ P (e i) := fun i hi => by
    rw [he]
    simp only [dif_pos hi]
    exact (hmem _).1 (S.orderEmbOfFin_mem rfl _)
  have hemono : ∀ i j, i < j → j < N → e i < e j := fun i j hij hj => by
    rw [he]
    simp only [dif_pos hj, dif_pos (hij.trans hj)]
    exact emb.strictMono hij
  have hesurj : ∀ y, y ∈ Ico (0 : ℝ) 1 ∧ P y → ∃ i, i < N ∧ e i = y := fun y hy => by
    have hr : y ∈ Set.range emb := by
      rw [hemb, Finset.range_orderEmbOfFin]
      exact (hmem y).2 hy
    obtain ⟨i, hi⟩ := hr
    refine ⟨i, i.2, ?_⟩
    rw [he]
    simp only [dif_pos i.2]
    exact hi
  -- the enumeration: `σ (r + N * q) = e r + q` for `r < N`
  set σ : ℤ → ℝ := fun k => e (k % N).toNat + ((k / N : ℤ) : ℝ) with hσ
  have key : ∀ (r : ℕ) (q : ℤ), r < N → σ (r + N * q) = e r + q := fun r q hr => by
    have hr' : (r : ℤ) < N := by exact_mod_cast hr
    rw [hσ]
    simp only
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg r) hr',
      Int.add_mul_ediv_left _ _ hNz, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r) hr',
      Int.toNat_natCast, zero_add]
  have decomp : ∀ k : ℤ, ∃ (r : ℕ) (q : ℤ), r < N ∧ k = r + N * q := fun k => by
    have h0 : 0 ≤ k % N := Int.emod_nonneg k hNz
    refine ⟨(k % N).toNat, k / N, (Int.toNat_lt h0).2 (Int.emod_lt_of_pos k (by omega)), ?_⟩
    rw [Int.toNat_of_nonneg h0, Int.emod_add_mul_ediv]
  refine ⟨hNpos, σ, strictMono_int_of_lt_succ fun k => ?_, fun k => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨r, q, hr, rfl⟩ := decomp k
    rw [key r q hr]
    rcases Nat.lt_or_ge (r + 1) N with h1 | h1
    · have h2 : (r : ℤ) + N * q + 1 = ((r + 1 : ℕ) : ℤ) + N * q := by
        push_cast
        ring
      rw [h2, key (r + 1) q h1]
      linarith [hemono r (r + 1) (Nat.lt_succ_self r) h1]
    · have h2 : (r : ℤ) + N * q + 1 = ((0 : ℕ) : ℤ) + N * (q + 1) := by
        have h3 : r + 1 = N := by omega
        push_cast [← h3]
        ring
      rw [h2, key 0 (q + 1) hNpos]
      push_cast
      linarith [(heS r hr).1.2, (heS 0 hNpos).1.1]
  · obtain ⟨r, q, hr, rfl⟩ := decomp k
    have h2 : (r : ℤ) + N * q + N = (r : ℤ) + N * (q + 1) := by ring
    rw [h2, key r q hr, key r (q + 1) hr]
    push_cast
    ring
  · obtain ⟨i, hi, hie⟩ := hesurj (Int.fract x) (hfract x hx)
    refine ⟨i + N * ⌊x⌋, ?_⟩
    rw [key i ⌊x⌋ hi, hie]
    exact (Int.fract_add_floor x).symm
  · rintro ⟨k, rfl⟩
    obtain ⟨r, q, hr, rfl⟩ := decomp k
    rw [key r q hr]
    exact (hint _ q).2 (heS r hr).2

/-! ### The change of parameter -/

/-- The steps of a strictly increasing sequence `σ` with `σ (k + N) = σ k + 1` are bounded below
by a positive constant. -/
theorem exists_pos_forall_le_sub {N : ℕ} (hN : 0 < N) {σ : ℤ → ℝ} (hσ : StrictMono σ)
    (hper : ∀ k, σ (k + N) = σ k + 1) : ∃ m : ℝ, 0 < m ∧ ∀ k, m ≤ σ (k + 1) - σ k := by
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image (Finset.range N)
    (fun i : ℕ => σ ((i : ℤ) + 1) - σ i) ⟨0, Finset.mem_range.2 hN⟩
  refine ⟨σ ((i₀ : ℤ) + 1) - σ i₀, sub_pos.2 (hσ (lt_add_one _)), fun k => ?_⟩
  have hg : Function.Periodic (fun k : ℤ => σ (k + 1) - σ k) (N : ℤ) := fun k => by
    show σ (k + N + 1) - σ (k + N) = σ (k + 1) - σ k
    rw [add_right_comm, hper, hper]
    ring
  have hk : σ (k + 1) - σ k = σ (k % N + 1) - σ (k % N) := by
    have h := hg.int_mul (k / N) (k % N)
    rw [Int.cast_id, mul_comm, Int.emod_add_mul_ediv] at h
    exact h
  have h0 : 0 ≤ k % N := Int.emod_nonneg k hNz
  have h1 : (k % N).toNat < N := (Int.toNat_lt h0).2 (Int.emod_lt_of_pos k (by omega))
  have h2 := hmin (k % N).toNat (Finset.mem_range.2 h1)
  rw [Int.toNat_of_nonneg h0] at h2
  rw [hk]
  exact h2

/-- A strictly increasing sequence `σ` with `σ (k + N) = σ k + 1` is interpolated at the
parameters `k / N` by a smooth function with positive derivative which commutes with
`t ↦ t + 1`. -/
theorem exists_contDiff_deriv_pos_apply_div {N : ℕ} (hN : 0 < N) {σ : ℤ → ℝ} (hσ : StrictMono σ)
    (hper : ∀ k, σ (k + N) = σ k + 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, φ (t + 1) = φ t + 1) ∧
      ∀ k : ℤ, φ (k / N) = σ k := by
  obtain ⟨m, hm, hstep⟩ := exists_pos_forall_le_sub hN hσ hper
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℤ → ℝ := fun q => σ q - m * q with ha
  have hamono : ∀ q, 0 ≤ a (q + 1) - a q := fun q => by
    rw [ha]
    push_cast
    linarith [hstep q]
  refine ⟨fun t => N * m * t + Real.stair a (2 * N * t + 1 / 2), ?_, fun t => ?_, fun t => ?_,
    fun k => ?_⟩
  · exact (contDiff_const.mul contDiff_id).add
      ((Real.contDiff_stair a).comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  · -- the derivative is at least `N * m`
    set τ : ℝ := 2 * N * t + 1 / 2 with hτ
    set q : ℤ := ⌈τ / 2⌉ - 1 with hq
    have h1 : 2 * (q : ℝ) < τ := by
      have := Int.ceil_lt_add_one (τ / 2)
      rw [hq]
      push_cast
      linarith
    have h2 : τ < 2 * q + 3 := by
      have := Int.le_ceil (τ / 2)
      rw [hq]
      push_cast
      linarith
    have hs := Real.hasDerivAt_stair a h1 h2
    have hlin : HasDerivAt (fun t : ℝ => 2 * N * t + 1 / 2) (2 * N) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * (N : ℝ))).add_const (1 / 2)
    have hcomp : HasDerivAt (Real.stair a ∘ fun t : ℝ => 2 * N * t + 1 / 2)
        ((a (q + 1) - a q) * deriv Real.smoothTransition (τ - 2 * q - 1) * (2 * N)) t :=
      HasDerivAt.comp t hs hlin
    have hmul : HasDerivAt (fun t : ℝ => N * m * t) (N * m) t := by
      simpa using (hasDerivAt_id t).const_mul ((N : ℝ) * m)
    have hd : HasDerivAt (fun t : ℝ => N * m * t + Real.stair a (2 * N * t + 1 / 2))
        (N * m + (a (q + 1) - a q) * deriv Real.smoothTransition (τ - 2 * q - 1) * (2 * N)) t :=
      hmul.add hcomp
    rw [hd.deriv]
    have h3 : 0 ≤ deriv Real.smoothTransition (τ - 2 * q - 1) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h4 : 0 ≤ (a (q + 1) - a q) * deriv Real.smoothTransition (τ - 2 * q - 1) * (2 * N) :=
      mul_nonneg (mul_nonneg (hamono q) h3) (by positivity)
    have h5 : 0 < (N : ℝ) * m := mul_pos hN' hm
    linarith
  · -- one turn
    have h1 : Real.stair a (2 * N * (t + 1) + 1 / 2) =
        Real.stair (fun q => a (q + N)) (2 * N * t + 1 / 2) := by
      rw [Real.stair_shift]
      congr 1
      push_cast
      ring
    have h2 : (fun q : ℤ => a (q + N)) = fun q => a q + (1 - m * N) := by
      funext q
      rw [ha]
      simp only
      rw [hper]
      push_cast
      ring
    have h3 : Real.stair (fun q => a q + (1 - m * N)) (2 * N * t + 1 / 2) =
        Real.stair a (2 * N * t + 1 / 2) + (1 - m * N) := by
      simp only [Real.stair]
      ring
    show N * m * (t + 1) + Real.stair a (2 * N * (t + 1) + 1 / 2) =
      N * m * t + Real.stair a (2 * N * t + 1 / 2) + 1
    rw [h1, h2, h3]
    ring
  · show N * m * ((k : ℝ) / N) + Real.stair a (2 * N * ((k : ℝ) / N) + 1 / 2) = σ k
    have h1 : 2 * (N : ℝ) * ((k : ℝ) / N) = 2 * k := by
      field_simp
    rw [h1, Real.stair_of_mem_Icc a (q := k) (by linarith) (by linarith), ha]
    field_simp
    ring

/-! ### The reparametrised curve -/

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- Two curves with the same image have the same class. -/
theorem pClass_eq_of_range_eq {c c₁ : ℝ → ℝ × ℝ} (h : range c₁ = range c) :
    pClass o' R A ![c₁] = pClass o' R A ![c] := by
  have hset : ∀ c : ℝ → ℝ × ℝ, pSet ![c] = proj '' range c := fun c => by
    ext x
    simp only [pSet, Matrix.cons_val_fin_one, mem_iUnion, mem_range, exists_const, mem_image,
      exists_exists_eq_and]
  rw [pClass, pClass, hset, hset, h]

/-- A lifted simple closed curve which crosses the walls transversally, meets them and has no
returning arc can be reparametrised so as to be in normal position, with its `N` wall points at
the parameters `k / N`. -/
theorem exists_equispaced {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (ht : IsTransverse c)
    (hr : ¬ HasReturn c) (hw : ∃ s, IsWall c s) :
    ∃ (N : ℕ) (c₁ : ℝ → ℝ × ℝ), IsNormal N c₁ w ∧ range c₁ = range c ∧ wallCount c = N := by
  obtain ⟨hsm, hadd, hvel, hoff, hinj⟩ := hc
  have hdiff : Differentiable ℝ c := hsm.differentiable (by simp)
  have hfin := ht.finite_isWall hdiff
  -- the wall parameters in increasing order
  have hwall : ∀ s, IsWall c (s + 1) ↔ IsWall c s := fun s => by
    unfold IsWall
    rw [hadd s]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨m, hm⟩
      exact ⟨m - w.1, by rw [Int.cast_sub, ← hm, Prod.fst_add, add_sub_cancel_right]⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + w.1, by rw [Int.cast_add, ← hm, Prod.fst_add]⟩
    · rintro ⟨m, hm⟩
      exact ⟨m - w.2, by rw [Int.cast_sub, ← hm, Prod.snd_add, add_sub_cancel_right]⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + w.2, by rw [Int.cast_add, ← hm, Prod.snd_add]⟩
  obtain ⟨hNpos, σ, hσ, hσper, hσW⟩ := exists_strictMono_forall_add_eq hwall hfin hw
  have hcount : wallCount c = hfin.toFinset.card := Nat.card_eq_card_finite_toFinset hfin
  -- the change of parameter
  obtain ⟨φ, hφsm, hφpos, hφadd, hφσ⟩ := exists_contDiff_deriv_pos_apply_div hNpos hσ hσper
  have hφmono : StrictMono φ := strictMono_of_deriv_pos hφpos
  have hφint : ∀ (t : ℝ) (k : ℤ), φ (t + k) = φ t + k := fun t k => by
    have hp : Function.Periodic (fun t => φ t - t) 1 := fun t => by
      show φ (t + 1) - (t + 1) = φ t - t
      rw [hφadd]
      ring
    have h := hp.int_mul k t
    simp only [mul_one] at h
    linarith
  have hφsurj : Function.Surjective φ := fun y => by
    have h1 : φ (⌊y - φ 0⌋ : ℝ) = φ 0 + ⌊y - φ 0⌋ := by
      rw [← hφint 0, zero_add]
    have h2 : φ ((⌊y - φ 0⌋ : ℝ) + 1) = φ 0 + ⌊y - φ 0⌋ + 1 := by
      rw [hφadd, h1]
    have h3 : y ∈ Icc (φ (⌊y - φ 0⌋ : ℝ)) (φ ((⌊y - φ 0⌋ : ℝ) + 1)) := by
      rw [h1, h2]
      constructor
      · linarith [Int.floor_le (y - φ 0)]
      · linarith [Int.lt_floor_add_one (y - φ 0)]
    obtain ⟨t, -, ht'⟩ := intermediate_value_Icc (by linarith) hφsm.continuous.continuousOn h3
    exact ⟨t, ht'⟩
  have hderiv : ∀ t, HasDerivAt (fun t => c (φ t)) (deriv φ t • deriv c (φ t)) t := fun t =>
    (hdiff (φ t)).hasDerivAt.scomp t (hφsm.differentiable (by simp) t).hasDerivAt
  refine ⟨hfin.toFinset.card, fun t => c (φ t), ⟨hNpos, ⟨hsm.comp hφsm, fun s => ?_, fun s => ?_,
    fun s => hoff _, fun s s' h => ?_⟩, fun s => ⟨fun h => ?_, fun h => ?_⟩, fun s => ?_, ?_⟩,
    hφsurj.range_comp c, hcount⟩
  · show c (φ (s + 1)) = c (φ s) + ((w.1 : ℝ), (w.2 : ℝ))
    rw [hφadd, hadd]
  · rw [(hderiv s).deriv]
    exact smul_ne_zero (hφpos s).ne' (hvel _)
  · obtain ⟨k, hk⟩ := hinj _ _ h
    exact ⟨k, hφmono.injective (by rw [hk, hφint])⟩
  · rw [(hderiv s).deriv, Prod.smul_fst, smul_eq_mul]
    exact mul_ne_zero (hφpos s).ne' ((ht (φ s)).1 h)
  · rw [(hderiv s).deriv, Prod.smul_snd, smul_eq_mul]
    exact mul_ne_zero (hφpos s).ne' ((ht (φ s)).2 h)
  · show IsWall c (φ s) ↔ ∃ k : ℤ, s = k / hfin.toFinset.card
    rw [hσW]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, hφmono.injective (by rw [hk, hφσ])⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, hφσ k⟩
  · rintro ⟨a, b, hab, hno, hsame⟩
    refine hr ⟨φ a, φ b, hφmono hab, fun s hs => ?_, hsame⟩
    obtain ⟨t, rfl⟩ := hφsurj s
    exact hno t ⟨hφmono.lt_iff_lt.1 hs.1, hφmono.lt_iff_lt.1 hs.2⟩

end Skein.Punctured
