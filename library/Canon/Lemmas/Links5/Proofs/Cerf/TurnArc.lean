/-
Turning a loop of a core from one plane of a chart into another.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.CoreCoord
import Canon.Lemmas.Links5.Proofs.Cerf.PlanarCore
import Canon.Lemmas.Links5.Proofs.Cerf.Reframe

/-!
# Turning a loop of a core

An arc of the core of a tube in a chart runs partly in the plane `u = 1/2`, framed to one side of
it, and partly beside it in the plane `s = 1`, framed by this plane.  An isotopy turns the second
part about the common line of the two planes into the first plane.

## Main results

* `Links5.Cerf.exists_areIsotopicTubes_of_turn`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

/-- A positive function which is the identity from `ε` on. -/
def positivePart (ε x : ℝ) : ℝ := x + (ε - x) * Real.smoothTransition (2 - 2 * x / ε)

theorem contDiff_positivePart (ε : ℝ) : ContDiff ℝ ∞ (positivePart ε) :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))))

theorem positivePart_of_ge {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : positivePart ε x = x := by
  rw [positivePart, Real.smoothTransition.zero_of_nonpos, mul_zero, add_zero]
  rw [sub_nonpos, le_div_iff₀ hε]
  linarith

theorem positivePart_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < positivePart ε x := by
  rcases le_or_gt x (ε / 2) with h | h
  · rw [positivePart, Real.smoothTransition.one_of_one_le]
    · linarith
    · rw [le_sub_comm, div_le_iff₀ hε]
      linarith
  · have h0 := Real.smoothTransition.nonneg (2 - 2 * x / ε)
    have h1 := Real.smoothTransition.le_one (2 - 2 * x / ε)
    rw [positivePart]
    nlinarith

/-- Two times which differ by periods but by less than one are equal. -/
theorem eq_of_sub_eq_period {s t : ℝ} {k : ℤ} (h : s - t = k * (2 * π)) (h' : |s - t| < 2 * π) :
    s = t := by
  have hπ := Real.two_pi_pos
  rw [h, abs_mul, abs_of_pos hπ, mul_lt_iff_lt_one_left hπ] at h'
  have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h')
  rw [this, Int.cast_zero, zero_mul] at h
  linarith

/-- The point `q` turned about the line `u = 1 / 2`, `s = 1` by the part `v` of a right angle. -/
def turnPoint (v : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (q.1 - 1 / 2) * Real.cos (v * (π / 2)),
    q.2.1 + (1 / 2 - q.1) * Real.sin (v * (π / 2)), q.2.2)

/-- The framing `f` turned with the point, its normal part growing to `μ`. -/
def turnFrame (v μ : ℝ) (f : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (f.1 * Real.cos (v * (π / 2)) ^ 2 + μ * Real.sin (v * (π / 2)) ^ 2,
    f.2.1 + Real.sin (v * (π / 2)) * Real.cos (v * (π / 2)) * (μ - f.1), f.2.2)

theorem contDiff_turnPoint : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => turnPoint p.1 p.2 := by
  unfold turnPoint
  fun_prop

theorem contDiff_turnFrame :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ × ℝ => turnFrame p.1 p.2.1 p.2.2 := by
  unfold turnFrame
  fun_prop

theorem cos_sin_mem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    Real.cos (v * (π / 2)) ∈ Icc (0 : ℝ) 1 ∧ Real.sin (v * (π / 2)) ∈ Icc (0 : ℝ) 1 := by
  have hπ := Real.pi_pos
  have h0 : 0 ≤ v * (π / 2) := mul_nonneg hv.1 (by positivity)
  have h1 : v * (π / 2) ≤ π / 2 := by nlinarith [hv.2]
  exact ⟨⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩, Real.cos_le_one _⟩,
    ⟨Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith⟩, Real.sin_le_one _⟩⟩

/-- Turning separates the points of the two half-planes. -/
theorem turnPoint_injective {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {q q' : ℝ × ℝ × ℝ}
    (hq : q.1 ≤ 1 / 2 ∧ q.2.1 ≤ 1 ∧ (q.1 = 1 / 2 ∨ q.2.1 = 1))
    (hq' : q'.1 ≤ 1 / 2 ∧ q'.2.1 ≤ 1 ∧ (q'.1 = 1 / 2 ∨ q'.2.1 = 1))
    (e : turnPoint v q = turnPoint v q') : q = q' := by
  obtain ⟨hc, hs⟩ := cos_sin_mem hv
  have h1 := Real.sin_sq_add_cos_sq (v * (π / 2))
  obtain ⟨u, s, τ⟩ := q
  obtain ⟨u', s', τ'⟩ := q'
  simp only [turnPoint, Prod.mk.injEq] at e hq hq' ⊢
  obtain ⟨e1, e2, e3⟩ := e
  set C := Real.cos (v * (π / 2))
  set S := Real.sin (v * (π / 2))
  have hu : (u - u') * C = 0 := by linarith
  have key : u = u' := by
    rcases mul_eq_zero.1 hu with h | h
    · linarith
    · have hS : S = 1 := by
        rw [h] at h1
        nlinarith [hs.1]
      rw [hS] at e2
      rcases hq.2.2 with h2 | h2 <;> rcases hq'.2.2 with h3 | h3 <;> nlinarith [hq.1, hq'.1, hq.2.1,
        hq'.2.1]
  subst key
  exact ⟨rfl, by linarith, e3⟩

/-- Turned framings stay independent of the turned velocities. -/
theorem linearIndependent_turn {v μ : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hμ : 0 < μ) {d f : ℝ × ℝ × ℝ}
    (hdf : ∀ a b : ℝ, a • d + b • f = 0 → a = 0 ∧ b = 0)
    (h : d.1 = 0 ∧ 0 < f.1 ∨ d.2.1 = 0 ∧ f.2.1 = 0) :
    LinearIndependent ℝ
      ![(d.1 * Real.cos (v * (π / 2)), d.2.1 - d.1 * Real.sin (v * (π / 2)), d.2.2),
        turnFrame v μ f] := by
  obtain ⟨hc, hs⟩ := cos_sin_mem hv
  have h1 := Real.sin_sq_add_cos_sq (v * (π / 2))
  obtain ⟨x, y, z⟩ := d
  obtain ⟨f₁, f₂, f₃⟩ := f
  rw [LinearIndependent.pair_iff]
  intro a b e
  simp only [turnFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at e hdf h
  obtain ⟨e1, e2, e3⟩ := e
  set C := Real.cos (v * (π / 2))
  set S := Real.sin (v * (π / 2))
  rcases h with ⟨rfl, hf⟩ | ⟨rfl, rfl⟩
  · have hb : b = 0 := by
      have h2 : 0 < f₁ * C ^ 2 + μ * S ^ 2 := by
        rcases hc.1.eq_or_lt with h | h
        · rw [← h] at h1 ⊢
          nlinarith
        · have := mul_pos hf (pow_pos h 2)
          have := mul_nonneg hμ.le (sq_nonneg S)
          linarith
      have h3 : b * (f₁ * C ^ 2 + μ * S ^ 2) = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right h2.ne'
    subst hb
    exact ⟨(hdf a 0 ⟨by ring, by linarith, by linarith⟩).1, rfl⟩
  · have h3 : b * μ * S = 0 := by
      have : b * μ * S * (S ^ 2 + C ^ 2) = 0 := by linear_combination S * e1 + C * e2
      rwa [h1, mul_one] at this
    rcases mul_eq_zero.1 h3 with h4 | h4
    · obtain rfl : b = 0 := (mul_eq_zero.1 h4).resolve_right hμ.ne'
      have h5 : a * x = 0 := by linear_combination C * e1 - S * e2 - a * x * h1
      exact ⟨(hdf a 0 ⟨by linarith, by ring, by linarith⟩).1, rfl⟩
    · have hC : C = 1 := by
        rw [h4] at h1
        nlinarith [hc.1]
      rw [h4, hC] at e1
      exact hdf a b ⟨by linarith, by ring, e3⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- Tubes with the same core over an interval have there the same velocity of the core. -/
theorem coreVec_eq {T T' : ℝ × ℂ → M} (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T)
    (hT' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T') {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) (h : ∀ s ∈ Icc a b, T' (s, 0) = T (s, 0)) : coreVec T' t = coreVec T t := by
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun s : ℝ => (s, (0 : ℂ))) t :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) t :=
    (uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt
  have key : ∀ {T : ℝ × ℂ → M}, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T →
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) (T ∘ fun s : ℝ => (s, (0 : ℂ))) (Icc a b) t =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℂ) := fun {T} hT => by
    rw [mfderivWithin_eq_mfderiv hu ((hT.mdifferentiable (by simp) _).comp t hl),
      mfderiv_comp t (hT.mdifferentiable (by simp) _) hl, mfderiv_prod_left]
    rfl
  have e : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) (T' ∘ fun s : ℝ => (s, (0 : ℂ))) (Icc a b) t =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) (T ∘ fun s : ℝ => (s, (0 : ℂ))) (Icc a b) t :=
    mfderivWithin_congr h (h t ht)
  rw [key hT, key hT'] at e
  exact DFunLike.congr_fun e (1 : ℝ)

/-- The framed directions of a tube are periodic. -/
theorem isFramed_add_int {T : ℝ × ℂ → M} (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T)
    (hp : ∀ t w, T (t + 2 * π, w) = T (t, w)) (k : ℤ) (t : ℝ) :
    IsFramed T (t + k * (2 * π)) = IsFramed T t := by
  obtain ⟨h1, h2⟩ := coreVec_frameVec_add_int hT hp k t
  funext v
  rw [IsFramed, h1, h2]
  rfl

/-- The framed directions of a tube are the same after one period. -/
theorem isFramed_add_period {T : ℝ × ℂ → M}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T) (hp : ∀ t w, T (t + 2 * π, w) = T (t, w))
    {t : ℝ} {v : EuclideanSpace ℝ (Fin 4)} : IsFramed T (t + 2 * π) v ↔ IsFramed T t v := by
  rw [← isFramed_add_int hT hp 1 t, Int.cast_one, one_mul]

/-- A direction to the side of the framing stays one when the core is kept and the framing direction
stays on its side. -/
theorem IsFramed.of_core_eq {T T' : ℝ × ℂ → M} {t : ℝ} {v : EuclideanSpace ℝ (Fin 4)}
    (hv : IsFramed T t v) (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T)
    (hT' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T') {a b : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b)
    (h : ∀ s ∈ Icc a b, T' (s, 0) = T (s, 0) ∧ IsFramed T' s (frameVec T s)) : IsFramed T' t v :=
  (h t ht).2.trans (coreVec_eq hT hT' hab ht fun s hs => (h s hs).1).symm hv

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {m : ℕ}

/-- **A loop of a core is turned from one plane of a chart into another.** -/
theorem exists_areIsotopicTubes_of_turn (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (i : Fin m)
    -- the chart
    {β : ℝ × ℝ × ℝ → M} {δ : ℝ} (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) ∞ β (squareBox (1 / 2) δ))
    (hβi : InjOn β (squareBox (1 / 2) δ))
    (hβd : ∀ q ∈ squareBox (1 / 2) δ, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β q))
    (hβl : ∀ q ∈ squareBox (1 / 2) δ, h (β q) = 0)
    -- the arc, in the two planes
    {t₀ t₁ ζ ε : ℝ} (hε : 0 < ε) (h01 : t₀ + ε < t₁ - ε) (h10 : t₁ < t₀ + 2 * π)
    (hi : ∀ t ∈ Ioo t₀ t₁, ∃ q ∈ squareBox (1 / 2) δ, q.2.2 ∈ Ioo (-ζ) (1 + ζ) ∧
      T i (t, 0) = β q ∧ q.2.1 ≤ 1 ∧
      ((q.1 = 1 / 2 ∧ ∃ v : ℝ × ℝ × ℝ, 0 < v.1 ∧
        IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β q v)) ∨
      (q.1 < 1 / 2 ∧ q.2.1 = 1 ∧ ∃ v : ℝ × ℝ × ℝ, v.2.1 = 0 ∧
        IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β q v))))
    (hend : ∀ t ∈ Ioo t₀ t₁, t < t₀ + ε ∨ t₁ - ε < t →
      ∃ x, (1 / 2, x) ∈ squareBox (1 / 2) δ ∧ T i (t, 0) = β (1 / 2, x))
    -- nothing else is in the box
    (hrest : ∀ q ∈ squareBox (1 / 2) δ, q.2.2 ∈ Ioo (-ζ) (1 + ζ) → ∀ t ∈ Icc t₁ (t₀ + 2 * π),
      β q ≠ T i (t, 0))
    (hoff : ∀ q ∈ squareBox (1 / 2) δ, ∀ k, k ≠ i → ∀ t, β q ≠ T k (t, 0)) :
    ∃ T' : Fin m → ℝ × ℂ → M, AreIsotopicTubes {x | h x = 0} T T' ∧
      (∀ k, k ≠ i → ∀ t, T' k =ᶠ[𝓝 (t, 0)] T k) ∧
      (∀ t ∈ Icc t₁ (t₀ + 2 * π), T' i =ᶠ[𝓝 (t, 0)] T i) ∧
      ∀ t ∈ Ioo t₀ t₁, ∀ q ∈ squareBox (1 / 2) δ, T i (t, 0) = β q →
        T' i (t, 0) = β (1 / 2, q.2.1 + (1 / 2 - q.1), q.2.2) ∧ ∃ v : ℝ × ℝ × ℝ, 0 < v.1 ∧
          IsFramed (T' i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β
            (1 / 2, q.2.1 + (1 / 2 - q.1), q.2.2) v) := by
  have hE : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  have hO := isOpen_squareBox (1 / 2) δ
  obtain ⟨c, f, hcf⟩ := exists_core_coordinates hh hreg hE hO hβ hβi hβd hβl (hT.contMDiff i)
    (hT.mem i) (J := Ioo t₀ t₁) fun t ht => by
      obtain ⟨q, hq, -, e, -⟩ := hi t ht
      exact ⟨q, hq, e.symm⟩
  have hsys : ∀ t, T i (t + 2 * π, 0) = T i (t, 0) := fun t => hT.periodic i t 0
  -- the position of the arc, and its velocity and framing there
  have hc : ∀ t ∈ Ioo t₀ t₁, (c t).2.2 ∈ Ioo (-ζ) (1 + ζ) ∧ (c t).1 ≤ 1 / 2 ∧ (c t).2.1 ≤ 1 ∧
      ((c t).1 = 1 / 2 ∨ (c t).2.1 = 1) := fun t ht => by
    obtain ⟨q, hq, hτ, e, hs, hcase⟩ := hi t ht
    obtain ⟨-, -, hm, e', -⟩ := hcf t ht
    obtain rfl : c t = q := hβi hm hq (e'.symm.trans e)
    exact ⟨hτ, hcase.elim (fun h => h.1.le) (fun h => h.1.le), hs,
      hcase.imp (fun h => h.1) fun h => h.2.1⟩
  have hcd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt c (deriv c t) t := fun t ht =>
    ((hcf t ht).1.differentiableAt (by simp)).hasDerivAt
  have hind : ∀ t ∈ Ioo t₀ t₁, ∀ a b : ℝ, a • deriv c t + b • f t = 0 → a = 0 ∧ b = 0 :=
    fun t ht a b e => by
      obtain ⟨-, -, -, -, h1, h2⟩ := hcf t ht
      exact eq_zero_of_chart (hT.mfderiv_injective i (t, 0)) h1 h2 e
  have hcase : ∀ t ∈ Ioo t₀ t₁, (c t).1 = 1 / 2 ∧ (deriv c t).1 = 0 ∧ 0 < (f t).1 ∨
      (c t).1 < 1 / 2 ∧ (deriv c t).2.1 = 0 ∧ (f t).2.1 = 0 := fun t ht => by
    obtain ⟨q, hq, -, e, -, hq'⟩ := hi t ht
    obtain ⟨-, -, hm, e', h1, h2⟩ := hcf t ht
    obtain rfl : c t = q := hβi hm hq (e'.symm.trans e)
    have hn := Ioo_mem_nhds ht.1 ht.2
    rcases hq' with ⟨hu, v, hv, hv'⟩ | ⟨hu, hs, v, hv, hv'⟩
    · have hd : (deriv c t).1 = 0 := IsLocalMax.hasDerivAt_eq_zero (f := fun t => (c t).1)
        (by filter_upwards [hn] with s hs using hu ▸ (hc s hs).2.1) (hcd t ht).fst
      obtain ⟨a, b, ha, rfl⟩ := (isFramed_chart_iff (hβd _ hm) h1 h2).1 hv'
      refine .inl ⟨hu, hd, ?_⟩
      simp only [Prod.fst_add, Prod.smul_fst, hd, mul_zero, add_zero, smul_eq_mul] at hv
      exact (mul_pos_iff_of_pos_left ha).1 hv
    · have hd : (deriv c t).2.1 = 0 := IsLocalMax.hasDerivAt_eq_zero (f := fun t => (c t).2.1)
        (by filter_upwards [hn] with s hs' using hs ▸ (hc s hs').2.2.1) (hcd t ht).snd.fst
      obtain ⟨a, b, ha, rfl⟩ := (isFramed_chart_iff (hβd _ hm) h1 h2).1 hv'
      refine .inr ⟨hu, hd, ?_⟩
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, hd, mul_zero, add_zero,
        smul_eq_mul] at hv
      exact (mul_eq_zero.1 hv).resolve_left ha.ne'
  have hends : ∀ t ∈ Ioo t₀ t₁, t < t₀ + ε ∨ t₁ - ε < t → (c t).1 = 1 / 2 := fun t ht h => by
    obtain ⟨x, hx, e⟩ := hend t ht h
    obtain ⟨-, -, hm, e', -⟩ := hcf t ht
    rw [hβi hm hx (e'.symm.trans e)]
  -- the inner interval, on which the framing is bounded below in the first plane
  set a₀ := t₀ + ε / 2
  set a₁ := t₁ - ε / 2
  have hsub : Icc a₀ a₁ ⊆ Ioo t₀ t₁ := Icc_subset_Ioo (by simp only [a₀]; linarith)
    (by simp only [a₁]; linarith)
  have h01' : a₀ < a₁ := by simp only [a₀, a₁]; linarith
  obtain ⟨μ, hμ, hμf⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ t ∈ Icc a₀ a₁, (c t).1 = 1 / 2 → μ ≤ (f t).1 := by
    have hK : IsCompact (Icc a₀ a₁ ∩ (fun t => (c t).1) ⁻¹' {1 / 2}) :=
      isCompact_Icc.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
        (fun t ht => ((hcf t (hsub ht)).1.continuousAt.fst).continuousWithinAt) isClosed_Icc
          isClosed_singleton) inter_subset_left
    obtain ⟨μ, hμ, h⟩ := hK.exists_forall_le' (f := fun t => (f t).1) (a := 0)
      (fun t ht => ((hcf t (hsub ht.1)).2.1.continuousAt.fst).continuousWithinAt) fun t ht =>
        ((hcase t (hsub ht.1)).resolve_right fun h => h.1.ne ht.2).2.2
    exact ⟨μ, hμ, fun t ht h' => h t ⟨ht, h'⟩⟩
  have hpt : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, turnPoint v (c t) ∈ squareBox (1 / 2) δ ∧
      (turnPoint v (c t)).2.2 ∈ Ioo (-ζ) (1 + ζ) := fun v hv t ht => by
    obtain ⟨hC, hS⟩ := cos_sin_mem hv
    obtain ⟨hτ, hu, hs, hus⟩ := hc t ht
    obtain ⟨-, -, ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, -⟩ := hcf t ht
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h5⟩, hτ⟩ <;> simp only [turnPoint]
    · nlinarith [hC.1, hC.2]
    · nlinarith [hC.1, hC.2]
    · nlinarith [hS.1, hS.2]
    · rcases hus with h | h
      · rw [h]
        linarith
      · rw [h]
        nlinarith [hS.1, hS.2]
  have hpi : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, ∀ s ∈ Ioo t₀ t₁,
      turnPoint v (c t) = turnPoint v (c s) → t = s := fun v hv t ht s hs e => by
    have e' := turnPoint_injective hv (hc t ht).2 (hc s hs).2 e
    obtain ⟨-, -, k, hk⟩ := hT.injective i i t s 0 0
      (by rw [(hcf t ht).2.2.2.1, (hcf s hs).2.2.2.1, e'])
    exact eq_of_sub_eq_period hk (abs_lt.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩)
  have hpd : ∀ v : ℝ, ∀ t ∈ Ioo t₀ t₁, deriv (fun t => turnPoint v (c t)) t =
      ((deriv c t).1 * Real.cos (v * (π / 2)),
        (deriv c t).2.1 - (deriv c t).1 * Real.sin (v * (π / 2)), (deriv c t).2.2) := by
    intro v t ht
    have h1 : HasDerivAt (fun t => (c t).1) (deriv c t).1 t := (hcd t ht).fst
    have h2 : HasDerivAt (fun t => (c t).2.1) (deriv c t).2.1 t := (hcd t ht).snd.fst
    have h3 : HasDerivAt (fun t => (c t).2.2) (deriv c t).2.2 t := (hcd t ht).snd.snd
    have h : HasDerivAt (fun t => turnPoint v (c t)) _ t :=
      (((h1.sub_const (1 / 2)).mul_const (Real.cos (v * (π / 2)))).const_add (1 / 2)).prodMk
        ((h2.add ((h1.const_sub (1 / 2)).mul_const (Real.sin (v * (π / 2))))).prodMk h3)
    rw [h.deriv]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only
    ring
  have hpu : ∀ v : ℝ, ∀ t ∈ Ioo t₀ t₁, (c t).1 = 1 / 2 → turnPoint v (c t) = c t :=
    fun v t ht h => Prod.ext (by simp [turnPoint, h]) (Prod.ext (by simp [turnPoint, h]) rfl)
  have hsm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => turnPoint q.1 (c q.2)) (univ ×ˢ Ioo a₀ a₁) :=
    fun q hq => (contDiff_turnPoint.contDiffAt.comp q (contDiffAt_fst.prodMk
      ((hcf q.2 (hsub (Ioo_subset_Icc_self hq.2))).1.comp q contDiffAt_snd))).contDiffWithinAt
  have hfm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => turnFrame q.1 (positivePart μ (f q.2).1) (f q.2))
      (univ ×ˢ Ioo a₀ a₁) := fun q hq => by
    have hf := (hcf q.2 (hsub (Ioo_subset_Icc_self hq.2))).2.1.comp q contDiffAt_snd
    exact (contDiff_turnFrame.contDiffAt.comp q (contDiffAt_fst.prodMk
      (((contDiff_positivePart μ).contDiffAt.comp q hf.fst).prodMk hf))).contDiffWithinAt
  have hfix : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo a₀ a₁, t < a₀ + ε / 2 ∨ a₁ - ε / 2 < t →
      turnPoint v (c t) = turnPoint 0 (c t) ∧ turnFrame v (positivePart μ (f t).1) (f t) =
        turnFrame 0 (positivePart μ (f t).1) (f t) := fun v _ t ht h => by
    have ht' := hsub (Ioo_subset_Icc_self ht)
    have hu := hends t ht' (by simpa [a₀, a₁, add_assoc, sub_sub] using h)
    refine ⟨(hpu v t ht' hu).trans (hpu 0 t ht' hu).symm, ?_⟩
    rw [positivePart_of_ge hμ (hμf t (Ioo_subset_Icc_self ht) hu)]
    refine Prod.ext ?_ (Prod.ext (by simp [turnFrame]) rfl)
    simp only [turnFrame, ← mul_add, Real.cos_sq_add_sin_sq]
  have hstart : ∀ t ∈ Ioo a₀ a₁, T i (t, 0) = β (turnPoint 0 (c t)) ∧
      IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (turnPoint 0 (c t))
        (turnFrame 0 (positivePart μ (f t).1) (f t))) := fun t ht => by
    obtain ⟨-, -, -, h1, -, h2⟩ := hcf t (hsub (Ioo_subset_Icc_self ht))
    have e1 : turnPoint 0 (c t) = c t := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [turnPoint]
    have e2 : turnFrame 0 (positivePart μ (f t).1) (f t) = f t := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [turnFrame]
    rw [e1, e2, ← h2]
    exact ⟨h1, isFramed_frameVec _ _⟩
  have haway : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo a₀ a₁, ∀ s ∈ Icc a₁ (a₀ + 2 * π),
      β (turnPoint v (c t)) ≠ T i (s, 0) := fun v hv t ht s hs e => by
    have ht' := hsub (Ioo_subset_Icc_self ht)
    obtain ⟨hm, hm'⟩ := hpt v hv t ht'
    -- the outer parts of the arc are not moved
    have hout : ∀ s' ∈ Ioo t₀ t₁, s' ≤ a₀ ∨ a₁ ≤ s' → T i (s', 0) = T i (s, 0) → False := by
      intro s' hs' h h'
      have hu := hends s' hs' (by
        simp only [a₀, a₁] at h
        exact h.imp (fun h => by linarith) fun h => by linarith)
      have e' := hpi v hv t ht' s' hs' (hβi hm (hpt v hv s' hs').1 (by
        rw [e, ← h', (hcf s' hs').2.2.2.1, hpu v s' hs' hu]))
      rw [e'] at ht
      exact h.elim (fun h => h.not_gt ht.1) fun h => h.not_gt ht.2
    rcases lt_or_ge s t₁ with h1 | h1
    · exact hout s ⟨by linarith [hs.1, ht'.1, ht.2], h1⟩ (.inr hs.1) rfl
    rcases le_or_gt s (t₀ + 2 * π) with h2 | h2
    · exact hrest _ hm hm' s ⟨h1, h2⟩ e
    · have hs2 := hs.2
      exact hout (s - 2 * π) ⟨by linarith, by simp only [a₀] at hs2; linarith⟩
        (.inl (by linarith)) (by rw [← hsys, sub_add_cancel])
  obtain ⟨T', hTT', hk, hr, hin⟩ := exists_areIsotopicTubes_of_arc hh hreg hT i hO hβ hβi hβd hβl
    h01' (by simp only [a₀, a₁]; linarith) (c := fun v t => turnPoint v (c t))
    (f := fun v t => turnFrame v (positivePart μ (f t).1) (f t)) hsm hfm
    (fun v hv t ht => (hpt v hv t (hsub (Ioo_subset_Icc_self ht))).1)
    (fun v hv t ht s hs e => hpi v hv t (hsub (Ioo_subset_Icc_self ht)) s
      (hsub (Ioo_subset_Icc_self hs)) e)
    (fun v hv t ht => by
      have ht' := hsub (Ioo_subset_Icc_self ht)
      rw [hpd v t ht']
      exact linearIndependent_turn hv (positivePart_pos hμ _) (hind t ht')
        ((hcase t ht').imp (fun h => h.2) fun h => h.2))
    (half_pos hε) hfix hstart haway
    fun v hv t ht k hk s => hoff _ (hpt v hv t (hsub (Ioo_subset_Icc_self ht))).1 k hk s
  have hT's : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (T' i) := by
    obtain ⟨H, -, hH, -, rfl⟩ := hTT'
    exact (hH 1).contMDiff i
  have hT'p : ∀ t w, T' i (t + 2 * π, w) = T' i (t, w) := by
    obtain ⟨H, -, hH, -, rfl⟩ := hTT'
    exact (hH 1).periodic i
  refine ⟨T', hTT', hk, fun t ht => hr t ⟨by simp only [a₁]; linarith [ht.1],
    by simp only [a₀]; linarith [ht.2]⟩, fun t ht q hq e => ?_⟩
  obtain ⟨-, -, hm, e', -, h2⟩ := hcf t ht
  obtain rfl : c t = q := hβi hm hq (e'.symm.trans e)
  by_cases hta : t ∈ Ioo a₀ a₁
  · obtain ⟨h3, h4⟩ := hin t hta
    have e1 : turnPoint 1 (c t) = (1 / 2, (c t).2.1 + (1 / 2 - (c t).1), (c t).2.2) := by
      simp [turnPoint]
    rw [e1] at h3 h4
    refine ⟨h3, _, ?_, h4⟩
    simpa [turnFrame] using positivePart_pos hμ _
  · have hta' : t ≤ a₀ ∨ a₁ ≤ t := by
      by_contra! h
      exact hta h
    have hu := hends t ht (by
      simp only [a₀, a₁] at hta'
      exact hta'.imp (fun h => by linarith) fun h => by linarith)
    have hf := ((hcase t ht).resolve_right fun h => h.1.ne hu).2.2
    have e1 : ((1 / 2, (c t).2.1 + (1 / 2 - (c t).1), (c t).2.2) : ℝ × ℝ × ℝ) = c t :=
      Prod.ext hu.symm (Prod.ext (by simp [hu]) rfl)
    have hv : IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (c t) (f t)) :=
      h2 ▸ isFramed_frameVec _ _
    rw [e1]
    rcases hta' with h | h
    · have hm : t + 2 * π ∈ Icc a₁ (a₀ + 2 * π) :=
        ⟨by simp only [a₁]; linarith [ht.1], by linarith⟩
      refine ⟨?_, f t, hf, ?_⟩
      · rw [← e', ← hsys, ← (hr _ hm).self_of_nhds, hT'p]
      · exact (isFramed_add_period hT's hT'p).1 ((isFramed_congr (hr _ hm)).2
          ((isFramed_add_period (hT.contMDiff i) (hT.periodic i)).2 hv))
    · have hm : t ∈ Icc a₁ (a₀ + 2 * π) := ⟨h, by simp only [a₀]; linarith [ht.2]⟩
      exact ⟨(hr t hm).self_of_nhds.trans e', f t, hf, (isFramed_congr (hr t hm)).2 hv⟩

end Links5.Cerf
