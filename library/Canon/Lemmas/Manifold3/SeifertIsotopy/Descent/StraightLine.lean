/-
Periodic lines that cross each side of the strips once, and the polygons of their heights.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Strips

/-!
# Straight lines

A periodic line with the period `P + Q I` that crosses the sides `re = m / 2` of the strips one
after another is homotopic off the spots to the polygon of any heights with the same integral
parts. If the line is simple modulo the lattice, translates keep their
order from side to side, so the heights may be taken to rise by `Q / P` over two sides. Such a
polygon is simple, and a band line where it keeps the level.

## Main definitions

* `Manifold3.SeifertIsotopy.interpolate`, `Manifold3.SeifertIsotopy.heightLine`
* `Manifold3.SeifertIsotopy.IsCrossingTimes`

## Main results

* `Manifold3.SeifertIsotopy.IsCrossingTimes.isPeriodicHomotopy`
* `Manifold3.SeifertIsotopy.IsCrossingTimes.exists_heights`
* `Manifold3.SeifertIsotopy.isBandLine_heightLine`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Complex

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The values `v` at the integers, joined linearly. -/
def interpolate (v : ℤ → ℝ) (x : ℝ) : ℝ :=
  v ⌊x⌋ + Int.fract x * (v (⌊x⌋ + 1) - v ⌊x⌋)

theorem interpolate_of_mem (v : ℤ → ℝ) {m : ℤ} {x : ℝ} (hx : x ∈ Icc (m : ℝ) (m + 1)) :
    interpolate v x = v m + (x - m) * (v (m + 1) - v m) := by
  rcases hx.2.eq_or_lt with rfl | h
  · simp [interpolate, Int.fract_add_one]
  · rw [interpolate, Int.fract, Int.floor_eq_iff.2 ⟨hx.1, h⟩]

@[simp] theorem interpolate_intCast (v : ℤ → ℝ) (m : ℤ) : interpolate v m = v m := by
  simp [interpolate]

theorem continuous_interpolate (v : ℤ → ℝ) : Continuous (interpolate v) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  set m := ⌊x⌋
  have hon : ∀ k : ℤ, ContinuousOn (interpolate v) (Icc (k : ℝ) (k + 1)) := fun k =>
    (by fun_prop : Continuous fun y : ℝ => v k + (y - k) * (v (k + 1) - v k)).continuousOn.congr
      fun y hy => interpolate_of_mem v hy
  have := (hon (m - 1)).union_continuousAt (x := x) (t := Icc (m : ℝ) (m + 1))
  have hu : Icc ((m : ℝ) - 1) m ∪ Icc (m : ℝ) (m + 1) = Icc ((m : ℝ) - 1) (m + 1) :=
    Icc_union_Icc_eq_Icc (by linarith) (by linarith)
  refine (ContinuousOn.continuousAt (s := Icc ((m : ℝ) - 1) (m + 1)) ?_
    (Icc_mem_nhds (by linarith [Int.floor_le x]) (Int.lt_floor_add_one x)))
  rw [← hu]
  refine ContinuousOn.union_of_isClosed ?_ (hon m) isClosed_Icc isClosed_Icc
  simpa using hon (m - 1)

/-- Values that rise by `c` over `n` steps give a function that does so. -/
theorem interpolate_add {v : ℤ → ℝ} {n : ℤ} {c : ℝ} (h : ∀ m, v (m + n) = v m + c) (x : ℝ) :
    interpolate v (x + n) = interpolate v x + c := by
  simp only [interpolate, Int.floor_add_intCast, Int.fract_add_intCast]
  rw [show ⌊x⌋ + n + 1 = ⌊x⌋ + 1 + n by ring, h, h]
  ring

/-- A point whose real part is between neighbouring sides is no spot. -/
theorem notMem_spots_of_re {m : ℤ} {z : ℂ} (h : z.re ∈ Ioo ((m : ℝ) / 2) ((m + 1) / 2)) :
    z ∉ spots := by
  rintro ⟨k, n, hk, -⟩
  rw [hk] at h
  have h1 : m < k := by exact_mod_cast (show (m : ℝ) < k by linarith [h.1])
  have h2 : k < m + 1 := by exact_mod_cast (show (k : ℝ) < m + 1 by linarith [h.2])
  omega

/-- A point of height strictly between neighbouring integers is no spot. -/
theorem notMem_spots_of_im {n : ℤ} {z : ℂ} (h : z.im ∈ Ioo (n : ℝ) (n + 1)) : z ∉ spots := by
  rintro ⟨k, n', -, hn⟩
  rw [hn] at h
  have h1 : n < n' := by exact_mod_cast h.1
  have h2 : n' < n + 1 := by exact_mod_cast h.2
  omega

/-- A number that is no integer lies strictly above its integral part. -/
theorem mem_Ioo_floor {x : ℝ} (h : ∀ n : ℤ, x ≠ n) : x ∈ Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1) :=
  ⟨lt_of_le_of_ne (Int.floor_le x) fun e => h _ e.symm, Int.lt_floor_add_one x⟩

/-- The polygon with the vertices `(m / 2, h m)`, with time `P` times faster. -/
def heightLine (P : ℤ) (h : ℤ → ℝ) (t : ℝ) : ℂ :=
  ⟨P * t, interpolate h (2 * P * t)⟩

@[simp] theorem heightLine_re (P : ℤ) (h : ℤ → ℝ) (t : ℝ) : (heightLine P h t).re = P * t := rfl

@[simp] theorem heightLine_im (P : ℤ) (h : ℤ → ℝ) (t : ℝ) :
    (heightLine P h t).im = interpolate h (2 * P * t) := rfl

theorem continuous_heightLine (P : ℤ) (h : ℤ → ℝ) : Continuous (heightLine P h) :=
  equivRealProdCLM.symm.continuous.comp ((continuous_const.mul continuous_id).prodMk
    ((continuous_interpolate h).comp (by fun_prop)))

/-- Heights that rise by `Q` over `2 P` sides give a line with the period `P + Q I`. -/
theorem heightLine_add_one {P Q : ℤ} {h : ℤ → ℝ} (hh : ∀ m, h (m + 2 * P) = h m + Q) (t : ℝ) :
    heightLine P h (t + 1) = heightLine P h t + (P + Q * I) := by
  apply Complex.ext
  · simp; ring
  · have := interpolate_add hh (2 * P * t)
    push_cast at this
    simp [mul_add, this]

/-- A polygon of heights off the integers is off the spots. -/
theorem heightLine_notMem_spots {P : ℤ} {h : ℤ → ℝ} (hn : ∀ m, ∀ n : ℤ, h m ≠ n) (t : ℝ) :
    heightLine P h t ∉ spots := by
  set x : ℝ := 2 * P * t with hx
  rcases (Int.floor_le x).eq_or_lt with e | e
  · refine notMem_spots_of_im (n := ⌊h ⌊x⌋⌋) ?_
    rw [heightLine_im, ← hx, ← e, interpolate_intCast, e]
    exact mem_Ioo_floor (hn _)
  · refine notMem_spots_of_re (m := ⌊x⌋) ⟨?_, ?_⟩ <;> rw [heightLine_re] <;>
      linarith [Int.lt_floor_add_one x]

/-- Whole periods add up. -/
theorem line_add_intCast {g : ℝ → ℂ} {v : ℂ} (hper : ∀ t, g (t + 1) = g t + v) (j : ℤ) (t : ℝ) :
    g (t + j) = g t + j * v := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih => push_cast at ih ⊢; rw [← add_assoc, hper, ih]; ring
  | pred j ih =>
    push_cast at ih ⊢
    have := hper (t + (-j - 1))
    rw [show t + (-(j : ℝ) - 1) + 1 = t + -j by ring, ih] at this
    linear_combination -this

/-- The times at which a line passes the sides `re = m / 2` in turn. -/
structure IsCrossingTimes (P : ℤ) (g : ℝ → ℂ) (τ : ℤ → ℝ) : Prop where
  /-- The times increase. -/
  strictMono : StrictMono τ
  /-- A period later come the sides of the translate. -/
  add_period : ∀ m, τ (m + 2 * P) = τ m + 1
  /-- At its time the line is on the side. -/
  re_eq : ∀ m, (g (τ m)).re = m / 2
  /-- Between two times it is in the open strip. -/
  re_mem : ∀ m, ∀ t ∈ Ioo (τ m) (τ (m + 1)), (g t).re ∈ Ioo ((m : ℝ) / 2) ((m + 1) / 2)

namespace IsCrossingTimes

variable {P Q : ℤ} {g : ℝ → ℂ} {τ : ℤ → ℝ}

/-- **The homotopy to a polygon.** A line off the spots that passes the sides in turn is homotopic
off the spots to the polygon of heights with the same integral parts. -/
theorem isPeriodicHomotopy (hτ : IsCrossingTimes P g τ) (hg : Continuous g)
    (hper : ∀ t, g (t + 1) = g t + (P + Q * I)) (hoff : ∀ t, g t ∉ spots) {h : ℤ → ℝ}
    (hh : ∀ m, h (m + 2 * P) = h m + Q) (hfl : ∀ m, ⌊(g (τ m)).im⌋ = ⌊h m⌋)
    (hn : ∀ m, ∀ n : ℤ, h m ≠ n) :
    IsPeriodicHomotopy spots (P + Q * I) g (heightLine P h) := by
  set ψ : ℝ → ℝ := fun t => interpolate τ (2 * P * t) with hψdef
  have hψ : Continuous ψ := (continuous_interpolate τ).comp (by fun_prop)
  have hψ1 : ∀ t, ψ (t + 1) = ψ t + 1 := fun t => by
    have := interpolate_add hτ.add_period (2 * P * t)
    push_cast at this
    simpa [ψ, mul_add] using this
  set c : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) with hcdef
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 1 := by simp [c]
  refine IsPeriodicHomotopy.trans (g' := g ∘ ψ)
    ⟨fun q => g ((1 - c q.1) * q.2 + c q.1 * ψ q.2), hg.comp (by fun_prop), fun t => by simp [hc0],
      fun t => by simp [hc1], fun s t => ?_, fun s t => hoff _⟩
    ⟨fun q => ((1 - c q.1 : ℝ) : ℂ) * g (ψ q.2) + ((c q.1 : ℝ) : ℂ) * heightLine P h q.2,
      ?_, fun t => by simp [hc0], fun t => by simp [hc1], fun s t => ?_, fun s t => ?_⟩
  · simp only [hψ1]
    rw [show (1 - c s) * (t + 1) + c s * (ψ t + 1) = (1 - c s) * t + c s * ψ t + 1 by ring, hper]
  · exact ((continuous_ofReal.comp (continuous_const.sub (hc.comp continuous_fst))).mul
      (hg.comp (hψ.comp continuous_snd))).add
      ((continuous_ofReal.comp (hc.comp continuous_fst)).mul
        ((continuous_heightLine P h).comp continuous_snd))
  · simp only [hψ1, hper, heightLine_add_one hh]
    push_cast
    ring
  obtain ⟨hs0, hs1⟩ := (projIcc (0 : ℝ) 1 zero_le_one s).2
  set x : ℝ := 2 * P * t with hx
  have hcomb : ∀ {u v lo hi : ℝ}, u ∈ Ioo lo hi → v ∈ Ioo lo hi →
      (1 - c s) * u + c s * v ∈ Ioo lo hi := fun {u v lo hi} hu hv =>
    (convex_Ioo lo hi).add_smul_sub_mem hu hv ⟨hs0, hs1⟩ |> fun h' => by
      simpa [c, smul_eq_mul, show ∀ r : ℝ, (1 - r) * u + r * v = u + r * (v - u) by intro; ring]
        using h'
  rcases (Int.floor_le x).eq_or_lt with e | e
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, x = m := ⟨_, e.symm⟩
    refine notMem_spots_of_im (n := ⌊h m⌋) ?_
    have hgi : (g (τ m)).im ∈ Ioo (⌊h m⌋ : ℝ) (⌊h m⌋ + 1) := by
      rw [← hfl]
      exact mem_Ioo_floor fun n hn' => hoff (τ m) ⟨m, n, hτ.re_eq _, hn'⟩
    have := hcomb hgi (mem_Ioo_floor (hn m))
    simpa [ψ, ← hx, hm, c] using this
  · refine notMem_spots_of_re (m := ⌊x⌋) ?_
    have hx1 := Int.lt_floor_add_one x
    have hlt := hτ.strictMono (show ⌊x⌋ < ⌊x⌋ + 1 by omega)
    have hψin : ψ t ∈ Ioo (τ ⌊x⌋) (τ (⌊x⌋ + 1)) := by
      simp only [ψ, ← hx, interpolate_of_mem τ (m := ⌊x⌋) ⟨e.le, hx1.le⟩]
      constructor <;> nlinarith
    have hline : (heightLine P h t).re ∈ Ioo ((⌊x⌋ : ℝ) / 2) ((⌊x⌋ + 1) / 2) := by
      rw [heightLine_re]
      constructor <;> linarith
    simpa using hcomb (hτ.re_mem _ _ hψin) hline

/-- Whole periods of sides add up. -/
theorem add_periods (hτ : IsCrossingTimes P g τ) (m j : ℤ) : τ (m + j * (2 * P)) = τ m + j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [show m + ((j : ℤ) + 1) * (2 * P) = m + j * (2 * P) + 2 * P by ring, hτ.add_period, ih]
    push_cast; ring
  | pred j ih =>
    have h := hτ.add_period (m + (-(j : ℤ) - 1) * (2 * P))
    rw [show m + (-(j : ℤ) - 1) * (2 * P) + 2 * P = m + -(j : ℤ) * (2 * P) by ring, ih] at h
    push_cast at h ⊢
    linarith

/-- A passage of the line, put on the strip `0 ≤ re ≤ 1` and moved up. -/
private def passage (g : ℝ → ℂ) (τ : ℤ → ℝ) (m n : ℤ) (u : ℝ) : ℂ :=
  ⟨2 * (g (τ m + u * (τ (m + 1) - τ m))).re - m,
    (g (τ m + u * (τ (m + 1) - τ m))).im + n⟩

/-- **Translates keep their order across a strip.** -/
theorem im_lt_im_succ (hτ : IsCrossingTimes P g τ) (hg : Continuous g)
    (hsimple : ∀ s t, ∀ m n : ℤ, g t = g s + (m + n * I) → ∃ j : ℤ, t = s + j)
    (hper : ∀ t, g (t + 1) = g t + (P + Q * I)) {m j n : ℤ} (hjn : ¬∃ e : ℤ, j = e * P ∧ n = e * Q)
    (hlt : (g (τ m)).im + n < (g (τ (m + 2 * j))).im) :
    (g (τ (m + 1))).im + n < (g (τ (m + 1 + 2 * j))).im := by
  have harc : ∀ k e, IsStripArc (passage g τ k e) := fun k e => by
    have hlt := hτ.strictMono (show k < k + 1 by omega)
    refine ⟨(equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (by fun_prop)
      (by fun_prop))).continuousOn, fun u _ v _ huv => ?_,
      by simp [passage, hτ.re_eq]; ring, by simp [passage, hτ.re_eq]; ring, fun u hu => ?_⟩
    · have hr := congrArg Complex.re huv
      have hi := congrArg Complex.im huv
      simp only [passage] at hr hi
      obtain ⟨i, hi'⟩ := hsimple (τ k + u * (τ (k + 1) - τ k)) (τ k + v * (τ (k + 1) - τ k)) 0 0
        (Complex.ext (by simp; linarith) (by simp; linarith))
      have hz := congrArg Complex.re (line_add_intCast hper i (τ k + u * (τ (k + 1) - τ k)))
      rw [← hi'] at hz
      simp at hz
      have hP : (P : ℝ) ≠ 0 := fun h => by
        have := hτ.add_period k
        simp [Int.cast_eq_zero.1 h] at this
      obtain rfl : i = 0 := by
        exact_mod_cast mul_right_cancel₀ hP (show (i : ℝ) * P = (0 : ℝ) * P by linarith)
      refine mul_right_cancel₀ (sub_ne_zero.2 hlt.ne') ?_
      push_cast at hi'
      linarith
    · have h := hτ.re_mem k (τ k + u * (τ (k + 1) - τ k))
        ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      constructor <;> simp only [passage] <;> linarith [h.1, h.2]
  by_contra hge
  obtain ⟨z, ⟨u, hu, hua⟩, v, hv, hvb⟩ := (harc m n).inter_nonempty
    (P := passage g τ (m + 2 * j) 0 '' Icc 0 1)
    (isCompact_Icc.image_of_continuousOn (harc _ 0).continuousOn)
    (isPreconnected_Icc.image _ (harc _ 0).continuousOn)
    (by rintro _ ⟨x, hx, rfl⟩; exact (harc _ 0).re_mem_Icc hx)
    (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
    (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
    (Or.inr ⟨(harc _ 0).right, by
      simpa [passage, show m + 2 * j + 1 = m + 1 + 2 * j by ring] using not_lt.1 hge⟩)
    (Or.inl ⟨(harc _ 0).left, by simpa [passage] using hlt.le⟩)
  have h := hua.trans hvb.symm
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [passage] at hr hi
  obtain ⟨i, hi'⟩ := hsimple (τ m + u * (τ (m + 1) - τ m))
    (τ (m + 2 * j) + v * (τ (m + 2 * j + 1) - τ (m + 2 * j))) j n
    (Complex.ext (by simp; push_cast at hr; linarith) (by simp; push_cast at hi; linarith))
  have := line_add_intCast hper i (τ m + u * (τ (m + 1) - τ m))
  rw [← hi'] at this
  have hp := congrArg Complex.re this
  have hq := congrArg Complex.im this
  simp at hp hq
  refine hjn ⟨i, ?_, ?_⟩
  · exact_mod_cast (show (j : ℝ) = i * P by push_cast at hr; linarith)
  · exact_mod_cast (show (n : ℝ) = i * Q by push_cast at hi; linarith)

/-- **The heights of a simple line.** They may be taken to rise by `Q / P` over two sides. -/
theorem exists_heights (hτ : IsCrossingTimes P g τ) (hP : 0 < P) (hg : Continuous g) (hper : ∀ t, g (t + 1) = g t + (P + Q * I))
    (hsimple : ∀ s t, ∀ m n : ℤ, g t = g s + (m + n * I) → ∃ j : ℤ, t = s + j) :
    ∃ h : ℤ → ℝ, (∀ m, h (m + 2) = h m + Q / P) ∧ (∀ m, ∀ n : ℤ, h m ≠ n) ∧
      ∀ m, ⌊(g (τ m)).im⌋ = ⌊h m⌋ := by
  set F : ℤ → ℝ := fun m => (g (τ m)).im with hF
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hperiod : ∀ z m : ℤ, F (m + z * (2 * P)) = F m + z * Q := fun z m => by
    simp [F, hτ.add_periods, line_add_intCast hper]
  -- the differences that are no multiples of the period stay between the same integers
  have hne : ∀ m j n : ℤ, ¬P ∣ j → F (m + 2 * j) ≠ F m + n := fun m j n hj e => by
    obtain ⟨i, hi⟩ := hsimple (τ m) (τ (m + 2 * j)) j n
      (Complex.ext (by simp [hτ.re_eq]; ring) (by simpa [F] using e))
    rw [← hτ.add_periods] at hi
    have := hτ.strictMono.injective hi
    exact hj ⟨i, by linarith⟩
  have hmono : ∀ m j : ℤ, ¬P ∣ j → ⌊F (m + 2 * j) - F m⌋ ≤ ⌊F (m + 1 + 2 * j) - F (m + 1)⌋ :=
    fun m j hj => Int.le_floor.2 (by
      have h0 := mem_Ioo_floor (x := F (m + 2 * j) - F m) fun n e => hne m j n hj (by linarith)
      linarith [hτ.im_lt_im_succ hg hsimple hper (m := m) (j := j)
        (n := ⌊F (m + 2 * j) - F m⌋) (fun ⟨e, he, _⟩ => hj ⟨e, by rw [he, mul_comm]⟩)
        (by simp only [F] at h0 ⊢; linarith [h0.1])])
  have hup : ∀ (j : ℤ), ¬P ∣ j → ∀ (k : ℕ) (m : ℤ),
      ⌊F (m + 2 * j) - F m⌋ ≤ ⌊F (m + k + 2 * j) - F (m + k)⌋ := by
    intro j hj k
    induction k with
    | zero => simp
    | succ k ih =>
      intro m
      refine (ih m).trans ?_
      have := hmono (m + k) j hj
      simpa [add_assoc] using this
  have hconst : ∀ (j : ℤ), ¬P ∣ j → ∀ m m' : ℤ,
      ⌊F (m + 2 * j) - F m⌋ ≤ ⌊F (m' + 2 * j) - F m'⌋ := by
    intro j hj m m'
    -- some period brings `m'` above `m`
    set z : ℤ := |m' - m| with hz
    have hk : 0 ≤ m' + z * (2 * P) - m := by
      nlinarith [neg_abs_le (m' - m), abs_nonneg (m' - m)]
    have := hup j hj (m' + z * (2 * P) - m).toNat m
    rw [Int.toNat_of_nonneg hk, show m + (m' + z * (2 * P) - m) = m' + z * (2 * P) by ring,
      show m' + z * (2 * P) + 2 * j = m' + 2 * j + z * (2 * P) by ring, hperiod, hperiod] at this
    simpa using this
  -- so the integral parts are those of the multiples of `Q / P`
  have hDb : ∀ m j : ℤ, ¬P ∣ j → (⌊F (m + 2 * j) - F m⌋ : ℝ) < j * Q / P ∧
      (j * Q / P : ℝ) < ⌊F (m + 2 * j) - F m⌋ + 1 := by
    intro m j hj
    set D := ⌊F (m + 2 * j) - F m⌋
    have hu : ∀ i : ℕ, F (m + 2 * j * (i + 1 : ℕ)) - F (m + 2 * j * i) ∈
        Ioo (D : ℝ) (D + 1) := fun i => by
      have e : (⌊F (m + 2 * j * i + 2 * j) - F (m + 2 * j * i)⌋ : ℤ) = D :=
        le_antisymm (hconst j hj _ _) (hconst j hj _ _)
      rw [show m + 2 * j * ((i + 1 : ℕ) : ℤ) = m + 2 * j * i + 2 * j by push_cast; ring, ← e]
      exact mem_Ioo_floor fun n hn => hne _ j n hj (by linarith)
    set N := P.toNat
    have hN : (N : ℤ) = P := Int.toNat_of_nonneg hP.le
    have hNpos : 0 < N := by omega
    have hsum : ∑ i ∈ Finset.range N, (F (m + 2 * j * (i + 1 : ℕ)) - F (m + 2 * j * i)) =
        j * Q := by
      rw [Finset.sum_range_sub (fun i : ℕ => F (m + 2 * j * i)), hN,
        show m + 2 * j * P = m + j * (2 * P) by ring, hperiod]
      simp
    have hlo := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hNpos.ne')
      fun i _ => (hu i).1
    have hhi := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hNpos.ne')
      fun i _ => (hu i).2
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (N : ℝ) = P by exact_mod_cast hN] at hlo hhi
    rw [lt_div_iff₀ hPr, div_lt_iff₀ hPr]
    constructor <;> linarith
  have hkey : ∀ m j : ℤ, (j : ℝ) * Q / P < ⌊F (m + 2 * j)⌋ - ⌊F m⌋ + 1 := by
    intro m j
    by_cases hj : P ∣ j
    · obtain ⟨e, rfl⟩ := hj
      rw [show m + 2 * (P * e) = m + e * (2 * P) by ring, hperiod,
        show F m + (e : ℝ) * Q = F m + ((e * Q : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
      push_cast
      field_simp
      linarith
    · refine (hDb m j hj).2.trans_le ?_
      have : ⌊F (m + 2 * j) - F m⌋ + ⌊F m⌋ ≤ ⌊F (m + 2 * j)⌋ := by
        have h := Int.le_floor_add (F (m + 2 * j) - F m) (F m)
        rwa [sub_add_cancel] at h
      have h' : (⌊F (m + 2 * j) - F m⌋ : ℝ) + ⌊F m⌋ ≤ ⌊F (m + 2 * j)⌋ := by exact_mod_cast this
      linarith
  -- a height on each of the two families of sides
  have hy : ∀ e : ℤ, ∃ y : ℝ, ∀ l : ℤ,
      y + l * Q / P ∈ Ioo (⌊F (2 * l + e)⌋ : ℝ) (⌊F (2 * l + e)⌋ + 1) := by
    intro e
    set N := P.toNat
    have hN : (N : ℤ) = P := Int.toNat_of_nonneg hP.le
    have hne' : (Finset.range N).Nonempty := Finset.nonempty_range_iff.2 (by omega)
    set b : ℕ → ℝ := fun l => ⌊F (2 * l + e)⌋ - (l : ℝ) * Q / P
    obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image _ b hne'
    obtain ⟨l₁, -, hl₁⟩ := Finset.exists_min_image _ b hne'
    have hlt : b l₀ < b l₁ + 1 := by
      have := hkey (2 * l₀ + e) ((l₁ : ℤ) - l₀)
      rw [show (2 * (l₀ : ℤ) + e + 2 * ((l₁ : ℤ) - l₀)) = 2 * l₁ + e by ring] at this
      simp only [b]
      push_cast at this
      rw [sub_mul, sub_div] at this
      linarith
    refine ⟨(b l₀ + (b l₁ + 1)) / 2, fun l => ?_⟩
    -- reduce modulo the period
    obtain ⟨q, r, hr, rfl⟩ : ∃ q : ℤ, ∃ r : ℕ, r < N ∧ l = r + q * P :=
      ⟨l / P, (l % P).toNat, by
        have := Int.emod_lt_of_pos l hP; have := Int.emod_nonneg l hP.ne'; omega, by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg l hP.ne')]
        linarith [Int.emod_add_mul_ediv l P, mul_comm (l / P) P]⟩
    rw [show 2 * ((r : ℤ) + q * P) + e = 2 * r + e + q * (2 * P) by ring, hperiod,
      show F (2 * r + e) + (q : ℝ) * Q = F (2 * r + e) + ((q * Q : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast]
    have h1 := hl₀ r (Finset.mem_range.2 hr)
    have h2 := hl₁ r (Finset.mem_range.2 hr)
    simp only [b] at h1 h2 hlt ⊢
    push_cast
    rw [show ((r : ℝ) + q * P) * Q / P = r * Q / P + q * Q by field_simp]
    constructor <;> linarith
  obtain ⟨y₀, hy₀⟩ := hy 0
  obtain ⟨y₁, hy₁⟩ := hy 1
  set h : ℤ → ℝ := fun m => (if Even m then y₀ else y₁) + (m / 2 : ℤ) * Q / P
  have hin : ∀ m, h m ∈ Ioo (⌊F m⌋ : ℝ) (⌊F m⌋ + 1) := fun m => by
    rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
    · simpa [h] using hy₀ l
    · simpa [h, show (2 * l + 1) / 2 = l by omega, Int.not_even_iff_odd.2 (odd_two_mul_add_one l)]
        using hy₁ l
  refine ⟨h, fun m => ?_, fun m n e => ?_, fun m => (Int.floor_eq_iff.2 ⟨(hin m).1.le, (hin m).2⟩).symm⟩
  · simp only [h, Int.even_add, even_two, iff_true, show (m + 2) / 2 = m / 2 + 1 by omega]
    push_cast
    ring
  · have := hin m
    rw [e] at this
    have h1 : ⌊F m⌋ < n := by exact_mod_cast this.1
    have h2 : n < ⌊F m⌋ + 1 := by exact_mod_cast this.2
    omega

end IsCrossingTimes

/-- Steps of two sides add up. -/
theorem heights_add {P Q : ℤ} {h : ℤ → ℝ} (hh : ∀ m, h (m + 2) = h m + Q / P) (m j : ℤ) :
    h (m + 2 * j) = h m + j * Q / P := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [show m + 2 * ((j : ℤ) + 1) = m + 2 * j + 2 by ring, hh, ih]
    push_cast; ring
  | pred j ih =>
    have := hh (m + 2 * (-(j : ℤ) - 1))
    rw [show m + 2 * (-(j : ℤ) - 1) + 2 = m + 2 * -(j : ℤ) by ring, ih] at this
    push_cast at this ⊢
    linear_combination -this

/-- Heights that rise by `Q / P` over two sides rise by `Q` over `2 P`. -/
theorem heights_add_period {P Q : ℤ} (hP : P ≠ 0) {h : ℤ → ℝ}
    (hh : ∀ m, h (m + 2) = h m + Q / P) (m : ℤ) : h (m + 2 * P) = h m + Q := by
  rw [heights_add hh, mul_comm, mul_div_cancel_right₀ _ (Int.cast_ne_zero.2 hP)]

/-- **A level polygon is a band line.** -/
theorem isBandLine_heightLine {P Q : ℤ} (hP : P ≠ 0) (hPQ : IsCoprime P Q) {h : ℤ → ℝ}
    (hh : ∀ m, h (m + 2) = h m + Q / P) (hn : ∀ m, ∀ n : ℤ, h m ≠ n) {i : Fin 3} {d : ℤ}
    (hlev : ∀ k, stripPart k = i → ⌊h (k + 1)⌋ = ⌊h k⌋ + d) :
    IsBandLine i d (P + Q * I) (heightLine P h) where
  continuous := continuous_heightLine P h
  add_one := heightLine_add_one (heights_add_period hP hh)
  notMem t := by
    rintro ⟨k, n, hk, hs, him⟩
    simp only [spotStrip, mem_ofPred_eq, heightLine_re, mem_Icc] at hs
    rw [heightLine_im, heightLine_re, interpolate_of_mem h (m := k)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩] at him
    set u : ℝ := 2 * P * t - k
    have hu0 : 0 ≤ u := by simp only [u]; linarith [hs.1]
    have hu1 : 0 ≤ 1 - u := by simp only [u]; linarith [hs.2]
    have a := mem_Ioo_floor (hn k)
    have b := mem_Ioo_floor (hn (k + 1))
    rw [hlev k hk] at b
    push_cast at b
    have him' : (1 - u) * h k + u * h (k + 1) = n + d * u := by simp only [u]; linarith
    have h1 : ((⌊h k⌋ : ℤ) : ℝ) < n := by
      rcases hu0.eq_or_lt with e | e
      · rw [← e] at him'; linarith [a.1]
      · nlinarith [mul_lt_mul_of_pos_left b.1 e, mul_le_mul_of_nonneg_left a.1.le hu1]
    have h2 : (n : ℝ) < ⌊h k⌋ + 1 := by
      rcases hu0.eq_or_lt with e | e
      · rw [← e] at him'; linarith [a.2]
      · nlinarith [mul_lt_mul_of_pos_left b.2 e, mul_le_mul_of_nonneg_left a.2.le hu1]
    norm_cast at h1 h2
    omega
  eq_of_eq s t m n e := by
    have hr := congrArg Complex.re e
    have hi := congrArg Complex.im e
    simp at hr hi
    rw [show (2 : ℝ) * P * t = 2 * P * s + ((2 * m : ℤ) : ℝ) by push_cast; linarith,
      interpolate_add (c := (m : ℝ) * Q / P) fun k => heights_add hh k m] at hi
    have hPr : (P : ℝ) ≠ 0 := Int.cast_ne_zero.2 hP
    have hz : (m : ℝ) * Q = n * P := by
      field_simp at hi
      linarith
    have hz' : m * Q = n * P := by exact_mod_cast hz
    obtain ⟨j, rfl⟩ : P ∣ m := hPQ.dvd_of_dvd_mul_right ⟨n, by linarith⟩
    exact ⟨j, mul_left_cancel₀ hPr (by push_cast at hr ⊢; linarith)⟩

end Manifold3.SeifertIsotopy

end
