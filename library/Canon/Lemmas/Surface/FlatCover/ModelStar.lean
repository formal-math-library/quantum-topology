/-
Horizontal segments near the special points of a flat model.
-/
import Canon.Lemmas.Surface.FlatCover.Downstairs
import Canon.Lemmas.Surface.FlatCover.Natural
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Polar coordinates of a flat model

In every chart the polar coordinates of a star read as `(s, θ) ↦ ± s exp (i θ) + b`, and so the
square of `s exp (i θ)` does not depend on the coordinates of a point.  Along a horizontal segment
in the stars it is `(t + b) ^ 2`, and therefore a segment which ends at special points ends as a
prong.

* `Surface.FlatModel.exists_reading_star`, `map_nhds_star`: the star near one of its points.
* `Surface.FlatModel.exists_sq_reading`: horizontal segments in the stars.
* `Surface.FlatModel.eventuallyEq_quarter`: segments which tend to the special points.
-/

open Complex Filter Topology Set
open scoped Real

namespace Surface

/-- The point of the plane with the given polar coordinates. -/
noncomputable def polarPoint (y : ℝ × ℝ) : ℂ := y.1 * exp ((y.2 : ℂ) * I)

/-- Polar coordinates depend continuously on distance and angle. -/
theorem continuous_polarPoint : Continuous polarPoint := by
  unfold polarPoint
  fun_prop

/-- The distance is the norm. -/
theorem norm_polarPoint {y : ℝ × ℝ} (hy : 0 < y.1) : ‖polarPoint y‖ = y.1 := by
  rw [polarPoint, norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hy.le, mul_one]

/-- The angle between `-π` and `π` is the argument. -/
theorem arg_polarPoint {y : ℝ × ℝ} (hy : 0 < y.1) (h : y.2 ∈ Ioc (-π) π) :
    arg (polarPoint y) = y.2 := by
  rw [polarPoint, exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hy h

/-- The polar coordinates are open at positive radius. -/
theorem map_polarPoint_nhds {y : ℝ × ℝ} (hy : 0 < y.1) :
    map polarPoint (𝓝 y) = 𝓝 (polarPoint y) := by
  refine le_antisymm (continuous_polarPoint.tendsto y) ?_
  let inv : ℂ → ℝ × ℝ := fun u => (‖u‖, y.2 + arg (u * exp (-((y.2 : ℂ) * I))))
  have hval : polarPoint y * exp (-((y.2 : ℂ) * I)) = y.1 := by
    rw [polarPoint, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hinv : inv (polarPoint y) = y := by
    simp only [inv, hval, norm_polarPoint hy, arg_ofReal_of_nonneg hy.le, add_zero]
  have hcont : ContinuousAt inv (polarPoint y) := by
    refine continuous_norm.continuousAt.prodMk (continuousAt_const.add ?_)
    refine ContinuousAt.comp (g := arg) (f := fun u => u * exp (-((y.2 : ℂ) * I))) ?_ (by fun_prop)
    rw [hval]
    exact continuousAt_arg (ofReal_mem_slitPlane.2 hy)
  have hright : ∀ u, polarPoint (inv u) = u := fun u => by
    simp only [polarPoint, inv]
    push_cast
    rw [add_mul, exp_add, mul_left_comm, norm_mul_exp_arg_mul_I_aux]
  calc 𝓝 (polarPoint y) = map polarPoint (map inv (𝓝 (polarPoint y))) := by
        rw [map_map, show polarPoint ∘ inv = id from funext hright, map_id]
    _ ≤ map polarPoint (𝓝 y) := map_mono (by
      have := hcont.tendsto
      rwa [hinv] at this)
where
  norm_mul_exp_arg_mul_I_aux {u : ℂ} {θ : ℝ} :
      exp ((θ : ℂ) * I) * ((‖u‖ : ℂ) * exp ((arg (u * exp (-((θ : ℂ) * I))) : ℂ) * I)) = u := by
    have h : ‖u * exp (-((θ : ℂ) * I))‖ = ‖u‖ := by
      rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
    rw [← h, norm_mul_exp_arg_mul_I, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

namespace FlatModel

variable {S : Type*} [TopologicalSpace S] {M : FlatModel S} {q q' : M.Special} {s s' θ θ' : ℝ}

/-- The star of a special point. -/
def starDisc (M : FlatModel S) (q : M.Special) (r : ℝ) : Set S :=
  Function.uncurry (M.star q) '' (Ioo 0 r ×ˢ univ)

/-- A point of a star lies in the source of a chart. -/
theorem exists_chart_star (hs : s ∈ Ioo 0 M.radius) (θ : ℝ) :
    ∃ e ∈ M.charts, M.star q s θ ∈ e.source := by
  refine M.exists_chart _ fun q' hq' => ?_
  have hu : s / 2 ∈ Ioo 0 M.radius := ⟨half_pos hs.1, (half_lt_self hs.1).trans hs.2⟩
  have hc : ContinuousAt (fun φ => M.star q s φ) θ :=
    (((M.continuousOn_star q).comp (f := fun φ : ℝ => (s, φ)) (by fun_prop)
      fun φ _ => ⟨hs, mem_univ _⟩).continuousAt (univ_mem (f := 𝓝 θ)))
  obtain ⟨φ, hφ, hφθ⟩ := (((hc.eventually (M.mem_nhds_point q' _ hq' _ hu)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi θ))).and (Ioo_mem_nhdsGT (lt_add_of_pos_right θ Real.pi_pos))).exists
  rcases hφ with h | ⟨⟨t, ψ⟩, ht, h⟩
  · obtain ⟨-, -, m, hm⟩ := (M.star_eq_iff q q _ hs _ hs _ _).1 h.symm
    have hp : (1 : ℝ) ≤ M.prongs q := Nat.one_le_cast.2 (M.prongs_pos q)
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hm0
      nlinarith [hφθ.1, Real.pi_pos, mul_le_mul hp le_rfl Real.pi_pos.le (by positivity)]
    · simp [hm] at hφθ
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith [hφθ.2, Real.pi_pos, mul_le_mul hp le_rfl Real.pi_pos.le (by positivity)]
  · change M.star q' t ψ = M.star q s φ at h
    obtain ⟨-, he, -⟩ := (M.star_eq_iff _ _ _ ⟨ht.1.1, ht.1.2.trans hu.2⟩ _ hs _ _).1 h
    have := ht.1.2
    simp only at this
    linarith [hs.1]

/-- One quarter of a star read in a chart. -/
theorem exists_reading_quarter {k : ℤ} (hs : s ∈ Ioo 0 M.radius)
    (hθ : θ ∈ Icc (k * (π / 2)) ((k + 1) * (π / 2))) {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ M.charts) (hx : M.star q s θ ∈ e.source) :
    ∃ (σ : ℤˣ) (b : ℂ), ∀ᶠ y in
      𝓝[Ioo 0 M.radius ×ˢ Icc (k * (π / 2)) ((k + 1) * (π / 2))] (s, θ),
      M.star q y.1 y.2 ∈ e.source ∧
        e (M.star q y.1 y.2) = ((σ : ℤ) : ℂ) * polarPoint y + b := by
  have hI : (I : ℂ) ^ k = exp (((k * (π / 2) : ℝ) : ℂ) * I) := by
    rw [show ((k * (π / 2) : ℝ) : ℂ) * I = (k : ℂ) * ((π : ℂ) / 2 * I) by push_cast; ring,
      exp_int_mul, exp_pi_div_two_mul_I]
  have key : ∀ y ∈ Ioo 0 M.radius ×ˢ Icc (k * (π / 2)) ((k + 1) * (π / 2)),
      polarPoint y ∈ (fun z => I ^ k * z) '' quarterDisc M.radius ∧
        M.star q ‖polarPoint y / I ^ k‖ (k * (π / 2) + arg (polarPoint y / I ^ k)) =
          M.star q y.1 y.2 := by
    rintro ⟨t, φ⟩ ⟨ht, hφ⟩
    have hz : polarPoint (t, φ) / I ^ k = polarPoint (t, φ - k * (π / 2)) := by
      rw [hI, polarPoint, polarPoint, mul_div_assoc, ← exp_sub]
      push_cast
      ring_nf
    have hmem : φ - k * (π / 2) ∈ Ioc (-π) π := by
      have := Real.pi_pos
      constructor <;> linarith [hφ.1, hφ.2]
    have hn := norm_polarPoint (y := (t, φ - k * (π / 2))) ht.1
    have ha := arg_polarPoint (y := (t, φ - k * (π / 2))) ht.1 hmem
    refine ⟨⟨_, ⟨?_, ?_, ?_, ?_⟩, mul_div_cancel₀ _ (zpow_ne_zero k I_ne_zero)⟩, ?_⟩
    · rw [hz, polarPoint, re_ofReal_mul, exp_ofReal_mul_I_re]
      exact mul_nonneg ht.1.le (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩)
    · rw [hz, polarPoint, im_ofReal_mul, exp_ofReal_mul_I_im]
      exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1])
        (by linarith [hφ.2, Real.pi_pos]))
    · exact fun h => ht.1.ne' (by rw [← hn, ← hz, h, norm_zero])
    · rw [hz, hn]; exact ht.2
    · rw [hz, hn, ha]
      congr 1
      ring
  obtain ⟨σ, b, h⟩ := (M.star_natural q k).exists_reading M.compatible (key (s, θ) ⟨hs, hθ⟩).1 he
    (by rwa [(key (s, θ) ⟨hs, hθ⟩).2])
  have ht : Tendsto polarPoint (𝓝[Ioo 0 M.radius ×ˢ Icc (k * (π / 2)) ((k + 1) * (π / 2))] (s, θ))
      (𝓝[(fun z => I ^ k * z) '' quarterDisc M.radius] polarPoint (s, θ)) :=
    continuous_polarPoint.continuousWithinAt.tendsto_nhdsWithin fun y hy => (key y hy).1
  refine ⟨σ, b, ?_⟩
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with y hy hy'
  rwa [(key y hy').2] at hy

/-- In a chart the polar coordinates of a star read as `± s exp (i θ) + b`. -/
theorem exists_reading_star (hs : s ∈ Ioo 0 M.radius) (θ : ℝ) {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ M.charts) (hx : M.star q s θ ∈ e.source) :
    ∃ (σ : ℤˣ) (b : ℂ), ∀ᶠ y in 𝓝 (s, θ), M.star q y.1 y.2 ∈ e.source ∧
      e (M.star q y.1 y.2) = ((σ : ℤ) : ℂ) * polarPoint y + b := by
  have hπ : (0 : ℝ) < π / 2 := by positivity
  set k : ℤ := ⌊θ / (π / 2)⌋
  have h1 : (k : ℝ) * (π / 2) ≤ θ := (le_div_iff₀ hπ).1 (Int.floor_le _)
  have h2 : θ < ((k : ℝ) + 1) * (π / 2) := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one _)
  have hnhds : ∀ a b : ℝ, a < θ → θ < b → Ioo 0 M.radius ×ˢ Icc a b ∈ 𝓝 (s, θ) := fun a b h h' =>
    prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) (Icc_mem_nhds h h')
  obtain ⟨σ, b, hk⟩ := exists_reading_quarter hs ⟨h1, h2.le⟩ he hx
  rcases h1.lt_or_eq with h | h
  · exact ⟨σ, b, by rwa [nhdsWithin_eq_nhds.2 (hnhds _ _ h h2)] at hk⟩
  obtain ⟨σ', b', hk'⟩ := exists_reading_quarter (k := k - 1) hs
    ⟨by push_cast; linarith, by push_cast; linarith⟩ he hx
  push_cast at hk'
  rw [sub_add_cancel] at hk'
  -- the two readings agree on the edge
  have hedge : ∀ l u : ℝ, l ≤ θ → θ ≤ u → Tendsto (fun t : ℝ => (t, θ)) (𝓝 s)
      (𝓝[Ioo 0 M.radius ×ˢ Icc l u] (s, θ)) := fun l u hl hu =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.prodMk continuous_const).tendsto s)
      (Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun t ht => ⟨ht, hl, hu⟩)
  have hev := ((hedge _ _ h1 h2.le).eventually hk).and
    ((hedge ((k - 1) * (π / 2)) (k * (π / 2)) (by linarith) h.ge).eventually hk')
  obtain ⟨t, ⟨⟨-, e1⟩, ⟨-, e2⟩⟩, hts⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi s))).and self_mem_nhdsWithin).exists
  obtain ⟨⟨-, e3⟩, ⟨-, e4⟩⟩ := hev.self_of_nhds
  have hσ : ((σ : ℤ) : ℂ) = ((σ' : ℤ) : ℂ) := by
    have : (((σ : ℤ) : ℂ) - (σ' : ℤ)) * ((t - s : ℝ) * exp ((θ : ℂ) * I)) = 0 := by
      simp only [polarPoint] at e1 e2 e3 e4
      rw [e1] at e2
      rw [e3] at e4
      push_cast
      linear_combination e2 - e4
    refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ?_)
    exact mul_ne_zero (ofReal_ne_zero.2 (sub_ne_zero.2 (ne_of_gt hts))) (exp_ne_zero _)
  have hb : b = b' := by
    rw [e3, hσ] at e4
    exact add_left_cancel e4
  subst hb
  refine ⟨σ, b, ?_⟩
  simp only [← hσ] at hk'
  have hU : Ioo 0 M.radius ×ˢ Icc ((k - 1) * (π / 2)) ((k + 1) * (π / 2)) ∈ 𝓝 (s, θ) :=
    hnhds _ _ (by linarith) h2
  rw [← nhdsWithin_eq_nhds.2 hU, ← Icc_union_Icc_eq_Icc (a := ((k : ℝ) - 1) * (π / 2))
    (b := (k : ℝ) * (π / 2)) (by linarith) (by linarith), prod_union, nhdsWithin_union,
    eventually_sup]
  exact ⟨hk', hk⟩

/-- The polar coordinates of a star are open. -/
theorem map_nhds_star (hs : s ∈ Ioo 0 M.radius) (θ : ℝ) :
    map (fun y : ℝ × ℝ => M.star q y.1 y.2) (𝓝 (s, θ)) = 𝓝 (M.star q s θ) := by
  obtain ⟨e, he, hx⟩ := exists_chart_star (q := q) hs θ
  obtain ⟨σ, b, h⟩ := exists_reading_star hs θ he hx
  have hev : (fun y : ℝ × ℝ => M.star q y.1 y.2) =ᶠ[𝓝 (s, θ)]
      e.symm ∘ (fun u => ((σ : ℤ) : ℂ) * u + b) ∘ polarPoint := by
    filter_upwards [h] with y hy
    rw [Function.comp_apply, Function.comp_apply, ← hy.2, e.left_inv hy.1]
  let A : ℂ ≃ₜ ℂ :=
    (Homeomorph.mulLeft₀ _ (Int.cast_ne_zero.2 σ.ne_zero : ((σ : ℤ) : ℂ) ≠ 0)).trans
      (Homeomorph.addRight b)
  have hA : map (fun u => ((σ : ℤ) : ℂ) * u + b) (𝓝 (polarPoint (s, θ))) =
      𝓝 (((σ : ℤ) : ℂ) * polarPoint (s, θ) + b) := A.map_nhds_eq _
  rw [map_congr hev, ← map_map, ← map_map, map_polarPoint_nhds hs.1, hA, ← h.self_of_nhds.2,
    e.symm.map_nhds_eq (e.map_source hx), e.left_inv hx]

/-- The square of `s exp (i θ)` does not depend on the coordinates. -/
theorem sq_polarPoint_eq {y y' : ℝ × ℝ} (hy : y.1 ∈ Ioo 0 M.radius) (hy' : y'.1 ∈ Ioo 0 M.radius)
    (h : M.star q y.1 y.2 = M.star q' y'.1 y'.2) :
    q = q' ∧ y.1 = y'.1 ∧ polarPoint y ^ 2 = polarPoint y' ^ 2 := by
  obtain ⟨rfl, he, m, hm⟩ := (M.star_eq_iff q q' _ hy _ hy' _ _).1 h
  refine ⟨rfl, he, ?_⟩
  simp only [polarPoint, mul_pow, ← exp_nat_mul, he, hm]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨-(m * (M.prongs q : ℤ)), by push_cast; ring⟩

/-- Along a horizontal segment in the stars the square of `s exp (i θ)` is `(t + b) ^ 2`. -/
theorem exists_sq_reading {g : ℝ → S} {A : Set ℝ} (hA : IsOpen A) (hA' : IsPreconnected A)
    (hne : A.Nonempty) (hg : IsNatural M.charts (fun z => g z.re) (ofReal '' A))
    (hin : ∀ t ∈ A, ∃ q, g t ∈ M.starDisc q M.radius) :
    ∃ (q : M.Special) (b : ℂ), ∀ t ∈ A, ∀ᶠ u in 𝓝 t, g u ∈ M.starDisc q M.radius ∧
      ∀ q' (y : ℝ × ℝ), y.1 ∈ Ioo 0 M.radius → M.star q' y.1 y.2 = g u →
        q' = q ∧ polarPoint y ^ 2 = ((u : ℂ) + b) ^ 2 := by
  let Q : M.Special × ℂ → Set ℝ := fun j => {t | ∀ᶠ u in 𝓝 t, g u ∈ M.starDisc j.1 M.radius ∧
    ∀ q' (y : ℝ × ℝ), y.1 ∈ Ioo 0 M.radius → M.star q' y.1 y.2 = g u →
      q' = j.1 ∧ polarPoint y ^ 2 = ((u : ℂ) + j.2) ^ 2}
  have hQo : ∀ j, IsOpen (Q j) := fun j => isOpen_setOfPred_eventually_nhds
  have hQd : ∀ j j' t, t ∈ Q j → t ∈ Q j' → j = j' := by
    intro j j' t h h'
    have h2 := (h.and h').mono fun u hu => by
      obtain ⟨⟨⟨y, hy, hyu⟩, ha⟩, -, hb⟩ := hu
      exact (⟨(hb j.1 y hy.1 hyu).1, (ha j.1 y hy.1 hyu).2.symm.trans (hb j.1 y hy.1 hyu).2⟩ :
        j.1 = j'.1 ∧ ((u : ℂ) + j.2) ^ 2 = ((u : ℂ) + j'.2) ^ 2)
    obtain ⟨u, ⟨-, e1⟩, hu⟩ :=
      ((h2.filter_mono (nhdsWithin_le_nhds (s := Ioi t))).and self_mem_nhdsWithin).exists
    obtain ⟨hq, e0⟩ := h2.self_of_nhds
    refine Prod.ext hq (mul_left_cancel₀ (show (2 * ((u : ℂ) - t)) ≠ 0 from
      mul_ne_zero two_ne_zero (sub_ne_zero.2 (ofReal_injective.ne (ne_of_gt hu)))) ?_)
    linear_combination e1 - e0
  have hex : ∀ t ∈ A, ∃ j, t ∈ Q j := by
    intro t ht
    obtain ⟨q, y₀, hy₀, hyt⟩ := hin t ht
    change M.star q y₀.1 y₀.2 = g t at hyt
    obtain ⟨e, he, hx⟩ := exists_chart_star (q := q) hy₀.1 y₀.2
    obtain ⟨σ, b, hσ⟩ := exists_reading_star hy₀.1 y₀.2 he hx
    obtain ⟨τ, d, hτ⟩ := hg.exists_reading M.compatible (mem_image_of_mem _ ht) he
      (by simpa [← hyt] using hx)
    have hτ' : ∀ᶠ u : ℝ in 𝓝 t, g u ∈ e.source ∧ e (g u) = ((τ : ℤ) : ℂ) * u + d := by
      rw [← (isometry_ofReal.isEmbedding.map_nhdsWithin_eq A t), eventually_map,
        nhdsWithin_eq_nhds.2 (hA.mem_nhds ht)] at hτ
      simpa using hτ
    have hV := inter_mem hσ (prod_mem_nhds (Ioo_mem_nhds hy₀.1.1 hy₀.1.2) (univ_mem (f := 𝓝 y₀.2)))
    have hnear := image_mem_map (m := fun y : ℝ × ℝ => M.star q y.1 y.2) hV
    rw [map_nhds_star hy₀.1, hyt] at hnear
    have hgc : ContinuousAt g t := by
      have := ((IsNatural.continuousOn hg).comp continuous_ofReal.continuousOn
        (mapsTo_image ofReal A)).continuousAt (hA.mem_nhds ht)
      simpa [Function.comp_def] using this
    refine ⟨(q, ((τ : ℤ) : ℂ) * (d - b)), ?_⟩
    filter_upwards [hτ', hgc.eventually hnear] with u ⟨_, hu⟩ ⟨y, ⟨⟨_, hy⟩, hyR⟩, hyu⟩
    change M.star q y.1 y.2 = g u at hyu
    refine ⟨⟨y, hyR, hyu⟩, fun q' y' hy' hy'u => ?_⟩
    obtain ⟨rfl, -, hsq⟩ := sq_polarPoint_eq hy' hyR.1 (hy'u.trans hyu.symm)
    refine ⟨rfl, hsq.trans ?_⟩
    rw [hyu, hu] at hy
    linear_combination -(((σ : ℤ) : ℂ) * polarPoint y + (((τ : ℤ) : ℂ) * u + (d - b))) * hy -
      polarPoint y ^ 2 * sign_mul_self σ + ((u : ℂ) ^ 2 - (d - b) ^ 2) * sign_mul_self τ
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨j, hj⟩ := hex t₀ ht₀
  refine ⟨j.1, j.2, fun t ht => ?_⟩
  refine hA'.subset_left_of_subset_union (hQo j) (isOpen_iUnion fun i : {i // i ≠ j} => hQo i.1)
    (disjoint_left.2 fun u hu hu' => ?_) (fun u hu => ?_) ⟨t₀, ht₀, hj⟩ ht
  · obtain ⟨⟨i, hi⟩, hu'⟩ := mem_iUnion.1 hu'
    exact hi (hQd _ _ u hu' hu)
  · obtain ⟨i, hi⟩ := hex u hu
    by_cases h : i = j
    · exact Or.inl (h ▸ hi)
    · exact Or.inr (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩)

end FlatModel

end Surface
