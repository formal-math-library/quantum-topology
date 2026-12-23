import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.ChordPolygon
import Canon.Other.Proofs.Lemmas.Knot.Polygon.KnotType
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Refinement
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Straighten

/-!
# Rounded families of polygons and homeomorphisms between them

A family of disjoint embedded polygons, rounded off by a small width, is a link. As the width
shrinks to zero the fine chord polygons move through straight complexes, so a piecewise affine
homeomorphism of space carries the chord polygons of the rounded curves onto the polygons. With
the chord polygons of isotopic links this gives: if the roundings of two families are isotopic
links, a piecewise affine homeomorphism of space, the identity outside a bounded set, carries one
family onto the other, component by component.

## Main results

* `Canon.Polygon.exists_link_rounding`: small roundings are links.
* `Canon.Polygon.exists_homeomorph_of_isIsotopicUnoriented`: the homeomorphism of space.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- A homeomorphism that carries chord polygons carries them point by point. -/
theorem ComplexCarries.exists_apply_chordPolygon {N : ℕ} [NeZero N] {γ γ' : ι → ℝ → E}
    (hγ : ∀ i, Periodic (γ i) 1) (hγ' : ∀ i, Periodic (γ' i) 1)
    (h : ComplexCarries (cycleEdges ι N) (chordVertices γ N) (chordVertices γ' N)) :
    ∃ G : E ≃ₜ E, IsPiecewiseAffineOn G univ ∧ IsPiecewiseAffineOn G.symm univ ∧
      (∃ R : ℝ, ∀ x, R < ‖x‖ → G x = x) ∧
      ∀ i s, G (chordPolygon N (γ i) s) = chordPolygon N (γ' i) s := by
  obtain ⟨G, hG, hG', hR, hedge⟩ := h
  refine ⟨G, hG, hG', hR, fun i s => ?_⟩
  set k := ⌊(N : ℝ) * s⌋
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  let v : Fin N := ⟨(k % N).toNat, by
    have := Int.emod_lt_of_pos k (show (0 : ℤ) < N by have := NeZero.pos N; omega)
    have := Int.emod_nonneg k hN
    omega⟩
  have hv : ((v : ℕ) : ℤ) = k % N := Int.toNat_of_nonneg (Int.emod_nonneg k hN)
  have key : ∀ δ : ι → ℝ → E, (∀ i, Periodic (δ i) 1) → chordPolygon N (δ i) s =
      AffineMap.lineMap (chordVertices δ N (i, v)) (chordVertices δ N (i, v + 1))
        (Int.fract ((N : ℝ) * s)) := fun δ hδ => by
    have hper : ∀ (x : ℕ) (y m : ℤ), (x : ℤ) = y + m * N →
        δ i ((x : ℝ) / N) = δ i ((y : ℝ) / N) := fun x y m hxy => by
      have hx : (x : ℝ) = y + m * N := by exact_mod_cast hxy
      rw [hx, add_div, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)),
        ← mul_one (m : ℝ)]
      exact (hδ i).int_mul m _
    rw [AffineMap.lineMap_apply_module, chordPolygon]
    simp only [chordVertices]
    rw [hper v k (-(k / N)) (by rw [hv, Int.emod_def]; ring)]
    congr 2
    rw [hper _ (k + 1) (-((k + 1) / N)) (by
      rw [Fin.val_add, Fin.coe_ofNat_eq_mod]
      push_cast
      rw [hv, Int.add_emod_emod, Int.emod_add_emod, Int.emod_def]
      ring)]
    push_cast
    rfl
  rw [key γ hγ, key γ' hγ']
  set a := Int.fract ((N : ℝ) * s)
  let w : ι × Fin N → ℝ := fun x =>
    (if x = (i, v) then 1 - a else 0) + if x = (i, v + 1) then a else 0
  have hw := hedge {(i, v), (i, v + 1)} (Finset.mem_image.2 ⟨(i, v), Finset.mem_univ _, rfl⟩) w
    (fun x _ => add_nonneg (by split_ifs <;> simp [a, (Int.fract_lt_one _).le])
      (by split_ifs <;> simp [a]))
    (by simp [w, Finset.sum_add_distrib])
  simpa [w, add_smul, ite_smul, Finset.sum_add_distrib, AffineMap.lineMap_apply_module] using hw

omit [Fintype ι] [DecidableEq ι] in
/-- Running a curve backwards runs its chord polygons backwards. -/
theorem chordPolygon_comp_neg {N : ℕ} (hN : N ≠ 0) (γ : ℝ → E) (s : ℝ) :
    chordPolygon N (fun t => γ (-t)) s = chordPolygon N γ (-s) := by
  have h : -s = (((-⌊(N : ℝ) * s⌋ - 1 : ℤ) : ℝ) + (1 - Int.fract ((N : ℝ) * s))) / N := by
    rw [eq_div_iff (Nat.cast_ne_zero.2 hN), Int.fract]
    push_cast
    ring
  rw [h, chordPolygon_eq hN γ _ ⟨by linarith [Int.fract_lt_one ((N : ℝ) * s)],
    by linarith [Int.fract_nonneg ((N : ℝ) * s)]⟩, chordPolygon, sub_sub_cancel, add_comm]
  push_cast
  congr 3 <;> ring

end

namespace Polygon

variable {m : ℕ} {p : ℕ → Space}

/-- A polygon run through at constant parameter speed on each edge. -/
theorem curve_max_uniformTime (hp : IsTimed m p (uniformTime m)) (q : ℤ) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) : curve m p (uniformTime m) (max · 0) ((q + b) / m) =
      (1 - b) • p (q % m).toNat + b • p ((q % m).toNat + 1) := by
  have hm : (0 : ℤ) < m := by exact_mod_cast hp.pos
  set i := (q % m).toNat
  have hi : (i : ℤ) = q % m := Int.toNat_of_nonneg (Int.emod_nonneg q hm.ne')
  have him : i < m := by have := Int.emod_lt_of_pos q hm; omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hp.pos
  have ht : ((q : ℝ) + b) / m = ((i : ℝ) + b) / m + (q / m : ℤ) := by
    have : (q : ℝ) = i + (m : ℝ) * (q / m : ℤ) := by
      exact_mod_cast (by rw [hi]; exact (Int.emod_add_mul_ediv q m).symm)
    rw [this]
    field_simp
    ring
  rw [ht]
  have hper := (curve_periodic (m := m) (p := p) (τ := uniformTime m) (max · 0)).int_mul
    (q / m) (((i : ℝ) + b) / m)
  rw [mul_one] at hper
  rw [hper, hp.curve_max_eq_of_mem_Icc him
    ⟨by simp only [uniformTime]; gcongr; linarith [hb.1],
      by simp only [uniformTime]; push_cast; gcongr; linarith [hb.2]⟩, velocity_of_lt him,
    smul_smul, show (((i : ℝ) + b) / m - uniformTime m i) *
      (uniformTime m (i + 1) - uniformTime m i)⁻¹ = b by
        simp only [uniformTime]; push_cast; field_simp; ring]
  module

/-- A polygon is the range of its parametrisation at constant parameter speed on each edge. -/
theorem range_curve_max_uniformTime (hp : IsTimed m p (uniformTime m)) :
    range (curve m p (uniformTime m) (max · 0)) = pointSet m p := by
  have hm : (0 : ℝ) < m := by exact_mod_cast hp.pos
  apply Subset.antisymm
  · rintro x ⟨t, rfl⟩
    have hb : Int.fract (m * t) ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have ht : t = ((⌊(m : ℝ) * t⌋ : ℝ) + Int.fract ((m : ℝ) * t)) / m := by
      rw [Int.floor_add_fract, mul_div_cancel_left₀ _ hm.ne']
    rw [ht, curve_max_uniformTime hp _ hb, pointSet, mem_iUnion₂]
    refine ⟨_, ?_, 1 - Int.fract ((m : ℝ) * t), _, sub_nonneg.2 hb.2, hb.1, sub_add_cancel _ _,
      rfl⟩
    have hm' : (0 : ℤ) < m := by exact_mod_cast hp.pos
    have := Int.emod_lt_of_pos ⌊(m : ℝ) * t⌋ hm'
    simp only [mem_Iio]
    omega
  · intro x hx
    obtain ⟨i, hi, a, b, ha, hb, hab, rfl⟩ := mem_iUnion₂.1 hx
    refine ⟨((i : ℤ) + b) / m, ?_⟩
    rw [curve_max_uniformTime hp i ⟨hb, by linarith⟩, Int.emod_eq_of_lt (by omega)
      (by exact_mod_cast hi), Int.toNat_natCast, ← eq_sub_of_add_eq hab]

/-- Where the mesh divides the edges the chord polygon is the polygon. -/
theorem chordPolygon_curve_max {N : ℕ} (hN : N ≠ 0) (hp : IsTimed m p (uniformTime m))
    (hdvd : m ∣ N) (s : ℝ) :
    chordPolygon N (curve m p (uniformTime m) (max · 0)) s =
      curve m p (uniformTime m) (max · 0) s := by
  obtain ⟨d, rfl⟩ := hdvd
  have hd : (0 : ℝ) < d := by
    have : d ≠ 0 := right_ne_zero_of_mul hN
    positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast hp.pos
  set k := ⌊((m * d : ℕ) : ℝ) * s⌋
  set a := Int.fract (((m * d : ℕ) : ℝ) * s)
  have hs : s = ((k : ℝ) + a) / (m * d : ℕ) := by
    rw [Int.floor_add_fract, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hN)]
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  set r := k % d
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast Int.emod_nonneg k hd'.ne'
  have hr1 : (r : ℝ) + 1 ≤ d := by exact_mod_cast Int.emod_lt_of_pos k hd'
  have hk : (k : ℝ) = (k / d : ℤ) * d + r := by
    exact_mod_cast (show k = k / d * d + k % d by rw [mul_comm, Int.mul_ediv_add_emod])
  have cell : ∀ b ∈ Icc (0 : ℝ) 1,
      curve m p (uniformTime m) (max · 0) (((k : ℝ) + b) / (m * d : ℕ)) =
      (1 - (r + b) / d) • p ((k / d) % m).toNat + ((r + b) / d) • p (((k / d) % m).toNat + 1) :=
    fun b hb => by
    rw [← curve_max_uniformTime hp (k / d) ⟨by positivity [hb.1], (div_le_one hd).2 (by
      linarith [hb.2])⟩]
    congr 1
    rw [hk]
    push_cast
    field_simp
    ring
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h0 := cell 0 (left_mem_Icc.2 zero_le_one)
  rw [add_zero] at h0
  rw [hs, chordPolygon_eq hN _ _ ha, h0, cell 1 (right_mem_Icc.2 zero_le_one), cell a ha]
  module

section Rounding

variable {k : ℕ} {m : Fin k → ℕ} {p : Fin k → ℕ → Space}
  (he : ∀ i, IsEmbedded (m i) (p i))
  (hd : ∀ i j, i ≠ j → Disjoint (pointSet (m i) (p i)) (pointSet (m j) (p j)))
include he hd

/-- The rounded curves of disjoint embedded polygons stay injective and disjoint down to width
zero, and are immersed at positive width. -/
theorem exists_rounding_width : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
    (∀ i, ∀ l < m i, 2 * δ < uniformTime (m i) (l + 1) - uniformTime (m i) l) ∧
    (∀ i t, deriv (curve (m i) (p i) (uniformTime (m i)) (smoothedMax δ)) t ≠ 0) ∧
    ∀ r : ℝ → ℝ, (r = (max · 0) ∨ ∃ w ∈ Ioc 0 δ, r = smoothedMax w) → ∀ i j s t,
      curve (m i) (p i) (uniformTime (m i)) r s = curve (m j) (p j) (uniformTime (m j)) r t →
        i = j ∧ ∃ n : ℤ, t = s + n := by
  have hτ := fun i => isTimed_uniformTime (he i).pos (he i).closed
  set F := fun i => curve (m i) (p i) (uniformTime (m i)) (max · 0)
  have hF : ∀ i, Continuous (F i) := fun i =>
    (continuous_curve_max (U := ℝ) (P := fun _ => p i) (T := fun _ => uniformTime (m i))
      (fun _ => continuous_const) (fun _ => continuous_const) fun _ => hτ i).comp
        ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  have hcoe : ∀ {s t : ℝ}, (s : UnitAddCircle) = t → ∃ n : ℤ, t = s + n := fun h => by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  choose w hw0 hw using fun i => exists_width (U := ℝ) (P := fun _ => p i)
    (T := fun _ => uniformTime (m i)) isCompact_singleton (singleton_nonempty (0 : ℝ))
    (fun _ => continuous_const) (fun _ => continuous_const) (fun _ => hτ i) fun _ _ => he i
  set B := fun i => ∑ l ∈ Finset.range (m i + 1), ‖bend (m i) (p i) (uniformTime (m i)) l‖
  have hsep : ∀ i j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), i ≠ j → ∀ s t, δ * B i + δ * B j < ‖F i s - F j t‖ := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact Eventually.of_forall fun _ h => absurd rfl h
    obtain ⟨c, hc0, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.exists_forall_le' (a := 0)
        (f := fun z : ℝ × ℝ => ‖F i z.1 - F j z.2‖)
        (((hF i).comp continuous_fst).sub ((hF j).comp continuous_snd)).norm.continuousOn
        fun z _ => norm_pos_iff.2 (sub_ne_zero.2 fun e => (hd i j hij).ne_of_mem
          (range_curve_max_uniformTime (hτ i) ▸ mem_range_self z.1)
          (range_curve_max_uniformTime (hτ j) ▸ mem_range_self z.2) e)
    refine (((continuous_id.mul continuous_const).add (continuous_id.mul
      continuous_const)).tendsto' 0 (0 : ℝ) (by simp) |>.eventually_lt_const hc0 |>.filter_mono
        nhdsWithin_le_nhds).mono fun δ hδ _ s t => hδ.trans_le ?_
    have := hc (Int.fract s, Int.fract t) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    simpa [F, curve] using this
  obtain ⟨δ₀, hδ₀, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((eventually_all.2 fun i => eventually_all.2 (hsep i)).and
      (eventually_all.2 fun i => Ioo_mem_nhdsGT (hw0 i)))
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨hfar, hwidth⟩ := hall hδ
  refine ⟨fun i => (hw i 0 rfl δ (hwidth i)).1, fun i => (hw i 0 rfl δ (hwidth i)).2.1, ?_⟩
  intro r hr i j s t e
  have hclose : ∀ i t, ‖curve (m i) (p i) (uniformTime (m i)) r t - F i t‖ ≤ δ * B i := by
    intro i t
    rcases hr with rfl | ⟨v, hv, rfl⟩
    · simp only [F, sub_self, norm_zero]
      exact mul_nonneg hδ.1.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    · exact (IsTimed.norm_curve_smoothedMax_sub_le hv.1 t).trans
        (mul_le_mul_of_nonneg_right hv.2 (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hij : i = j := by
    by_contra hne
    refine (hfar i j hne s t).not_ge ?_
    rw [show F i s - F j t = (F i s - curve (m i) (p i) (uniformTime (m i)) r s) +
      (curve (m j) (p j) (uniformTime (m j)) r t - F j t) by rw [e]; abel]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_rev _ _).trans_le (hclose i s))
      (hclose j t))
  subst hij
  refine ⟨rfl, hcoe ?_⟩
  rcases hr with rfl | ⟨v, hv, rfl⟩
  · exact (he i).coe_eq_of_curve_max_eq (hτ i) e
  · exact (hw i 0 rfl v ⟨hv.1, hv.2.trans_lt (hwidth i).2⟩).2.2 s t e

/-- Small roundings of disjoint embedded polygons form a link. -/
theorem exists_link_rounding : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ (L : Link) (h : L.numComponents = k),
    ∀ i, L.curve i = curve (m (Fin.cast h i)) (p (Fin.cast h i))
      (uniformTime (m (Fin.cast h i))) (smoothedMax δ) := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_rounding_width he hd
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨hgap, hreg, hinj⟩ := H δ hδ
  refine ⟨⟨k, fun i => curve (m i) (p i) (uniformTime (m i)) (smoothedMax δ), fun i => ?_,
    fun i => curve_periodic _, hreg, fun i j s t => hinj _
      (.inr ⟨δ, ⟨hδ.1, le_rfl⟩, rfl⟩) i j s t⟩, rfl, fun i => rfl⟩
  exact (contDiff_curve_smoothedMax (U := ℝ) (P := fun _ => p i)
    (T := fun _ => uniformTime (m i)) (δ := fun _ => δ) (fun _ => contDiff_const)
    (fun _ => contDiff_const) contDiff_const
    (fun _ => isTimed_uniformTime (he i).pos (he i).closed) (fun _ => hδ.1)
    fun _ => hgap i).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- The fine chord polygons of small roundings are carried onto those of the polygons. -/
theorem exists_complexCarries_rounding : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ComplexCarries (cycleEdges (Fin k) N)
      (chordVertices (fun i => curve (m i) (p i) (uniformTime (m i)) (smoothedMax δ)) N)
      (chordVertices (fun i => curve (m i) (p i) (uniformTime (m i)) (max · 0)) N) := by
  classical
  have hτ := fun i => isTimed_uniformTime (he i).pos (he i).closed
  obtain ⟨δ₀, hδ₀, H⟩ := exists_rounding_width he hd
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨hgap, -, hinj⟩ := H δ hδ
  -- the hinge of width `δ` times the parameter, cut off at one
  let w : ℝ → ℝ := fun u => δ * min |u| 1
  have hw : ∀ u, 0 ≤ w u ∧ w u ≤ δ := fun u =>
    ⟨mul_nonneg hδ.1.le (by positivity), mul_le_of_le_one_right hδ.1.le (min_le_right _ _)⟩
  let r : ℝ → ℝ → ℝ := fun u => if w u = 0 then (max · 0) else smoothedMax (w u)
  have hr : ∀ u, IsHinge (r u) δ := fun u => by
    rcases eq_or_ne (w u) 0 with h | h <;> simp only [r, h, if_true, if_false]
    · exact isHinge_max hδ.1.le
    · have := isHinge_smoothedMax ((hw u).1.lt_of_ne h.symm)
      exact ⟨hδ.1.le, fun x hx => this.eq_zero x (hx.trans (neg_le_neg (hw u).2)),
        fun x hx => this.eq_self x ((hw u).2.trans hx)⟩
  have hrc : Continuous fun z : ℝ × ℝ => r z.1 z.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨u, x⟩ => ?_
    have hwc : Continuous fun z : ℝ × ℝ => w z.1 := by fun_prop
    rcases eq_or_ne (w u) 0 with h | h
    · have hsmall : Tendsto (fun z : ℝ × ℝ => r z.1 z.2 - max z.2 0) (𝓝 (u, x)) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun z : ℝ × ℝ => w z.1) (fun z => ?_) (hwc.tendsto' _ _ h)
        rcases eq_or_ne (w z.1) 0 with h' | h'
        · simp [r, h']
        · simp only [r, h', if_false]
          exact abs_smoothedMax_sub_max_le ((hw _).1.lt_of_ne h'.symm) _
      have := hsmall.add
        ((continuous_snd.max (continuous_const (y := (0 : ℝ)))).tendsto ((u, x) : ℝ × ℝ))
      simpa [ContinuousAt, r, h] using this
    · have hev : (fun z : ℝ × ℝ => r z.1 z.2) =ᶠ[𝓝 (u, x)] fun z => smoothedMax (w z.1) z.2 := by
        filter_upwards [hwc.continuousAt.eventually_ne h] with z hz
        simp only [r, if_neg hz]
      refine ContinuousAt.congr ?_ hev.symm
      exact hwc.continuousAt.mul (Braiding.contDiff_ramp.continuous.continuousAt.comp
        (continuousAt_snd.div hwc.continuousAt h))
  let K : ℝ → Fin k → ℝ → Space := fun u i => curve (m i) (p i) (uniformTime (m i)) (r u)
  have hK1 : K 1 = fun i => curve (m i) (p i) (uniformTime (m i)) (smoothedMax δ) := by
    funext i
    simp [K, r, w, hδ.1.ne']
  have hK0 : K 0 = fun i => curve (m i) (p i) (uniformTime (m i)) (max · 0) := by
    funext i
    simp [K, r, w]
  have hKc : ∀ i, Continuous fun z : ℝ × ℝ => K z.1 i z.2 := fun i => by
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨j, n, -, e⟩ := eventually_eq_corner (P := fun _ : ℝ => p i)
      (T := fun _ => uniformTime (m i)) (δ := fun _ => δ) (r := r) (fun _ => continuous_const)
      continuous_const (fun _ => hτ i) hr z (hgap i)
    refine ContinuousAt.congr ?_ (EventuallyEq.symm e)
    have hx : Continuous fun q : ℝ × ℝ => q.2 - n - uniformTime (m i) j := by fun_prop
    exact ((continuous_const.add (hx.smul continuous_const)).add
      ((hrc.comp (continuous_fst.prodMk hx)).smul continuous_const)).continuousAt
  have hmono : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ i s₀, ∃ (v : Space) (ρ : ℝ), 0 < ρ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, dist u u₀ < ρ →
        StrictMonoOn (fun t => ⟪v, K u i t⟫) (Metric.ball s₀ ρ) := by
    intro u₀ _ i s₀
    obtain ⟨j, n, x, hj, hs, hdom⟩ := (hτ i).exists_inDomain (hgap i) s₀
    obtain ⟨a, ha, ha'⟩ := (he i).exists_acute (hτ i) hj
    set τ := uniformTime (m i)
    refine ⟨a, min (τ j + x - (prevTime (m i) τ j + δ)) (τ (j + 1) - δ - (τ j + x)),
      lt_min (sub_pos.2 hdom.1) (sub_pos.2 hdom.2), fun u _ _ => ?_⟩
    have heq : ∀ t ∈ Metric.ball s₀ (min (τ j + x - (prevTime (m i) τ j + δ))
        (τ (j + 1) - δ - (τ j + x))),
        K u i t = corner (m i) (p i) τ (r u) j (t - n - τ j) := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt, lt_min_iff, neg_lt, lt_min_iff] at ht
      have h := (hτ i).curve_eq_corner (hr u) hj (x := t - n - τ j)
        ⟨by linarith [ht.1.1], by linarith [ht.2.2]⟩ n
      rwa [show (n : ℝ) + (τ j + (t - n - τ j)) = t by ring] at h
    have hsm : StrictMono fun y => ⟪a, corner (m i) (p i) τ (r u) j y⟫ := by
      rcases eq_or_ne (w u) 0 with h | h <;> simp only [r, h, if_true, if_false]
      · intro y z hyz
        simp only [corner, bend, inner_add_right, inner_sub_right, real_inner_smul_right]
        rcases le_total y 0 with hy | hy <;> rcases le_total z 0 with hz | hz <;>
          simp only [max_eq_left, max_eq_right, hy, hz] <;>
          nlinarith [mul_pos (sub_pos.2 hyz) (lt_min ha ha'),
            min_le_left ⟪a, velocity (m i) (p i) τ (j + (m i - 1))⟫ ⟪a, velocity (m i) (p i) τ j⟫,
            min_le_right ⟪a, velocity (m i) (p i) τ (j + (m i - 1))⟫ ⟪a, velocity (m i) (p i) τ j⟫]
      · exact strictMono_of_deriv_pos fun y => by
          obtain ⟨d, hd, hder⟩ :=
            IsTimed.exists_hasDerivAt_corner ((hw u).1.lt_of_ne h.symm) ha ha' y
          have hi : HasDerivAt (fun y => ⟪a, corner (m i) (p i) τ (smoothedMax (w u)) j y⟫)
              ⟪a, d⟫ y := (innerSL ℝ a).hasFDerivAt.comp_hasDerivAt y hder
          rwa [hi.deriv]
    intro y hy z hz hyz
    show ⟪a, K u i y⟫ < ⟪a, K u i z⟫
    rw [heq y hy, heq z hz]
    exact hsm (by linarith)
  filter_upwards [eventually_complexCarries_chord hKc hmono (fun u i => curve_periodic _)
    fun u _ i j s t e => hinj (r u) (by
      rcases eq_or_ne (w u) 0 with h | h <;> simp only [r, h, if_true, if_false]
      · exact .inl trivial
      · exact .inr ⟨w u, ⟨(hw u).1.lt_of_ne h.symm, (hw u).2⟩, rfl⟩) i j s t e] with N hN hN0
  rw [← hK0, ← hK1]
  exact (hN hN0).symm

end Rounding

/-- If small roundings of two families of disjoint embedded polygons are isotopic links, up to
directions, a piecewise affine homeomorphism of space that is the identity outside a bounded set
carries the one family onto the other, polygon by polygon. -/
theorem exists_homeomorph_of_isIsotopicUnoriented {k k' : ℕ} {m : Fin k → ℕ}
    {p : Fin k → ℕ → Space} {m' : Fin k' → ℕ} {p' : Fin k' → ℕ → Space}
    (he : ∀ i, IsEmbedded (m i) (p i))
    (hd : ∀ i j, i ≠ j → Disjoint (pointSet (m i) (p i)) (pointSet (m j) (p j)))
    (he' : ∀ i, IsEmbedded (m' i) (p' i))
    (hd' : ∀ i j, i ≠ j → Disjoint (pointSet (m' i) (p' i)) (pointSet (m' j) (p' j))) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ δ' ∈ Ioo 0 δ₀, ∀ (L L' : Link) (h : L.numComponents = k)
      (h' : L'.numComponents = k'),
      (∀ i, L.curve i = curve (m (Fin.cast h i)) (p (Fin.cast h i))
        (uniformTime (m (Fin.cast h i))) (smoothedMax δ)) →
      (∀ i, L'.curve i = curve (m' (Fin.cast h' i)) (p' (Fin.cast h' i))
        (uniformTime (m' (Fin.cast h' i))) (smoothedMax δ')) →
      L.IsIsotopicUnoriented L' →
      ∃ (G : Space ≃ₜ Space) (e : Fin k ≃ Fin k'), IsPiecewiseAffineOn G univ ∧
        IsPiecewiseAffineOn G.symm univ ∧ (∃ R : ℝ, ∀ x, R < ‖x‖ → G x = x) ∧
        ∀ i, G '' pointSet (m i) (p i) = pointSet (m' (e i)) (p' (e i)) := by
  obtain ⟨a, ha, hA⟩ := exists_complexCarries_rounding he hd
  obtain ⟨b, hb, hB⟩ := exists_complexCarries_rounding he' hd'
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro δ hδ δ' hδ' L L' h h' hL hL' hiso
  subst h h'
  simp only [Fin.cast_eq_self] at hL hL'
  obtain ⟨r, hr⟩ := hiso
  obtain ⟨e, hC⟩ := hr.eventually_complexCarries_chord
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((hA δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩).and
    (hB δ' ⟨hδ'.1, hδ'.2.trans_le (min_le_right _ _)⟩)).and hC)
  set M := (∏ i, m i) * ∏ i, m' i
  have hM : 0 < M :=
    Nat.mul_pos (Finset.prod_pos fun i _ => (he i).pos) (Finset.prod_pos fun i _ => (he' i).pos)
  set N := M * (N₀ + 1)
  have : NeZero N := ⟨(Nat.mul_pos hM N₀.succ_pos).ne'⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN₀ N ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hM))
  obtain ⟨G₁, p₁, q₁, ⟨R₁, hR₁⟩, a₁⟩ := (h1 this).exists_apply_chordPolygon
    (fun i => curve_periodic _) (fun i => curve_periodic _)
  obtain ⟨G₂, p₂, q₂, ⟨R₂, hR₂⟩, a₂⟩ := (h2 this).exists_apply_chordPolygon
    (fun i => curve_periodic _) (fun i => curve_periodic _)
  obtain ⟨G₃, p₃, q₃, ⟨R₃, hR₃⟩, a₃⟩ := (h3 this).exists_apply_chordPolygon
    (L.reverseComponents r).periodic (fun i => L'.periodic (e i))
  have hmN : ∀ i, m i ∣ N := fun i =>
    ((Finset.dvd_prod_of_mem m (Finset.mem_univ i)).mul_right _).mul_right _
  have hmN' : ∀ i, m' i ∣ N := fun i =>
    ((Finset.dvd_prod_of_mem m' (Finset.mem_univ i)).mul_left _).mul_right _
  refine ⟨(G₁.symm.trans G₃).trans G₂, e, p₂.comp (p₃.comp q₁ (mapsTo_univ _ _))
      (mapsTo_univ _ _), p₁.comp (q₃.comp q₂ (mapsTo_univ _ _)) (mapsTo_univ _ _),
    ⟨max R₁ (max R₂ R₃), fun x hx => ?_⟩, fun i => ?_⟩
  · simp only [max_lt_iff] at hx
    show G₂ (G₃ (G₁.symm x)) = x
    rw [G₁.symm_apply_eq.2 (hR₁ x hx.1).symm, hR₃ x hx.2.2, hR₂ x hx.2.1]
  -- the curves match up to the direction of each
  obtain ⟨σ, hσ, hrev⟩ : ∃ σ : ℝ → ℝ, Involutive σ ∧ ∀ s,
      chordPolygon N ((L.reverseComponents r).curve i) s = chordPolygon N (L.curve i) (σ s) := by
    cases h : r i
    · exact ⟨id, fun _ => rfl, fun s => by simp [Link.reverseComponents, h]⟩
    · exact ⟨Neg.neg, neg_neg, fun s => by
        simp [Link.reverseComponents, h, chordPolygon_comp_neg (NeZero.ne N)]⟩
  have hL₁ : chordPolygon N (L.curve i) = chordPolygon N (curve (m i) (p i) (uniformTime (m i))
      (smoothedMax δ)) := by rw [hL]
  have key : ∀ s, G₂ (G₃ (G₁.symm (curve (m i) (p i) (uniformTime (m i)) (max · 0) (σ s)))) =
      curve (m' (e i)) (p' (e i)) (uniformTime (m' (e i))) (max · 0) s := fun s => by
    rw [← chordPolygon_curve_max (NeZero.ne N) (isTimed_uniformTime (he i).pos (he i).closed)
      (hmN i), ← a₁ i (σ s), G₁.symm_apply_apply, ← hL₁, ← hrev, a₃ i s, hL', a₂ (e i) s,
      chordPolygon_curve_max (NeZero.ne N) (isTimed_uniformTime (he' _).pos (he' _).closed)
        (hmN' _)]
  rw [← range_curve_max_uniformTime (isTimed_uniformTime (he i).pos (he i).closed),
    ← range_curve_max_uniformTime (isTimed_uniformTime (he' _).pos (he' _).closed),
    ← range_comp]
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨σ t, ?_⟩)
    (range_subset_iff.2 fun t => ⟨σ t, key t⟩)
  exact (key (σ t)).symm.trans (by rw [hσ]; rfl)

end Polygon

end Canon
