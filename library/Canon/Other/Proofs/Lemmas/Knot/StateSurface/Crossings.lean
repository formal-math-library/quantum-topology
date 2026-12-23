import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Corner
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.ArcFunction

/-!
# A knot in standard position over the crossings of its diagram

Every knot with a diagram is isotopic to one with the same shadow that runs at height `1` along
an upper branch and at height `-1` along a lower branch in a square chart at each crossing, and
between these heights elsewhere. In the chart at a crossing the positive first axis leads to
slot `1` and the positive second axis to slot `0`, so that the chart always reverses the
orientation of the plane and the `A`-smoothing cuts off the quadrants where the coordinates have
equal signs.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

namespace LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link}

/-- The chart at a crossing in units of `ε`: the upper branch runs along the first axis towards
slot `1`, the lower one along the second axis towards slot `0`. -/
def scaledChart (V : D.Visits L) (ε : ℝ) (c : Fin D.numCrossings) (u : ℝ × ℝ) : ℝ × ℝ :=
  L.crossingChart (V.strand (c, true)) (V.strand (c, false))
    ((D.sign c : ℝ) * (ε * u.1), -(ε * u.2))

/-- The two visits of a crossing are at different places of the link. -/
lemma not_sameParam_strand (V : D.Visits L) (c : Fin D.numCrossings) :
    ¬ SameParam (V.strand (c, true)) (V.strand (c, false)) := fun ⟨h, k, hk⟩ => by
  simpa using (V.eq_of_time_eq (x := (c, true)) (y := (c, false)) (k := k) (k' := 0) h
    (by simpa using hk.symm)).1

/-- Distinct crossings lie over distinct points of the plane. -/
lemma eq_of_shadow_strand_eq (V : D.Visits L) {c d : Fin D.numCrossings}
    (h : L.shadow (V.comp (c, false)) (V.time (c, false)) =
      L.shadow (V.comp (d, false)) (V.time (d, false))) : c = d := by
  rcases V.generic.double (V.strand (c, false)) (V.strand (c, true)) (V.strand (d, false))
    (V.time_mem _) (V.time_mem _) (V.time_mem _) (V.meets c).symm h with e | e | e
  · simpa using V.injective e
  · exact (Prod.ext_iff.1 (V.injective e)).1
  · simpa using (Prod.ext_iff.1 (V.injective e)).2

/-- Two parameters over the point of a crossing are its two visits. -/
lemma shadow_eq_crossing (V : D.Visits L) {c : Fin D.numCrossings}
    {p : Fin L.numComponents × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (h : L.shadow p.1 p.2 = L.shadow (V.comp (c, false)) (V.time (c, false))) :
    p = V.strand (c, false) ∨ p = V.strand (c, true) := by
  rcases V.generic.double (V.strand (c, false)) (V.strand (c, true)) p
    (V.time_mem _) (V.time_mem _) hp (V.meets c).symm h.symm with e | e | e
  · simpa using V.injective e
  · exact Or.inl e.symm
  · exact Or.inr e.symm

end LinkDiagram.Visits

namespace StateSurface

/-- A diagram drawn on a link in standard position over its crossings: square charts of the
plane at the crossings, disjoint and meeting the shadow in the axes only, over which the upper
branch has height `1` and the lower one height `-1`; all heights are between these. -/
structure Crossings (D : LinkDiagram) (L : Link) extends D.Visits L where
  /-- The unit of the charts in parameters of the link. -/
  radius : ℝ
  radius_pos : 0 < radius
  height_visit : ∀ c b a, |a| ≤ 3 * radius →
    L.curve (strand (c, b)).1 ((strand (c, b)).2 + a) 2 = if b then 1 else -1
  abs_height_le : ∀ i t, |L.curve i t 2| ≤ 1
  injOn_chart : ∀ c, InjOn (toVisits.scaledChart radius c) (Icc (-3) 3 ×ˢ Icc (-3) 3)
  cross_ne : ∀ c, ∀ u ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3,
    Link.planeCross
      (deriv (L.shadow (strand (c, true)).1) ((strand (c,
          true)).2 + (D.sign c : ℝ) * (radius * u.1)))
      (deriv (L.shadow (strand (c, false)).1) ((strand (c, false)).2 + -(radius * u.2))) ≠ 0
  meets_chart : ∀ c, ∀ u ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, ∀ r : Fin L.numComponents × ℝ,
    L.shadow r.1 r.2 = toVisits.scaledChart radius c u →
      u.2 = 0 ∧ SameParam r ((strand (c, true)).1,
          (strand (c, true)).2 + (D.sign c : ℝ) * (radius * u.1)) ∨
        u.1 = 0 ∧ SameParam r ((strand (c, false)).1, (strand (c, false)).2 + -(radius * u.2))
  disjoint_chart : ∀ c d, c ≠ d →
    Disjoint (toVisits.scaledChart radius c '' (Icc (-3) 3 ×ˢ Icc (-3) 3))
      (toVisits.scaledChart radius d '' (Icc (-3) 3 ×ˢ Icc (-3) 3))

variable {D : LinkDiagram} {L : Link}

/-- Small units give disjoint charts that meet the shadow in the axes only. -/
theorem eventually_charts (V : D.Visits L) (c : Fin D.numCrossings) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      InjOn (V.scaledChart ε c) (Icc (-3) 3 ×ˢ Icc (-3) 3) ∧
      (∀ u ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, Link.planeCross
        (deriv (L.shadow (V.comp (c, true))) (V.time (c, true) + (D.sign c : ℝ) * (ε * u.1)))
        (deriv (L.shadow (V.comp (c, false))) (V.time (c, false) + -(ε * u.2))) ≠ 0) ∧
      ∀ u ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, ∀ r : Fin L.numComponents × ℝ,
        L.shadow r.1 r.2 = V.scaledChart ε c u →
          u.2 = 0 ∧ SameParam r (V.comp (c, true), V.time (c, true) + (D.sign c : ℝ) * (ε * u.1)) ∨
            u.1 = 0 ∧ SameParam r (V.comp (c, false), V.time (c, false) + -(ε * u.2)) := by
  have h3 : Tendsto (fun ε : ℝ => 3 * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) =>
      show (0 : ℝ) < 3 * ε by positivity⟩
    simpa using ((continuous_const_mul (3 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h3.eventually (V.generic.eventually_crossingChart (V.not_sameParam_strand c)
    (V.meets c)), eventually_mem_nhdsWithin] with ε hev (hε : 0 < ε)
  obtain ⟨hinj, hcr, hm⟩ := hev
  have hsign : (D.sign c : ℝ) = 1 ∨ (D.sign c : ℝ) = -1 := by
    cases h : D.isPositive c <;> simp [LinkDiagram.sign, h]
  have hmem : ∀ u ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3,
      (((D.sign c : ℝ) * (ε * u.1), -(ε * u.2)) : ℝ × ℝ) ∈
        Icc (-(3 * ε)) (3 * ε) ×ˢ Icc (-(3 * ε)) (3 * ε) := by
    rintro u ⟨⟨h1, h2⟩, h3, h4⟩
    rcases hsign with h | h <;> rw [h] <;> exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith,
        by nlinarith⟩
  refine ⟨fun u hu v hv h => ?_, fun u hu => hcr _ (hmem u hu), fun u hu r hr => ?_⟩
  · have := hinj (hmem u hu) (hmem v hv) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    simp only at h1 h2
    rcases hsign with h | h <;> rw [h] at h1 <;>
      exact Prod.ext (by nlinarith) (by nlinarith)
  · rcases hm _ (hmem u hu) r hr with ⟨h, hs⟩ | ⟨h, hs⟩
    · exact Or.inl ⟨by simpa [hε.ne'] using h, hs⟩
    · refine Or.inr ⟨?_, hs⟩
      rcases hsign with h' | h' <;> simpa [h', hε.ne'] using h

/-- Small units give charts of different crossings with disjoint images. -/
theorem eventually_disjoint (V : D.Visits L) {c d : Fin D.numCrossings} (h : c ≠ d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Disjoint (V.scaledChart ε c '' (Icc (-3) 3 ×ˢ Icc (-3) 3))
        (V.scaledChart ε d '' (Icc (-3) 3 ×ˢ Icc (-3) 3)) := by
  set K : Set ((ℝ × ℝ) × ℝ × ℝ) := (Icc (-3) 3 ×ˢ Icc (-3) 3) ×ˢ (Icc (-3) 3 ×ˢ Icc (-3) 3)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)
  have hcont : Continuous fun p : ℝ × ((ℝ × ℝ) × ℝ × ℝ) =>
      V.scaledChart p.1 c p.2.1 - V.scaledChart p.1 d p.2.2 := by
    have hs : ∀ i, Continuous (L.shadow i) := fun i => (L.contDiff_shadow i).continuous
    simp only [LinkDiagram.Visits.scaledChart, Link.crossingChart]
    fun_prop
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ K, V.scaledChart ε c p.1 - V.scaledChart ε d p.2 ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun p _ => ?_
    refine hcont.continuousAt.eventually_ne (sub_ne_zero.2 fun e => h ?_)
    refine V.eq_of_shadow_strand_eq ?_
    simpa [LinkDiagram.Visits.scaledChart, Link.crossingChart, V.meets] using e
  filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε
  rw [disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
  exact hε (u, v) ⟨hu, hv⟩ (sub_eq_zero.2 e.symm)

/-- A periodic bump that is `1` near `0` and vanishes away from a larger neighbourhood of the
integers. -/
def plateau (a b t : ℝ) : ℝ := Real.smoothTransition ((Real.cos (2 * Real.pi * t) - a) / (b - a))

/-- A knot with a diagram is isotopic to one in standard position over the crossings. -/
theorem exists_crossings (K : Knot) (hD : D.Represents K.1) :
    ∃ K' : Knot, K.1.IsIsotopic K'.1 ∧ Nonempty (Crossings D K'.1) := by
  obtain ⟨L, hiso, hproj⟩ := hD
  obtain ⟨V⟩ := hproj.nonempty_visits
  have hk : L.IsKnot := by
    obtain ⟨e, -⟩ := hiso
    show L.numComponents = 1
    rw [← Fin.equiv_iff_eq.1 ⟨e⟩]; exact K.2
  -- the unit of the charts
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ c, InjOn (V.scaledChart ε c) (Icc (-3) 3 ×ˢ Icc (-3) 3) ∧
      (∀ u ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, Link.planeCross
        (deriv (L.shadow (V.comp (c, true))) (V.time (c, true) + (D.sign c : ℝ) * (ε * u.1)))
        (deriv (L.shadow (V.comp (c, false))) (V.time (c, false) + -(ε * u.2))) ≠ 0) ∧
      ∀ u ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, ∀ r : Fin L.numComponents × ℝ,
        L.shadow r.1 r.2 = V.scaledChart ε c u →
          u.2 = 0 ∧ SameParam r (V.comp (c, true), V.time (c, true) + (D.sign c : ℝ) * (ε * u.1)) ∨
            u.1 = 0 ∧ SameParam r (V.comp (c, false), V.time (c, false) + -(ε * u.2))) ∧
      ∀ c d, c ≠ d → Disjoint (V.scaledChart ε c '' (Icc (-3) 3 ×ˢ Icc (-3) 3))
        (V.scaledChart ε d '' (Icc (-3) 3 ×ˢ Icc (-3) 3)) := by
    refine (eventually_all.2 fun c => eventually_charts V c).and
      (eventually_all.2 fun c => eventually_all.2 fun d => ?_)
    rcases eq_or_ne c d with h | h
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (eventually_disjoint V h).mono fun _ hd _ => hd
  -- the two levels of the plateaus, from the distances between visits
  have hsep : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 / 4 ∧
      ∀ x y, x ≠ y → Real.cos (2 * Real.pi * (V.time x - V.time y)) < Real.cos
          (2 * Real.pi * r) := by
    have hcos : Tendsto (fun r : ℝ => Real.cos (2 * Real.pi * r)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((show Continuous fun r : ℝ => Real.cos (2 * Real.pi * r) by fun_prop).tendsto 0
        ).mono_left nhdsWithin_le_nhds
    refine ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono
      nhdsWithin_le_nhds).and (eventually_all.2 fun x => eventually_all.2 fun y => ?_)
    rcases eq_or_ne x y with h | h
    · exact Eventually.of_forall fun _ h' => absurd h h'
    refine (hcos.eventually (eventually_gt_nhds ((Real.cos_le_one _).lt_of_ne fun e => ?_))).mono
      fun r hr _ => hr
    obtain ⟨k, hk'⟩ := (Real.cos_eq_one_iff _).1 e
    have : Subsingleton (Fin L.numComponents) := by rw [hk]; infer_instance
    refine h (V.eq_of_time_eq (x := x) (y := y) (k := 0) (k' := k) (Subsingleton.elim _ _) ?_).1
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    have : (k : ℝ) = V.time x - V.time y := mul_left_cancel₀ hp (by linarith)
    push_cast; linarith
  obtain ⟨r, ⟨hr4, hr⟩, (hr0 : 0 < r)⟩ := (hsep.and eventually_mem_nhdsWithin).exists
  obtain ⟨ε, ⟨⟨hchart, hdisj⟩, hεr⟩, hε0⟩ := ((hev.and
    ((eventually_lt_nhds (show (0 : ℝ) < r / 12 by positivity)).filter_mono
      nhdsWithin_le_nhds)).and eventually_mem_nhdsWithin).exists
  simp only [mem_Ioi] at hε0
  have hπ := Real.pi_pos
  set b := Real.cos (2 * Real.pi * (3 * ε))
  set a := Real.cos (2 * Real.pi * (r / 2))
  have hab : a < b := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    (by nlinarith)
  have hone : ∀ t, |t| ≤ 3 * ε → plateau a b t = 1 := fun t ht => by
    refine Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 ?_)
    have : b ≤ Real.cos (2 * Real.pi * t) := by
      rw [← Real.cos_abs (2 * Real.pi * t), abs_mul,
          abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    linarith
  have hzero : ∀ x y, x ≠ y → ∀ t, plateau a b (t - V.time x) ≠ 0 →
      plateau a b (t - V.time y) = 0 := by
    intro x y hxy t hne
    by_contra hne'
    have hbig : ∀ z, plateau a b (t - V.time z) ≠ 0 → a < Real.cos (2 * Real.pi * (t - V.time z)) :=
      fun z hz => by
        by_contra hle
        exact hz (Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hle]) (by linarith)))
    have hx := hbig x hne
    have hy := hbig y hne'
    set A := 2 * Real.pi * (t - V.time x)
    set B := 2 * Real.pi * (t - V.time y)
    have hA : Real.cos (2 * Real.pi * (V.time x - V.time y)) = Real.cos (B - A) := by
      congr 1; ring
    have h1 := hr x y hxy
    rw [hA, Real.cos_sub] at h1
    -- two angles close to the integers differ by little
    have hsA : Real.sin A ^ 2 < 1 - a ^ 2 := by
      have h0 : 0 < a := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
      nlinarith [Real.sin_sq_add_cos_sq A]
    have hsB : Real.sin B ^ 2 < 1 - a ^ 2 := by
      have h0 : 0 < a := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
      nlinarith [Real.sin_sq_add_cos_sq B]
    have h0 : 0 < a := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have h2 : Real.cos (2 * Real.pi * r) = 2 * a ^ 2 - 1 := by
      rw [show 2 * Real.pi * r = 2 * (2 * Real.pi * (r / 2)) by ring, Real.cos_two_mul]
    nlinarith [sq_nonneg (Real.sin A + Real.sin B), mul_lt_mul'' hy hx h0.le h0.le]
  let σ : Fin D.numCrossings × Bool → ℝ := fun x => if x.2 then 1 else -1
  let f : Fin L.numComponents → ℝ → ℝ := fun _ t => ∑ x, σ x * plateau a b (t - V.time x)
  have hplateau : ContDiff ℝ ∞ (plateau a b) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i => ContDiff.sum fun x _ =>
    contDiff_const.mul (hplateau.comp (contDiff_id.sub contDiff_const))
  have hfp : ∀ i, Function.Periodic (f i) 1 := fun i t => by
    simp only [f, plateau, show ∀ x, 2 * Real.pi * (t + 1 - V.time x) =
      2 * Real.pi * (t - V.time x) + 2 * Real.pi by intro x; ring, Real.cos_add_two_pi]
  have hsub : Subsingleton (Fin L.numComponents) := by rw [hk]; infer_instance
  have hval : ∀ x i d, |d| ≤ 3 * ε → f i (V.time x + d) = σ x := fun x i d hd => by
    have h1 : plateau a b (V.time x + d - V.time x) = 1 := hone _ (by simpa using hd)
    simp only [f]
    rw [Finset.sum_eq_single x (fun y _ hy => by
      rw [hzero x y (Ne.symm hy) _ (by rw [h1]; norm_num), mul_zero]) (by simp), h1, mul_one]
  have habs : ∀ i t, |f i t| ≤ 1 := fun i t => by
    simp only [f]
    by_cases h : ∃ x, plateau a b (t - V.time x) ≠ 0
    · obtain ⟨x, hx⟩ := h
      rw [Finset.sum_eq_single x (fun y _ hy => by rw [hzero x y (Ne.symm hy) _ hx, mul_zero])
        (by simp), abs_mul]
      have : |σ x| = 1 := by simp only [σ]; split_ifs <;> simp
      rw [this, one_mul, plateau, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · simp only [not_exists, not_not] at h
      simp [h]
  -- the heights on the way keep the upper branches upper
  let g : ℝ → Fin L.numComponents → ℝ → ℝ := fun s i t =>
    (1 - s) * L.curve i t 2 + s * f i t
  have hgsep : ∀ s ∈ Icc (0 : ℝ) 1, L.SeparatesDoublePoints (g s) := by
    intro s hs p q hp hq hsh hg'
    by_contra hne
    have hdp : L.IsDoublePoint p := ⟨q, hq, fun ⟨h1, k, hk'⟩ => hne (Prod.ext h1.symm (by
      have h1' : ((k : ℤ) : ℝ) < 1 := by linarith [hp.2, hq.1]
      have h2' : (-1 : ℝ) < ((k : ℤ) : ℝ) := by linarith [hp.1, hq.2]
      have : k = 0 := by
        have : (k : ℤ) < 1 := by exact_mod_cast h1'
        have : (-1 : ℤ) < k := by exact_mod_cast h2'
        omega
      subst this; simpa using hk')), hsh.symm⟩
    obtain ⟨⟨c, b₀⟩, rfl⟩ := (V.mem_range p).2 ⟨hp, hdp⟩
    have hlow : L.shadow q.1 q.2 = L.shadow (V.comp (c, false)) (V.time (c, false)) := by
      rw [← hsh]; cases b₀ <;> [rfl; exact V.meets c]
    have hq' := V.shadow_eq_crossing hq hlow
    have hv : ∀ b', g s (V.comp (c, b')) (V.time (c, b')) =
        (1 - s) * L.curve (V.comp (c, b')) (V.time (c, b')) 2 + s * σ (c, b') := fun b' => by
      simp only [g]
      rw [← hval (c, b') (V.comp (c, b')) 0 (by simp; linarith)]
      simp
    have hlt : g s (V.comp (c, false)) (V.time (c, false)) <
        g s (V.comp (c, true)) (V.time (c, true)) := by
      rw [hv, hv]
      simp only [σ, Bool.false_eq_true, if_false, if_true]
      nlinarith [V.higher c, hs.1, hs.2,
          mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 (V.higher c).le)]
    rcases hq' with rfl | rfl <;> cases b₀
    exacts [hne rfl, hlt.ne' hg', hlt.ne hg', hne rfl]
  have hgd : ∀ s i, ContDiff ℝ ∞ (g s i) := fun s i =>
    (contDiff_const.mul (contDiff_euclidean.1 (L.smooth i) 2)).add (contDiff_const.mul (hf i))
  have hgp : ∀ s i, Function.Periodic (g s i) 1 := fun s i t => by
    simp [g, hfp i t, L.periodic i t]
  let M : (s : ℝ) → s ∈ Icc (0 : ℝ) 1 → Knot := fun s hs =>
    ⟨L.withHeight V.generic (g s) (hgd s) (hgp s) (hgsep s hs), hk⟩
  let i₀ : Fin L.numComponents := ⟨0, by rw [hk]; norm_num⟩
  have hcurve : ∀ s hs, (M s hs).curve =
      fun t => (!₂[L.curve i₀ t 0, L.curve i₀ t 1, g s i₀ t] : EuclideanSpace ℝ (Fin 3)) :=
    fun s hs => funext fun t => rfl
  have htype : Knot.type ⟨L, hk⟩ = (M 1 ⟨zero_le_one, le_rfl⟩).type := by
    refine Knot.type_eq_of_family
      (H := fun s t => (!₂[L.curve i₀ t 0, L.curve i₀ t 1, g s i₀ t] : EuclideanSpace ℝ (Fin 3)))
      ?_ (a := 0) (b := 1) (fun s hs => ?_) ?_ (hcurve 1 ⟨zero_le_one, le_rfl⟩)
    · refine contDiff_euclidean.2 fun j => ?_
      fin_cases j <;> simp [g, Function.uncurry]
      · exact (contDiff_euclidean.1 (L.smooth i₀) 0).comp contDiff_snd
      · exact (contDiff_euclidean.1 (L.smooth i₀) 1).comp contDiff_snd
      · exact ((contDiff_const.sub contDiff_fst).mul
          ((contDiff_euclidean.1 (L.smooth i₀) 2).comp contDiff_snd)).add
            (contDiff_fst.mul ((hf i₀).comp contDiff_snd))
    · rw [uIcc_of_le zero_le_one] at hs
      exact ⟨M s hs, hcurve s hs⟩
    · funext t
      refine PiLp.ext fun j => ?_
      fin_cases j <;> simp [g, Knot.curve, i₀]
  refine ⟨M 1 ⟨zero_le_one, le_rfl⟩, hiso.trans (Knot.type_eq_iff.1 htype), ?_⟩
  set L' := L.withHeight V.generic (g 1) (hgd 1) (hgp 1) (hgsep 1 ⟨zero_le_one, le_rfl⟩)
  have hsh : L'.shadow = L.shadow := Link.shadow_withHeight
  have hdp : ∀ p : Fin L.numComponents × ℝ, L'.IsDoublePoint p ↔ L.IsDoublePoint p :=
    Link.isDoublePoint_withHeight (L := L) (hg := V.generic) (hf := hgd 1) (hp := hgp 1)
      (hsep := hgsep 1 ⟨zero_le_one, le_rfl⟩)
  have htwo : ∀ (i : Fin L.numComponents) t, L'.curve i t 2 = f i t := fun i t =>
    (Link.withHeight_apply_two (L := L) (hg := V.generic) (hf := hgd 1) (hp := hgp 1)
      (hsep := hgsep 1 ⟨zero_le_one, le_rfl⟩) i t).trans (by simp [g])
  let V' : D.Visits L' :=
    { generic := Link.isGeneric_withHeight
      strand := V.strand
      injective := V.injective
      mem_range := fun p => (V.mem_range p).trans
        (and_congr_right fun _ => (hdp p).symm)
      meets := fun c => by rw [hsh]; exact V.meets c
      higher := fun c => by
        rw [htwo, htwo]
        have h0 := fun b' => hval (c, b') (V.comp (c, b')) 0 (by simp; linarith)
        simp only [add_zero, σ] at h0
        rw [h0, h0]; norm_num
      positive := fun c => by rw [hsh]; exact V.positive c
      next := fun c b' => by
        obtain ⟨c', b'', h1, h2, δ, h3, h4, h5, h6⟩ := V.next c b'
        exact ⟨c', b'', h1, h2, δ, h3, h4, h5, fun u hu =>
          mt (hdp _).1 (h6 u hu)⟩
      free := V.free }
  have hchart' : ∀ c, V'.scaledChart ε c = V.scaledChart ε c := fun c => by
    funext u
    simp only [LinkDiagram.Visits.scaledChart, Link.crossingChart, hsh, V']
  show Nonempty (Crossings D L')
  exact ⟨{ toVisits := V'
           radius := ε
           radius_pos := hε0
           height_visit := fun c b' d hd => by
             exact (htwo _ _).trans (hval (c, b') (V.comp (c, b')) d hd)
           abs_height_le := fun i t => (congrArg abs (htwo i t)).trans_le (habs i t)
           injOn_chart := fun c => by rw [hchart']; exact (hchart c).1
           cross_ne := fun c => by simp only [hsh]; exact (hchart c).2.1
           meets_chart := fun c u hu r h => by
             rw [hchart', hsh] at h
             exact (hchart c).2.2 u hu r h
           disjoint_chart := fun c d h => by rw [hchart', hchart']; exact hdisj c d h }⟩

end StateSurface

end Canon
