/-
A dot on the cylinder over a web can be moved along its edge.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.FurtherTheorems.DottedFoams.DottedFoam
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Dots over an edge

A smooth family of diffeomorphisms of space that keep a web moves each point of an edge to every
other point of that edge.  So a dot on the cylinder over a web can be moved along its facet.

## Main results

* `WebFoams.isMovedAlong_of_mem_edge`: points of one edge are moved to each other.
* `WebFoams.isIsotopic_of_isEdgeDot`: two cylinders with one dot over the same edge are isotopic.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace WebFoams

open InstantonWeb FurtherTheorems.DottedFoams

/-- A smooth family of diffeomorphisms of space that keep the set `K` starts at the identity and
at time one carries `x` to `y`. -/
def IsMovedAlong (K : Set Space) (x y : Space) : Prop :=
  ∃ f g : ℝ × Space → Space, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
    (∀ s z, g (s, f (s, z)) = z ∧ f (s, g (s, z)) = z ∧ (f (s, z) ∈ K ↔ z ∈ K)) ∧
    (∀ z, f (0, z) = z) ∧ f (1, x) = y

variable {K : Set Space} {x y z : Space}

theorem IsMovedAlong.symm (h : IsMovedAlong K x y) : IsMovedAlong K y x := by
  obtain ⟨f, g, hf, hg, hs, h0, h1⟩ := h
  refine ⟨g, f, hg, hf, fun s z => ⟨(hs s z).2.1, (hs s z).1, ?_⟩, fun z => ?_, ?_⟩
  · rw [← (hs s (g (s, z))).2.2, (hs s z).2.1]
  · have := (hs 0 z).1
    rwa [h0] at this
  · rw [← h1]
    exact (hs 1 x).1

theorem IsMovedAlong.trans (h : IsMovedAlong K x y) (h' : IsMovedAlong K y z) :
    IsMovedAlong K x z := by
  obtain ⟨f, g, hf, hg, hs, h0, h1⟩ := h
  obtain ⟨f', g', hf', hg', hs', h0', h1'⟩ := h'
  refine ⟨fun p => f' (p.1, f p), fun p => g (p.1, g' p), hf'.comp (contDiff_fst.prodMk hf),
    hg.comp (contDiff_fst.prodMk hg'), fun s w => ⟨?_, ?_, ?_⟩, fun w => ?_, ?_⟩
  · change g (s, g' (s, f' (s, f (s, w)))) = w
    rw [(hs' s _).1, (hs s w).1]
  · change f' (s, f (s, g (s, g' (s, w)))) = w
    rw [(hs s _).2.1, (hs' s w).2.1]
  · exact (hs' s _).2.2.trans (hs s w).2.2
  · change f' (0, f (0, w)) = w
    rw [h0, h0']
  · change f' (1, f (1, x)) = z
    rw [h1, h1']

/-- A flow of space along the first axis, supported in a ball about the origin, which moves the
origin to all nearby points of the axis. -/
theorem exists_axisFlow {r : ℝ} (hr : 0 < r) : ∃ Θ : ℝ → Space → Space,
    ContDiff ℝ ∞ (fun p : ℝ × Space => Θ p.1 p.2) ∧ (∀ u, Θ 0 u = u) ∧
      (∀ s u, Θ (-s) (Θ s u) = u) ∧ (∀ s u, r ≤ ‖u‖ → Θ s u = u) ∧
      (∀ s u i, i ≠ 0 → Θ s u i = u i) ∧ ∀ᶠ a in 𝓝 (0 : ℝ), ∃ s, Θ s 0 0 = a := by
  let f : ContDiffBump (0 : Space) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let v : Space → Space := fun u => f u • EuclideanSpace.single 0 (1 : ℝ)
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow (v := v)
    (f.contDiff.smul contDiff_const) f.hasCompactSupport.smul_right
  have hcoord : ∀ u i t, HasDerivAt (fun s => Θ s u i) (v (Θ t u) i) t := fun u i t =>
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hd t u))
  refine ⟨Θ, hΘ, h0, fun s u => ?_, fun s u hu => hfix s u ?_, fun s u i hi => ?_, ?_⟩
  · rw [← hadd, neg_add_cancel, h0]
  · have : f u = 0 := f.zero_of_le_dist (by simpa using hu)
    simp [v, this]
  · have h : ∀ t, deriv (fun s => Θ s u i) t = 0 := fun t => by
      rw [(hcoord u i t).deriv]
      simp [v, hi]
    rw [is_const_of_deriv_eq_zero (fun t => (hcoord u i t).differentiableAt) h s 0, h0]
  · have hg : ContDiff ℝ ∞ fun s => Θ s 0 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff.comp
        (hΘ.comp (contDiff_id.prodMk contDiff_const))
    have h1 : HasStrictDerivAt (fun s => Θ s 0 0) 1 0 := by
      refine hg.contDiffAt.hasStrictDerivAt' ?_ (by simp)
      have := hcoord 0 0 0
      have e : f 0 = 1 := f.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)
      simpa [v, h0, e] using this
    have h2 := h1.map_nhds_eq one_ne_zero
    rw [h0] at h2
    have h3 : range (fun s => Θ s 0 0) ∈ map (fun s => Θ s 0 0) (𝓝 0) := range_mem_map
    rw [h2] at h3
    exact h3

/-- Near a point at which it is a smooth curve, a set is kept by diffeomorphisms that move this
point to its neighbours. -/
theorem eventually_isMovedAlong {p : Space} (h : HasLocalModel K p {x | x 1 = 0 ∧ x 2 = 0}) :
    ∀ᶠ y in 𝓝[K] p, IsMovedAlong K p y := by
  classical
  obtain ⟨φ, hp, h0, hs, ht, hm⟩ := h
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (h0 ▸ φ.map_source hp))
  obtain ⟨Θ, hΘ, hΘ0, hinv, hfix, haxis, hev⟩ := exists_axisFlow hr
  have hT : ∀ s, ∀ u ∈ φ.target, Θ s u ∈ φ.target := fun s u hu => by
    rcases le_or_gt r ‖Θ s u‖ with h | h
    · have := hfix (-s) _ h
      rw [hinv] at this
      rwa [← this]
    · exact hball (by simpa using h.le)
  let F : ℝ → Space → Space := fun s x => if x ∈ φ.source then φ.symm (Θ s (φ x)) else x
  have hF : ∀ s, ∀ x ∈ φ.source, F s x = φ.symm (Θ s (φ x)) := fun s x hx => if_pos hx
  have hF' : ∀ s, ∀ x ∉ φ.source, F s x = x := fun s x hx => if_neg hx
  have hFs : ∀ s, ∀ x ∈ φ.source, F s x ∈ φ.source ∧ φ (F s x) = Θ s (φ x) := fun s x hx => by
    have := hT s _ (φ.map_source hx)
    rw [hF s x hx]
    exact ⟨φ.map_target this, φ.right_inv this⟩
  have hFinv : ∀ s x, F (-s) (F s x) = x := fun s x => by
    by_cases hx : x ∈ φ.source
    · rw [hF (-s) _ (hFs s x hx).1, (hFs s x hx).2, hinv, φ.left_inv hx]
    · rw [hF' s x hx, hF' _ x hx]
  have hFK : ∀ s x, F s x ∈ K ↔ x ∈ K := fun s x => by
    by_cases hx : x ∈ φ.source
    · rw [hm _ (hFs s x hx).1, hm x hx, (hFs s x hx).2, mem_ofPred_eq, mem_ofPred_eq,
        haxis s _ 1 one_ne_zero, haxis s _ 2 (by decide)]
    · rw [hF' s x hx]
  have hC : IsCompact (φ.symm '' closedBall 0 r) :=
    (isCompact_closedBall 0 r).image_of_continuousOn (φ.continuousOn_symm.mono hball)
  have hsm : ContDiff ℝ ∞ fun q : ℝ × Space => F q.1 q.2 := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q.2 ∈ φ.source
    · have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × Space => φ.symm (Θ q.1 (φ q.2)))
          (univ ×ˢ φ.source) :=
        ht.comp (hΘ.comp_contDiffOn (contDiffOn_fst.prodMk
          (hs.comp contDiffOn_snd fun q hq => hq.2))) fun q hq => hT _ _ (φ.map_source hq.2)
      have h2 : (univ ×ˢ φ.source : Set (ℝ × Space)) ∈ 𝓝 q :=
        (isOpen_univ.prod φ.open_source).mem_nhds ⟨mem_univ _, hq⟩
      exact (h1.contDiffAt h2).congr_of_eventuallyEq
        (eventually_of_mem h2 fun q hq => hF _ _ hq.2)
    · have h2 : (univ ×ˢ (φ.symm '' closedBall 0 r)ᶜ : Set (ℝ × Space)) ∈ 𝓝 q := by
        refine (isOpen_univ.prod hC.isClosed.isOpen_compl).mem_nhds ⟨mem_univ _, ?_⟩
        rintro ⟨u, hu, e⟩
        exact hq (e ▸ φ.map_target (hball hu))
      refine contDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem h2 fun q hq => ?_)
      by_cases hx : q.2 ∈ φ.source
      · have : r ≤ ‖φ q.2‖ := by
          by_contra! h
          exact hq.2 ⟨φ q.2, by simpa using h.le, φ.left_inv hx⟩
        change F q.1 q.2 = q.2
        rw [hF _ _ hx, hfix _ _ this, φ.left_inv hx]
      · exact hF' _ _ hx
  have hcont : Tendsto (fun y => φ y 0) (𝓝[K] p) (𝓝 0) := by
    have h1 : ContinuousAt (fun y => φ y 0) p :=
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.continuousAt.comp
        (φ.continuousAt hp)
    have h2 : φ p 0 = 0 := by simp [h0]
    exact (h2 ▸ h1.tendsto).mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually hev, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hp)] with y hy hyK hys
  obtain ⟨s, hs⟩ := hy
  have e : Θ s 0 = φ y := by
    have hax := (hm y hys).1 hyK
    ext i
    fin_cases i
    · exact hs
    · exact (haxis s 0 1 one_ne_zero).trans hax.1.symm
    · exact (haxis s 0 2 (by decide)).trans hax.2.symm
  refine ⟨fun q => F (q.1 * s) q.2, fun q => F (-(q.1 * s)) q.2,
    hsm.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd),
    hsm.comp ((contDiff_fst.mul contDiff_const).neg.prodMk contDiff_snd),
    fun t x => ⟨hFinv _ x, ?_, hFK _ x⟩, fun x => ?_, ?_⟩
  · simpa using hFinv (-(t * s)) x
  · by_cases hx : x ∈ φ.source
    · simp [hF _ _ hx, hΘ0, φ.left_inv hx]
    · exact hF' _ _ hx
  · simp [hF _ _ hp, h0, e, φ.left_inv hys]

/-- **Points of one edge** of a web are moved to each other by diffeomorphisms that keep the
web. -/
theorem isMovedAlong_of_mem_edge {K : Web} (e : K.Edge) (hx : x ∈ e.points) (hy : y ∈ e.points) :
    IsMovedAlong K.carrier x y := by
  obtain ⟨S, p, hp, rfl⟩ := e
  have hsub : connectedComponentIn (K.carrier \ K.vertices) p ⊆ K.carrier \ K.vertices :=
    connectedComponentIn_subset _ _
  refine isPreconnected_connectedComponentIn.induction₂ (IsMovedAlong K.carrier)
    (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy
  exact nhdsWithin_mono _ (hsub.trans sdiff_subset)
    (eventually_isMovedAlong (K.smooth_edge x (hsub hx)))

/-- The change of time on `[0, 1]` that multiplies the odds `t / (1 - t)` by `exp c`. -/
def oddsTime (c t : ℝ) : ℝ :=
  Real.exp c * t / (1 - t + Real.exp c * t)

theorem oddsTime_denom_pos (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t + Real.exp c * t := by
  have := Real.exp_pos c
  rcases eq_or_lt_of_le ht.1 with h | h
  · simp [← h]
  · nlinarith [ht.2, mul_pos this h]

theorem oddsTime_mem (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : oddsTime c t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (mul_nonneg (Real.exp_pos c).le ht.1) (oddsTime_denom_pos c ht).le,
    (div_le_one (oddsTime_denom_pos c ht)).2 (by linarith [ht.2])⟩

theorem oddsTime_neg (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    oddsTime (-c) (oddsTime c t) = t := by
  have h1 := oddsTime_denom_pos c ht
  have h2 := Real.exp_pos c
  rw [oddsTime, oddsTime, Real.exp_neg]
  field_simp
  ring_nf

theorem exists_oddsTime_eq {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) :
    ∃ c, oddsTime c t = t' := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 - t' := by linarith [ht'.2]
  have h3 := ht.1
  have h4 := ht'.1
  refine ⟨Real.log (t' * (1 - t) / (t * (1 - t'))), ?_⟩
  rw [oddsTime, Real.exp_log (by positivity)]
  field_simp
  ring

/-- **A dot may be moved along an edge.**  Two cylinders over a web, each with one dot over the
same edge, are isotopic. -/
theorem isIsotopic_of_isEdgeDot {K : Web} {e : K.Edge} {F F' : DottedFoam K K}
    (hF : F.IsEdgeDot e) (hF' : F'.IsEdgeDot e) : F.IsIsotopic F' := by
  obtain ⟨hc, q, hq, hd⟩ := hF
  obtain ⟨hc', q', hq', hd'⟩ := hF'
  have ht : q.1 ∈ Ioo (0 : ℝ) 1 := by
    have := F.isFacetPoint q (hd ▸ rfl)
    exact ⟨this.1, this.2.1⟩
  have ht' : q'.1 ∈ Ioo (0 : ℝ) 1 := by
    have := F'.isFacetPoint q' (hd' ▸ rfl)
    exact ⟨this.1, this.2.1⟩
  obtain ⟨c, hct⟩ := exists_oddsTime_eq ht ht'
  obtain ⟨f, g, hf, hg, hs, h0, h1⟩ := isMovedAlong_of_mem_edge e hq hq'
  let b : ℝ → ℝ := fun t => t * (1 - t) / (q.1 * (1 - q.1))
  have hb : ContDiff ℝ ∞ b := (contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const _
  have hodds : ∀ a : ℝ, ContDiffOn ℝ ∞ (fun p : ℝ × SpaceTime => oddsTime (p.1 * a) p.2.1)
      (univ ×ˢ Foam.slab) := fun a => by
    have h2 : ContDiff ℝ ∞ fun p : ℝ × SpaceTime => p.2.1 := contDiff_fst.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × SpaceTime => Real.exp (p.1 * a) * p.2.1 :=
      (Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const)).mul h2
    exact h3.contDiffOn.div ((contDiff_const.sub h2).add h3).contDiffOn fun p hp =>
      (oddsTime_denom_pos _ hp.2.1).ne'
  let h : ℝ × SpaceTime → SpaceTime := fun p =>
    (oddsTime (p.1 * c) p.2.1, f (p.1 * b p.2.1, p.2.2))
  let k : ℝ × SpaceTime → SpaceTime := fun p =>
    (oddsTime (p.1 * -c) p.2.1, g (p.1 * b (oddsTime (p.1 * -c) p.2.1), p.2.2))
  have hmem : ∀ s, MapsTo (fun q => h (s, q)) Foam.slab Foam.slab ∧
      MapsTo (fun q => k (s, q)) Foam.slab Foam.slab ∧
      ∀ q ∈ Foam.slab, k (s, h (s, q)) = q ∧ h (s, k (s, q)) = q ∧
        (q.1 = 0 ∨ q.1 = 1 → h (s, q) = q) := by
    refine fun s => ⟨fun q hq => ⟨oddsTime_mem _ hq.1, mem_univ _⟩,
      fun q hq => ⟨oddsTime_mem _ hq.1, mem_univ _⟩, fun q hq => ⟨?_, ?_, ?_⟩⟩
    · have e : oddsTime (s * -c) (oddsTime (s * c) q.1) = q.1 := by
        rw [mul_neg, oddsTime_neg _ hq.1]
      refine Prod.ext e ?_
      change g (s * b (oddsTime (s * -c) (oddsTime (s * c) q.1)), f (s * b q.1, q.2)) = q.2
      rw [e, (hs _ _).1]
    · have e : oddsTime (s * c) (oddsTime (s * -c) q.1) = q.1 := by
        simpa using oddsTime_neg (s * -c) hq.1
      exact Prod.ext e (hs _ _).2.1
    · rintro (e | e)
      · refine Prod.ext ?_ ?_
        · simp [h, oddsTime, e]
        · simp [h, b, e, h0]
      · refine Prod.ext ?_ ?_
        · simp [h, oddsTime, e]
        · simp [h, b, e, h0]
  refine ⟨h, k, (hodds c).prodMk (hf.comp_contDiffOn ?_), (hodds (-c)).prodMk
    (hg.comp_contDiffOn ?_), hmem, fun q _ => ?_, ?_, ?_⟩
  · exact (contDiff_fst.mul (hb.comp (contDiff_fst.comp contDiff_snd))).contDiffOn.prodMk
      (contDiff_snd.comp contDiff_snd).contDiffOn
  · exact (contDiff_fst.contDiffOn.mul (hb.comp_contDiffOn (hodds (-c)))).prodMk
      (contDiff_snd.comp contDiff_snd).contDiffOn
  · exact Prod.ext (by simp [h, oddsTime]) (by simp [h, h0])
  · rw [hc, hc']
    refine Subset.antisymm ?_ fun q hq => ⟨k (1, q), ⟨((hmem 1).2.1 ⟨hq.1, mem_univ _⟩).1, ?_⟩,
      ((hmem 1).2.2 q ⟨hq.1, mem_univ _⟩).2.1⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨oddsTime_mem _ hq.1, (hs _ _).2.2.2 hq.2⟩
    · change g (_, q.2) ∈ K.carrier
      rw [← (hs _ _).2.2, (hs _ _).2.1]
      exact hq.2
  · rw [hd, hd', image_singleton]
    have e : b q.1 = 1 := div_self (mul_pos ht.1 (by linarith [ht.2])).ne'
    refine congrArg _ (Prod.ext ?_ ?_)
    · simpa [h] using hct
    · simpa [h, e] using h1

end WebFoams
