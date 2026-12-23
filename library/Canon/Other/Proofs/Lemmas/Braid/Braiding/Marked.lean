import Canon.Other.Proofs.Lemmas.Braid.Braiding.MarkCrossings
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Framing
import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.ShearCrossing
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Matched

/-!
# Braiding a link with marked crossings, whatever their switchings

A centred link in general position is given with some crossings at which both strands turn
anticlockwise about the origin. The lower strand may be raised above the upper one at any of
them. Braiding and a small shear do not touch these crossings, so all the links so obtained are
braided over one shadow, on which each marked crossing stays a crossing at nearly the same
parameters; wherever the angular momentum is large the shadow hardly moves.

## Main results

* `Canon.Braiding.exists_markedBraiding`
-/

noncomputable section

open scoped Topology ContDiff
open Set Filter Function

namespace Canon.Braiding

open GeneralPosition CircleParam

variable {L : Link}

/-- Where the angular momentum is above the bound of the windows the braiding moves nothing. -/
theorem moved_eq_of_lt_turn {ι : Type} [Fintype ι] {C : Cutting L ι} {e ℓ K τ : ℝ}
    (hadm : C.Admissible e ℓ)
    (hwin : ∀ k, ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w), L.turn (C.comp k) t < τ)
    {i : Fin L.numComponents} {t : ℝ} (h : τ < L.turn i t) :
    C.movedShadow e ℓ 1 i t = L.shadow i t ∧ C.movedHeight e ℓ K 1 i t = L.curve i t 2 := by
  have h0 : ∀ k, C.comp k = i → C.profile e ℓ k t = 0 := fun k hk =>
    Cutting.profile_eq_zero_of_not_mem hadm fun j hj => by
      have := hwin k _ hj
      rw [hk, sub_eq_add_neg, ← Int.cast_neg, L.turn_add_int] at this
      linarith
  have h1 : C.shadowPush e ℓ i t = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [h0 k (Finset.mem_filter.1 hk).2, zero_smul]
  have h2 : C.lift e ℓ K i t = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [h0 k (Finset.mem_filter.1 hk).2, zero_mul]
  simp [Cutting.movedShadow, Cutting.movedHeight, h1, h2]

/-- **Braiding with marked crossings.** A centred link `L` in general position has crossings,
marked by the parameters `a p` of the upper and `b p` of the lower visit, at which both strands
turn anticlockwise. There are a braided link `M` in general position and a projection of it with
one crossing `c p` for each mark, of the same sign and visited at nearly the same parameters. The
shadows of `L` and `M` are close where the angular momentum of `L` is at least `τ₀`. For every
set `U` of marks the link `L` with the lower strands in `U` raised is isotopic, component by
component, to `M` with other heights, for which exactly the crossings of `U` are switched. -/
theorem exists_markedBraiding {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Link)
    (hL : L.IsGeneric) (hc : L.IsCentred) (a b : ι → Fin L.numComponents × ℝ)
    (hmk : IsMarking L a b) {δ τ₀ ε : ℝ} (hδ : 0 < δ) (hτ₀ : 0 < τ₀) (hε : 0 < ε) :
    ∃ (M : Link) (hM : M.IsGeneric) (e : Fin L.numComponents ≃ Fin M.numComponents)
      (D : LinkDiagram) (strand : Fin D.numCrossings × Bool → Fin M.numComponents × ℝ)
      (c : ι → Fin D.numCrossings),
      M.IsBraided ∧ D.IsProjectionVia M strand ∧ Injective c ∧
      (∀ p β, (e.symm (strand (c p, β)).1, (strand (c p, β)).2) ∈
        paramWindow (if β then a p else b p) δ) ∧
      (∀ p, D.isPositive (c p) = true ↔ 0 < Link.planeCross
        (deriv (L.shadow (a p).1) (a p).2) (deriv (L.shadow (b p).1) (b p).2)) ∧
      (∀ i t, τ₀ ≤ L.turn i t → ‖M.shadow (e i) t - L.shadow i t‖ < ε) ∧
      ∀ U : Finset ι, ∃ (f : Fin L.numComponents → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
        (hp : ∀ i, Periodic (f i) 1) (hsep : L.SeparatesDoublePoints f)
        (f' : Fin M.numComponents → ℝ → ℝ) (hf' : ∀ i, ContDiff ℝ ∞ (f' i))
        (hp' : ∀ i, Periodic (f' i) 1) (hsep' : M.SeparatesDoublePoints f'),
        (∀ p, f (b p).1 (b p).2 < f (a p).1 (a p).2 ↔ p ∉ U) ∧
        (∀ x y : Fin L.numComponents × ℝ, L.shadow x.1 x.2 = L.shadow y.1 y.2 →
          reduceParam x ≠ reduceParam y →
          (∀ p, L.shadow x.1 x.2 ≠ L.shadow (a p).1 (a p).2) →
            (f y.1 y.2 < f x.1 x.2 ↔ L.curve y.1 y.2 2 < L.curve x.1 x.2 2)) ∧
        (L.withHeight hL f hf hp hsep).IsIsotopicMatching (M.withHeight hM f' hf' hp' hsep')
          id e ∧
        ∀ d, f' (strand (d, false)).1 (strand (d, false)).2 <
          f' (strand (d, true)).1 (strand (d, true)).2 ↔ d ∉ U.image c := by
  classical
  set P : ι → ℝ × ℝ := fun p => L.shadow (a p).1 (a p).2 with hPdef
  set g : Fin L.numComponents → ℝ → ℝ := fun i t => L.curve i t 2 with hgdef
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i => contDiff_curve_two L i
  have hgp : ∀ i, Periodic (g i) 1 := fun i t => by simp [hgdef, L.periodic i t]
  -- the windows about the marked parameters
  choose r hr hrex hruniq using fun p => exists_radius_shear_crossing
    (L.contDiff_shadow_infty (a p).1) (L.contDiff_shadow_infty (b p).1) (hgs (a p).1)
    (hgs (b p).1) (hmk.shadow_eq p) (hmk.cross_ne p)
  obtain ⟨rI, hrI, hrIinj⟩ := exists_forall_shear_injective L hL.immersed
  obtain ⟨W, hττ₀, hrad⟩ := hmk.exists_markBumps hL hτ₀
    (r := fun p => min (min δ (rI / 2)) (r p))
    (fun p => lt_min (lt_min hδ (half_pos hrI)) (hr p))
  set τ := W.bound with hτdef
  set δ₀ := W.radius with hδ₀def
  set c₀ := W.gap with hc₀def
  have hδ₀ : 0 < δ₀ := W.radius_pos
  have hc₀ : 0 < c₀ := W.gap_pos
  have hδle : ∀ p, δ₀ ≤ δ ∧ 2 * δ₀ ≤ rI ∧ δ₀ ≤ r p := fun p => by
    have := hrad p
    simp only [le_min_iff] at this
    exact ⟨this.1.1, by linarith [this.1.2], this.2⟩
  set D : ι → ℝ := W.height with hDdef
  have hD : ∀ p, 0 < D p := fun p => MarkBumps.height_pos hmk W p
  set φ : Finset ι → Fin L.numComponents → ℝ → ℝ := W.lift with hφ
  have hφnn : ∀ U i t, 0 ≤ φ U i t := MarkBumps.lift_nonneg hmk
  set f : Finset ι → Fin L.numComponents → ℝ → ℝ := W.heights with hf
  have hfs := W.contDiff_heights
  have hfp := W.periodic_heights
  have hsep : ∀ U, L.SeparatesDoublePoints (f U) :=
    MarkBumps.separatesDoublePoints_heights hmk hL
  -- the cuttings, with margins below the distance to the marked crossings
  obtain ⟨δ₁, hδ₁, hδτ⟩ : ∃ δ₁ > 0, ∀ i x y, |x - y| < δ₁ →
      |L.turn i x - L.turn i y| < τ := by
    choose d hd hdτ using fun i =>
      exists_forall_abs_sub_lt_of_periodic (L.continuous_turn i) (L.turn_periodic i) W.bound_pos
    obtain ⟨d', hd', hle⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_all.2 fun i => nhdsWithin_le_nhds (Iio_mem_nhds (hd i)))).exists
    exact ⟨d', hd', fun i x y hxy => hdτ i x y (hxy.trans (hle i))⟩
  obtain ⟨κ, _, C, hCw⟩ := exists_cutting_of_isCentred hL hc hδ₁
  have hwin : ∀ k, ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w), L.turn (C.comp k) t < τ :=
    fun k t ht => C.turn_lt_of_mem_window hδτ hCw ht
  have hfree : ∀ U k, ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w),
      ∀ p : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = L.shadow (C.comp k) t →
        f U p.1 p.2 = L.curve p.1 p.2 2 ∧ f U (C.comp k) t = L.curve (C.comp k) t 2 :=
    fun U k t ht x hst => by
    obtain ⟨h₁, h₂⟩ := MarkBumps.lift_of_turn_lt hmk hL U (y := (C.comp k, t)) (hwin k t ht) hst
    exact ⟨add_eq_left.2 h₁, add_eq_left.2 h₂⟩
  let CU : ∀ U, Cutting (L.withHeight hL (f U) (hfs U) (hfp U) (hsep U)) κ := fun U =>
    C.withHeight hL (hfree U)
  choose ρ c₁ R hM₁ using fun U => (CU U).exists_margins (Link.isGeneric_withHeight).immersed
  set c' : Finset ι → ℝ := fun U => min (c₁ U) (c₀ / 4)
  have hM : ∀ U, (CU U).Margins (ρ U) (c' U) (R U) := fun U =>
    (hM₁ U).mono (lt_min (hM₁ U).c_pos (by linarith)) (min_le_left _ _) le_rfl
  obtain ⟨e, ℓ, Kh, hT⟩ := exists_common_tuned CU ρ c' R hM
  have hadm : C.Admissible e ℓ :=
    ⟨(hT ∅).e_pos, (hT ∅).e_le, (hT ∅).ℓ_pos, (hT ∅).ℓ_le⟩
  set M : Finset ι → Link := fun U => (hT U).link (s := 1) ⟨zero_le_one, le_rfl⟩ with hMdef
  set m : Fin L.numComponents → ℝ → ℝ := fun i => C.movedHeight e ℓ Kh 1 i with hm
  have hMcurve : ∀ U (i : Fin L.numComponents) t, (M U).curve i t =
      !₂[(C.movedShadow e ℓ 1 i t).1, (C.movedShadow e ℓ 1 i t).2, m i t + φ U i t] :=
    fun U i t => by
    show (CU U).moved e ℓ Kh 1 i t = _
    simp only [Cutting.moved, CU, Cutting.movedShadow_withHeight,
      Cutting.movedHeight_withHeight, hf, hφ, hm, MarkBumps.heights, add_sub_cancel_left]
  have hMm : ∀ (i : Fin L.numComponents) t, (M ∅).curve i t 2 = m i t := fun i t => by
    rw [hMcurve]; simp [hφ, MarkBumps.lift]
  have hms : ∀ i : Fin L.numComponents, ContDiff ℝ ∞ (m i) := fun i =>
    (funext (hMm i) : (fun t => (M ∅).curve i t 2) = m i) ▸ contDiff_curve_two (M ∅) i
  have hmp : ∀ i : Fin L.numComponents, Periodic (m i) 1 := fun i t => by
    rw [← hMm, ← hMm, (M ∅).periodic i t]
  have hstill : ∀ {i : Fin L.numComponents} {t}, τ < L.turn i t →
      C.movedShadow e ℓ 1 i t = L.shadow i t ∧ m i t = g i t :=
    fun ht => moved_eq_of_lt_turn hadm hwin ht
  -- what the braiding puts over a marked crossing was near it
  set R₀ := R ∅ with hR₀def
  have hR₁ : 1 ≤ R₀ := (hM ∅).one_le
  have hgR : ∀ i t, |g i t| ≤ R₀ := fun i t => by
    have h := (hM ∅).abs_curve_le i t
    simpa [Link.withHeight, hf, MarkBumps.heights, MarkBumps.lift] using h
  have hreach : ∀ p (y : Fin L.numComponents × ℝ), |m y.1 y.2| ≤ 5 * R₀ →
      ‖C.movedShadow e ℓ 1 y.1 y.2 - P p‖ < c₀ / 2 →
        y ∈ paramWindow (a p) δ₀ ∨ y ∈ paramWindow (b p) δ₀ := fun p y hy hyP => by
    refine W.near_mark p y ?_
    have hc'₀ : c' ∅ ≤ c₀ / 4 := min_le_right _ _
    have hs₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hpush : ‖(1 : ℝ) • C.shadowPush e ℓ y.1 y.2‖ ≤ c' ∅ := by
      rcases (hT ∅).light_or_heavy y.1 y.2 with hlight | ⟨k, hk, -, hone⟩
      · have := ((hT ∅).light_bounds hs₁ (a := y.2) hlight).1
        exact this.trans (by linarith [(hM ∅).c_pos])
      · obtain ⟨h₁, h₂⟩ := Cutting.shadowPush_eq (C := C) (K := Kh) (e := e) (ℓ := ℓ) hk hone
        rw [one_smul, h₁]
        set σ := C.profile e ℓ k y.2
        have hσ := (hadm.profile_mem k y.2).1
        have hσK : σ * Kh ≤ 5 * R₀ + R₀ := by
          refine (hT ∅).le_of_height hσ (k := k) ?_
          have hmy : m y.1 y.2 = g y.1 y.2 + 1 * (σ * C.height Kh k) := by
            simp only [hm, hgdef, Cutting.movedHeight, h₂]
          rw [show σ * |(CU ∅).height Kh k| = |σ * C.height Kh k| by
            rw [abs_mul, abs_of_nonneg hσ]; rfl,
            show σ * C.height Kh k = m y.1 y.2 - g y.1 y.2 by linarith]
          exact (abs_sub _ _).trans (add_le_add hy (hgR _ _))
        refine ((hT ∅).norm_smul_push_le hσ k y.1 y.2).trans ?_
        have hK := (hT ∅).K_bounds.2.1
        have hK1 := (hT ∅).one_lt
        refine le_of_mul_le_mul_right (a := Kh) ?_ (by linarith)
        have : 3 * R₀ * (σ * Kh) ≤ 3 * R₀ * (6 * R₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith
    have : L.shadow y.1 y.2 - P p = (C.movedShadow e ℓ 1 y.1 y.2 - P p) -
        (1 : ℝ) • C.shadowPush e ℓ y.1 y.2 := by
      simp only [Cutting.movedShadow]; abel
    rw [this]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  -- the shear
  obtain ⟨r₁, hr₁, htilts⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun U => eventually_exists_link_tilted (M U) m hms hmp)
  obtain ⟨r₂, hr₂, hbraid⟩ := BraidTwist.exists_ball_isBraided (hT ∅).isBraided_link
  have hexist : ∀ p, ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∃ y x, |y - (a p).2| < δ₀ ∧ |x - (b p).2| < δ₀ ∧
      L.shadow (a p).1 y + g (a p).1 y • v = L.shadow (b p).1 x + g (b p).1 x • v ∧
      3 / 4 < W.bump p (b p).1 x ∧
      0 < Link.planeCross (deriv (L.shadow (a p).1) y + deriv (g (a p).1) y • v)
        (deriv (L.shadow (b p).1) x + deriv (g (b p).1) x • v) *
        Link.planeCross (deriv (L.shadow (a p).1) (a p).2)
          (deriv (L.shadow (b p).1) (b p).2) := fun p => by
    have hdc := fun i => (L.contDiff_shadow_infty i).continuous_deriv (by simp)
    have hgc := fun i => (hgs i).continuous_deriv (by simp)
    have hG : Continuous fun q : (ℝ × ℝ) × ℝ × ℝ => Link.planeCross
          (deriv (L.shadow (a p).1) q.2.1 + deriv (g (a p).1) q.2.1 • q.1)
          (deriv (L.shadow (b p).1) q.2.2 + deriv (g (b p).1) q.2.2 • q.1) *
        Link.planeCross (deriv (L.shadow (a p).1) (a p).2)
          (deriv (L.shadow (b p).1) (b p).2) := by
      have := hdc (a p).1
      have := hdc (b p).1
      have := hgc (a p).1
      have := hgc (b p).1
      unfold Link.planeCross
      fun_prop
    have hev : ∀ᶠ q in 𝓝 (((0 : ℝ × ℝ), (a p).2, (b p).2) : (ℝ × ℝ) × ℝ × ℝ),
        |q.2.1 - (a p).2| < δ₀ ∧ |q.2.2 - (b p).2| < δ₀ ∧ 3 / 4 < W.bump p (b p).1 q.2.2 ∧
          0 < Link.planeCross (deriv (L.shadow (a p).1) q.2.1 + deriv (g (a p).1) q.2.1 • q.1)
            (deriv (L.shadow (b p).1) q.2.2 + deriv (g (b p).1) q.2.2 • q.1) *
            Link.planeCross (deriv (L.shadow (a p).1) (a p).2)
              (deriv (L.shadow (b p).1) (b p).2) := by
      refine (Continuous.tendsto (by fun_prop) _ |>.eventually_lt_const (by simpa using hδ₀)).and
        ((Continuous.tendsto (by fun_prop) _ |>.eventually_lt_const (by simpa using hδ₀)).and
        ((((W.contDiff_bump p (b p).1).continuous.comp
            (continuous_snd.comp continuous_snd)).tendsto _
          |>.eventually_const_lt (by simp [W.bump_lower]; norm_num)).and
        (hG.tendsto _ |>.eventually_const_lt (by
          simpa using mul_self_pos.2 (hmk.cross_ne p)))))
    obtain ⟨ε', hε', hεb⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [hrex p ε' hε', Metric.ball_mem_nhds (0 : ℝ × ℝ) hε']
      with v ⟨y, x, hy, hx, he⟩ hv
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hεb (y := (v, y, x))
      (max_lt (Metric.mem_ball.1 hv) (max_lt hy hx))
    exact ⟨y, x, e₁, e₂, he, e₃, e₄⟩
  obtain ⟨r₃, hr₃, hexist'⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hexist)
  obtain ⟨r₄, hr₄, hr₄r⟩ : ∃ r₄ > 0, ∀ p, r₄ ≤ r p :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_all.2 fun p => eventually_of_mem (Ioc_mem_nhdsGT (hr p))
        fun _ h => h.2)).exists
  obtain ⟨v, hv, hgen⟩ := GeneralPosition.exists_mem_isGeneric_shearLink (M ∅)
    (U := Metric.ball 0 (min r₁ (min r₂ (min r₃ (min r₄ (min rI
      (min (c₀ / (32 * R₀)) (ε / (2 * R₀)))))))))
    Metric.isOpen_ball (Metric.nonempty_ball.2 (by positivity))
  simp only [Metric.mem_ball, lt_min_iff] at hv
  obtain ⟨hv₁, hv₂, hv₃, hv₄, hvI, hvc, hvε⟩ := hv
  simp only [dist_zero_right] at hv₄ hvI hvc hvε
  set L' := shearLink (M ∅) v
  obtain ⟨Dg, -, strand, hvia⟩ := hgen.exists_isProjectionOf
  obtain ⟨hinjS, hrange, hcross, -, -⟩ := id hvia
  have hL'c : ∀ (i : Fin L.numComponents) x,
      L'.curve i x = tilted ((M ∅).curve i) (m i) v x := fun i x => by
    ext j; fin_cases j <;> simp [L', shearLink, shearBy, tilted, hMm, mul_comm]
  have hsh' : ∀ (i : Fin L.numComponents) x,
      L'.shadow i x = C.movedShadow e ℓ 1 i x + m i x • v := fun i x => by
    ext <;> simp [Link.shadow, hL'c, tilted, hMcurve]
  have hflat : ∀ (i : Fin L.numComponents) x, τ < L.turn i x →
      L'.shadow i x = L.shadow i x + g i x • v := fun i x hx => by
    rw [hsh', (hstill hx).1, (hstill hx).2]
  have hht : ∀ (i : Fin L.numComponents) x, L'.curve i x 2 = m i x := fun i x => by
    simp [hL'c, tilted, hMm]
  -- heights over the shadow of the sheared link
  set f' : Finset ι → Fin L'.numComponents → ℝ → ℝ := fun U i x => m i x + φ U i x with hf'
  have hfs' : ∀ U i, ContDiff ℝ ∞ (f' U i) := fun U i => (hms i).add (W.contDiff_lift U i)
  have hfp' : ∀ U i, Periodic (f' U i) 1 := fun U i x => by
    exact congrArg₂ (· + ·) (hmp i x) (W.periodic_lift U i x)
  have hsep' : ∀ U, L'.SeparatesDoublePoints (f' U) := by
    rintro U ⟨i, s⟩ ⟨j, t⟩ hx hy hsh he
    change Fin L.numComponents at i
    change Fin L.numComponents at j
    obtain ⟨Nv, ev, hNv⟩ := htilts hv₁ U
    have hsame : Nv.curve (ev i) s = Nv.curve (ev j) t := by
      refine ((congrFun (hNv i) s).trans ?_).trans (congrFun (hNv j) t).symm
      simp only [hsh', Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hsh
      ext j; fin_cases j <;> simp [tilted, hMcurve]
      exacts [hsh.1, hsh.2, he]
    obtain ⟨h₁, k, hk⟩ := Nv.eq_imp _ _ _ _ hsame
    have := (reduceParam_eq_iff (x := (j, t)) (y := (i, s))).2
      ⟨(ev.injective h₁).symm, k, by linarith⟩
    exact (((reduceParam_of_mem hy).symm.trans this).trans (reduceParam_of_mem hx)).symm
  -- the crossings at the marks
  choose ys xs hys hxs hcr' hβx hposx using fun p => hexist' hv₃ p
  have hysA : ∀ p, ((a p).1, ys p) ∈ paramWindow (a p) δ₀ := fun p =>
    ⟨rfl, 0, by simpa using hys p⟩
  have hxsB : ∀ p, ((b p).1, xs p) ∈ paramWindow (b p) δ₀ := fun p =>
    ⟨rfl, 0, by simpa using hxs p⟩
  let S : Fin L.numComponents → ℝ → ℝ × ℝ := fun i x => L'.shadow i x
  let strd : Fin Dg.numCrossings × Bool → Fin L.numComponents × ℝ := strand
  have hsub : ∀ (i : Fin L.numComponents) (t : ℝ) (l : ℤ),
      L.shadow i (t - l) + g i (t - l) • v = L.shadow i t + g i t • v := fun i t l => by
    simp [hgdef, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int, L.curve_add_int]
  have hS : IsShearedShadow W v R₀ S m ys xs :=
    { periodic_shadow := fun i => L'.shadow_periodic i
      periodic_height := hmp
      still := fun i t ht => ⟨hflat i t ht, (hstill ht).2⟩
      height_bound := hgR
      shear_small := by rwa [← lt_div_iff₀ (by positivity)]
      reach := fun p y hy h => hreach p y hy (by
        convert h using 2
        simp only [S, hsh']; abel_nf; rfl)
      mem_upper := hysA
      mem_lower := hxsB
      meet := fun p => by
        simp only [S]
        rw [hflat _ _ (W.mem_upper p _ (hysA p)).1, hflat _ _ (W.mem_lower p _ (hxsB p)).1]
        exact hcr' p
      bump_gt := hβx
      unique := fun p y hy z hz hs => by
        simp only [S] at hs
        rw [hflat _ _ (W.mem_upper p _ hy).1, hflat _ _ (W.mem_lower p _ hz).1] at hs
        obtain ⟨hi, k, hk⟩ := hy
        obtain ⟨hj, j, hj'⟩ := hz
        rw [hi, hj] at hs
        have hrp := (hδle p).2.2
        obtain ⟨h₁, -⟩ := hruniq p v (y.2 - k) (z.2 - j) (ys p) (xs p)
          (hv₄.trans_le (hr₄r p))
          (by rw [sub_right_comm]; linarith) (by rw [sub_right_comm]; linarith)
          ((hys p).trans_le hrp) ((hxs p).trans_le hrp) (by rw [hsub, hsub, hs]) (hcr' p)
        exact reduceParam_eq_iff.2 ⟨hi, k, by show y.2 - ys p = _; linarith⟩
      lower_injective := fun p y hy z hz hs => by
        simp only [S] at hs
        rw [hflat _ _ (W.mem_lower p _ hy).1, hflat _ _ (W.mem_lower p _ hz).1] at hs
        obtain ⟨hi, k, hk⟩ := hy
        obtain ⟨hj, j, hj'⟩ := hz
        rw [hi, hj] at hs
        have := hrIinj v hvI (b p).1 (y.2 - k) (z.2 - j) (by
          have h₁ := abs_lt.1 hk; have h₂ := abs_lt.1 hj'
          rw [abs_lt]; constructor <;> linarith [(hδle p).2.1]) (by rw [hsub, hsub, hs])
        exact reduceParam_eq_iff.2 ⟨hi.trans hj.symm, k - j, by push_cast; linarith⟩ }
  have hI : ∀ x, (strd x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((hrange _).1 ⟨x, rfl⟩).1
  have hsame : ∀ d, S (strd (d, true)).1 (strd (d, true)).2 =
      S (strd (d, false)).1 (strd (d, false)).2 := fun d => (hcross d).1
  have hover : ∀ d, m (strd (d, false)).1 (strd (d, false)).2 <
      m (strd (d, true)).1 (strd (d, true)).2 := fun d =>
    lt_of_eq_of_lt (hht _ _).symm (lt_of_lt_of_eq (hcross d).2.1 (hht _ _))
  have hred : ∀ z : Fin L.numComponents × ℝ,
      S (reduceParam z).1 (reduceParam z).2 = S z.1 z.2 := fun z =>
    apply_eq_of_reduceParam hS.periodic_shadow (reduceParam_of_mem (reduceParam_mem z))
  choose cr hcr₁ hcr₂ using hS.exists_crossing hmk (strand := strd) hinjS hI hsame hover
    (fun x y h hne => (hrange (reduceParam x)).2 ⟨reduceParam_mem x, reduceParam y,
      reduceParam_mem y, fun hh => hne (by
        obtain ⟨hi, k, hk⟩ := hh
        have := (reduceParam_eq_iff (x := reduceParam x) (y := reduceParam y)).2
          ⟨hi.symm, k, sub_eq_iff_eq_add'.2 hk⟩
        rwa [reduceParam_of_mem (reduceParam_mem x), reduceParam_of_mem (reduceParam_mem y)]
          at this),
      ((hred y).trans h.symm).trans (hred x).symm⟩)
    (fun x y z h h' => hgen.double (reduceParam x) (reduceParam y) (reduceParam z)
      (reduceParam_mem x) (reduceParam_mem y) (reduceParam_mem z)
      (((hred x).trans h).trans (hred y).symm) (((hred x).trans h').trans (hred z).symm))
  have hA : ∀ p, strd (cr p, true) ∈ paramWindow (a p) δ₀ := fun p =>
    (hcr₁ p).symm ▸ reduceParam_mem_paramWindow (hysA p)
  have hB : ∀ p, strd (cr p, false) ∈ paramWindow (b p) δ₀ := fun p =>
    (hcr₂ p).symm ▸ reduceParam_mem_paramWindow (hxsB p)
  have hcrinj : Injective cr := fun p q h =>
    W.upper_unique p q _ (hA p) (h ▸ hA q)
  refine ⟨L', hgen, Equiv.refl _, Dg, strand, cr, hbraid v (Metric.mem_ball.2 hv₂), hvia,
    hcrinj, fun p β' => ?_, fun p => ?_, fun i t ht => ?_, fun U => ?_⟩
  · cases β'
    · exact paramWindow_subset (hδle p).1 (hB p)
    · exact paramWindow_subset (hδle p).1 (hA p)
  · rw [(hcross (cr p)).2.2]
    have hd : ∀ (i : Fin L.numComponents) t, τ < L.turn i t →
        deriv (L'.shadow i) t = deriv (L.shadow i) t + deriv (g i) t • v := fun i t ht => by
      have heq : L'.shadow i =ᶠ[𝓝 t] fun s => L.shadow i s + g i s • v :=
        ((L.continuous_turn i).tendsto t |>.eventually_const_lt ht).mono (hflat i)
      rw [heq.deriv_eq]
      exact (((L.contDiff_shadow_infty i).differentiable (by simp) t).hasDerivAt.add
        (((hgs i).differentiable (by simp) t).hasDerivAt.smul_const v)).deriv
    have hper : ∀ (i : Fin L.numComponents) (t : ℝ),
        deriv (L'.shadow i) (Int.fract t) = deriv (L'.shadow i) t := fun i t =>
      eq_of_coe_eq (g := deriv (L'.shadow i)) (fun s => by
        rw [← deriv_comp_add_const (L'.shadow i) 1 s, funext (L'.shadow_periodic i)]) (coe_fract t)
    rw [show strand (cr p, true) = _ from hcr₁ p, show strand (cr p, false) = _ from hcr₂ p]
    show 0 < Link.planeCross (deriv (L'.shadow (a p).1) (Int.fract (ys p)))
      (deriv (L'.shadow (b p).1) (Int.fract (xs p))) ↔ _
    rw [hper, hper, hd _ _ (W.mem_upper p _ (hysA p)).1, hd _ _ (W.mem_lower p _ (hxsB p)).1]
    have := hposx p
    exact ⟨fun h => pos_of_mul_pos_right this h.le, fun h => pos_of_mul_pos_left this h.le⟩
  · show ‖L'.shadow i t - L.shadow i t‖ < ε
    rw [hflat i t (lt_of_lt_of_le hττ₀ ht), add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hv' : ‖v‖ * (2 * R₀) < ε := by rwa [← lt_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hgR i t) (norm_nonneg v), norm_nonneg v]
  refine ⟨f U, hfs U, hfp U, hsep U, f' U, hfs' U, hfp' U, hsep' U, fun p => ?_,
    fun x y h hne hnm => ?_, ?_, fun d => ?_⟩
  · rw [hf, MarkBumps.heights_upper, MarkBumps.heights_lower]
    split_ifs with hpU
    · exact iff_of_false (by
        have := hD p
        simp only [D, MarkBumps.height] at this ⊢
        linarith)
        (not_not.2 hpU)
    · exact iff_of_true (by linarith [hmk.lower_lt p]) hpU
  · simp [hf, MarkBumps.heights, MarkBumps.lift_of_unmarked U h hne hnm,
      MarkBumps.lift_of_unmarked U h.symm hne.symm fun p => h ▸ hnm p]
  · have h₁ : (L.withHeight hL (f U) (hfs U) (hfp U) (hsep U)).IsIsotopicMatching (M U) id id :=
      Link.isIsotopicMatching_of_family (La := L.withHeight hL (f U) (hfs U) (hfp U) (hsep U))
        (Lb := M U) (H := fun i u => (CU U).moved e ℓ Kh u i)
        (fun i => (hT U).toAdmissible.contDiff_moved i) (a := 0) (b := 1)
        (fun u hu => by
          rw [uIcc_of_le zero_le_one] at hu
          exact ⟨(hT U).link hu, Equiv.refl _, fun i => rfl⟩)
        (Equiv.refl _) (fun i => (Cutting.moved_zero i).symm) (Equiv.refl _) fun i => rfl
    refine h₁.trans (Link.isIsotopicMatching_of_family
      (H := fun (i : Fin L.numComponents) u x => tilted ((M U).curve i) (m i) (u • v) x)
      (fun i => ?_) (a := 0) (b := 1) (fun u hu => ?_) (La := M U) (Equiv.refl _) (fun i => ?_)
      (Lb := L'.withHeight hgen _ (hfs' U) (hfp' U) (hsep' U)) (Equiv.refl _) fun i => ?_)
    · exact ((((M U).smooth i).comp contDiff_snd).add (((hms i).comp contDiff_snd).smul
        (contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop)))
    · rw [uIcc_of_le zero_le_one] at hu
      exact htilts (y := u • v) (lt_of_le_of_lt (by
        rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
        exact mul_le_of_le_one_left (norm_nonneg v) hu.2) hv₁) U
    · funext x
      show (M U).curve i x = _
      ext j; fin_cases j <;> simp [tilted]
    · funext x
      show (!₂[L'.curve i x 0, L'.curve i x 1, m i x + φ U i x] : EuclideanSpace ℝ (Fin 3)) = _
      ext j; fin_cases j <;> simp [hL'c, tilted, hMcurve]
  · refine Iff.trans ?_ (not_congr (hS.switched_iff hmk hinjS hI hsame hover cr hcr₁ hcr₂ U d))
    refine ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (not_lt.1 h) fun e => ?_⟩
    have := hsep' U _ _ (hI (d, false)) (hI (d, true)) (hsame d).symm e
    exact Bool.noConfusion (congrArg Prod.snd (hinjS this))

end Canon.Braiding

end
