import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopyFixing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parameters
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.ShearedBand
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.GluedTwist

/-!
# Two curves crossing a third once, and the twist along it

Two curves cross a curve `y` once each, at different points. A band about `y` has the first as
fibre over zero and shows the second as a path through `(c, 0)`. The twist along the narrowed band
carries the first to a curve which crosses the second exactly once more in the band, transversely.

## Main definitions

* `IsDualBand e a b y w η μ C c L`

## Main results

* `Canon.exists_isDualBand`
* `Canon.IsDualBand.eventually_twist`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A band about `y` with fibre `a` over zero in which `b` is the path `L` through `(c, 0)`, of
slopes bounded by `C` and `μ`. -/
structure IsDualBand (e : ℝ × ℝ → F) (a b y : SimpleClosedCurve (𝓡 2) F) (w η μ C c : ℝ)
    (L : ℝ → ℝ × ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e
  fibred : IsFibredBand e a w
  core : ∀ x, e (x, 0) = y x
  pos : 0 < η
  slope_pos : 0 < μ
  start : L 0 = (c, 0)
  path : ∀ t ∈ Icc (-η) η, DifferentiableAt ℝ L t ∧ e (L t) = b t ∧ |(deriv L t).1| ≤ C ∧
    μ ≤ (deriv L t).2 ∧ (L t).1 ∈ Ioo (0 : ℝ) 1
  meet : ∀ p ∈ strip w, e p ∈ b.range → ∃ (t : ℝ) (m : ℤ), |t| < η ∧ p = ((L t).1 + m, (L t).2)

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- Two curves crossing `y` once each, at different points, have such a band inside any open sets
about `y`, with the second crossing at any parameter between zero and one. -/
theorem exists_isDualBand (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b y : SimpleClosedCurve (𝓡 2) F} (hyU : y.range ⊆ U) (hay : a.IsTransverse y)
    (hby : b.IsTransverse y) {p₀ p₁ : F} (hiay : a.range ∩ y.range = {p₀})
    (hiby : b.range ∩ y.range = {p₁}) (hne : p₀ ≠ p₁) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ (a' b' y' : SimpleClosedCurve (𝓡 2) F) (e : ℝ × ℝ → F) (w η μ C : ℝ) (L : ℝ → ℝ × ℝ),
      (a'.range = a.range ∧ b'.range = b.range ∧ y'.range = y.range) ∧
      (a' 0 = p₀ ∧ b' 0 = p₁) ∧ IsDualBand e a' b' y' w η μ C c L ∧ e '' strip w ⊆ U := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ : p₀ ∈ a.range ∩ y.range := hiay.symm ▸ mem_singleton p₀
  have hp₁ : p₁ ∈ b.range ∩ y.range := hiby.symm ▸ mem_singleton p₁
  obtain ⟨a', ha', hra, -⟩ := a.exists_shift s
  obtain ⟨y₁, hy₁, hry, -⟩ := y.exists_shift t
  have ha0 : a' 0 = p₀ := by rw [ha', zero_add, hs]
  have hy0 : y₁ 0 = p₀ := by rw [hy₁, zero_add, ht]
  obtain ⟨x, hx⟩ : p₁ ∈ y₁.range := hry.symm ▸ hp₁.2
  obtain ⟨d, hd, hxd⟩ := y₁.periodic.exists_mem_Ico₀ one_pos x
  have hd' : d ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hd.1 fun h => hne ?_, hd.2⟩
    rw [← hy0, h, ← hxd, hx]
  obtain ⟨u, hu, hu0, hud⟩ := exists_isParameterChange_apply_eq hc hd'
  set y' := y₁.reparam u hu
  have hry' : y'.range = y.range := (y₁.range_reparam hu).trans hry
  have hy'0 : y' 0 = p₀ := by change y₁ (u 0) = p₀; rw [hu0, hy0]
  have hy'c : y' c = p₁ := by change y₁ (u c) = p₁; rw [hud, ← hxd, hx]
  obtain ⟨e, w₀, hes, hb₀, hcore, -⟩ := exists_isFibredBand o (a := a') (b := y')
    (ha0.trans hy'0.symm) (hay.of_range_eq hra hry')
    (SimpleClosedCurve.exists_int_of_inter_subset (by rw [hra, hry', hiay, ha0]))
    hU (hry' ▸ hyU)
  obtain ⟨b', L, hrb, hb'0, hL0, hL2, hev⟩ := exists_crossing_lift hb₀.band hcore
    (hby.of_range_eq rfl hry') (x₀ := c) (by rw [hy'c]; exact hp₁.1)
  rw [hy'c] at hb'0
  obtain ⟨hLs, -, -⟩ := hev.self_of_nhds
  have hcd : ContinuousAt (deriv L) 0 :=
    ((hLs.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply
      (continuousAt_const (y := (1 : ℝ)))).congr (.of_forall fun u => fderiv_apply_one_eq_deriv)
  set μ := (deriv L 0).2 / 2
  set C := |(deriv L 0).1| + 1
  have hev' : ∀ᶠ t in 𝓝 0, (DifferentiableAt ℝ L t ∧ e (L t) = b' t ∧ |(deriv L t).1| ≤ C ∧
      μ ≤ (deriv L t).2 ∧ (L t).1 ∈ Ioo (0 : ℝ) 1) ∧ L t ∈ strip w₀ := by
    have h₁ : ∀ᶠ t in 𝓝 0, |(deriv L t).1| < C :=
      hcd.fst.abs.eventually_lt continuousAt_const (lt_add_one _)
    have h₂ : ∀ᶠ t in 𝓝 0, μ < (deriv L t).2 :=
      continuousAt_const.eventually_lt hcd.snd (by simp only [μ]; linarith)
    have h₃ : ∀ᶠ t in 𝓝 0, (L t).1 ∈ Ioo (0 : ℝ) 1 :=
      hLs.continuousAt.fst.eventually (isOpen_Ioo.mem_nhds (by
        change (L 0).1 ∈ _; rw [hL0]; exact hc))
    filter_upwards [hev, h₁, h₂, h₃] with t h h₁ h₂ h₃
    exact ⟨⟨h.1.differentiableAt (by simp), h.2.2, h₁.le, h₂.le, h₃⟩, h.2.1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev'
  have hη : ∀ t ∈ Icc (-(ε / 2)) (ε / 2), dist t 0 < ε := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨w₁, hw₁, hw₁le, havoid⟩ := hb₀.band.exists_strip_avoid hcore
    (SimpleClosedCurve.exists_int_of_inter_subset
      (a := b') (b := y') (by rw [hrb, hry', hiby, hb'0])) (half_pos hε)
  obtain ⟨w, hw, hww₁, hb, heU⟩ := exists_isFibredBand_of_band (hb₀.band.mono hw₁ hw₁le) hcore
    (fun x hx => hb₀.fibre x (hx.trans_le hw₁le))
    (SimpleClosedCurve.exists_int_of_inter_subset (by rw [hra, hry', hiay, ha0])) hU (hry' ▸ hyU)
  refine ⟨a', b', y', e, w, ε / 2, μ, C, L, ⟨hra, hrb, hry'⟩, ⟨ha0, hb'0⟩,
    ⟨hes, hb, hcore, half_pos hε, half_pos hL2, hL0, fun t ht => (hball (hη t ht)).1,
      fun p hp hpb => ?_⟩, heU⟩
  obtain ⟨x, hx⟩ : e p ∈ b'.range := hpb
  have hpw : p ∈ strip w₁ := show |p.2| < w₁ from lt_of_lt_of_le hp hww₁
  obtain ⟨m, hm⟩ := havoid x (hx ▸ mem_image_of_mem e hpw)
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hm
  obtain ⟨⟨-, hb'', -⟩, hstrip⟩ := hball (hη (x - m) ⟨h₁.le, h₂.le⟩)
  have he : e (L (x - m)) = e p := by
    rw [hb'', ← hx]
    simpa using b'.periodic.sub_int_mul_eq m
  obtain ⟨h2', n, h1'⟩ :=
    hb₀.band.injective_mod _ hstrip p (show |p.2| < w₀ from lt_of_lt_of_le hpw hw₁le) he
  exact ⟨x - m, n, hm, Prod.ext h1' h2'.symm⟩

namespace IsDualBand

variable {e : ℝ × ℝ → F} {a b y : SimpleClosedCurve (𝓡 2) F} {w η μ C c : ℝ} {L : ℝ → ℝ × ℝ}

omit [IsManifold (𝓡 2) ∞ F] in
/-- The twist in either sense along the band, narrowed enough, carries `a` to a curve which meets
`b` in the band at exactly one point, transversely. -/
theorem eventually_twist (hB : IsDualBand e a b y w η μ C c L) (n : ℤˣ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < w ∧
      ∀ h : IsAnnularBand (𝓡 2) (fun q : ℝ × ℝ => e (q.1, squeezeLine r q.2)),
        ∃ (t₀ : ℝ) (m : ℤ), |t₀| < η ∧ |(L t₀).2| < r ∧
          (n : ℤ) * squeezedStep r (L t₀).2 = (L t₀).1 + m ∧
          0 < deriv (squeezedStep r) (L t₀).2 * (deriv L t₀).2 - (n : ℤ) * (deriv L t₀).1 ∧
          b t₀ ∈ (a.mapDiffeomorph (bandTwist h n)).range ∧
          ∀ s t, (a.mapDiffeomorph (bandTwist h n)) s = b t → b t ∈ e '' strip w →
            b t = b t₀ ∧
            Submodule.span ℝ {(a.mapDiffeomorph (bandTwist h n)).velocity s, b.velocity t} = ⊤ := by
  have hnn : ((n : ℤ) : ℝ) * n = 1 := by
    rcases Int.units_eq_one_or n with rfl | rfl <;> norm_num
  have hw := hB.fibred.band.pos
  have hη := hB.pos
  have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
  -- the first coordinate seen by the step
  set k : ℝ := if n = 1 then 0 else 1 with hk
  have hkn : ((n : ℤ) : ℝ) * k = -k := by
    rcases Int.units_eq_one_or n with rfl | rfl
    · simp [hk]
    · simp only [hk, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
      norm_num
  set L₁ : ℝ → ℝ := fun t => (n : ℤ) * (L t).1 + k with hL₁
  have hd₁ : ∀ t ∈ Icc (-η) η, HasDerivAt L₁ ((n : ℤ) * (deriv L t).1) t := fun t ht =>
    (HasDerivAt.const_mul _ (d := fun t => (L t).1)
      (hB.path t ht).1.hasDerivAt.fst).add_const k
  have hd₂ : ∀ t ∈ Icc (-η) η, HasDerivAt (fun t => (L t).2) (deriv L t).2 t := fun t ht =>
    (hB.path t ht).1.hasDerivAt.snd
  have habs : ∀ x : ℝ, |((n : ℤ) : ℝ) * x| = |x| := fun x => by
    rcases Int.units_eq_one_or n with rfl | rfl <;> simp
  have hrange : ∀ t ∈ Icc (-η) η, L₁ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    obtain ⟨h₁, h₂⟩ := (hB.path t ht).2.2.2.2
    rcases Int.units_eq_one_or n with rfl | rfl
    · simp only [hL₁, hk, if_pos]
      push_cast
      constructor <;> linarith
    · simp only [hL₁, hk, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
      push_cast
      constructor <;> linarith
  filter_upwards [eventually_crossing_squeezedStep (c := L₁ 0) (C := C) hη hB.slope_pos
    (fun t ht => ⟨(hd₁ t ht).differentiableAt, by
      rw [(hd₁ t ht).deriv, habs]; exact (hB.path t ht).2.2.1⟩)
    (fun t ht => ⟨(hd₂ t ht).differentiableAt, by
      rw [(hd₂ t ht).deriv]; exact (hB.path t ht).2.2.2.1⟩)
    rfl (by simp [hB.start]) hrange,
    nhdsWithin_le_nhds (gt_mem_nhds hw), self_mem_nhdsWithin] with r hcross hrw hr
  have hr : 0 < r := hr
  refine ⟨hr, hrw, fun h => ?_⟩
  obtain ⟨t₀, ht₀, heq, hin, hpos, huniq⟩ := hcross
  set P := squeezedStep r
  set T := bandTwist h (n : ℤ)
  have hTe : ∀ x s : ℝ, |s| < w → T (e (x, s)) = e (x + (n : ℤ) * P s, s) := fun x s hs =>
    hB.fibred.band.twist_squeezeLine_apply hr hrw.le n hs
  have hTa : ∀ s, |s| < w → T (a s) = e ((n : ℤ) * P s, s) := fun s hs => by
    rw [← hB.fibred.fibre s hs, hTe 0 s hs, zero_add]
  have ht₀' := Ioo_subset_Icc_self ht₀
  have hin' : |(L t₀).2| < w := hin.trans hrw
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (j : ℝ) = -k := by
    rcases Int.units_eq_one_or n with rfl | rfl
    · exact ⟨0, by simp [hk]⟩
    · exact ⟨-1, by simp [hk, show (-1 : ℤˣ) ≠ 1 by decide]⟩
  have hval : (n : ℤ) * P (L t₀).2 = (L t₀).1 + j := by
    rw [heq, hL₁, mul_add, ← mul_assoc, hnn, one_mul, hkn, hj]
  rw [(hd₁ t₀ ht₀').deriv, (hd₂ t₀ ht₀').deriv] at hpos
  have hb₀ : b t₀ = e ((n : ℤ) * P (L t₀).2, (L t₀).2) := by
    rw [hval, hB.fibred.band.apply_add_int, ← (hB.path t₀ ht₀').2.1]
  refine ⟨t₀, j, abs_lt.2 ht₀, hin, hval, hpos,
    ⟨(L t₀).2, (hTa _ hin').trans hb₀.symm⟩, fun s t hst hmem => ?_⟩
  -- a common point in the band comes from the fibre
  obtain ⟨s', hs', hs''⟩ : ∃ s', |s'| < w ∧ a s = a s' := by
    by_cases hmem' : a s ∈ e '' strip w
    · obtain ⟨v, hv, he'⟩ := hB.fibred.exists_of_mem_strip hmem'
      exact ⟨v, hv, he'.trans (hB.fibred.fibre v hv)⟩
    · have hfix : T (a s) = a s := Band.twist_of_notMem (fun hx => hmem' (by
        rw [((hB.fibred.band.mono hr hrw.le).isBand_squeezeLine).2] at hx
        exact image_mono (fun q hq => lt_trans (show |q.2| < r from hq) hrw) hx)) _
      exact absurd ((hfix.symm.trans hst) ▸ hmem) hmem'
  have hγs : T (a s) = e ((n : ℤ) * P s', s') := by rw [hs'', hTa s' hs']
  obtain ⟨τ, i, hτ, hp⟩ := hB.meet ((n : ℤ) * P s', s') hs' ⟨t, hst.symm.trans hγs⟩
  obtain ⟨hp₁, rfl⟩ := Prod.mk.inj hp
  have hτI : τ ∈ Icc (-η) η := ⟨(abs_lt.1 hτ).1.le, (abs_lt.1 hτ).2.le⟩
  have hPτ : P (L τ).2 = L₁ τ := by
    obtain ⟨p₀, p₁⟩ := squeezedStep_mem_Icc r (L τ).2
    obtain ⟨l₀, l₁⟩ := hrange τ hτI
    have e₁ : P (L τ).2 = L₁ τ + ((n : ℤ) * ((i : ℝ) - j)) := by
      have h := congrArg (((n : ℤ) : ℝ) * ·) hp₁
      simp only [← mul_assoc, hnn, one_mul] at h
      rw [h, hL₁, hj]
      linear_combination -hkn
    obtain ⟨z, hz⟩ : ∃ z : ℤ, ((n : ℤ) : ℝ) * ((i : ℝ) - j) = z :=
      ⟨(n : ℤ) * (i - j), by push_cast; ring⟩
    rw [hz] at e₁
    have hb : (-1 : ℝ) < z ∧ (z : ℝ) < 1 := by constructor <;> linarith
    have : -1 < z ∧ z < 1 := ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
    obtain rfl : z = 0 := by omega
    rw [e₁, Int.cast_zero, add_zero]
  obtain rfl := huniq τ ⟨(abs_lt.1 hτ).1, (abs_lt.1 hτ).2⟩ hPτ
  have hbt : b t = b τ := by
    rw [← hst]
    exact hγs.trans hb₀.symm
  refine ⟨hbt, ?_⟩
  -- transversality at that point
  obtain ⟨m₁, hm₁⟩ := b.injective_mod τ t hbt.symm
  obtain ⟨m₂, hm₂⟩ := a.injective_mod _ s hs''.symm
  rw [hm₁, hm₂, b.velocity_add_int, (a.mapDiffeomorph T).velocity_add_int]
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e ((n : ℤ) * P (L τ).2, (L τ).2) with hD
  have hpd : HasDerivAt (fun u : ℝ => (((n : ℤ) * P u, u) : ℝ × ℝ))
      ((n : ℤ) * deriv P (L τ).2, 1) (L τ).2 :=
    (((contDiff_squeezedStep hr).differentiable (by simp) _).hasDerivAt.const_mul _).prodMk
      (hasDerivAt_id' _)
  have hvγ : (a.mapDiffeomorph T).velocity (L τ).2 = D ((n : ℤ) * deriv P (L τ).2, 1) := by
    refine (hB.fibred.band.velocity_eq hpd.differentiableAt hin' ?_).trans (congrArg D hpd.deriv)
    filter_upwards [(continuous_abs.tendsto _).eventually (gt_mem_nhds hin')] with u hu
    exact (hTa u hu).symm
  have hLj : HasDerivAt (fun u => ((L u).1 + (j : ℝ), (L u).2)) (deriv L τ) τ :=
    (HasDerivAt.add_const (f := fun t => (L t).1) (j : ℝ)
      (hB.path τ ht₀').1.hasDerivAt.fst).prodMk (hd₂ τ ht₀')
  have hvb : b.velocity τ = D (deriv L τ) := by
    refine (hB.fibred.band.velocity_eq hLj.differentiableAt hin' ?_).trans ?_
    · filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2] with u hu
      rw [hB.fibred.band.apply_add_int, ← (hB.path u hu).2.1]
    · rw [← hval]
      exact congrArg D hLj.deriv
  rw [hvγ, hvb]
  refine (span_image_pair_eq_top_iff (D := D) (hB.fibred.band.bijective_mfderiv _ hin') _ _).2 ?_
  intro hz
  simp only at hz
  have : ((n : ℤ) : ℝ) * ((n : ℤ) * deriv P (L τ).2 * (deriv L τ).2 - 1 * (deriv L τ).1) = 0 := by
    rw [hz, mul_zero]
  rw [mul_sub, ← mul_assoc, ← mul_assoc, hnn, one_mul, one_mul] at this
  linarith

end IsDualBand

end Canon
