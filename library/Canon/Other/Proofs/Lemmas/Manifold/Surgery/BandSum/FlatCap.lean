import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveSegment
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Cap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.SideChart

/-!
# Caps from loops in a band

A loop that in a chart runs up the side `x = -1` of a band to the height `y = -9/16`, stays above
it in the lower half of the band and leaves down the side `x = 1` is there the image of a cap.

## Main results

* `Canon.IsBandChart.exists_isBandCap`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace IsBandChart

variable {ψ : E3 → E3}

/-- A straight segment along the sides of a band, seen through the chart. -/
lemma contDiff_comp_line (hψ : IsBandChart ψ) (x p m : ℝ) :
    ContDiff ℝ ∞ fun u : ℝ => ψ !₂[x, p + m * u, 0] := by
  refine hψ.smooth.comp (contDiff_euclidean.2 fun k => ?_)
  fin_cases k
  exacts [contDiff_const, contDiff_const.add (contDiff_const.mul contDiff_id), contDiff_const]

/-- Such a segment is regular. -/
lemma deriv_comp_line_ne_zero (hψ : IsBandChart ψ) (x p : ℝ) {m : ℝ} (hm : m ≠ 0) (u : ℝ) :
    deriv (fun u : ℝ => ψ !₂[x, p + m * u, 0]) u ≠ 0 := by
  have hl : (fun u : ℝ => (!₂[x, p + m * u, 0] : E3)) =
      fun u => !₂[x, p, 0] + u • (m • EuclideanSpace.single 1 (1 : ℝ)) := by
    funext u
    ext k
    fin_cases k <;> simp [mul_comm]
  have h : HasDerivAt (fun u : ℝ => (!₂[x, p + m * u, 0] : E3))
      (m • EuclideanSpace.single 1 (1 : ℝ)) u := by
    rw [hl]
    simpa using ((hasDerivAt_id u).smul_const
      (m • EuclideanSpace.single 1 (1 : ℝ))).const_add (!₂[x, p, 0] : E3)
  show deriv (ψ ∘ fun u : ℝ => (!₂[x, p + m * u, 0] : E3)) u ≠ 0
  rw [((hψ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u h).deriv]
  intro h0
  have := hψ.deriv_injective _ (h0.trans (map_zero _).symm)
  simp [hm] at this

/-- Such a segment has no double point. -/
lemma injective_comp_line (hψ : IsBandChart ψ) (x p : ℝ) {m : ℝ} (hm : m ≠ 0) :
    Injective fun u : ℝ => ψ !₂[x, p + m * u, 0] := fun u v h => by
  simpa [hm] using congrArg (fun q : E3 => q 1) (hψ.injective h)

/-- A loop that runs in the chart along the sides of a band below `y = -9/16` and between them
stays in the flat part `-9/16 ≤ y ≤ -1/2` is there traced by a cap. -/
theorem exists_isBandCap (hψ : IsBandChart ψ) {β : ℝ → E3} (hβ : ContDiff ℝ ∞ β)
    (hp : Periodic β 1) (hd : ∀ t, deriv β t ≠ 0) (hi : ∀ s t, β s = β t → ∃ k : ℤ, t = s + k)
    {x y z w : ℝ} (hxy : x < y) (hyz : y < z) (hzw : z < w) (hwx : w < x + 1)
    (hy : β y = ψ !₂[-1, -(9 / 16), 0]) (hz : β z = ψ !₂[1, -(9 / 16), 0])
    (hleft : ∀ r ∈ Ico (-1 : ℝ) (-(9 / 16)), ψ !₂[-1, r, 0] ∈ β '' Ioo x y)
    (hright : ∀ r ∈ Ico (-1 : ℝ) (-(9 / 16)), ψ !₂[1, r, 0] ∈ β '' Ioo z w)
    (hmid : ∀ t ∈ Icc y z, ∃ q : E3,
      |q 0| ≤ 2 ∧ -(9 / 16) ≤ q 1 ∧ q 1 ≤ -(1 / 2) ∧ q 2 = 0 ∧ ψ q = β t) :
    ∃ c : ℝ → E3, IsBandCap c ∧ ∀ u ∈ Ico (0 : ℝ) (1 / 16), ψ (c u) ∈ range β := by
  set L : ℝ → E3 := fun u => !₂[-1, -1 + 16 * u, 0]
  set R' : ℝ → E3 := fun u => !₂[1, 0 + -16 * u, 0]
  -- the parameters along the two sides
  obtain ⟨ρa, sa, pa, ea, xa, ha⟩ := exists_increasing_param hβ hp hd hi
    (hψ.contDiff_comp_line (-1) (-1) 16) (a := 0) (b := 7 / 256) (by norm_num)
    (fun u _ => hψ.deriv_comp_line_ne_zero (-1) (-1) (by norm_num) u)
    (hψ.injective_comp_line (-1) (-1) (by norm_num)).injOn (x := x) (by linarith)
    (by rw [hy]; norm_num) fun u hu => hleft _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hneg : ∀ t, deriv (fun t => β (-t)) t = -deriv β (-t) := fun t => deriv_comp_neg ..
  obtain ⟨ρ', s', p', e', z', h'⟩ := exists_increasing_param (γ := fun t => β (-t))
    (hβ.comp contDiff_neg)
    (fun t => by
      show β (-(t + 1)) = β (-t)
      rw [← hp (-(t + 1))]
      ring_nf)
    (fun t => by rw [hneg]; exact neg_ne_zero.2 (hd _))
    (fun s t e => by
      obtain ⟨k, hk⟩ := hi _ _ e
      exact ⟨-k, by push_cast; linarith⟩)
    (hψ.contDiff_comp_line 1 (-(1 : ℝ) - 9 / 16) 16) (a := 9 / 256) (b := 16 / 256)
    (by norm_num) (fun u _ => hψ.deriv_comp_line_ne_zero 1 _ (by norm_num) u)
    (hψ.injective_comp_line 1 _ (by norm_num)).injOn (x := -w)
    (y := -z) (by linarith) (by simp only [neg_neg, hz]; norm_num)
    (fun u hu => by
      obtain ⟨t, ht, e⟩ := hright (-1 - 9 / 16 + 16 * u)
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using e⟩)
  set ρb : ℝ → ℝ := fun u => -ρ' (25 / 256 - u)
  have sb : ContDiff ℝ ∞ ρb := (s'.comp (contDiff_const.sub contDiff_id)).neg
  have pb : ∀ u, 0 < deriv ρb u := fun u => by
    have h := ((s'.differentiable (by simp) _).hasDerivAt.comp_const_sub (25 / 256) u).fun_neg
    rw [neg_neg] at h
    exact h.deriv ▸ p' _
  have eb : ρb (9 / 256) = z := by
    norm_num at e'
    norm_num [ρb, e']
  have wb : ρb (16 / 256) < w := by
    have : ρb (16 / 256) = -ρ' (9 / 256) := by norm_num [ρb]
    linarith
  have hb : ∀ u ∈ Icc (9 / 256 : ℝ) (16 / 256), β (ρb u) = ψ (R' u) := fun u hu =>
    (h' (25 / 256 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).trans (congrArg ψ (by
      ext k
      fin_cases k <;> simp [R']
      ring))
  have ma := strictMono_of_deriv_pos pa
  have mb := strictMono_of_deriv_pos pb
  -- one parameter for the whole cap
  obtain ⟨h, sh, hha, hhb, ph⟩ := exists_increasing_germs (f := ρa) (g := ρb)
    (a := 3 / 128) (b := 5 / 128) (by norm_num) isOpen_univ (mem_univ _) sa.contDiffOn
    isOpen_univ (mem_univ _) sb.contDiffOn (pa _) (pb _)
    (by linarith [ma (show (3 / 128 : ℝ) < 7 / 256 by norm_num),
      mb (show (9 / 256 : ℝ) < 5 / 128 by norm_num)])
  set R : ℝ → ℝ := fun u => if u ≤ 3 / 128 then ρa u else if u ≤ 5 / 128 then h u else ρb u
  have hR1 : ∀ {u}, u < 5 / 128 → R =ᶠ[𝓝 u] fun v => if v ≤ 3 / 128 then ρa v else h v :=
    fun hu => by
      filter_upwards [Iio_mem_nhds hu] with v hv
      simp [R, (show v ≤ 5 / 128 from le_of_lt hv)]
  have hR2 : ∀ {u}, 3 / 128 < u → R =ᶠ[𝓝 u] fun v => if v ≤ 5 / 128 then h v else ρb v :=
    fun hu => by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      simp [R, not_le.2 (show 3 / 128 < v from hv)]
  have sR : ContDiff ℝ ∞ R := contDiff_iff_contDiffAt.2 fun u => by
    rcases lt_or_ge u (5 / 128) with hu | hu
    · exact (contDiff_ite_le sa sh hha.symm).contDiffAt.congr_of_eventuallyEq (hR1 hu)
    · exact (contDiff_ite_le sh sb hhb).contDiffAt.congr_of_eventuallyEq
        (hR2 (by linarith))
  have pR : ∀ u, 0 < deriv R u := fun u => by
    rcases lt_trichotomy u (3 / 128) with hu | rfl | hu
    · have : R =ᶠ[𝓝 u] ρa := by
        filter_upwards [Iio_mem_nhds hu] with v hv
        simp [R, (show v ≤ 3 / 128 from le_of_lt hv)]
      exact this.deriv_eq ▸ pa u
    · have : R =ᶠ[𝓝 (3 / 128)] ρa := by
        filter_upwards [hR1 (show (3 / 128 : ℝ) < 5 / 128 by norm_num), hha] with v hv hv'
        rw [hv]
        split_ifs
        exacts [rfl, hv']
      exact this.deriv_eq ▸ pa _
    rcases lt_trichotomy u (5 / 128) with hu' | rfl | hu'
    · have : R =ᶠ[𝓝 u] h := by
        filter_upwards [hR2 hu, Iio_mem_nhds hu'] with v hv hv'
        rw [hv, if_pos (le_of_lt hv')]
      exact this.deriv_eq ▸ ph u ⟨hu.le, hu'.le⟩
    · have : R =ᶠ[𝓝 (5 / 128)] ρb := by
        filter_upwards [hR2 hu, hhb] with v hv hv'
        rw [hv]
        split_ifs
        exacts [hv', rfl]
      exact this.deriv_eq ▸ pb _
    · have : R =ᶠ[𝓝 u] ρb := by
        filter_upwards [hR2 hu, Ioi_mem_nhds hu'] with v hv hv'
        rw [hv, if_neg (not_le.2 (show 5 / 128 < v from hv'))]
      exact this.deriv_eq ▸ pb u
  have mR := strictMono_of_deriv_pos pR
  have hRa : R (3 / 128) = ρa (3 / 128) := by simp [R]
  have hRb : R (5 / 128) = ρb (5 / 128) := by norm_num [R, hhb.eq_of_nhds]
  -- the cap
  set c : ℝ → E3 := fun u =>
    if u ≤ 3 / 128 then L u else if u ≤ 5 / 128 then invFun ψ (β (R u)) else R' u
  have hpoint : ∀ u ∈ Icc (3 / 128 : ℝ) (5 / 128), ∃ q : E3,
      |q 0| ≤ 2 ∧ -(5 / 8) ≤ q 1 ∧ q 1 ≤ -(1 / 2) ∧ q 2 = 0 ∧ ψ q = β (R u) := fun u hu => by
    have l0 : ρa (3 / 128) ≤ R u := hRa ▸ mR.monotone hu.1
    have l1 : R u ≤ ρb (5 / 128) := hRb ▸ mR.monotone hu.2
    rcases le_total (R u) y with hy' | hy'
    · obtain ⟨v, hv, e⟩ := intermediate_value_Icc (show (3 / 128 : ℝ) ≤ 7 / 256 by norm_num)
        sa.continuous.continuousOn (show R u ∈ Icc (ρa (3 / 128)) (ρa (7 / 256)) from
          ⟨l0, ea.symm ▸ hy'⟩)
      refine ⟨L v, ?_, ?_, ?_, by simp [L], (ha v ⟨by linarith [hv.1], hv.2⟩).symm.trans
        (congrArg β e)⟩ <;> simp [L] <;> linarith [hv.1, hv.2]
    rcases le_total (R u) z with hz' | hz'
    · obtain ⟨q, q0, q1, q1', q2, e⟩ := hmid (R u) ⟨hy', hz'⟩
      exact ⟨q, q0, by linarith, q1', q2, e⟩
    · obtain ⟨v, hv, e⟩ := intermediate_value_Icc (show (9 / 256 : ℝ) ≤ 5 / 128 by norm_num)
        sb.continuous.continuousOn (show R u ∈ Icc (ρb (9 / 256)) (ρb (5 / 128)) from
          ⟨eb.symm ▸ hz', l1⟩)
      refine ⟨R' v, ?_, ?_, ?_, by simp [R'],
        (hb v ⟨hv.1, by linarith [hv.2]⟩).symm.trans (congrArg β e)⟩ <;>
        simp [R'] <;> linarith [hv.1, hv.2]
  have hinv : ∀ q, invFun ψ (ψ q) = q := leftInverse_invFun hψ.injective
  have hc : ∀ u ∈ Icc (0 : ℝ) (1 / 16), c u = invFun ψ (β (R u)) ∧ ψ (c u) = β (R u) :=
    fun u hu => by
      rcases le_or_gt u (3 / 128) with h3 | h3
      · simp only [c, R, h3, if_true, ha u ⟨hu.1, by linarith⟩, hinv]
        exact ⟨rfl, rfl⟩
      rcases le_or_gt u (5 / 128) with h5 | h5
      · obtain ⟨q, -, -, -, -, e⟩ := hpoint u ⟨h3.le, h5⟩
        simp only [c, not_le.2 h3, h5, if_true, if_false, ← e, hinv]
        exact ⟨trivial, trivial⟩
      · simp only [c, R, not_le.2 h3, not_le.2 h5, if_false,
          hb u ⟨by linarith, by linarith [hu.2]⟩, hinv]
        exact ⟨trivial, trivial⟩
  have hnear : ∀ {u}, u ∈ Ioo (0 : ℝ) (1 / 16) →
      c =ᶠ[𝓝 u] (fun v => invFun ψ (β (R v))) ∧ (ψ ∘ c) =ᶠ[𝓝 u] β ∘ R := fun hu => by
    constructor <;> filter_upwards [Icc_mem_nhds hu.1 hu.2] with v hv
    exacts [(hc v hv).1, (hc v hv).2]
  have hline : ∀ {u : ℝ}, u < 3 / 128 → c =ᶠ[𝓝 u] L := fun hu => by
    filter_upwards [Iio_mem_nhds hu] with v hv
    simp [c, (show v ≤ 3 / 128 from le_of_lt hv)]
  have hline' : ∀ {u : ℝ}, 5 / 128 < u → c =ᶠ[𝓝 u] R' := fun hu => by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hv' : 5 / 128 < v := hv
    simp [c, not_le.2 hv', not_le.2 (show 3 / 128 < v by linarith)]
  have sc : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun u => by
    have hlineD : ∀ x p m : ℝ, ContDiff ℝ ∞ fun u : ℝ => (!₂[x, p + m * u, 0] : E3) :=
      fun x p m => contDiff_euclidean.2 fun k => by
        fin_cases k
        exacts [contDiff_const, contDiff_const.add (contDiff_const.mul contDiff_id),
          contDiff_const]
    rcases lt_or_ge u (3 / 128) with h3 | h3
    · exact (hlineD _ _ _).contDiffAt.congr_of_eventuallyEq (hline h3)
    rcases lt_or_ge (5 / 128) u with h5 | h5
    · exact (hlineD _ _ _).contDiffAt.congr_of_eventuallyEq (hline' h5)
    have hu : u ∈ Ioo (0 : ℝ) (1 / 16) := ⟨by linarith, by linarith⟩
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hnear hu).1
    have e := (hc u ⟨hu.1.le, hu.2.le⟩).2
    have hi' := hψ.contDiffAt_invFun (c u)
    rw [e] at hi'
    exact hi'.comp u (hβ.comp sR).contDiffAt
  refine ⟨c, ⟨sc, fun u h0 => ?_, fun u hu => ?_, fun u hu => ?_, fun u => ?_, fun u hu => ?_,
    fun u hu v hv e => ?_⟩, fun u hu => ?_⟩
  · have hl : ∀ x p m : ℝ, m ≠ 0 → c =ᶠ[𝓝 u] (fun v : ℝ => !₂[x, p + m * v, 0]) → False :=
      fun x p m hm he => by
        refine hψ.deriv_comp_line_ne_zero x p hm u ?_
        have := (hψ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
          (sc.differentiable (by simp) u).hasDerivAt
        rw [h0, map_zero] at this
        exact (this.congr_of_eventuallyEq (he.fun_comp ψ).symm).deriv
    rcases lt_or_ge u (3 / 128) with h3 | h3
    · exact hl _ _ _ (by norm_num) (hline h3)
    rcases lt_or_ge (5 / 128) u with h5 | h5
    · exact hl _ _ _ (by norm_num) (hline' h5)
    have hu : u ∈ Ioo (0 : ℝ) (1 / 16) := ⟨by linarith, by linarith⟩
    have h1 := (hψ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (sc.differentiable (by simp) u).hasDerivAt
    rw [h0, map_zero] at h1
    have h2 := (hβ.differentiable (by simp) (R u)).hasDerivAt.scomp u
      (sR.differentiable (by simp) u).hasDerivAt
    exact smul_ne_zero (pR u).ne' (hd _)
      ((h1.congr_of_eventuallyEq (hnear hu).2.symm).unique h2).symm
  · simp only [c, hu, if_true, L]
    ext k
    fin_cases k <;> simp
    ring
  · rcases hu.eq_or_lt with rfl | h5
    · rw [(hc _ ⟨by norm_num, by norm_num⟩).1, hRb, hb _ ⟨by norm_num, by norm_num⟩, hinv]
      ext k
      fin_cases k <;> simp [R']
    · simp only [c, not_le.2 h5, not_le.2 (show 3 / 128 < u by linarith), if_false, R']
      ext k
      fin_cases k <;> simp
  · rcases le_or_gt u (3 / 128) with h3 | h3
    · simp [c, h3, L]
    rcases le_or_gt u (5 / 128) with h5 | h5
    · obtain ⟨q, -, -, -, q2, e⟩ := hpoint u ⟨h3.le, h5⟩
      simp only [c, not_le.2 h3, h5, if_true, if_false, ← e, hinv, q2]
    · simp [c, not_le.2 h3, not_le.2 h5, R']
  · obtain ⟨u0, u1⟩ := hu
    rcases le_or_gt u (3 / 128) with h3 | h3
    · simp only [c, h3, if_true, L, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by norm_num, by linarith, by linarith, fun _ => trivial⟩
    rcases le_or_gt u (5 / 128) with h5 | h5
    · obtain ⟨q, q0, q1, q1', -, e⟩ := hpoint u ⟨h3.le, h5⟩
      simp only [c, not_le.2 h3, h5, if_true, if_false, ← e, hinv]
      exact ⟨q0, by linarith, q1', fun h => by linarith⟩
    · simp only [c, not_le.2 h3, not_le.2 h5, if_false, R', PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by norm_num, by linarith, by linarith, fun h => by linarith⟩
  · have hu' : u ∈ Icc (0 : ℝ) (1 / 16) := Ico_subset_Icc_self hu
    have hv' : v ∈ Icc (0 : ℝ) (1 / 16) := Ico_subset_Icc_self hv
    have e' : β (R u) = β (R v) := by rw [← (hc u hu').2, ← (hc v hv').2, e]
    obtain ⟨k, hk⟩ := hi _ _ e'
    have b0 : ∀ {s}, s ∈ Icc (0 : ℝ) (1 / 16) → x < R s ∧ R s < w := fun {s} hs => by
      have h0 : R 0 = ρa 0 := by norm_num [R]
      have h1 : R (1 / 16) = ρb (16 / 256) := by norm_num [R]
      exact ⟨lt_of_lt_of_le (h0 ▸ xa) (mR.monotone hs.1),
        lt_of_le_of_lt (mR.monotone hs.2) (h1 ▸ wb)⟩
    obtain ⟨a0, a1⟩ := b0 hu'
    obtain ⟨c0, c1⟩ := b0 hv'
    have k0 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
    have k1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    rw [show k = 0 by omega, Int.cast_zero, add_zero] at hk
    exact (mR.injective hk).symm
  · exact ⟨R u, (hc u (Ico_subset_Icc_self hu)).2.symm⟩

end IsBandChart

end Canon

end
