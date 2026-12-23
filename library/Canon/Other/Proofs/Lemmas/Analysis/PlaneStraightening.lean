import Canon.Other.Proofs.Lemmas.Analysis.PlaneOrbitEscape
import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Straightening a family of plane fields

A field `exp θ` on the plane, with `θ` zero outside a square, is joined to the constant field `1`
by the fields `exp (ρ s • θ)`. Flowing from a vertical line left of the square gives a smooth
family of diffeomorphisms of the plane that carry the horizontal lines to the orbits, fix
everything to the left, above and below the square, and commute with translations far to the
right.

## Main results

* `Canon.exists_planeField_straightening`: this family, with its inverse family.
-/

noncomputable section

open Complex Set Filter Function
open scoped ContDiff Topology

namespace Canon

/-- A smooth compactly supported function on the line, zero at `0` and one at `1`. -/
def parameterCutoff (s : ℝ) : ℝ :=
  s * Real.smoothTransition (s + 2) * Real.smoothTransition (3 - s)

lemma contDiff_parameterCutoff : ContDiff ℝ ∞ parameterCutoff :=
  (contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

@[simp]
lemma parameterCutoff_zero : parameterCutoff 0 = 0 := by simp [parameterCutoff]

@[simp]
lemma parameterCutoff_one : parameterCutoff 1 = 1 := by
  simp [parameterCutoff, Real.smoothTransition.one_of_one_le, show (1 : ℝ) ≤ 1 + 2 by norm_num,
    show (1 : ℝ) ≤ 3 - 1 by norm_num]

lemma parameterCutoff_of_notMem {s : ℝ} (h : s ∉ Icc (-2 : ℝ) 3) : parameterCutoff s = 0 := by
  rcases not_and_or.1 h with h | h
  · simp [parameterCutoff,
      Real.smoothTransition.zero_of_nonpos (show s + 2 ≤ 0 by linarith [not_le.1 h])]
  · simp [parameterCutoff,
      Real.smoothTransition.zero_of_nonpos (show 3 - s ≤ 0 by linarith [not_le.1 h])]

/-- A field `exp θ` with `θ` zero outside a square is straightened by a smooth family of
diffeomorphisms, joining the identity to one that carries horizontal lines to orbits. -/
theorem exists_planeField_straightening {θ : ℂ → ℂ} (hθ : ContDiff ℝ ∞ θ) {R : ℝ}
    (hθ0 : ∀ z : ℂ, R ≤ |z.re| ∨ R ≤ |z.im| → θ z = 0) :
    ∃ (g k : ℝ → ℂ → ℂ) (Q N : ℝ), ContDiff ℝ ∞ (fun p : ℝ × ℂ => g p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => k p.1 p.2) ∧ (∀ s z, k s (g s z) = z) ∧
      (∀ s z, g s (k s z) = z) ∧ (∀ z, g 0 z = z) ∧
      (∀ s, s ∉ Icc (-2 : ℝ) 3 → ∀ z, g s z = z) ∧
      (∀ s (z : ℂ), z.re ≤ -Q ∨ Q ≤ |z.im| → g s z = z) ∧
      (∀ s (z : ℂ), N ≤ z.re → ∀ u : ℝ, 0 ≤ u → g s (z + u) = g s z + u) ∧
      ∀ (z : ℂ) (u : ℝ),
        HasDerivAt (fun x : ℝ => g 1 (z + x)) (exp (θ (g 1 (z + u)))) u := by
  set ρ := parameterCutoff
  set R₁ := max R 0
  have hθ0' : ∀ z : ℂ, R₁ ≤ |z.re| ∨ R₁ ≤ |z.im| → θ z = 0 := fun z hz =>
    hθ0 z (hz.imp (le_max_left _ _).trans (le_max_left _ _).trans)
  let v : ℝ → ℂ → ℂ := fun s z => exp ((ρ s : ℂ) * θ z)
  have hv1 : ∀ s (z : ℂ), R₁ ≤ |z.re| ∨ R₁ ≤ |z.im| → v s z = 1 := fun s z hz => by
    simp [v, hθ0' z hz]
  -- the field on parameters and points
  let W : ℝ × ℂ → ℝ × ℂ := fun p => (0, v p.1 p.2)
  have hWsm : ContDiff ℝ ∞ W :=
    contDiff_const.prodMk (contDiff_exp.comp
      ((ofRealCLM.contDiff.comp (contDiff_parameterCutoff.comp contDiff_fst)).mul
        (hθ.comp contDiff_snd)))
  have hWc : HasCompactSupport fun p => W p - (0, 1) := by
    refine HasCompactSupport.intro
      (isCompact_Icc (a := (-2 : ℝ)) (b := 3) |>.prod
        ((isCompact_Icc (a := -R₁) (b := R₁)).reProdIm (isCompact_Icc (a := -R₁) (b := R₁))))
      fun p hp => ?_
    rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · simp [W, v, ρ, parameterCutoff_of_notMem hp]
    · rw [mem_reProdIm, not_and_or, mem_Icc, mem_Icc, ← abs_le, ← abs_le, not_le, not_le] at hp
      simp [W, hv1 p.1 p.2 (hp.imp le_of_lt le_of_lt)]
  have hW' : ContDiff ℝ ∞ fun p => W p - ((0 : ℝ), (1 : ℂ)) := hWsm.sub contDiff_const
  obtain ⟨κ, hκ⟩ : ∃ κ, LipschitzWith κ W := by
    obtain ⟨κ, hκ⟩ := hW'.lipschitzWith_of_hasCompactSupport hWc (by simp)
    exact ⟨κ, LipschitzWith.of_dist_le_mul fun p q => by
      simpa [dist_eq_norm] using hκ.dist_le_mul p q⟩
  obtain ⟨C, hC⟩ := hWc.exists_bound_of_continuous hW'.continuous
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hΦd⟩ := exists_smoothFlow hκ
    (L := Real.toNNReal C + ‖((0 : ℝ), (1 : ℂ))‖₊) (fun p => by
      rw [NNReal.coe_add, coe_nnnorm]
      refine (sub_le_iff_le_add.1 ((norm_sub_norm_le _ _).trans (hC p))).trans ?_
      gcongr
      exact Real.le_coe_toNNReal C) hWsm
  have hfst : ∀ u p, (Φ u p).1 = p.1 := fun u p => by
    have hd : ∀ x, HasDerivAt (fun x => (Φ x p).1) 0 x := fun x =>
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x (hΦd p x)
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
      u 0
    simpa [hΦ0] using this
  let φ : ℝ → ℝ → ℂ → ℂ := fun s u z => (Φ u (s, z)).2
  have hpair : ∀ s u z, Φ u (s, z) = (s, φ s u z) := fun s u z => Prod.ext (hfst u (s, z)) rfl
  have hφ0 : ∀ s z, φ s 0 z = z := fun s z => by simp [φ, hΦ0]
  have hφadd : ∀ s a b z, φ s (a + b) z = φ s a (φ s b z) := fun s a b z => by
    show (Φ (a + b) (s, z)).2 = _
    rw [hΦadd, hpair s b z]
  have hφd : ∀ s z u, HasDerivAt (fun x => φ s x z) (v s (φ s u z)) u := fun s z u => by
    have := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u (hΦd (s, z) u)
    rwa [hpair] at this
  have hφsm : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => φ p.1 p.2.1 p.2.2 :=
    contDiff_snd.comp (hΦ.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
  have hvL : ∀ s, LipschitzWith κ (v s) := fun s => LipschitzWith.of_dist_le_mul fun a b => by
    simpa [W, Prod.dist_eq] using hκ.dist_le_mul (s, a) (s, b)
  -- lines along which the field is constant
  have hline : ∀ s (q : ℂ) (a b : ℝ), a < 0 → 0 < b → (∀ u ∈ Ioo a b, v s (q + u) = 1) →
      ∀ u ∈ Ioo a b, φ s u q = q + u := by
    intro s q a b ha hb h
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => v s) (s := fun _ => univ)
      (fun _ _ => (hvL s).lipschitzOnWith) (t₀ := 0) ⟨ha, hb⟩
      (fun u _ => ⟨hφd s q u, mem_univ _⟩) (fun u hu => ⟨?_, mem_univ _⟩) (by simp [hφ0])
    rw [h u hu]
    simpa using (ofRealCLM.hasDerivAt (x := u)).const_add q
  set Q := R₁ + 1
  have hR₁ : 0 ≤ R₁ := le_max_right _ _
  have hleft : ∀ s (q : ℂ) (u : ℝ), q.re ≤ -Q → u ≤ 0 → φ s u q = q + u := fun s q u hq hu =>
    hline s q (u - 1) 1 (by linarith) one_pos (fun x hx => hv1 _ _ (.inl (by
      rw [le_abs]; right; simp; linarith [hx.2, show Q = R₁ + 1 from rfl])))
      u ⟨by linarith, by linarith⟩
  have hright : ∀ s (q : ℂ) (u : ℝ), Q ≤ q.re → 0 ≤ u → φ s u q = q + u := fun s q u hq hu =>
    hline s q (-1) (u + 1) (by norm_num) (by linarith) (fun x hx => hv1 _ _ (.inl (by
      rw [le_abs]; left; simp; linarith [hx.1, show Q = R₁ + 1 from rfl])))
      u ⟨by linarith, by linarith⟩
  have houter : ∀ s (q : ℂ) (u : ℝ), Q ≤ |q.im| → φ s u q = q + u := fun s q u hq =>
    hline s q (-|u| - 1) (|u| + 1) (by linarith [abs_nonneg u]) (by linarith [abs_nonneg u])
      (fun x _ => hv1 _ _ (.inr (by simp; linarith [show Q = R₁ + 1 from rfl])))
      u ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
  let start : ℂ → ℂ := fun z => (-Q : ℝ) + (z.im : ℂ) * I
  let g : ℝ → ℂ → ℂ := fun s z => φ s (z.re + Q) (start z)
  have hstart : ∀ z : ℂ, start z + ((z.re + Q : ℝ) : ℂ) = z := fun z => by
    apply Complex.ext <;> simp [start]
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => g p.1 p.2 :=
    hφsm.comp (contDiff_fst.prodMk (((reCLM.contDiff.comp contDiff_snd).add contDiff_const).prodMk
      (contDiff_const.add ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).mul
        contDiff_const))))
  have hgadd : ∀ s z (u : ℝ), g s (z + u) = φ s u (g s z) := fun s z u => by
    show φ s _ _ = φ s u (φ s _ _)
    rw [← hφadd, show start (z + u) = start z by simp [start],
      show (z + u).re + Q = u + (z.re + Q) by simp; ring]
  have hfix : ∀ s (z : ℂ), z.re ≤ -Q ∨ Q ≤ |z.im| → g s z = z := by
    rintro s z (hz | hz)
    · rw [show g s z = _ from hleft s (start z) (z.re + Q) (by simp [start]) (by linarith), hstart]
    · rw [show g s z = _ from houter s (start z) (z.re + Q) (by simpa [start] using hz), hstart]
  have htrivial : ∀ s, ρ s = 0 → ∀ z, g s z = z := fun s hs z => by
    rw [show g s z = _ from hline s (start z) (-|z.re + Q| - 1) (|z.re + Q| + 1)
      (by linarith [abs_nonneg (z.re + Q)]) (by linarith [abs_nonneg (z.re + Q)])
      (fun x _ => by simp [v, hs]) _
      ⟨by linarith [neg_abs_le (z.re + Q)], by linarith [le_abs_self (z.re + Q)]⟩, hstart]
  have hginj : ∀ s, Injective (g s) := fun s a b h => by
    have key : ∀ (z : ℂ) (c : ℝ), z.re + Q ≤ c → φ s (-c) (g s z) = z - c := fun z c hc => by
      rw [← hgadd, hfix s _ (.inl (by simp; linarith))]
      simp [sub_eq_add_neg]
    have hc := key a (max (a.re + Q) (b.re + Q)) (le_max_left _ _)
    rw [h, key b _ (le_max_right _ _)] at hc
    exact (sub_left_inj.1 hc).symm
  have hgsurj : ∀ s, Surjective (g s) := by
    intro s w
    set M := max Q w.re
    obtain ⟨u, hu, hout⟩ := exists_orbit_notMem (V := fun z => -v s z)
      (Φ := fun u z => φ s (-u) z)
      (hφsm.comp (contDiff_const.prodMk (contDiff_fst.neg.prodMk contDiff_snd))) (fun z => by
        simp [hφ0]) (fun a b z => by rw [neg_add, hφadd])
      (fun z u => by
        have := (hφd s z (-u)).scomp u (hasDerivAt_neg u)
        rw [neg_smul, one_smul] at this
        exact this)
      (θ := fun z => (ρ s : ℂ) * θ z + (Real.pi : ℂ) * I)
      ((continuous_const.mul hθ.continuous).add continuous_const)
      (fun z => by simp [v, exp_add, exp_pi_mul_I])
      ((isCompact_Icc (a := -Q) (b := M)).reProdIm (isCompact_Icc (a := -Q) (b := Q))) w
    set q := φ s (-u) w
    have hback : φ s u q = w := by rw [← hφadd, add_neg_cancel, hφ0]
    rw [mem_reProdIm, not_and_or, mem_Icc, mem_Icc, not_and_or, ← abs_le, not_le, not_le,
      not_le] at hout
    rcases hout with (h | h) | h
    · exact ⟨q + u, by rw [hgadd, hfix s q (.inl h.le), hback]⟩
    · have := congrArg Complex.re ((hright s q u ((le_max_left _ _).trans h.le) hu).symm.trans
        hback)
      simp at this
      linarith [le_max_right Q w.re]
    · exact ⟨q + u, by rw [hgadd, hfix s q (.inr h.le), hback]⟩
  -- the inverse family is smooth
  let k : ℝ → ℂ → ℂ := fun s => invFun (g s)
  have hkg : ∀ s z, k s (g s z) = z := fun s => leftInverse_invFun (hginj s)
  have hgk : ∀ s z, g s (k s z) = z := fun s => rightInverse_invFun (hgsurj s)
  have hk : ContDiff ℝ ∞ fun p : ℝ × ℂ => k p.1 p.2 := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    set c := (k p.1 p.2).re + Q + 1
    let T : ℝ × ℂ → ℂ := fun p => φ p.1 (-c) p.2
    have hT : ContDiff ℝ ∞ T :=
      hφsm.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have hp : T p = k p.1 p.2 - c := by
      show φ p.1 (-c) p.2 = _
      conv_lhs => rw [← hgk p.1 p.2]
      rw [← hgadd, hfix p.1 _ (.inl (by simp [c]; linarith))]
      simp [sub_eq_add_neg]
    refine ((hT.add (contDiff_const (c := (c : ℂ)))).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hT.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_lt continuous_re continuous_const).mem_nhds
        (show (T p).re < -Q by rw [hp]; simp [c]; linarith))] with q hq
    refine hginj q.1 ?_
    rw [hgk, hgadd, hfix q.1 (T q) (.inl hq.le), ← hφadd, add_neg_cancel, hφ0]
  -- far to the right
  have hexit : ∀ s y : ℝ, ∃ n : ℕ, Q < (g s ((n : ℝ) + (y : ℂ) * I)).re := by
    intro s y
    suffices ∃ z : ℂ, z.im = y ∧ Q < (g s z).re by
      obtain ⟨z, hz, hlt⟩ := this
      obtain ⟨n, hn⟩ := exists_nat_ge z.re
      refine ⟨n, ?_⟩
      rw [show ((n : ℝ) : ℂ) + (y : ℂ) * I = z + ((n - z.re : ℝ) : ℂ) by
        apply Complex.ext <;> simp [hz], hgadd, hright s _ _ hlt.le (by linarith)]
      simp
      linarith
    rcases le_or_gt Q |y| with hy | hy
    · exact ⟨((Q + 1 : ℝ) : ℂ) + y * I, by simp, by rw [hfix s _ (.inr (by simpa using hy))]; simp⟩
    obtain ⟨u, hu, hout⟩ := exists_orbit_notMem (V := v s) (Φ := φ s)
      (hφsm.comp (contDiff_const.prodMk contDiff_id)) (hφ0 s) (hφadd s) (hφd s)
      (θ := fun z => (ρ s : ℂ) * θ z) (continuous_const.mul hθ.continuous) (fun z => rfl)
      ((isCompact_Icc (a := -Q - 1) (b := Q)).reProdIm (isCompact_Icc (a := -Q) (b := Q)))
      (((-Q : ℝ) : ℂ) + (y : ℂ) * I)
    set z : ℂ := ((-Q + u : ℝ) : ℂ) + (y : ℂ) * I
    have hz : g s z = φ s u (((-Q : ℝ) : ℂ) + (y : ℂ) * I) := by
      rw [show z = (((-Q : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) by
        apply Complex.ext <;> simp [z], hgadd, hfix s _ (.inl (by simp))]
    rw [← hz, mem_reProdIm, not_and_or, mem_Icc, mem_Icc, not_and_or, ← abs_le, not_le, not_le,
      not_le] at hout
    have hsame : (g s z).re ≤ -Q ∨ Q ≤ |(g s z).im| → g s z = z := fun h =>
      hginj s (hfix s _ h)
    refine ⟨z, by simp [z], ?_⟩
    rcases hout with (h | h) | h
    · rw [hsame (.inl (by linarith))] at h
      simp [z] at h
      linarith
    · exact h
    · rw [hsame (.inr h.le)] at h
      simp [z] at h
      linarith
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ p ∈ Icc (-2 : ℝ) 3 ×ˢ Icc (-Q) Q,
      Q < (g p.1 ((N₀ : ℝ) + (p.2 : ℂ) * I)).re := by
    let O : ℕ → Set (ℝ × ℝ) := fun n => {p | Q < (g p.1 ((n : ℝ) + (p.2 : ℂ) * I)).re}
    have hmono : Monotone O := fun m n hmn p (hp : Q < _) => by
      show Q < (g p.1 ((n : ℝ) + (p.2 : ℂ) * I)).re
      have h : (0 : ℝ) ≤ n - m := sub_nonneg.2 (Nat.cast_le.2 hmn)
      rw [show ((n : ℝ) : ℂ) + (p.2 : ℂ) * I =
        ((m : ℝ) + (p.2 : ℂ) * I) + ((n - m : ℝ) : ℂ) by push_cast; ring, hgadd,
        hright _ _ _ hp.le h]
      simp only [add_re, ofReal_re]
      linarith
    exact (isCompact_Icc.prod isCompact_Icc).elim_directed_cover O
      (fun n => isOpen_lt continuous_const (continuous_re.comp (hg.continuous.comp
        (continuous_fst.prodMk (continuous_const.add
          ((continuous_ofReal.comp continuous_snd).mul continuous_const))))))
      (fun p _ => mem_iUnion.2 (hexit p.1 p.2)) hmono.directed_le
  set N := max (N₀ : ℝ) (Q + 1)
  refine ⟨g, k, Q, N, hg, hk, hkg, hgk, htrivial 0 parameterCutoff_zero,
    fun s hs => htrivial s (parameterCutoff_of_notMem hs), hfix, fun s z hz u hu => ?_,
    fun z u => ?_⟩
  · rw [hgadd]
    refine hright s _ u ?_ hu
    by_cases hs : s ∈ Icc (-2 : ℝ) 3
    · rcases le_or_gt Q |z.im| with hi | hi
      · rw [hfix s z (.inr hi)]
        linarith [le_max_right (N₀ : ℝ) (Q + 1)]
      · have h : Q < (g s ((N₀ : ℝ) + (z.im : ℂ) * I)).re := hN₀ (s, z.im) ⟨hs, abs_le.1 hi.le⟩
        have h0 : (0 : ℝ) ≤ z.re - N₀ := by linarith [le_max_left (N₀ : ℝ) (Q + 1)]
        rw [show z = ((N₀ : ℝ) + (z.im : ℂ) * I) + ((z.re - N₀ : ℝ) : ℂ) by
          apply Complex.ext <;> simp, hgadd, hright s _ _ h.le h0]
        simp only [add_re, ofReal_re]
        linarith
    · rw [htrivial s (parameterCutoff_of_notMem hs)]
      linarith [le_max_right (N₀ : ℝ) (Q + 1)]
  · rw [show (fun x : ℝ => g 1 (z + x)) = fun x => φ 1 x (g 1 z) from
      funext fun x => hgadd 1 z x, hgadd]
    simpa [v, ρ] using hφd 1 (g 1 z) u

end Canon
