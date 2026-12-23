/-
The standing strips of the ribbons of a crossing and of its smoothings.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.CrossingTransport
import Canon.Lemmas.Skein.RibbonSurgery.SmoothingPieces

/-!
# The standing strips of the ribbons of a crossing and of its smoothings

The two ribbons of a crossing and the two ribbons of each of its smoothings, run through by
changes of speed inside the ball of a chart, are standing strips of that chart: the direction of
a ribbon of the crossing keeps its angle, and the direction of a turning ribbon turns by a
quarter, at a point where the rounded absolute value has the slope `u` by the angle
`π / 4 + arctan u`.  So the matrices of these strips satisfy the relation of a crossing.

## Main definitions and statements

* `Skein.RogerYang.Classical.ballStrip`, `Skein.RogerYang.Classical.ballLen`: the strip of a
  ribbon in the ball and its length.
* `Skein.RogerYang.Classical.stripMatrix_ballStrip_crossing`: **the relation of the ribbons of a
  crossing and of its smoothings**.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller FundamentalGroup Skein.FrameSign
open Skein.RibbonSurgery Skein.RibbonSurgery.SmoothingPieces

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {U : Type*} [TopologicalSpace U]
  [IsManifold (𝓡 2) ∞ Sbar] {ι : U → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → U} {Γ : Subgroup SL(2, ℝ)} {σ : Sbar → ℍ}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {e : ℝ}

/-- The strip of the ribbon `r` of the pairing `G` in the ball. -/
def ballStrip (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (e : ℝ) (G : PortPairing)
    (θ : Fin 2 → ℝ → ℝ) (r : Fin 2) (q : ℝ × ℝ) : Sbar × ℝ :=
  φ (G.ribbon r (θ r q.1, e * q.2))

/-- The length of the strip of the ribbon `r`. -/
abbrev ballLen (lam : Fin 4 → ℝ) (G : PortPairing) (r : Fin 2) : ℝ :=
  9 * (lam (G.port r false) + lam (G.port r true)) / 4

/-- The hill function is flat outside `[-1, 1]`. -/
private theorem deriv_hill_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : deriv hill x = 0 := by
  have h : hill =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hx)
      fun y hy => hill_of_one_le (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

section Strips

variable (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
  (hφ : IsImmersedBall ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ) (he : |e| = 1)
  (hV : ∀ q ∈ standardBall, (φ q).1 ∈ range ι) {lam : Fin 4 → ℝ} (hlam : ∀ d, 0 < lam d)
include hτ hφ he hV hlam

omit [TopologicalSpace U] in
/-- A ribbon whose derivative is a positive multiple of a direction of continuous angle and
slope, horizontal at the two ports, is a standing strip between the data of these directions. -/
theorem isStandingStrip_ballStrip {G : PortPairing} {θ : Fin 2 → ℝ → ℝ} {r : Fin 2}
    (hθ : IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    {R : ℝ → EuclideanSpace ℝ (Fin 3)} {s α h : ℝ → ℝ} (hs : ∀ u, 0 < s u)
    (hα : Continuous α) (hh : Continuous h)
    (hR : ∀ u v, G.ribbon r (u, v) = R u + v • !₂[0, 0, 1 / 4])
    (hR' : ∀ u, HasDerivAt R (s u • standingDir (α u) (h u)) u)
    (h0 : h (-(9 / 4)) = 0) (h1 : h (9 / 4) = 0) :
    IsStandingStrip ι j N φ e (ballStrip φ e G θ r) (ballLen lam G r)
      (portDatum (G.port r false) (α (-(9 / 4)))) (portDatum (G.port r true) (α (9 / 4))) := by
  have hℓ : 0 < ballLen lam G r := by
    have := hlam (G.port r false)
    have := hlam (G.port r true)
    positivity
  let P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => G.ribbon r (θ r q.1, e * q.2)
  let D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun z => (deriv (θ r) z.1 •
    ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hP : ContDiff ℝ ∞ P :=
    (G.contDiff r).comp
      ((hθ.contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  have hθ' : ∀ x, HasDerivAt (θ r) (deriv (θ r) x) x := fun x =>
    (hθ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  have hD : ∀ z, HasFDerivAt P ((fderiv ℝ (G.ribbon r) (θ r z.1, e * z.2)).comp (D z)) z :=
    fun z => (((G.contDiff r).differentiable (by simp)).differentiableAt.hasFDerivAt).comp z
      (((hθ' z.1).comp_hasFDerivAt z hasFDerivAt_fst).prodMk (hasFDerivAt_snd.const_mul e))
  have hball : ∀ z ∈ Icc 0 (ballLen lam G r) ×ˢ Icc (-1 : ℝ) 1, P z ∈ standardBall := by
    intro z hz
    have h2 : e * z.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
      rw [abs_mul, he, one_mul]
      exact abs_le.2 hz.2)
    obtain ⟨hl, hr⟩ := hθ.mem_Icc (hlam _) (hlam _) hz.1
    exact (G.mem_standardBall_iff r _ _ h2).2 (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨⟨hℓ, (hφ.contMDiff.comp hP.contMDiff).contMDiffOn, fun z hz => ?_,
    fun z hz => hV _ (hball z hz), fun x _ t _ => hφ.notMem_boundary _⟩,
    fun x => (P (x, 0), α (θ r x), h (θ r x)), ?_, ?_, ?_, fun x hx => ?_⟩
  · have hu := uniqueMDiffOn_rect hℓ z hz
    have hPm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) P z :=
      (hD z).differentiableAt.mdifferentiableAt
    have hφm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ (P z) :=
      hφ.contMDiff.mdifferentiableAt (by simp)
    rw [show ballStrip φ e G θ r = φ ∘ P from rfl,
      mfderivWithin_eq_mfderiv hu (hφm.comp z hPm), mfderiv_comp z hφm hPm, mfderiv_eq_fderiv,
      (hD z).fderiv]
    refine (hφ.injective_mfderiv _).comp ((G.injective_fderiv r _).comp fun v w hvw => ?_)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hvw
    exact Prod.ext (mul_left_cancel₀ (hθ.deriv_pos z.1).ne' e1)
      (mul_left_cancel₀ (abs_ne_zero.1 (by rw [he]; exact one_ne_zero)) e2)
  · exact ((hP.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
      ((hα.comp hθ.contDiff.continuous).prodMk (hh.comp hθ.contDiff.continuous))).continuousOn
  · simp only [portDatum, P, hθ.apply_zero (hlam _), h0, mul_zero,
      G.of_le r (-(9 / 4)) 0 (by norm_num), neg_neg]
  · simp only [portDatum, P, hθ.apply_len (hlam _), h1, mul_zero,
      G.of_ge r (9 / 4) 0 (by norm_num)]
  · refine ⟨hball _ (mk_zero_mem_rect hx), rfl, ?_⟩
    have hPeq : P = fun q => R (θ r q.1) + (e * q.2) • !₂[0, 0, 1 / 4] := funext fun q => hR _ _
    have hd : HasFDerivAt P ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (deriv (θ r) x • s (θ r x) • standingDir (α (θ r x)) (h (θ r x))) +
        (e • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight !₂[0, 0, 1 / 4]) (x, 0) := by
      rw [hPeq]
      have hA : HasFDerivAt ((R ∘ θ r) ∘ Prod.fst) _ ((x, 0) : ℝ × ℝ) :=
        (((hR' (θ r x)).scomp x (hθ' x)).hasFDerivAt).comp ((x, 0) : ℝ × ℝ) hasFDerivAt_fst
      exact (hA.congr_fderiv (by ext <;> simp)).add
        ((hasFDerivAt_snd.const_mul e).smul_const _)
    refine stripFrame_eq_standingFrame hτ hφ.contMDiff hℓ (fun z _ => rfl) hx
      (s := deriv (θ r) x * s (θ r x)) (mul_pos (hθ.deriv_pos x) (hs _)) hd.differentiableAt ?_ ?_
    · rw [hd.fderiv]
      simp [smul_smul]
    · rw [hd.fderiv]
      ext k
      fin_cases k <;> simp [div_eq_mul_inv]

omit [TopologicalSpace U] in
/-- The upper ribbon of the crossing keeps the angle `π`. -/
theorem isStandingStrip_straight_zero {θ : Fin 2 → ℝ → ℝ}
    (hθ : IsSpeedChange (lam (PortPairing.straight.port 0 false))
      (lam (PortPairing.straight.port 0 true)) (θ 0)) :
    IsStandingStrip ι j N φ e (ballStrip φ e PortPairing.straight θ 0)
      (ballLen lam PortPairing.straight 0) (portDatum 0 Real.pi) (portDatum 2 Real.pi) := by
  refine isStandingStrip_ballStrip hτ hφ he hV hlam hθ
    (R := fun u => (-u) • !₂[1, 0, 0] + hill (-u) • !₂[0, 0, 1]) (s := fun _ => 1)
    (α := fun _ => Real.pi) (h := fun u => -deriv hill (-u)) (fun _ => one_pos) continuous_const
    ((contDiff_hill.continuous_deriv (by simp)).comp continuous_neg).neg (fun u v => ?_)
    (fun u => ?_) ?_ ?_
  · change overRibbon (-u, v) = _
    ext k
    fin_cases k <;> simp [overRibbon, div_eq_mul_inv]
  · refine (((hasDerivAt_neg u).smul_const _).add
      ((((contDiff_hill.differentiable (by simp)).differentiableAt.hasDerivAt).comp u
        (hasDerivAt_neg u)).smul_const _)).congr_deriv ?_
    ext k
    fin_cases k <;> simp [standingDir]
  · exact neg_eq_zero.2 (deriv_hill_of_one_lt_abs (by norm_num))
  · exact neg_eq_zero.2 (deriv_hill_of_one_lt_abs (by norm_num))

omit [TopologicalSpace U] in
/-- The lower ribbon of the crossing keeps the angle `3π/2`. -/
theorem isStandingStrip_straight_one {θ : Fin 2 → ℝ → ℝ}
    (hθ : IsSpeedChange (lam (PortPairing.straight.port 1 false))
      (lam (PortPairing.straight.port 1 true)) (θ 1)) :
    IsStandingStrip ι j N φ e (ballStrip φ e PortPairing.straight θ 1)
      (ballLen lam PortPairing.straight 1) (portDatum 1 (3 * Real.pi / 2))
      (portDatum 3 (3 * Real.pi / 2)) := by
  have hpi : Real.cos (3 * Real.pi / 2) = 0 ∧ Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring]
    simp
  refine isStandingStrip_ballStrip hτ hφ he hV hlam hθ
    (R := fun u => (-u) • !₂[0, 1, 0] + hill (-u) • !₂[0, 0, -1]) (s := fun _ => 1)
    (α := fun _ => 3 * Real.pi / 2) (h := fun u => deriv hill (-u)) (fun _ => one_pos)
    continuous_const
    ((contDiff_hill.continuous_deriv (by simp)).comp continuous_neg) (fun u v => ?_)
    (fun u => ?_) ?_ ?_
  · change underRibbon (-u, v) = _
    ext k
    fin_cases k <;> simp [underRibbon, div_eq_mul_inv]
  · refine (((hasDerivAt_neg u).smul_const _).add
      ((((contDiff_hill.differentiable (by simp)).differentiableAt.hasDerivAt).comp u
        (hasDerivAt_neg u)).smul_const _)).congr_deriv ?_
    ext k
    fin_cases k <;> simp [standingDir, hpi]
  · exact deriv_hill_of_one_lt_abs (by norm_num)
  · exact deriv_hill_of_one_lt_abs (by norm_num)

omit [TopologicalSpace U] in
open KauffmanSphere (axis) in
/-- A turning ribbon turns by a quarter. -/
theorem isStandingStrip_turn {d₀ : Fin 4} {θ : Fin 2 → ℝ → ℝ} {r : Fin 2} {d d' : Fin 4}
    (hd : turnPort d₀ r false = d) (hd' : turnPort d₀ r true = d') {a ε : ℝ}
    (hθ : IsSpeedChange (lam ((PortPairing.turn d₀).port r false))
      (lam ((PortPairing.turn d₀).port r true)) (θ r))
    (hε : ε = 1 ∨ ε = -1) (ha : axis d = (-Real.cos a, -Real.sin a))
    (ha' : axis d' = (-ε * Real.sin a, ε * Real.cos a)) {b : ℝ} (hb : a + ε * (Real.pi / 2) = b) :
    IsStandingStrip ι j N φ e (ballStrip φ e (PortPairing.turn d₀) θ r)
      (ballLen lam (PortPairing.turn d₀) r) (portDatum d a) (portDatum d' b) := by
  have hleft : deriv smoothAbs (-(9 / 4)) = -1 := by
    have h : smoothAbs =ᶠ[𝓝 (-(9 / 4) : ℝ)] fun y => -y :=
      Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (-(9 / 4) : ℝ) < -(3 / 2)))
        fun y hy => by
          rw [smoothAbs_eq_abs_of_le, abs_of_neg] <;>
            linarith [mem_Iio.1 hy, neg_le_abs y]
    rw [h.deriv_eq]
    simp
  have hright : deriv smoothAbs (9 / 4) = 1 := by
    have h : smoothAbs =ᶠ[𝓝 (9 / 4 : ℝ)] id :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (3 / 2 : ℝ) < 9 / 4))
        fun y hy => by
          rw [smoothAbs_eq_abs_of_le, abs_of_pos, id] <;> linarith [mem_Ioi.1 hy, le_abs_self y]
    rw [h.deriv_eq, deriv_id]
  have key : ∀ u : ℝ,
      √(1 + u ^ 2) / √2 * Real.cos (Real.pi / 4 + Real.arctan u) = (1 - u) / 2 ∧
        √(1 + u ^ 2) / √2 * Real.sin (Real.pi / 4 + Real.arctan u) = (1 + u) / 2 := fun u => by
    have hu : √(1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_arctan,
      Real.sin_arctan]
    constructor <;> field_simp
  have h := isStandingStrip_ballStrip hτ hφ he hV hlam (r := r) hθ
    (R := fun u => ((smoothAbs u - u) / 2) • !₂[(axis d).1, (axis d).2, 0] +
      ((smoothAbs u + u) / 2) • !₂[(axis d').1, (axis d').2, 0])
    (s := fun u => √(1 + deriv smoothAbs u ^ 2) / √2)
    (α := fun u => a + ε * (Real.pi / 4 + Real.arctan (deriv smoothAbs u))) (h := fun _ => 0)
    (fun u => by positivity)
    (by
      have hc : Continuous (deriv smoothAbs) := contDiff_smoothAbs.continuous_deriv (by simp)
      fun_prop)
    continuous_const (fun u v => ?_) (fun u => ?_) rfl rfl
  · simpa [hd, hd', hleft, hright, hb, Real.arctan_neg,
      show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring] using h
  · change turnRibbon (turnPort d₀ r false) (turnPort d₀ r true) (u, v) = _
    rw [hd, hd']
    ext k
    fin_cases k <;> simp [turnRibbon, div_eq_mul_inv]
  · have hs : HasDerivAt smoothAbs (deriv smoothAbs u) u :=
      (contDiff_smoothAbs.differentiable (by simp)).differentiableAt.hasDerivAt
    refine ((((hs.sub (hasDerivAt_id u)).div_const 2).smul_const _).add
      (((hs.add (hasDerivAt_id u)).div_const 2).smul_const _)).congr_deriv ?_
    obtain ⟨hc, hn⟩ := key (deriv smoothAbs u)
    generalize √(1 + deriv smoothAbs u ^ 2) / √2 = q,
      Real.pi / 4 + Real.arctan (deriv smoothAbs u) = ψ at hc hn ⊢
    rw [ha, ha']
    ext k
    rcases hε with rfl | rfl <;> fin_cases k <;> simp [standingDir, Real.cos_add, Real.sin_add]
    · linear_combination -Real.cos a * hc + Real.sin a * hn
    · linear_combination -Real.sin a * hc - Real.cos a * hn
    · linear_combination -Real.cos a * hc - Real.sin a * hn
    · linear_combination -Real.sin a * hc + Real.cos a * hn

end Strips

/-- **The relation of the ribbons of a crossing and of its smoothings.** -/
theorem stripMatrix_ballStrip_crossing (hι : IsOpenEmbedding ι) (hu : IsUniformization Γ p)
    (hneg : (-1 : SL(2, ℝ)) ∉ Γ) (hσ : IsLiftSection ι p σ)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hφ : IsImmersedBall ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ) (he : |e| = 1)
    (hV : ∀ q ∈ standardBall, (φ q).1 ∈ range ι) {lam : Fin 4 → ℝ} (hlam : ∀ d, 0 < lam d)
    {θP θA θB : Fin 2 → ℝ → ℝ}
    (hP : ∀ r, IsSpeedChange (lam (PortPairing.straight.port r false))
      (lam (PortPairing.straight.port r true)) (θP r))
    (hA : ∀ r, IsSpeedChange (lam ((PortPairing.turn 2).port r false))
      (lam ((PortPairing.turn 2).port r true)) (θA r))
    (hB : ∀ r, IsSpeedChange (lam ((PortPairing.turn 3).port r false))
      (lam ((PortPairing.turn 3).port r true)) (θB r))
    (i : Fin 4 → Fin 2) :
    let K := fun G θ r => stripMatrix ι j N p Γ σ (ballStrip φ e G θ r) (ballLen lam G r)
    K PortPairing.straight θP 0 (i 0) (i 2) * K PortPairing.straight θP 1 (i 1) (i 3) =
      K (PortPairing.turn 2) θA 0 (i 2) (i 1) * K (PortPairing.turn 2) θA 1 (i 3) (i 0) +
      K (PortPairing.turn 3) θB 0 (i 3) (i 2) * K (PortPairing.turn 3) θB 1 (i 0) (i 1) := by
  intro K
  have hpi : Real.cos (5 * Real.pi / 2) = 0 ∧ Real.sin (5 * Real.pi / 2) = 1 := by
    rw [show 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring]
    simp
  exact stripMatrix_crossing hι hu hneg hσ hτ hφ.contMDiff hφ.injective_mfderiv
    (abs_ne_zero.1 (by rw [he]; exact one_ne_zero)) hV
    (isStandingStrip_straight_zero hτ hφ he hV hlam (hP 0))
    (isStandingStrip_straight_one hτ hφ he hV hlam (hP 1))
    (isStandingStrip_turn hτ hφ he hV hlam (d := 2) (d' := 1) (by decide) (by decide) (hA 0)
      (ε := 1) (.inl rfl) (by simp [KauffmanSphere.axis]) (by simp [KauffmanSphere.axis])
      (by ring))
    (isStandingStrip_turn hτ hφ he hV hlam (d := 3) (d' := 0) (by decide) (by decide) (hA 1)
      (ε := -1) (.inr rfl) (by simp [KauffmanSphere.axis, hpi]) (by simp [KauffmanSphere.axis, hpi])
      (by ring))
    (isStandingStrip_turn hτ hφ he hV hlam (d := 3) (d' := 2) (by decide) (by decide) (hB 0)
      (ε := 1) (.inl rfl) (by simp [KauffmanSphere.axis, hpi]) (by simp [KauffmanSphere.axis, hpi])
      (by ring))
    (isStandingStrip_turn hτ hφ he hV hlam (d := 0) (d' := 1) (by decide) (by decide) (hB 1)
      (ε := -1) (.inr rfl) (by simp [KauffmanSphere.axis]) (by simp [KauffmanSphere.axis])
      (by ring)) i

end Skein.RogerYang.Classical

end
