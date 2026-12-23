import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.RadialField
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# A knot and a surface made radial in a shell, with some rays fixed

A field orthogonal to the position follows a knot where the velocity of the knot is a multiple of
the unit position plus the field. Its flow makes the knot radial, and over a shell without events
it makes a surface radial as well while it fixes the rays on which the field vanishes.

## Main definitions

* `Canon.followSet`: the values of a field that follows a knot at a point.

## Main results

* `Canon.exists_followSelection`: local fields that follow a knot;
* `Canon.eventually_radial_of_follows`: the flow of such a field makes the knot radial;
* `Canon.exists_straighten_shell_fixed`: the surface and the knot made radial in a shell.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The values at `y` of a field `w` such that the knot, where it passes `y`, moves along the unit
position plus `w`. -/
def followSet (K : Knot) (y : E) : Set E :=
  {v | ∀ u, K.curve u = y →
    deriv K.curve u = (⟪y, deriv K.curve u⟫ / ‖y‖) • (‖y‖⁻¹ • y + v)}

/-- The values that follow a knot form an affine set. -/
lemma convex_followSet (K : Knot) (y : E) : Convex ℝ (followSet K y) := by
  intro v hv v' hv' a b _ _ hab u hu
  calc deriv K.curve u = a • deriv K.curve u + b • deriv K.curve u := by
        rw [← add_smul, hab, one_smul]
    _ = a • ((⟪y, deriv K.curve u⟫ / ‖y‖) • (‖y‖⁻¹ • y + v)) +
        b • ((⟪y, deriv K.curve u⟫ / ‖y‖) • (‖y‖⁻¹ • y + v')) := by rw [← hv u hu, ← hv' u hu]
    _ = _ := by
        obtain rfl : b = 1 - a := by linarith
        module

/-- Where the distance from the origin is not critical along the knot, a smooth local field
orthogonal to the position follows it. -/
theorem exists_followSelection (K : Knot) (t : ℝ) (h : ⟪K.curve t, deriv K.curve t⟫ ≠ 0) :
    ∃ U ∈ 𝓝 (K.curve t), ∃ s : E → E, ContDiffOn ℝ ∞ s U ∧
      ∀ z ∈ U, ⟪z, s z⟫ = 0 ∧ s z ∈ followSet K z := by
  obtain ⟨U, hU, τ, hτ, hτc⟩ := K.exists_local_parameter t
  obtain ⟨V, hVU, hVo, htV⟩ := mem_nhds_iff.1 hU
  have hd : ∀ u u' : ℝ, ((u : ℝ) : UnitAddCircle) = u' → deriv K.curve u = deriv K.curve u' := by
    intro u u' he
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 he)
    have hp : (fun x => K.curve (x + k)) = K.curve := funext fun x => by
      simpa using (K.periodic_curve.int_mul k) x
    rw [show u' = u + k by simp at hk; linarith, ← deriv_comp_add_const, hp]
  set c : E → E := fun z => deriv K.curve (τ z) with hc
  have hcs : ContDiffOn ℝ ∞ c V :=
    ((contDiff_infty_iff_deriv.1 K.contDiff_curve).2).comp_contDiffOn (hτ.mono hVU)
  have ht0 : ⟪K.curve t, c (K.curve t)⟫ ≠ 0 := by
    have e : c (K.curve t) = deriv K.curve t := hd _ _ (hτc t (hVU htV))
    rwa [e]
  obtain ⟨W, hWsub, hWo, htW⟩ := mem_nhds_iff.1 (inter_mem (hVo.mem_nhds htV)
    (((continuousAt_id.inner ((hcs.continuousOn).continuousAt (hVo.mem_nhds htV)))).eventually_ne
      ht0))
  refine ⟨W, hWo.mem_nhds htW,
    fun z => (‖z‖ / ⟪z, c z⟫) • c z - ‖z‖⁻¹ • z, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨hzV, hz0⟩ := hWsub hz
    have hn : z ≠ 0 := fun e => hz0 (by simp [e])
    have hcz : ContDiffAt ℝ ∞ c z := hcs.contDiffAt (hVo.mem_nhds hzV)
    exact (((contDiffAt_norm ℝ hn).div (contDiffAt_id.inner ℝ hcz) hz0).smul hcz |>.sub
      (((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.2 hn)).smul contDiffAt_id)).contDiffWithinAt
  obtain ⟨hzV, hz0⟩ := hWsub hz
  have hn : z ≠ 0 := fun e => hz0 (by simp [e])
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hn
  constructor
  · have hz0' : ⟪z, c z⟫ ≠ 0 := hz0
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  · intro u hu
    have he : c z = deriv K.curve u := by
      rw [hc, ← hu]
      exact hd _ _ (hτc u (hVU (hu ▸ hzV)))
    rw [← he, add_sub_cancel, smul_smul,
      show ⟪z, c z⟫ / ‖z‖ * (‖z‖ / ⟪z, c z⟫) = 1 by
        have hz0' : ⟪z, c z⟫ ≠ 0 := hz0
        field_simp, one_smul]

/-- The flow of a field that follows a knot near one of its points makes it radial there: nearby
the direction is constant, and the ray of that direction stays on the knot. -/
theorem eventually_radial_of_follows {ψ : AmbientIsotopy} {w : E → E} {l u : ℝ} (hl : 0 < l)
    (hn : ∀ x, ‖ψ.toFun 1 x‖ = ‖x‖)
    (hψ : ∀ v : E, ‖v‖ = 1 → ∀ r ∈ Icc l u, HasDerivAt (fun r => ψ.toFun 1 (r • v))
      (r⁻¹ • ψ.toFun 1 (r • v) + w (ψ.toFun 1 (r • v))) r)
    (K : Knot) {t : ℝ} (ht : ‖K.curve t‖ ∈ Ioo l u) (h : ⟪K.curve t, deriv K.curve t⟫ ≠ 0)
    (hw : ∀ᶠ s in 𝓝 t, w (K.curve s) ∈ followSet K (K.curve s)) :
    (∀ᶠ s in 𝓝 t, ‖K.curve s‖⁻¹ • ψ.invFun 1 (K.curve s) =
      ‖K.curve t‖⁻¹ • ψ.invFun 1 (K.curve t)) ∧
      ∀ᶠ r in 𝓝 ‖K.curve t‖,
        ψ.toFun 1 (r • ‖K.curve t‖⁻¹ • ψ.invFun 1 (K.curve t)) ∈ range K.curve := by
  have hinv : ∀ x, ‖ψ.invFun 1 x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← ψ.right_inv 1 x]
    exact (hn _).symm
  have hK : Differentiable ℝ K.curve := K.contDiff_curve.differentiable (by simp)
  set ρ : ℝ → ℝ := fun s => ‖K.curve s‖ with hρ
  set G : ℝ → E := fun s => (ρ s)⁻¹ • ψ.invFun 1 (K.curve s) with hG
  set v := G t
  have hd : ∀ᶠ s in 𝓝 t, HasDerivAt G 0 s := by
    filter_upwards [hw, (hK.continuous.norm.continuousAt).eventually_mem (Ioo_mem_nhds ht.1 ht.2)]
      with s hs hsI
    have hρ0 : 0 < ρ s := hl.trans hsI.1
    have hne : K.curve s ≠ 0 := norm_pos_iff.1 hρ0
    set y := K.curve s
    have hρd : HasDerivAt ρ (⟪y, deriv K.curve s⟫ / ρ s) s := by
      have h2 := ((hK s).hasDerivAt.norm_sq).sqrt (by positivity)
      simpa [hρ, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left] using h2
    set ρ' := ⟪y, deriv K.curve s⟫ / ρ s
    have hG1 : ‖G s‖ = 1 := by
      simp [G, norm_smul, hinv, hρ, y, norm_ne_zero_iff.2 hne]
    have hback : ρ s • G s = ψ.invFun 1 y := by simp [G, smul_smul, hρ0.ne', y]
    have hL := ((ψ.smooth_inv_at 1).differentiable (by simp)
      (ψ.toFun 1 (ρ s • G s))).hasFDerivAt.comp_hasDerivAt (ρ s) (hψ _ hG1 _ ⟨hsI.1.le, hsI.2.le⟩)
    have hid : HasDerivAt (fun r : ℝ => ψ.invFun 1 (ψ.toFun 1 (r • G s))) (G s) (ρ s) := by
      simpa [ψ.left_inv] using (hasDerivAt_id (ρ s)).smul_const (G s)
    have hDv := hL.unique hid
    rw [hback, ψ.right_inv] at hDv
    have hkd : HasDerivAt (fun s => ψ.invFun 1 (K.curve s)) (ρ' • G s) s := by
      refine (((ψ.smooth_inv_at 1).differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt s
        (hK s).hasDerivAt).congr_deriv ?_
      rw [hs s rfl, map_smul]
      exact congrArg (ρ' • ·) hDv
    refine ((hρd.inv hρ0.ne').smul hkd).congr_deriv ?_
    simp only [Pi.inv_apply, show ψ.invFun 1 (K.curve s) = ρ s • G s from hback.symm]
    simp only [smul_smul]
    refine (add_smul (_ : ℝ) _ (G s)).symm.trans ?_
    convert zero_smul ℝ (G s) using 2
    field_simp
    ring
  have hG : ∀ᶠ s in 𝓝 t, G s = v := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hd
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    exact (convex_ball t ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (hb z hz).differentiableAt.differentiableWithinAt) (fun z hz => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, (hb z hz).hasFDerivAt.fderiv]
        ext; simp) hs (Metric.mem_ball_self hε)
  refine ⟨hG, ?_⟩
  have hstrict : HasStrictDerivAt ρ (⟪K.curve t, deriv K.curve t⟫ / ρ t) t := by
    have hne : K.curve t ≠ 0 := norm_pos_iff.1 (hl.trans ht.1)
    have hc : ContDiffAt ℝ ∞ ρ t :=
      (contDiffAt_norm ℝ hne).comp t K.contDiff_curve.contDiffAt
    have hρd : HasDerivAt ρ (⟪K.curve t, deriv K.curve t⟫ / ρ t) t := by
      have h2 := ((hK t).hasDerivAt.norm_sq).sqrt (by positivity)
      simpa [hρ, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left] using h2
    exact hc.hasStrictDerivAt' hρd (by simp)
  show ∀ᶠ r in 𝓝 (ρ t), _
  rw [← hstrict.map_nhds_eq (div_ne_zero h (hl.trans ht.1).ne'), eventually_map]
  filter_upwards [hG, (hK.continuous.norm.continuousAt).eventually_mem (Ioo_mem_nhds ht.1 ht.2)]
    with s hs hsI
  refine ⟨s, ?_⟩
  have hρ0 : ρ s ≠ 0 := (hl.trans hsI.1).ne'
  show K.curve s = ψ.toFun 1 (ρ s • v)
  rw [← hs]
  simp [G, smul_smul, hρ0, ψ.right_inv]

/-- An isotopy keeping the norm, the identity on the radius `a`, is cut off outside a
neighbourhood of a shell `a ≤ ‖x‖ ≤ b`, where it stays as it was. The rays that it fixes near the
shell stay fixed. -/
theorem exists_shellCutoff (ψ : AmbientIsotopy) (hn : ∀ x, ‖ψ.toFun 1 x‖ = ‖x‖) {a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (hδa : δ < a) (ha : ∀ x, ‖x‖ = a → ψ.toFun 1 x = x) :
    ∃ Ψ : AmbientIsotopy, (∀ t x, ‖Ψ.toFun t x‖ = ‖x‖) ∧
      (∀ t (x : E), ‖x‖ ≤ a - δ ∨ b + δ ≤ ‖x‖ → Ψ.toFun t x = x) ∧
      (∀ x : E, ‖x‖ ∈ Icc a b → Ψ.toFun 1 x = ψ.toFun 1 x) ∧
      ∀ x : E, (∀ r ∈ Icc (a - δ) (b + δ), ψ.toFun 1 (r • ‖x‖⁻¹ • x) = r • ‖x‖⁻¹ • x) →
        ∀ t, Ψ.toFun t x = x := by
  have ha0 : 0 < a := hδ.trans hδa
  set S := Real.smoothTransition
  let τ : ℝ → E → ℝ := fun t x => a + S t * (slabTime a b δ ‖x‖ - a)
  have hτI : ∀ t x, τ t x ∈ Icc (a - δ) (b + δ) := fun t x => by
    by_cases h : ‖x‖ ≤ a - δ ∨ b + δ ≤ ‖x‖
    · simp [τ, slabTime_of_le hδ h, hδ.le]; linarith
    rw [not_or, not_le, not_le] at h
    set A := Real.smoothTransition ((‖x‖ - a + δ) / δ) *
      Real.smoothTransition ((b + δ - ‖x‖) / δ)
    have hA : S t * A ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (Real.smoothTransition.nonneg _)
        (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)),
      mul_le_one₀ (Real.smoothTransition.le_one _)
        (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
        (mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _))⟩
    have e : τ t x = a + S t * A * (‖x‖ - a) := by simp only [τ, slabTime, A]; ring
    rw [e]
    constructor <;> nlinarith [hA.1, hA.2]
  have hτ0 : ∀ t x, 0 < τ t x := fun t x => (sub_pos.2 hδa).trans_le (hτI t x).1
  let T : (E → E) → ℝ → E → E := fun f t x => (‖x‖ / τ t x) • f ((τ t x / ‖x‖) • x)
  have hinvn : ∀ x, ‖ψ.invFun 1 x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← ψ.right_inv 1 x]
    exact (hn _).symm
  have hinva : ∀ x, ‖x‖ = a → ψ.invFun 1 x = x := fun x hx => by
    conv_lhs => rw [← ha x hx]
    exact ψ.left_inv 1 x
  have hnorm : ∀ f : E → E, (∀ x, ‖f x‖ = ‖x‖) → ∀ t x, ‖T f t x‖ = ‖x‖ := fun f hf t x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [T]
    · simp [T, norm_smul, hf, abs_of_pos (hτ0 t x), hx, (hτ0 t x).ne']
  have hstill : ∀ f : E → E, (∀ x, ‖x‖ = a → f x = x) → ∀ t x, τ t x = a → T f t x = x := by
    intro f hf t x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [T]
    · simp [T, hx, hf _ (by simp [norm_smul, abs_of_pos ha0, hx0] : ‖(a / ‖x‖) • x‖ = a),
        smul_smul, ha0.ne', hx0]
  have hsmooth : ∀ f : E → E, ContDiff ℝ ∞ f → (∀ x, ‖x‖ = a → f x = x) →
      ContDiff ℝ ∞ (uncurry (T f)) := fun f hf hfa => contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q.2 = 0
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      have : ∀ᶠ p in 𝓝 q, ‖p.2‖ < a - δ :=
        (continuous_snd.norm.tendsto q).eventually (gt_mem_nhds (by simp [hq, hδa]))
      filter_upwards [this] with p hp
      exact hstill f hfa p.1 p.2 (by simp [τ, slabTime_of_le hδ (Or.inl hp.le)])
    · have hn' : ContDiffAt ℝ ∞ (fun p : ℝ × E => ‖p.2‖) q :=
        (contDiffAt_norm ℝ hq).comp q contDiffAt_snd
      have hτ : ContDiffAt ℝ ∞ (fun p : ℝ × E => τ p.1 p.2) q :=
        contDiffAt_const.add ((Real.smoothTransition.contDiff.contDiffAt.comp q contDiffAt_fst).mul
          (((contDiff_slabTime a b δ).contDiffAt.comp q hn').sub contDiffAt_const))
      exact (hn'.div hτ (hτ0 q.1 q.2).ne').smul
        (hf.contDiffAt.comp q ((hτ.div hn' (by simpa using hq)).smul contDiffAt_snd))
  have hcancel : ∀ f g : E → E, (∀ x, g (f x) = x) → (∀ x, ‖f x‖ = ‖x‖) →
      ∀ t x, T g t (T f t x) = x := by
    intro f g hgf hf t x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [T]
    have h1 := hnorm f hf t x
    have h2 : τ t (T f t x) = τ t x := by simp only [τ, h1]
    show (‖T f t x‖ / τ t (T f t x)) • g ((τ t (T f t x) / ‖T f t x‖) • T f t x) = x
    rw [h1, h2]
    simp [T, smul_smul, hgf, hx, (hτ0 t x).ne']
  refine ⟨⟨T (ψ.toFun 1), T (ψ.invFun 1), hsmooth _ (ψ.smooth_at 1) ha,
    hsmooth _ (ψ.smooth_inv_at 1) hinva, hcancel _ _ (ψ.left_inv 1) hn,
    hcancel _ _ (ψ.right_inv 1) hinvn, fun x => ?_⟩, hnorm _ hn, fun t x hx => ?_,
    fun x hx => ?_, fun x hx t => ?_⟩
  · exact hstill _ ha 0 x (by simp [τ, S, Real.smoothTransition.zero_of_nonpos])
  · exact hstill _ ha t x (by simp [τ, slabTime_of_le hδ hx])
  · have hx0 : ‖x‖ ≠ 0 := (ha0.trans_le hx.1).ne'
    have hτ1 : τ 1 x = ‖x‖ := by
      simp [τ, S, Real.smoothTransition.one_of_one_le, slabTime_of_mem hδ hx]
    simp [T, hτ1, hx0]
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp [T]
    have e : (τ t x / ‖x‖) • x = τ t x • ‖x‖⁻¹ • x := by rw [smul_smul, div_eq_mul_inv]
    show (‖x‖ / τ t x) • ψ.toFun 1 ((τ t x / ‖x‖) • x) = x
    rw [e, hx _ (hτI t x)]
    have := (hτ0 t x).ne'
    have := norm_ne_zero_iff.2 hx0
    simp only [smul_smul]
    rw [show ‖x‖ / τ t x * (τ t x * ‖x‖⁻¹) = 1 by field_simp, one_smul]

/-- A property that is closed and open along a segment holds everywhere on it or nowhere. -/
lemma iff_of_isClosed_of_eventually {P : ℝ → Prop} {a b : ℝ}
    (hcl : IsClosed {r | r ∈ Icc a b ∧ P r})
    (hop : ∀ r ∈ Icc a b, P r → ∀ᶠ r' in 𝓝 r, r' ∈ Icc a b → P r') {r r' : ℝ}
    (hr : r ∈ Icc a b) (hr' : r' ∈ Icc a b) : P r ↔ P r' := by
  suffices ∀ {r r'}, r ∈ Icc a b → r' ∈ Icc a b → P r → P r' from ⟨this hr hr', this hr' hr⟩
  intro r r' hr hr' hP
  by_contra hn
  obtain ⟨U, hUsub, hUo, hUmem⟩ : ∃ U : Set ℝ, (∀ z ∈ U, z ∈ Icc a b → P z) ∧ IsOpen U ∧
      ∀ z ∈ Icc a b, P z → z ∈ U :=
    ⟨interior {z | z ∈ Icc a b → P z}, fun z hz => interior_subset hz, isOpen_interior,
      fun z hz hPz => mem_interior_iff_mem_nhds.2 (hop z hz hPz)⟩
  obtain ⟨z, hz, hzU, hzc⟩ := isPreconnected_Icc U {r | r ∈ Icc a b ∧ P r}ᶜ hUo hcl.isOpen_compl
    (fun z hz => (Classical.em (P z)).imp (hUmem z hz) fun hnP h => hnP h.2)
    ⟨r, hr, hUmem r hr hP⟩ ⟨r', hr', fun h => hn h.2⟩
  exact hzc ⟨hz, hUsub z hzU hz⟩

/-- In a shell over which the zero set of `f` nowhere has the sphere about the origin as tangent
plane and the knot crosses the spheres off that set, let the rays in a compact set `Q` of
directions miss both. An isotopy keeping the norm, fixing the complement of the shell and the
rays in `Q`, makes the zero set and the knot radial in a narrower shell. -/
theorem exists_straighten_shell_fixed (K : Knot) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {Q : Set E}
    (hQ : IsCompact Q) (hQ1 : ∀ q ∈ Q, ‖q‖ = 1) {l a b u : ℝ} (hl : 0 < l) (hla : l < a)
    (hab : a ≤ b) (hbu : b < u)
    (hS : ∀ x : E, ‖x‖ ∈ Icc l u → f x = 0 → ∃ v, ⟪x, v⟫ = 0 ∧ fderiv ℝ f x v ≠ 0)
    (hK : ∀ t, ‖K.curve t‖ ∈ Icc l u → ⟪K.curve t, deriv K.curve t⟫ ≠ 0 ∧ f (K.curve t) ≠ 0)
    (hfree : ∀ r ∈ Icc l u, ∀ q ∈ Q, f (r • q) ≠ 0 ∧ r • q ∉ range K.curve) :
    ∃ ψ : AmbientIsotopy, (∀ t x, ‖ψ.toFun t x‖ = ‖x‖) ∧
      (∀ t (x : E), ‖x‖ ≤ l ∨ u ≤ ‖x‖ → ψ.toFun t x = x) ∧
      (∀ t (x : E), ‖x‖⁻¹ • x ∈ Q → ψ.toFun t x = x) ∧
      ∀ v : E, ‖v‖ = 1 → ∀ r ∈ Icc a b, ∀ r' ∈ Icc a b,
        (f (ψ.toFun 1 (r • v)) = 0 ↔ f (ψ.toFun 1 (r' • v)) = 0) ∧
          (ψ.toFun 1 (r • v) ∈ range K.curve ↔ ψ.toFun 1 (r' • v) ∈ range K.curve) := by
  have hrange : IsCompact (range K.curve) :=
    K.periodic_curve.compact_of_continuous one_ne_zero K.contDiff_curve.continuous
  set Sh : Set E := {x | ‖x‖ ∈ Icc l u}
  have hSh : IsClosed Sh := isClosed_Icc.preimage continuous_norm
  have hShc : IsCompact Sh := (isCompact_closedBall (0 : E) u).of_isClosed_subset hSh
    fun x hx => mem_closedBall_zero_iff.2 hx.2
  set KS : Set E := range K.curve ∩ Sh with hKS
  set QS : Set E := (fun p : ℝ × E => p.1 • p.2) '' (Icc l u ×ˢ Q) with hQS
  have hKSc : IsClosed KS := hrange.isClosed.inter hSh
  have hQSc : IsClosed QS := ((isCompact_Icc.prod hQ).image (by fun_prop)).isClosed
  set O : Set E := {x | x ≠ 0 ∧ ∃ v, ⟪x, v⟫ = 0 ∧ fderiv ℝ f x v ≠ 0} ∩ (KS ∪ QS)ᶜ with hO
  have htan : ∀ {x v : E}, x ≠ 0 → ⟪x, v⟫ = 0 → fderiv ℝ f x v ≠ 0 →
      fderiv ℝ f x (tangential x v) ≠ 0 := fun {x v} hx hv hne => by
    simp [tangential, hv, hne, hx]
  have hcont : ∀ v : E, ContDiff ℝ ∞ fun z => fderiv ℝ f z (tangential z v) := fun v =>
    (hf.fderiv_right (by simp)).clm_apply (contDiff_tangential contDiff_id contDiff_const)
  have hOo : IsOpen O := by
    refine IsOpen.inter (isOpen_iff_eventually.2 fun x ⟨hx, v, hv, hne⟩ => ?_)
      (hKSc.union hQSc).isOpen_compl
    exact ((continuousAt_id.eventually_ne hx).and ((hcont v).continuous.continuousAt.eventually_ne
      (htan hx hv hne))).mono fun z hz => ⟨hz.1, _, inner_tangential z v, hz.2⟩
  obtain ⟨δ, hδ, hNO⟩ : ∃ δ > 0, Metric.cthickening δ (Sh ∩ {x | f x = 0}) ⊆ O := by
    refine (hShc.inter_right
      (isClosed_eq hf.continuous continuous_const)).exists_cthickening_subset_open hOo ?_
    rintro x ⟨hxS, hx0⟩
    refine ⟨⟨norm_pos_iff.1 (hl.trans_le hxS.1), hS x hxS hx0⟩, ?_⟩
    rintro (⟨⟨t, rfl⟩, -⟩ | ⟨⟨r, q⟩, ⟨hr, hq⟩, rfl⟩)
    · exact (hK t hxS).2 hx0
    · exact (hfree r hr q hq).1 hx0
  set N := Metric.cthickening δ (Sh ∩ {x | f x = 0})
  have hNc : IsClosed N := Metric.isClosed_cthickening
  -- the field
  obtain ⟨w, hw, hperp, hwt⟩ := exists_radialField
    (t := fun y => {v | y ∈ N → fderiv ℝ f y (‖y‖⁻¹ • y + v) = 0} ∩
      ({v | y ∈ KS → v ∈ followSet K y} ∩ {v | y ∈ QS → v = 0}))
    (fun y => by
      refine Convex.inter ?_ (Convex.inter ?_ ?_)
      · by_cases hy : y ∈ N
        · simp only [hy, true_implies, map_add, add_eq_zero_iff_eq_neg']
          exact convex_hyperplane (fderiv ℝ f y).toLinearMap.isLinear _
        · simp [hy, convex_univ]
      · by_cases hy : y ∈ KS
        · simpa [hy] using convex_followSet K y
        · simp [hy, convex_univ]
      · by_cases hy : y ∈ QS
        · simp [hy]
        · simp [hy, convex_univ])
    fun y => by
      by_cases hyN : y ∈ N
      · obtain ⟨⟨hy0, v, hv, hne⟩, hyd⟩ := hNO hyN
        have hU : (KS ∪ QS)ᶜ ∩ {z | z ≠ 0 ∧ fderiv ℝ f z (tangential z v) ≠ 0} ∈ 𝓝 y :=
          inter_mem ((hKSc.union hQSc).isOpen_compl.mem_nhds hyd)
            ((continuousAt_id.eventually_ne hy0).and
              ((hcont v).continuous.continuousAt.eventually_ne (htan hy0 hv hne)))
        refine ⟨_, hU, fun z => (-(fderiv ℝ f z (‖z‖⁻¹ • z)) /
          fderiv ℝ f z (tangential z v)) • tangential z v, fun z hz => ?_, fun z hz => ?_⟩
        · obtain ⟨-, hz0, hzd⟩ := hz
          exact ((((hf.fderiv_right (m := ∞) (by simp)).contDiffAt.clm_apply
            (((contDiffAt_norm ℝ hz0).inv (norm_ne_zero_iff.2 hz0)).smul contDiffAt_id)).neg.div
              (hcont v).contDiffAt hzd).smul
            (contDiff_tangential contDiff_id contDiff_const).contDiffAt).contDiffWithinAt
        · obtain ⟨hzd, hz0, hne'⟩ := hz
          refine ⟨by simp [real_inner_smul_right, inner_tangential], fun _ => ?_,
            fun h => absurd (Or.inl h) hzd, fun h => absurd (Or.inr h) hzd⟩
          rw [map_add, map_smul _ _ (tangential z v), smul_eq_mul, div_mul_cancel₀ _ hne',
            add_neg_cancel]
      by_cases hyK : y ∈ KS
      · obtain ⟨⟨t, rfl⟩, hyS⟩ := hyK
        obtain ⟨U, hU, s, hs, hst⟩ := exists_followSelection K t (hK t hyS).1
        have hyQ : K.curve t ∉ QS := by
          rintro ⟨⟨r, q⟩, ⟨hr, hq⟩, e⟩
          exact (hfree r hr q hq).2 ⟨t, e.symm⟩
        refine ⟨U ∩ (N ∪ QS)ᶜ, inter_mem hU ((hNc.union hQSc).isOpen_compl.mem_nhds
          (not_or.2 ⟨hyN, hyQ⟩)), s, hs.mono inter_subset_left, fun z hz => ?_⟩
        exact ⟨(hst z hz.1).1, fun h => absurd (Or.inl h) hz.2, fun _ => (hst z hz.1).2,
          fun h => absurd (Or.inr h) hz.2⟩
      exact ⟨(N ∪ KS)ᶜ, (hNc.union hKSc).isOpen_compl.mem_nhds (not_or.2 ⟨hyN, hyK⟩),
        fun _ => 0, contDiffOn_const, fun z hz => ⟨inner_zero_right _,
          fun h => absurd (Or.inl h) hz, fun h => absurd (Or.inr h) hz, fun _ => rfl⟩⟩
  -- its flow, cut off
  have ha : 0 < a := hl.trans hla
  obtain ⟨ψ₀, hn₀, ha₀, hψ₀⟩ := exists_radialFlow hw hperp hl hla.le (hab.trans hbu.le)
  obtain ⟨δ', hδ', hal, hbu'⟩ : ∃ δ' > 0, l ≤ a - δ' ∧ b + δ' ≤ u :=
    ⟨min (a - l) (u - b), lt_min (sub_pos.2 hla) (sub_pos.2 hbu),
      by linarith [min_le_left (a - l) (u - b)], by linarith [min_le_right (a - l) (u - b)]⟩
  obtain ⟨ψ, hψn, hψoff, hψeq, hψray⟩ :=
    exists_shellCutoff ψ₀ (hn₀ 1) hab hδ' (by linarith) fun x hx => ha₀ 1 x hx
  refine ⟨ψ, hψn, fun t x hx => hψoff t x (hx.imp (fun h => h.trans hal) hbu'.trans),
    fun t x hx => hψray x (fun r hr => ?_) t, fun v hv r hr r' hr' => ?_⟩
  · -- the rays in `Q` are lines of the field
    have hq1 := hQ1 _ hx
    set q := ‖x‖⁻¹ • x
    have hray : ∀ s ∈ Icc l u, ‖s • q‖ = s ∧
        HasDerivWithinAt (fun s => s • q) (s⁻¹ • s • q + w (s • q)) (Icc l u) s := fun s hs => by
      have hs0 : 0 < s := hl.trans_le hs.1
      refine ⟨by simp [norm_smul, hq1, abs_of_pos hs0], ?_⟩
      rw [(hwt (s • q)).2.2 ⟨(s, q), ⟨hs, hx⟩, rfl⟩, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul,
        add_zero]
      simpa using ((hasDerivAt_id s).smul_const q).hasDerivWithinAt
    obtain ⟨v, hv, hline⟩ := eq_radialLine_of_hasDerivAt hl (hn₀ 1) hψ₀ le_rfl le_rfl
      (hla.le.trans (hab.trans hbu.le)) hray
    have hva := hline a ⟨hla.le, hab.trans hbu.le⟩
    rw [ha₀ 1 _ (by simp [norm_smul, hv, abs_of_pos ha])] at hva
    rw [(smul_right_injective E ha.ne') hva]
    exact (hline r ⟨hal.trans hr.1, hr.2.trans hbu'⟩).symm.trans (by
      rw [(smul_right_injective E ha.ne') hva])
  · have hnv : ∀ s ∈ Icc a b, ‖s • v‖ = s := fun s hs => by
      simp [norm_smul, hv, abs_of_pos (ha.trans_le hs.1)]
    have hsub : Icc a b ⊆ Ioo l u := fun s hs => ⟨hla.trans_le hs.1, hs.2.trans_lt hbu⟩
    have he : ∀ s ∈ Icc a b, ψ.toFun 1 (s • v) = ψ₀.toFun 1 (s • v) := fun s hs =>
      hψeq _ (by rwa [hnv s hs])
    rw [he r hr, he r' hr']
    have hcu : Continuous fun s : ℝ => ψ₀.toFun 1 (s • v) :=
      (ψ₀.smooth_at 1).continuous.comp (continuous_id.smul continuous_const)
    constructor
    · refine iff_of_isClosed_of_eventually
        (isClosed_Icc.inter (isClosed_eq (hf.continuous.comp hcu) continuous_const))
        (fun s hs hs0 => ?_) hr hr'
      have hsN : ∀ᶠ z in 𝓝 s, z ∈ Icc l u ∧ ψ₀.toFun 1 (z • v) ∈ N := by
        refine Filter.Eventually.and (Icc_mem_nhds (hsub hs).1 (hsub hs).2)
          (hcu.continuousAt.eventually_mem ?_)
        refine mem_interior_iff_mem_nhds.1 (Metric.thickening_subset_interior_cthickening δ _
          (Metric.self_subset_thickening hδ _ ⟨?_, hs0⟩))
        show ‖_‖ ∈ Icc l u
        rw [hn₀, hnv s hs]
        exact Ioo_subset_Icc_self (hsub hs)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsN
      filter_upwards [Metric.ball_mem_nhds s hε] with z hz _
      have hd : ∀ z ∈ Metric.ball s ε,
          HasDerivAt (fun z => f (ψ₀.toFun 1 (z • v))) 0 z := fun z hz => by
        obtain ⟨hzI, hzN⟩ := hball z hz
        refine ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
          (hψ₀ v hv z hzI)).congr_deriv ?_
        have := (hwt _).1 hzN
        rwa [hn₀, norm_smul, hv, mul_one, Real.norm_eq_abs,
          abs_of_pos (hl.trans_le hzI.1)] at this
      rw [← hs0]
      exact (convex_ball s ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
          exact (hd z hz).hasFDerivAt.fderiv.trans (by ext; simp)) hz (Metric.mem_ball_self hε)
    · refine iff_of_isClosed_of_eventually
        (isClosed_Icc.inter (hrange.isClosed.preimage hcu)) (fun s hs ⟨t, ht⟩ => ?_) hr hr'
      have hnt : ‖K.curve t‖ = s := by rw [ht, hn₀, hnv s hs]
      have htI : ‖K.curve t‖ ∈ Ioo l u := by rw [hnt]; exact hsub hs
      have hev := (eventually_radial_of_follows hl (hn₀ 1) hψ₀ K htI
        (hK t (Ioo_subset_Icc_self htI)).1 (by
          filter_upwards [K.contDiff_curve.continuous.norm.continuousAt.eventually_mem
            (Ioo_mem_nhds htI.1 htI.2)] with z hz
          exact (hwt _).2.1 ⟨mem_range_self z, Ioo_subset_Icc_self hz⟩)).2
      rw [hnt, ht, ψ₀.left_inv, smul_smul s⁻¹, inv_mul_cancel₀ (ha.trans_le hs.1).ne',
        one_smul] at hev
      exact hev.mono fun z hz _ => hz

end Canon
