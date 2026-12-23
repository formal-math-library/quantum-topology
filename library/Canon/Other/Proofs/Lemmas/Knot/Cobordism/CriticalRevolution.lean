import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CapDisc
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CriticalParam

/-!
# Critical points of surfaces of revolution

On a surface of revolution about the time axis the time is critical only on the axis, and where
the time is a smooth function, of non-zero derivative, of the squared radius it is non-degenerate
there. So the cap, tilted or not, has one critical point, its bottom, and it is non-degenerate.

## Main results

* `LinkCobordism.isNondegenerateCriticalPoint_revolution`,
  `LinkCobordism.IsCriticalPoint.eq_of_revolution`;
* `LinkCobordism.cap_critical`, `LinkCobordism.tiltedCap_critical`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {w g : ℝ → ℝ}

/-- Where `g` gives the time at each squared radius up to one and has non-zero derivative at
nought, the point on the axis is a non-degenerate critical point. -/
theorem isNondegenerateCriticalPoint_revolution (T : LinkCobordism L₀ L₁)
    (hT : T.carrier = Revolution.surface w) (hg : ContDiffAt ℝ ∞ g 0) (hg' : deriv g 0 ≠ 0)
    (h0 : g 0 ∈ Ioo (0 : ℝ) 1) (hmem : ∀ v ∈ Icc (0 : ℝ) 1, g v ∈ Icc 0 1 ∧ w (g v) = v) :
    T.IsNondegenerateCriticalPoint (0, g 0) := by
  set f : ℝ × ℝ → SpaceTime := fun y => (!₂[y.1, y.2, 0], g (y.1 ^ 2 + y.2 ^ 2))
  have hf : ContDiffAt ℝ ∞ f 0 := by
    refine ContDiffAt.prodMk (ContDiff.contDiffAt (contDiff_euclidean.2 fun i => ?_))
      (ContDiffAt.comp (0 : ℝ × ℝ) (g := g) (by simpa using hg) (by fun_prop))
    fin_cases i <;> simp <;> fun_prop
  have hsmall : ∀ᶠ y : ℝ × ℝ in 𝓝 0, y.1 ^ 2 + y.2 ^ 2 ≤ 1 :=
    ((by fun_prop : Continuous fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2).continuousAt.eventually_lt
      continuousAt_const (by simp)).mono fun _ h => h.le
  have hcar : ∀ᶠ y in 𝓝 0, f y ∈ T.carrier := hsmall.mono fun y hy => by
    obtain ⟨ht, hwg⟩ := hmem _ ⟨by positivity, hy⟩
    exact hT ▸ (show f y ∈ Revolution.surface w from ⟨by simp [f], ht, by simp [f, hwg]⟩)
  have hp : f 0 = (0, g 0) :=
    Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp [f]) (by simp [f])
  rw [← hp]
  exact isNondegenerateCriticalPoint_of_squares (g := g) (σ := 1) (σ' := 1)
    (by rw [hp]; exact h0) hf (injective_fderiv_of_leftInverse (G := fun q => (q.1 0, q.1 1))
      (by fun_prop) (hf.differentiableAt (by simp)) (Eventually.of_forall fun y => by
        simp [f])) hcar hg hg' (Eventually.of_forall fun y => by simp [f]) one_ne_zero one_ne_zero

/-- A critical point of a surface of revolution lies on the axis. -/
theorem IsCriticalPoint.eq_of_revolution {T : LinkCobordism L₀ L₁} {q : SpaceTime}
    (hq : T.IsCriticalPoint q) (hT : T.carrier = Revolution.surface w) (hw : ContDiff ℝ ∞ w)
    (hinv : q.2 ∈ Icc (0 : ℝ) 1 → 0 ≤ w q.2 → g (w q.2) = q.2) : q = (0, g 0) := by
  obtain ⟨hz, ht, he⟩ : q ∈ Revolution.surface w := hT ▸ hq.1
  obtain ⟨hx, hy⟩ := hq.eq_zero_of_linear (a := 2 * q.1 0) (b := 2 * q.1 1)
    (c := -deriv w q.2) fun u hu => by
      obtain ⟨h2, h⟩ := Revolution.of_mem_tangentSpan hw (hT ▸ hq.1) (hT ▸ hu)
      exact ⟨h2, by linarith⟩
  have hx' : q.1 0 = 0 := by linarith
  have hy' : q.1 1 = 0 := by linarith
  have hw0 : w q.2 = 0 := by rw [← he, hx', hy']; ring
  refine Prod.ext (PiLp.ext fun i => ?_) ?_
  · fin_cases i <;> simp [hx', hy', hz]
  · simpa [hw0] using (hinv ht hw0.ge).symm

/-- The bottom of the cap is its one critical point, non-degenerate. -/
theorem cap_critical : cap.IsNondegenerateCriticalPoint (0, 1 / 2) ∧
    ∀ q, cap.IsCriticalPoint q → q = (0, 1 / 2) := by
  have e : ((0, 1 / 2) : SpaceTime) = (0, (fun v : ℝ => (1 + v) / 2) 0) := by norm_num
  rw [e]
  exact ⟨cap.isNondegenerateCriticalPoint_revolution rfl (g := fun v => (1 + v) / 2)
      (by fun_prop) (by rw [(((hasDerivAt_id' (0 : ℝ)).const_add 1).div_const 2).deriv]; norm_num)
      (by norm_num) fun v hv => ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩,
        by simp [Revolution.capRadiusSq]; ring⟩,
    fun q hq => hq.eq_of_revolution (g := fun v => (1 + v) / 2) rfl Revolution.contDiff_capRadiusSq fun _ _ => by
      simp [Revolution.capRadiusSq]⟩

/-- The bottom of the tilted cap is its one critical point, non-degenerate. -/
theorem tiltedCap_critical : tiltedCap.IsNondegenerateCriticalPoint (0, 1 / 2) ∧
    ∀ q, tiltedCap.IsCriticalPoint q → q = (0, 1 / 2) := by
  have hd := contDiff_tilt.differentiable (by simp)
  have hd' := contDiff_tilt_symm.differentiable (by simp)
  have hfix : tilt ((0, 1 / 2) : SpaceTime) = (0, 1 / 2) :=
    Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp [tilt]) rfl
  obtain ⟨⟨hc, hint, f, hf, hf0, hinj, hmem, hhess⟩, huniq⟩ := cap_critical
  have hsnd : ∀ q v, (fderiv ℝ tilt q v).2 = v.2 := fun q v => by
    have h := (hd q).hasFDerivAt.snd.unique (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
    simpa using DFunLike.congr_fun h v
  have hcrit : ∀ q, tiltedCap.IsCriticalPoint q ↔ cap.IsCriticalPoint (tilt.symm q) := fun q => by
    refine and_congr (mem_image_equiv (f := tilt)) ⟨fun h v hv => ?_, fun h v hv => ?_⟩
    · rw [← hsnd (tilt.symm q) v]
      refine h _ ((mem_tangentSpan_image_iff hd hd').2 ?_)
      have e' := EndFixed.fderiv_symm_fderiv hd hd' (tilt.symm q) v
      rw [tilt.apply_symm_apply] at e'
      rwa [e']
    · have h1 := h _ ((mem_tangentSpan_image_iff hd hd').1 hv)
      rwa [← hsnd (tilt.symm q), EndFixed.fderiv_fderiv_symm hd hd'] at h1
  refine ⟨⟨(hcrit _).2 ?_, hint, tilt ∘ f, contDiff_tilt.contDiffAt.comp _ hf,
    by rw [Function.comp_apply, hf0, hfix], ?_, hmem.mono fun y hy => mem_image_of_mem _ hy,
    hhess⟩, fun q hq => ?_⟩
  · rwa [← hfix, Equiv.symm_apply_apply]
  · rw [fderiv_comp _ (hd _) (hf.differentiableAt (by simp))]
    intro u v huv
    refine hinj ?_
    simpa [EndFixed.fderiv_symm_fderiv hd hd'] using congrArg (fderiv ℝ tilt.symm (tilt (f 0))) huv
  · rw [← tilt.apply_symm_apply q, huniq _ ((hcrit q).1 hq), hfix]

end Canon.LinkCobordism
