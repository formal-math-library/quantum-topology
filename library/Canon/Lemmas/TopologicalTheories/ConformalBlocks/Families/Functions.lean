/-
Extension of functions with poles at the points to the nearby curves of a smooth family.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.GlobalTails
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Basic
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Primitive
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.System
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.PolarPrimitive

/-!
# Functions on the curves of a family

Near every parameter of a smooth family of pointed curves there are one number `d` and one set of
parameters over which every function of the central curve, holomorphic off the points and with
poles of orders at most `N ≥ d`, extends to a smooth family of such functions.  A combination of
the corrected polar monomials is holomorphic on a curve as soon as the combination of their forms
vanishes; the monomials of orders at most `d` give every form at the centre, so they cancel the
forms of the others by coefficients smooth in the parameter.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.PolarSystem.isFunctionFamily`: combinations.
* `FarTopology.ConformalBlocks.PointedCurve.PolarSystem.exists_combination`: the central curve.
* `FarTopology.ConformalBlocks.PointedCurve.PolarSystem.exists_cancel`: cancelling the forms.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.exists_functionFamily_eq`: extension.
-/

noncomputable section

open Set Filter Metric BordismB CFT StableMappingClass.Moduli RiemannSurface
open scoped Topology Manifold ContDiff ComplexConjugate

namespace FarTopology.ConformalBlocks.PointedCurve

/-- The Wirtinger derivatives of a combination. -/
theorem wirtinger_sum_mul {ι : Type*} (s : Finset ι) {a : ι → ℂ} {F : ι → ℂ → ℂ} {z : ℂ}
    (hF : ∀ l ∈ s, DifferentiableAt ℝ (F l) z) :
    wirtinger (fun w => ∑ l ∈ s, a l * F l w) z = ∑ l ∈ s, a l * wirtinger (F l) z ∧
      wirtingerBar (fun w => ∑ l ∈ s, a l * F l w) z = ∑ l ∈ s, a l * wirtingerBar (F l) z := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  rw [fderiv_fun_sum fun l hl => (hF l hl).const_mul (a l), sum_apply, Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [fderiv_const_mul (hF l hl), smul_apply, fderiv_apply_eq (F l), smul_eq_mul]
  ring

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : P → PointedCurve S m} {p₀ : P}

/-- The real index of the polar monomials of orders at most `N`. -/
def polarIndex {N : PointIndex S m → ℕ} (a : (Σ i, Fin (N i)) × Bool) :
    (PointIndex S m × ℕ) × Bool :=
  ((a.1.1, a.1.2.1), a.2)

/-- **A combination of corrected monomials with vanishing form is a family of functions.** -/
theorem PolarSystem.isFunctionFamily (T : PolarSystem c p₀) {U : Set P}
    (hU : IsOpen U) (hUT : U ⊆ T.base) {A : Type*} [Fintype A]
    (ι : A → (PointIndex S m × ℕ) × Bool) {N : PointIndex S m → ℕ}
    (hN : ∀ a, (ι a).1.2 < N (ι a).1.1) {b : P → A → ℝ}
    (hb : ∀ a, ContDiffOn ℝ ∞ (fun p => b p a) U)
    (h0 : ∀ p ∈ U, ∑ a, b p a • T.form (ι a) p = 0)
    {v : S.surface.carrier → ℂ} (hv : IsLocallyConstant v) :
    IsFunctionFamily c U N fun p y => (∑ a, (b p a : ℂ) * T.fn (ι a) p y) + v y := by
  classical
  set C := fun p => (c p).complexStructure
  set f : P → S.surface.carrier → ℂ := fun p y => (∑ a, (b p a : ℂ) * T.fn (ι a) p y) + v y
  have hbC : ∀ a p, p ∈ U → ContDiffAt ℝ ∞ (fun q => (b q a : ℂ)) p := fun a p hp =>
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hb a)).contDiffAt (hU.mem_nhds hp)
  have hvd : ∀ (e : atlas ℂ (C p₀).Curve) z, z ∈ e.1.target →
      (fun w => v (e.1.symm w)) =ᶠ[𝓝 z] fun _ => v (e.1.symm z) := fun e z hz =>
    ((e.1.continuousAt_symm hz).preimage_mem_nhds
      ((hv.isOpen_fiber (v (e.1.symm z))).mem_nhds rfl))
  -- smoothness in the charts and holomorphy
  have key : ∀ (e : atlas ℂ (C p₀).Curve) p z, p ∈ U → z ∈ e.1.target →
      (e.1.symm z : S.surface.carrier) ∉ range (c p).point →
      ContDiffAt ℝ ∞ (fun q : P × ℂ => f q.1 (e.1.symm q.2)) (p, z) ∧
        wirtingerBar (fun w => f p (e.1.symm w)) z =
          coefficientFamily C p₀ p e z * wirtinger (fun w => f p (e.1.symm w)) z := by
    intro e p z hp hz hy
    have hF := fun a => T.fn_off (ι a) e p z (hUT hp) hz hy
    have hd : ∀ a, DifferentiableAt ℝ (fun w => T.fn (ι a) p (e.1.symm w)) z := fun a =>
      (Beltrami.contDiffAt_slice (T := fun p w => T.fn (ι a) p (e.1.symm w))
        (hF a).1).differentiableAt (by simp)
    refine ⟨(ContDiffAt.sum fun a _ => ((hbC a p hp).comp (p, z) contDiffAt_fst).mul
      (hF a).1).add ?_, ?_⟩
    · refine (contDiffAt_const (c := v (e.1.symm z))).congr_of_eventuallyEq ?_
      exact (show ContinuousAt (Prod.snd : P × ℂ → ℂ) (p, z) from continuousAt_snd).eventually
        (hvd e z hz)
    · have hv' := hvd e z hz
      have hsum := wirtinger_sum_mul Finset.univ (a := fun a => (b p a : ℂ))
        (F := fun a w => T.fn (ι a) p (e.1.symm w)) fun a _ => hd a
      have hvd' : DifferentiableAt ℝ (fun w => v (e.1.symm w)) z :=
        (differentiableAt_const _).congr_of_eventuallyEq hv'
      have hsd : DifferentiableAt ℝ
          (fun w => ∑ a, (b p a : ℂ) * T.fn (ι a) p (e.1.symm w)) z :=
        DifferentiableAt.fun_sum fun a _ => (hd a).const_mul _
      obtain ⟨h1, h2⟩ := wirtinger_add hsd hvd'
      rw [(wirtinger_congr hv').1,
        (wirtinger_of_differentiableAt (differentiableAt_const (v (e.1.symm z)))).1, deriv_const,
        add_zero, hsum.1] at h1
      rw [(wirtinger_congr hv').2,
        (wirtinger_of_differentiableAt (differentiableAt_const (v (e.1.symm z)))).2,
        add_zero, hsum.2] at h2
      rw [h1, h2, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      have hform := congrArg (fun k : holomorphicOneForms (C p₀).Curve => k.1 e z) (h0 p hp)
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
        Complex.real_smul, ZeroMemClass.coe_zero, Pi.zero_apply] at hform
      calc ∑ a, ((b p a : ℂ) * wirtingerBar (fun w => T.fn (ι a) p (e.1.symm w)) z -
            coefficientFamily C p₀ p e z *
              ((b p a : ℂ) * wirtinger (fun w => T.fn (ι a) p (e.1.symm w)) z))
          = ∑ a, (conj ((b p a : ℂ) * (T.form (ι a) p).1 e z) -
            coefficientFamily C p₀ p e z * ((b p a : ℂ) * (T.form (ι a) p).1 e z)) :=
            Finset.sum_congr rfl fun a _ => by
              rw [map_mul, Complex.conj_ofReal]
              linear_combination (b p a : ℂ) * (hF a).2
        _ = 0 := by
            rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.mul_sum, hform, map_zero, mul_zero,
              sub_zero]
  have hhol : ∀ p ∈ U, (C p).IsHolomorphicOn (f p) (range (c p).point)ᶜ := fun p hp y hy => by
    let y' : (C p₀).Curve := y
    let e : atlas ℂ (C p₀).Curve := chartMem y'
    have hye : y' ∈ e.1.source := mem_chart_source ℂ y'
    have hy' : (e.1.symm (e.1 y') : S.surface.carrier) = y := e.1.left_inv hye
    obtain ⟨h1, h2⟩ := key e p _ hp (e.1.map_source hye) (by rw [hy']; exact hy)
    have h := (C p₀).mdifferentiableAt_of_wirtingerBar_eq (C p) (f := f p) e (e.1.map_source hye)
      ((Beltrami.contDiffAt_slice (T := fun p w => f p (e.1.symm w)) h1).differentiableAt
        (by simp)) h2
    rwa [show (e.1.symm (e.1 y') : S.surface.carrier) = y from hy'] at h
  refine ⟨?_, hhol, fun i => ?_⟩
  · rintro ⟨p, y⟩ ⟨hp, hy⟩
    let y' : (C p₀).Curve := y
    let e : atlas ℂ (C p₀).Curve := chartMem y'
    have hye : y' ∈ e.1.source := mem_chart_source ℂ y'
    exact (((C p₀).contMDiffAt_prod_iff (G := f) e hye).2 (key e p _ hp (e.1.map_source hye)
      (by rw [show (e.1.symm (e.1 y') : S.surface.carrier) = y from e.1.left_inv hye]
          exact hy)).1).contMDiffWithinAt
  · choose R hR hRe using fun a => T.expansion (ι a) i
    set H : P × ℂ → ℂ := fun q => (∑ a, (b q.1 a : ℂ) *
      ((if (ι a).1.1 = i then polarUnit (ι a).2 * q.2 ^ (N i - ((ι a).1.2 + 1)) else 0) +
        q.2 ^ N i * R a q)) + q.2 ^ N i * v ((c q.1).coordInv i q.2)
    have hHd : ContDiffOn ℝ ∞ H (U ×ˢ ball 0 T.radius) := by
      refine (ContDiffOn.sum fun a _ => ?_).add ((contDiffOn_snd.pow _).mul ?_)
      · refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hb a)).comp contDiffOn_fst
          fun q hq => hq.1).mul (ContDiffOn.add ?_
            ((contDiffOn_snd.pow _).mul ((hR a).mono (Set.prod_mono hUT Subset.rfl))))
        split_ifs
        · exact contDiffOn_const.mul (contDiffOn_snd.pow _)
        · exact contDiffOn_const
      · intro q hq
        refine ((contDiffAt_const (c := v ((c q.1).coordInv i q.2))).congr_of_eventuallyEq
          ?_).contDiffWithinAt
        exact ((T.contMDiffOn_coordInv i).contMDiffAt ((T.isOpen_base.prod isOpen_ball).mem_nhds
          ⟨hUT hq.1, hq.2⟩)).continuousAt.preimage_mem_nhds
            ((hv.isOpen_fiber (v ((c q.1).coordInv i q.2))).mem_nhds rfl)
    have hHf : ∀ p ∈ U, ∀ s ∈ ball (0 : ℂ) T.radius, s ≠ 0 →
        f p ((c p).coordInv i s) = H (p, s) / s ^ N i := by
      intro p hp s hs hs0
      have hsN : s ^ N i ≠ 0 := pow_ne_zero _ hs0
      rw [eq_div_iff hsN]
      simp only [f, H, add_mul, Finset.sum_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) (mul_comm _ _)
      obtain ⟨h1, h2⟩ := hRe a p (hUT hp) s hs hs0
      split_ifs with h
      · have hk : s ^ N i = s ^ ((ι a).1.2 + 1) * s ^ (N i - ((ι a).1.2 + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' (h ▸ hN a)]
        rw [h1 h, hk]
        field_simp [pow_ne_zero ((ι a).1.2 + 1) hs0]
      · rw [h2 h]
        ring
    refine ⟨T.radius, T.radius_pos, H, hHd, fun p hp => ?_, hHf⟩
    have hne : ∀ s ∈ ball (0 : ℂ) T.radius, s ≠ 0 →
        DifferentiableAt ℂ (fun s => H (p, s)) s := by
      intro s hs hs0
      obtain ⟨hst, hsp⟩ := T.coordInv_mem i p (hUT hp) s hs
      have hcomp : DifferentiableAt ℂ (fun u => f p ((c p).coordInv i u)) s :=
        mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ))
          (M' := (C p).Curve) s (hhol p hp _ (hsp hs0))
          (((contMDiffOn_symm_of_mem_maximalAtlas ((c p).insertion.2 i).1).contMDiffAt
            (((c p).insertion.coord i).open_target.mem_nhds hst)).mdifferentiableAt (by simp)))
      refine ((differentiableAt_id.pow (N i)).mul hcomp).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hs, isOpen_compl_singleton.mem_nhds hs0] with u hu hu0
      show H (p, u) = u ^ N i * f p ((c p).coordInv i u)
      rw [hHf p hp u hu hu0, mul_div_cancel₀ _ (pow_ne_zero _ hu0)]
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds 0 T.radius_pos)).1
        ⟨fun s hs => (hne s hs.1 hs.2).differentiableWithinAt, ?_⟩
    exact (hHd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => ⟨hp, hs⟩).continuousAt (ball_mem_nhds 0 T.radius_pos)

/-- **The central curve**: a function with `∂̄` a smooth form off the points and poles of orders
at most `N` is a combination of the corrected monomials up to a smooth function. -/
theorem PolarSystem.exists_combination (T : PolarSystem c p₀)
    {θ : atlas ℂ (c p₀).complexStructure.Curve → ℂ → ℂ}
    (hθ : θ ∈ zeroOneForms (c p₀).complexStructure.Curve) {h : S.surface.carrier → ℂ}
    (hh : ∀ (e : atlas ℂ (c p₀).complexStructure.Curve) (z : ℂ), z ∈ e.1.target →
      (e.1.symm z : S.surface.carrier) ∉ range (c p₀).point →
      DifferentiableAt ℝ (fun w => h (e.1.symm w)) z ∧
        wirtingerBar (fun w => h (e.1.symm w)) z = θ e z)
    {N : PointIndex S m → ℕ} (hpole : ∀ i, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), h ((c p₀).coordInv i s) = G s / s ^ N i) :
    ∃ (b : (Σ i, Fin (N i)) × Bool → ℝ) (v : (c p₀).complexStructure.Curve → ℂ),
      IsSmoothFunction v ∧
      dbar v = θ - (fun e z => conj ((∑ a, b a • T.form (polarIndex a) p₀).1 e z)) ∧
      ∀ y : S.surface.carrier, y ∉ range (c p₀).point →
        h y = v y + ∑ a, (b a : ℂ) * T.fn (polarIndex a) p₀ y := by
  classical
  let C := (c p₀).complexStructure
  choose G hG hGe using hpole
  choose a R₀ hR₀ hR₀e using fun i => exists_eq_sum_add (hG i) (N i)
  let b : (Σ i, Fin (N i)) × Bool → ℝ := fun q =>
    cond q.2 (a q.1.1 q.1.2).im (a q.1.1 q.1.2).re
  choose R hR hRe using fun (q : (Σ i, Fin (N i)) × Bool) i => T.expansion (polarIndex q) i
  let K := ∑ q, b q • T.form (polarIndex q) p₀
  let g : S.surface.carrier → ℂ := fun y => h y - ∑ q, (b q : ℂ) * T.fn (polarIndex q) p₀ y
  let rest : PointIndex S m → ℂ → ℂ := fun i s => R₀ i s - ∑ q, (b q : ℂ) * R q i (p₀, s)
  have hrest : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), g ((c p₀).coordInv i s) = rest i s := by
    intro i
    filter_upwards [hGe i, hR₀e i, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds 0 T.radius_pos)] with s h1 h2 (hs0 : s ≠ 0) hs
    simp only [g, rest, h1, h2]
    have hterm : ∀ q : (Σ i, Fin (N i)) × Bool,
        T.fn (polarIndex q) p₀ ((c p₀).coordInv i s) =
          (if q.1.1 = i then polarUnit q.2 * (s ^ (q.1.2.1 + 1))⁻¹ else 0) + R q i (p₀, s) :=
      fun q => by
        obtain ⟨ha, hb⟩ := hRe q i p₀ T.mem_base s hs hs0
        split_ifs with hi
        · exact ha hi
        · rw [hb hi, zero_add]
    simp only [hterm, mul_add, Finset.sum_add_distrib]
    have hpol : ∑ q : (Σ i, Fin (N i)) × Bool,
        (b q : ℂ) * (if q.1.1 = i then polarUnit q.2 * (s ^ (q.1.2.1 + 1))⁻¹ else 0) =
          ∑ k, a i k * (s ^ (k.1 + 1))⁻¹ := by
      rw [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_eq_single i
        (fun j _ hj => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => by
          simp [hj]) (by simp)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_bool]
      simp only [b, polarUnit, cond_true, cond_false, if_true]
      conv_rhs => rw [← Complex.re_add_im (a i k)]
      ring
    rw [hpol]
    exact add_sub_add_left_eq_sub _ _ _
  have hrestc : ∀ i, ContinuousAt (rest i) 0 := fun i =>
    (hR₀ i).continuousAt.sub (tendsto_finsetSum _ fun q _ => continuousAt_const.mul
      (((hR q i).continuousOn.continuousAt ((T.isOpen_base.prod isOpen_ball).mem_nhds
        ⟨T.mem_base, mem_ball_self T.radius_pos⟩)).comp
          (continuousAt_const.prodMk continuousAt_id)))
  let v : C.Curve → ℂ := fun y =>
    if hy : (y : S.surface.carrier) ∈ range (c p₀).point then rest hy.choose 0 else g y
  have hvoff : ∀ y : S.surface.carrier, y ∉ range (c p₀).point → v y = g y := fun y hy => dif_neg hy
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : (y : S.surface.carrier) ∈ range (c p₀).point
    · have hi := hy.choose_spec
      set i := hy.choose
      set ξ := (c p₀).insertion.coord i
      have hys : y ∈ ξ.source := hi ▸ ((c p₀).insertion.2 i).2.1
      have hy0 : ξ y = 0 := hi ▸ ((c p₀).insertion.2 i).2.2
      have hev : v =ᶠ[𝓝 y] rest i ∘ ξ := by
        have h0 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
            g ((c p₀).coordInv i s) = rest i s ∧ (c p₀).coordInv i s ∉ range (c p₀).point := by
          filter_upwards [hrest i, self_mem_nhdsWithin,
            nhdsWithin_le_nhds (ball_mem_nhds 0 T.radius_pos)] with s hs (hs0 : s ≠ 0) hsb
          exact ⟨hs, (T.coordInv_mem i p₀ T.mem_base s hsb).2 hs0⟩
        have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 →
            g ((c p₀).coordInv i s) = rest i s ∧ (c p₀).coordInv i s ∉ range (c p₀).point :=
          eventually_nhdsWithin_iff.1 h0
        filter_upwards [ξ.open_source.mem_nhds hys,
          (ξ.continuousAt hys).eventually (by rw [hy0]; exact h1)] with x hx hx'
        by_cases hx0 : ξ x = 0
        · have hxy : x = y := ξ.injOn hx hys (hx0.trans hy0.symm)
          subst hxy
          show v x = rest i (ξ x)
          rw [hx0]
          exact dif_pos hy
        · obtain ⟨hg, hn⟩ := hx' hx0
          have hxx : (c p₀).coordInv i (ξ x) = x := ξ.left_inv hx
          rw [hxx] at hg hn
          exact (hvoff x hn).trans hg
      refine ContinuousAt.congr_of_eventuallyEq (ContinuousAt.comp ?_ (ξ.continuousAt hys)) hev
      rw [hy0]
      exact hrestc i
    · have hn : ∀ᶠ x : C.Curve in 𝓝 y, (x : S.surface.carrier) ∉ range (c p₀).point :=
        (Set.finite_range (c p₀).point).isClosed.isOpen_compl.mem_nhds hy
      let e : atlas ℂ C.Curve := chartMem y
      have hye : y ∈ e.1.source := mem_chart_source ℂ y
      have hy' : (e.1.symm (e.1 y) : S.surface.carrier) ∉ range (c p₀).point := by
        rw [show (e.1.symm (e.1 y) : S.surface.carrier) = y from e.1.left_inv hye]
        exact hy
      have hd : ContinuousAt (fun w => g (e.1.symm w)) (e.1 y) :=
        (hh e _ (e.1.map_source hye) hy').1.continuousAt.sub
          (tendsto_finsetSum _ fun q _ => continuousAt_const.mul
            (Beltrami.contDiffAt_slice (T := fun p w => T.fn (polarIndex q) p (e.1.symm w))
              (T.fn_off (polarIndex q) e p₀ _ T.mem_base (e.1.map_source hye) hy').1).continuousAt)
      refine (hd.comp (e.1.continuousAt hye)).congr_of_eventuallyEq ?_
      filter_upwards [hn, e.1.open_source.mem_nhds hye] with x hx hxs
      rw [hvoff x hx]
      exact congrArg g (e.1.left_inv hxs).symm
  obtain ⟨hv, hdv⟩ := isSmoothFunction_of_wirtingerBar (v := v)
    (θ := θ - fun e z => conj (K.1 e z)) (sub_mem hθ (conjForm_mem K.2))
    (T := {y : C.Curve | (y : S.surface.carrier) ∈ range (c p₀).point})
    (Set.finite_range (c p₀).point) hvc fun e z hz hy => by
      have hev : v ∘ e.1.symm =ᶠ[𝓝 z] fun w => g (e.1.symm w) := by
        filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds
          ((Set.finite_range (c p₀).point).isClosed.isOpen_compl.mem_nhds hy)] with w hw
        exact hvoff _ hw
      obtain ⟨hd, hθe⟩ := hh e z hz hy
      have hF := fun q : (Σ i, Fin (N i)) × Bool => T.fn_off (polarIndex q) e p₀ z T.mem_base hz hy
      have hFd : ∀ q, DifferentiableAt ℝ (fun w => T.fn (polarIndex q) p₀ (e.1.symm w)) z :=
        fun q => (Beltrami.contDiffAt_slice (T := fun p w => T.fn (polarIndex q) p (e.1.symm w))
          (hF q).1).differentiableAt (by simp)
      have hsum := (wirtinger_sum_mul Finset.univ (a := fun q => (b q : ℂ))
        (F := fun q w => T.fn (polarIndex q) p₀ (e.1.symm w)) fun q _ => hFd q).2
      have hsd : DifferentiableAt ℝ
          (fun w => ∑ q, (b q : ℂ) * T.fn (polarIndex q) p₀ (e.1.symm w)) z :=
        DifferentiableAt.fun_sum fun q _ => (hFd q).const_mul _
      refine ⟨(hd.sub hsd).congr_of_eventuallyEq hev, ?_⟩
      rw [(wirtinger_congr hev).2, show (fun w => g (e.1.symm w)) = fun w =>
        h (e.1.symm w) + -1 * ∑ q, (b q : ℂ) * T.fn (polarIndex q) p₀ (e.1.symm w) from
          funext fun w => by simp [g, sub_eq_add_neg],
        (wirtinger_add hd (hsd.const_mul (-1))).2, (wirtinger_const_mul _ hsd).2, hθe, hsum]
      have hμ : coefficientFamily (fun p => (c p).complexStructure) p₀ p₀ e z = 0 :=
        C.coefficientOf_change_self e hz
      have hval : ∀ q, wirtingerBar (fun w => T.fn (polarIndex q) p₀ (e.1.symm w)) z =
          conj ((T.form (polarIndex q) p₀).1 e z) := fun q => by
        have h2 := (hF q).2
        rwa [hμ, zero_mul, zero_mul, sub_zero, sub_zero] at h2
      simp only [hval, Pi.sub_apply, K, Submodule.coe_sum, Finset.sum_apply,
        Submodule.coe_smul_of_tower, Pi.smul_apply, Complex.real_smul, map_sum, map_mul,
        Complex.conj_ofReal]
      ring
  refine ⟨b, v, hv, hdv, fun y hy => ?_⟩
  rw [hvoff y hy]
  exact (sub_add_cancel _ _).symm

/-- **The low monomials give every form** at the centre. -/
theorem PolarSystem.exists_form_eq (T : PolarSystem c p₀) :
    ∃ d : ℕ, ∀ k : holomorphicOneForms (c p₀).complexStructure.Curve,
      ∃ b : (Σ _ : PointIndex S m, Fin d) × Bool → ℝ,
        ∑ a, b a • T.form (polarIndex a) p₀ = k := by
  classical
  set C := (c p₀).complexStructure
  let x : PointIndex S m → C.Curve := (c p₀).insertion.point
  have hx : Function.Injective x := (c p₀).insertion.point_injective
  have key : ∀ k : holomorphicOneForms C.Curve, ∃ n : ℕ, ∀ d ≥ n,
      ∃ b : (Σ _ : PointIndex S m, Fin d) × Bool → ℝ,
        ∑ a, b a • T.form (polarIndex a) p₀ = k := by
    intro k
    obtain ⟨u, hu, hu0⟩ := exists_dbar_eq_conj_near hx k
    have hθ : (fun e z => conj (k.1 e z)) - dbar u ∈ zeroOneForms C.Curve :=
      sub_mem (conjForm_mem k.2) (dbar_mem hu)
    obtain ⟨h, hh, hm⟩ := exists_dbar_eq_off_points hx (fun y => by
      obtain ⟨i, hi⟩ := (c p₀).exists_point_mem y
      exact ⟨i, hi⟩) hθ fun i => hu0 i (chartMem (x i)) (mem_chart_source ℂ (x i))
    have hmero : ∀ i, _root_.MeromorphicAt (fun s => h ((c p₀).coordInv i s)) 0 := fun i => by
      set φ := (c p₀).insertion.coord i
      obtain ⟨-, hsrc, hzero⟩ := (c p₀).insertion.2 i
      have hsymm0 : φ.symm 0 = x i := by rw [← hzero]; exact φ.left_inv hsrc
      have h1 : _root_.MeromorphicAt (h ∘ (chartAt ℂ (x i)).symm)
          ((chartAt ℂ (x i) ∘ φ.symm) 0) := by
        rw [Function.comp_apply, hsymm0]
        exact hm i
      refine (h1.comp_analyticAt ((c p₀).insertion.analyticAt_chart_coord_symm i)).congr
        (Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
      filter_upwards [(φ.continuousAt_symm (hzero ▸ φ.map_source hsrc)).preimage_mem_nhds
        ((chartAt ℂ (x i)).open_source.mem_nhds (by rw [hsymm0]; exact mem_chart_source ℂ (x i)))]
        with s hs
      exact congrArg h ((chartAt ℂ (x i)).left_inv hs)
    choose n hn using hmero
    refine ⟨Finset.univ.sup n, fun d hd => ?_⟩
    obtain ⟨b, v, hv, hdv, -⟩ := T.exists_combination hθ (h := h)
      (fun e z hz hy => hh e z hz hy) (N := fun _ => d) fun i => by
        refine ⟨fun s => (s - 0) ^ n i • h ((c p₀).coordInv i s) * s ^ (d - n i),
          (hn i).mul (analyticAt_id.pow _), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs0 : s ≠ 0)
        have hle : n i ≤ d := (Finset.le_sup (Finset.mem_univ i)).trans hd
        rw [sub_zero, smul_eq_mul, eq_div_iff (pow_ne_zero _ hs0), mul_comm (s ^ n i), mul_assoc,
          ← pow_add, Nat.add_sub_cancel' hle]
    refine ⟨b, ?_⟩
    have hsum : IsSmoothFunction (v + u) := hv.add hu
    refine sub_eq_zero.1 (eq_zero_of_dbar_add_conj C hsum fun e z _ => ?_).1
    rw [(dbar_add hv hu).1, hdv]
    simp only [Pi.add_apply, Pi.sub_apply, Submodule.coe_sub, map_sub]
    ring
  have := Module.Finite.trans (R := ℝ) ℂ (holomorphicOneForms C.Curve)
  let B := Module.finBasis ℝ (holomorphicOneForms C.Curve)
  choose n hn using fun l => key (B l)
  refine ⟨Finset.univ.sup n, fun k => ?_⟩
  choose b hb using fun l => hn l (Finset.univ.sup n) (Finset.le_sup (Finset.mem_univ l))
  refine ⟨∑ l, B.repr k l • b l, ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, hb]
  exact B.sum_repr k

variable [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
/-- **The low monomials cancel the forms of the others** near the centre, by coefficients smooth
in the parameter, which vanish where there is nothing to cancel. -/
theorem PolarSystem.exists_cancel (T : PolarSystem c p₀) :
    ∃ (d : ℕ) (U : Set P), IsOpen U ∧ p₀ ∈ U ∧ U ⊆ T.base ∧
      ∀ (A : Type) [Fintype A] (ι : A → (PointIndex S m × ℕ) × Bool) (b : P → A → ℝ),
        (∀ a, ContDiffOn ℝ ∞ (fun p => b p a) U) →
        ∃ e : P → (Σ _ : PointIndex S m, Fin d) × Bool → ℝ,
          (∀ a, ContDiffOn ℝ ∞ (fun p => e p a) U) ∧
          (∀ p ∈ U, ∑ a, b p a • T.form (ι a) p + ∑ a, e p a • T.form (polarIndex a) p = 0) ∧
          ∀ p ∈ U, ∑ a, b p a • T.form (ι a) p = 0 → e p = 0 := by
  classical
  obtain ⟨d, hd⟩ := T.exists_form_eq
  set C := (c p₀).complexStructure
  let V := holomorphicOneForms C.Curve
  have := Module.Finite.trans (R := ℝ) ℂ V
  let Θ : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFun
  let J := (Σ _ : PointIndex S m, Fin d) × Bool
  let L : P → (J → ℝ) →ₗ[ℝ] V := fun p =>
    ∑ a, (LinearMap.proj a).smulRight (T.form (polarIndex a) p)
  have hL : ∀ p x, L p x = ∑ a, x a • T.form (polarIndex a) p := fun p x => by
    simp [L, LinearMap.sum_apply]
    rfl
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (L p₀)
    (LinearMap.range_eq_top.2 fun k => by
      obtain ⟨b, hb⟩ := hd k
      exact ⟨b, by rw [hL, hb]⟩)
  let E := Fin (Module.finrank ℝ V) → ℝ
  let sE : E →L[ℝ] (J → ℝ) := LinearMap.toContinuousLinearMap (s ∘ₗ Θ.symm.toLinearMap)
  let M : P → E →L[ℝ] E := fun p =>
    LinearMap.toContinuousLinearMap (Θ.toLinearMap ∘ₗ L p ∘ₗ s ∘ₗ Θ.symm.toLinearMap)
  have hform : ∀ j, ContDiffOn ℝ ∞ (fun p => Θ (T.form j p)) T.base := fun j =>
    contDiffOn_pi.2 fun l => T.contDiffOn_form j (LinearMap.proj l ∘ₗ Θ.toLinearMap)
  have hM : ContDiffOn ℝ ∞ M T.base := contDiffOn_clm_apply.2 fun x =>
    (ContDiffOn.sum (s := (Finset.univ : Finset J)) fun a _ =>
      (hform (polarIndex a)).const_smul (s (Θ.symm x) a)).congr fun p _ => by
        simp [M, hL, map_sum, map_smul]
  have hM₀ : M p₀ = 1 := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun hs (Θ.symm x)
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h
    show Θ (L p₀ (s (Θ.symm x))) = x
    rw [h, LinearEquiv.apply_symm_apply]
  set U : Set P := T.base ∩ M ⁻¹' {A | IsUnit A}
  have hU : IsOpen U := hM.continuousOn.isOpen_inter_preimage T.isOpen_base Units.isOpen
  refine ⟨d, U, hU, ⟨T.mem_base, show IsUnit (M p₀) by rw [hM₀]; exact isUnit_one⟩,
    inter_subset_left, fun A _ ι b hb => ?_⟩
  let r : P → E := fun p => ∑ a, b p a • Θ (T.form (ι a) p)
  have hr : ContDiffOn ℝ ∞ r U := ContDiffOn.sum fun a _ =>
    (hb a).smul ((hform (ι a)).mono inter_subset_left)
  have hinv : ContDiffOn ℝ ∞ (fun p => Ring.inverse (M p)) U := fun p hp =>
    ((Beltrami.contDiffAt_inverse_of_isUnit hp.2).comp p
      (hM.contDiffAt (T.isOpen_base.mem_nhds hp.1))).contDiffWithinAt
  refine ⟨fun p a => -(sE (Ring.inverse (M p) (r p))) a, fun a =>
    ((contDiffOn_pi.1 (sE.contDiff.comp_contDiffOn (hinv.clm_apply hr))) a).neg,
    fun p hp => Θ.injective ?_, fun p _ h0 => funext fun a => ?_⟩
  · have h1 : M p (Ring.inverse (M p) (r p)) = r p := by
      rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hp.2, one_apply_eq_self]
    have h2 : Θ (L p (sE (Ring.inverse (M p) (r p)))) = r p := h1
    rw [hL, map_sum] at h2
    simp only [map_smul] at h2
    rw [map_zero, map_add, map_sum, map_sum]
    simp only [map_smul, neg_smul, Finset.sum_neg_distrib]
    rw [h2]
    exact add_neg_cancel _
  · have hr0 : r p = 0 := by simpa [r, map_sum, map_smul] using congrArg Θ h0
    simp [hr0]

/-- **Extension to the nearby curves**: near `p₀` every function of the central curve with poles
of orders at most `N ≥ d` at the points, and no other, is a member of a smooth family. -/
theorem IsSmoothFamily.exists_functionFamily_eq (hc : IsSmoothFamily c) (p₀ : P) :
    ∃ (d : ℕ) (U : Set P), IsOpen U ∧ p₀ ∈ U ∧
      ∀ (N : PointIndex S m → ℕ), (∀ i, d ≤ N i) → ∀ g : S.surface.carrier → ℂ,
        (c p₀).complexStructure.IsHolomorphicOn g (range (c p₀).point)ᶜ →
        (∀ i, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
          ∀ᶠ s in 𝓝[≠] (0 : ℂ), g ((c p₀).coordInv i s) = G s / s ^ N i) →
        ∃ f : P → S.surface.carrier → ℂ, IsFunctionFamily c U N f ∧
          EqOn (f p₀) g (range (c p₀).point)ᶜ := by
  classical
  obtain ⟨T⟩ := nonempty_polarSystem hc p₀
  obtain ⟨d, U, hU, hp₀, hUT, hcancel⟩ := T.exists_cancel
  set C := (c p₀).complexStructure
  refine ⟨d, U, hU, hp₀, ?_⟩
  intro N hN g hg hpole
  obtain ⟨b₀, v, hv, hdv, hgv⟩ := T.exists_combination (θ := 0) (zero_mem _) (h := g)
    (fun e z hz hy => by
      have hmd := hg _ hy
      have hd := ((mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ))
        (M' := C.Curve) z hmd (((contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (n := ω) e.2)).contMDiffAt
            (e.1.open_target.mem_nhds hz)).mdifferentiableAt (by simp)))) :
          DifferentiableAt ℂ (fun w => g (e.1.symm w)) z)
      exact ⟨hd.restrictScalars ℝ, (wirtinger_of_differentiableAt hd).2⟩) hpole
  have huniq := eq_zero_of_dbar_add_conj C hv (k := ∑ a, b₀ a • T.form (polarIndex a) p₀)
    fun e z _ => by
      rw [hdv]
      simp
  obtain ⟨e, he, hform, hzero⟩ :=
    hcancel _ polarIndex (fun _ => b₀) fun _ => contDiffOn_const
  refine ⟨fun p y => (∑ a, (Sum.elim b₀ (e p) a : ℝ) *
      T.fn (Sum.elim polarIndex polarIndex a) p y) + v y,
    T.isFunctionFamily hU hUT _
      (Sum.rec (fun a => a.1.2.2) fun a => a.1.2.2.trans_le (hN a.1.1))
      (Sum.rec (fun a => contDiffOn_const) he)
      (fun p hp => ?_) huniq.2, fun y hy => ?_⟩
  · rw [Fintype.sum_sum_type]
    exact hform p hp
  · show (∑ a, (Sum.elim b₀ (e p₀) a : ℝ) * T.fn (Sum.elim polarIndex polarIndex a) p₀ y) + v y =
      g y
    rw [hgv y hy, hzero p₀ hp₀ huniq.1, Fintype.sum_sum_type]
    simp [add_comm]

end FarTopology.ConformalBlocks.PointedCurve

end
