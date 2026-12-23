/-
Half-discs at a circle and the components of a complement beside them.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.StraighteningCoordinates
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Half-discs at a circle

Let a closed set `W` of a surface be, near a circle, that circle alone.  Around each point of the
circle a positive disc has the circle as its imaginary axis; its two halves lie in components of
the complement of `W`, and these are the only components with that point in their closure.  So a
component with one point of the circle in its closure has all of the circle there, and at most
two components do.

## Main results

* `FloerAnalysis.BP.IsDisc.comp_mul`: a disc after a rotation and scaling of the plane.
* `Sutured.exists_disc_axis`: the disc.
* `Sutured.connectedComponentIn_half`: a half lies in one component.
* `Sutured.mem_closure_component_iff`: the components at a point of the axis.
* `Sutured.range_subset_closure_component`: all of the circle or none.
* `Sutured.component_eq_or_of_adjacent`: at most two components are beside a circle.
-/

open Set Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- A disc read after multiplication by a non-zero number is a disc. -/
theorem IsDisc.comp_mul {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ψ : ℂ → S} {O : Set ℂ} (h : IsDisc ψ O) {a : ℂ} (ha : a ≠ 0) :
    IsDisc (fun z => ψ (a * z)) ((fun z => a * z) ⁻¹' O) := by
  have hm : ContDiff ℝ ∞ fun z : ℂ => a * z := contDiff_const.mul contDiff_id
  refine ⟨h.isOpen.preimage hm.continuous,
    h.contMDiffOn.comp hm.contMDiff.contMDiffOn fun _ hz => hz,
    fun x hx y hy hxy => mul_left_cancel₀ ha (h.injOn hx hy hxy), fun z hz => ?_⟩
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (a * z)
  let T : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => a * w) z
  have hcomp : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => ψ (a * w)) z : ℂ →L[ℝ] ℂ) = A.comp T :=
    mfderiv_comp z (h.mdifferentiableAt hz) (hm.contMDiff.mdifferentiableAt (by simp))
  have hT : T.det = Complex.normSq a := by
    refine HS.det_of_forall_eq_mul fun v => ?_
    have hd : HasFDerivAt (fun w : ℂ => a * w) (a • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).const_mul a
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => a * w) z : ℂ →L[ℝ] ℂ) v = _
    rw [hd.hasMFDerivAt.mfderiv]
    exact mul_comm a v
  calc (0 : ℝ) < A.det * T.det := mul_pos (h.det_pos _ hz) (hT ▸ Complex.normSq_pos.2 ha)
    _ = (A.comp T).det := (det_comp A T).symm
    _ = _ := congrArg ContinuousLinearMap.det hcomp.symm

end FloerAnalysis.BP

namespace Sutured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {c : Fin d → Circle → S} {W : Set S}

/-- **The disc at a point of a circle**, with the circle as its imaginary axis and inside a given
neighbourhood of the point. -/
theorem exists_disc_axis
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {j : Fin d} {p : S}
    (hp : p ∈ range (c j)) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ ψ O, FloerAnalysis.BP.IsDisc ψ O ∧ ball (0 : ℂ) 1 ⊆ O ∧ ψ 0 = p ∧
      (∀ z ∈ ball (0 : ℂ) 1, ψ z ∈ U) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ψ z ∈ range (c j) ↔ z.re = 0 := by
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  have hcf := FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding hc hd
  have hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ) :=
    fun k => (hc k).contMDiff.comp contMDiff_circleExp
  set p := c j (Circle.exp θ)
  have hN : ∀ᶠ y in 𝓝 p, y ∈ U ∧ (y ∈ ⋃ k, range (c k) → y ∈ range (c j)) := by
    refine Eventually.and hU ?_
    have hev : ∀ᶠ y in 𝓝 p, ∀ k, y ∈ range (c k) → k = j := eventually_all.2 fun k => by
      rcases eq_or_ne k j with hk | hk
      · exact Eventually.of_forall fun _ _ => hk
      · exact ((hcf.isClosed_range k).isOpen_compl.eventually_mem
          (disjoint_right.1 (hd hk) ⟨_, rfl⟩)).mono fun y hy h => absurd h hy
    filter_upwards [hev] with y hy hyU
    obtain ⟨k, hk⟩ := mem_iUnion.1 hyU
    exact hy k hk ▸ hk
  obtain ⟨r, Ψ, -, -, hΨ, hsub, -, hax⟩ :=
    FloerAnalysis.exists_straightening_arc (n := ⊤) (by simp) hcf hsm j θ hN
  have hsrc : ∀ w ∈ ball (0 : ℂ) 1, Ψ.symm w ∈ Ψ.source := fun w hw =>
    Ψ.map_target (hΨ.target_eq.symm ▸ hw)
  have hR : ∀ w ∈ ball (0 : ℂ) 1, Ψ (Ψ.symm w) = w := fun w hw =>
    Ψ.right_inv (hΨ.target_eq.symm ▸ hw)
  have hchart : ∀ w ∈ ball (0 : ℂ) 1, Ψ.symm w ∈ (chartAt ℂ p).source := fun w hw =>
    hΨ.source_subset (hsrc w hw)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hdisc : FloerAnalysis.BP.IsDisc Ψ.symm (ball (0 : ℂ) 1) := by
    have hcm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ.symm (ball (0 : ℂ) 1) := by
      refine ((contMDiffOn_chart_symm (x := p) (n := ∞)).comp hΨ.contDiffOn.contMDiffOn
        fun w hw => (chartAt ℂ p).map_source (hchart w hw)).congr fun w hw => ?_
      exact ((chartAt ℂ p).left_inv (hchart w hw)).symm
    refine ⟨isOpen_ball, hcm, Ψ.symm.injOn.mono (by simp [hΨ.target_eq]), fun w hw => ?_⟩
    obtain ⟨m, hm, he⟩ := FloerAnalysis.HS.exists_pos_det_chartAt_comp
      ((hcm.contMDiffAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt (by simp)) (hchart w hw)
    exact pos_of_mul_pos_right (he ▸ hΨ.det_pos w hw) hm.le
  have hmul : ∀ z ∈ ball (0 : ℂ) 1, Complex.I * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    simpa [mem_ball_zero_iff] using hz
  refine ⟨fun z => Ψ.symm (Complex.I * z), _, hdisc.comp_mul Complex.I_ne_zero, hmul, ?_,
    fun z hz => (hsub (hsrc _ (hmul z hz))).1, fun z hz => ?_⟩
  · show Ψ.symm (Complex.I * 0) = p
    rw [mul_zero, ← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  · have h := hax _ (hsrc _ (hmul z hz))
    rw [hR _ (hmul z hz), Complex.I_mul_im] at h
    exact ⟨fun hj => h.1 (mem_iUnion.2 ⟨j, hj⟩),
      fun h0 => (hsub (hsrc _ (hmul z hz))).2 (h.2 h0)⟩

variable {ψ : ℂ → S} {O : Set ℂ}

omit [RiemannSurface S] in
/-- **A half lies in one component.** -/
theorem connectedComponentIn_half (hψ : FloerAnalysis.BP.IsDisc ψ O) (hO : ball (0 : ℂ) 1 ⊆ O)
    (hW : ∀ z ∈ ball (0 : ℂ) 1, ψ z ∈ W ↔ z.re = 0) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (h : 0 < z.re * w.re) :
    connectedComponentIn Wᶜ (ψ z) = connectedComponentIn Wᶜ (ψ w) := by
  set H := ball (0 : ℂ) 1 ∩ {u | 0 < (z.re • Complex.reCLM) u}
  have hH : IsPreconnected H := ((convex_ball (0 : ℂ) 1).inter
    (convex_halfSpace_gt (z.re • Complex.reCLM).toLinearMap.isLinear 0)).isPreconnected
  have hsub : ψ '' H ⊆ Wᶜ := by
    rintro _ ⟨u, hu, rfl⟩ huW
    have h0 : 0 < z.re * u.re := by simpa using hu.2
    simp [(hW u hu.1).1 huW] at h0
  have hzH : z ∈ H := ⟨hz, by simpa using mul_self_pos.2 (left_ne_zero_of_mul h.ne')⟩
  have hwH : w ∈ H := ⟨hw, by simpa using h⟩
  exact connectedComponentIn_eq ((hH.image ψ (hψ.contMDiffOn.continuousOn.mono
    (inter_subset_left.trans hO))).subset_connectedComponentIn (mem_image_of_mem ψ hzH) hsub
      (mem_image_of_mem ψ hwH))

/-- **The components at a point of the axis** are those of the two halves. -/
theorem mem_closure_component_iff (hψ : FloerAnalysis.BP.IsDisc ψ O) (hO : ball (0 : ℂ) 1 ⊆ O)
    (hW : ∀ z ∈ ball (0 : ℂ) 1, ψ z ∈ W ↔ z.re = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz0 : z.re = 0) {x : S} :
    ψ z ∈ closure (connectedComponentIn Wᶜ x) ↔
      connectedComponentIn Wᶜ x = connectedComponentIn Wᶜ (ψ (1 / 2)) ∨
        connectedComponentIn Wᶜ x = connectedComponentIn Wᶜ (ψ (-1 / 2)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hp : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧ (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    constructor <;> norm_num [mem_ball_zero_iff]
  constructor
  · intro h
    obtain ⟨q, ⟨w, hw, rfl⟩, hq⟩ := mem_closure_iff.1 h _ (hψ.isOpen_image isOpen_ball hO)
      (mem_image_of_mem ψ hz)
    have hw0 : w.re ≠ 0 := fun h0 => connectedComponentIn_subset _ _ hq ((hW w hw).2 h0)
    rw [connectedComponentIn_eq hq]
    rcases lt_or_gt_of_ne hw0 with hlt | hgt
    · exact Or.inr (connectedComponentIn_half hψ hO hW hw hp.2 (by norm_num; linarith))
    · exact Or.inl (connectedComponentIn_half hψ hO hW hw hp.1 (by norm_num; linarith))
  · have key : ∀ e ∈ ball (0 : ℂ) 1, e.re ≠ 0 →
        ψ z ∈ closure (connectedComponentIn Wᶜ (ψ e)) := by
      intro e he he0
      set g : ℝ → ℂ := fun t => z + t • (e - z)
      have hball : ∀ t ∈ Ioc (0 : ℝ) 1, g t ∈ ball (0 : ℂ) 1 := fun t ht =>
        (convex_ball 0 1).add_smul_sub_mem hz he ⟨ht.1.le, ht.2⟩
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ψ (g t) ∈ connectedComponentIn Wᶜ (ψ e) := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        have hre : (g t).re = t * e.re := by simp [g, hz0]
        have hgW : ψ (g t) ∉ W := fun h => mul_ne_zero ht.1.ne' he0
          (hre ▸ (hW _ (hball t ⟨ht.1, ht.2.le⟩)).1 h)
        rw [← connectedComponentIn_half hψ hO hW (hball t ⟨ht.1, ht.2.le⟩) he
          (by rw [hre, mul_assoc]; exact mul_pos ht.1 (mul_self_pos.2 he0))]
        exact mem_connectedComponentIn hgW
      exact mem_closure_of_tendsto ((hψ.contMDiffOn.continuousOn.continuousAt
        (hψ.isOpen.mem_nhds (hO hz))).tendsto.comp
          (((show Continuous g by fun_prop).tendsto' 0 z (by simp [g])).mono_left
            nhdsWithin_le_nhds)) hev
    rintro (h | h) <;> rw [h]
    · exact key _ hp.1 (by norm_num)
    · exact key _ hp.2 (by norm_num)

variable (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
  (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {j : Fin d}
  (hnear : ∀ q ∈ range (c j), ∀ᶠ y in 𝓝 q, y ∈ W ↔ y ∈ range (c j))

include hc hd hnear

/-- A disc at a point of a circle that is all of `W` nearby. -/
theorem exists_disc_axis_walls {p : S} (hp : p ∈ range (c j)) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ ψ O, FloerAnalysis.BP.IsDisc ψ O ∧ ball (0 : ℂ) 1 ⊆ O ∧ ψ 0 = p ∧
      (∀ z ∈ ball (0 : ℂ) 1, ψ z ∈ U) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (ψ z ∈ range (c j) ↔ z.re = 0) ∧ (ψ z ∈ W ↔ z.re = 0) := by
  obtain ⟨ψ, O, hψ, hO, h0, hsub, hax⟩ :=
    exists_disc_axis hc hd hp (inter_mem hU (hnear p hp))
  exact ⟨ψ, O, hψ, hO, h0, fun z hz => (hsub z hz).1,
    fun z hz => ⟨hax z hz, (hsub z hz).2.trans (hax z hz)⟩⟩

/-- A component beside a point of a circle is beside all of it. -/
theorem range_subset_closure_component {x p : S} (hp : p ∈ range (c j))
    (hpx : p ∈ closure (connectedComponentIn Wᶜ x)) :
    range (c j) ⊆ closure (connectedComponentIn Wᶜ x) := by
  have hcont : Continuous (c j) := (hc j).isEmbedding.continuous
  have hopen : IsOpen {s | c j s ∈ closure (connectedComponentIn Wᶜ x)} := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    obtain ⟨ψ, O, hψ, hO, h0, -, hax⟩ :=
      exists_disc_axis_walls hc hd hnear (mem_range_self s) (univ_mem (f := 𝓝 (c j s)))
    have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      ((hψ.isOpen_image isOpen_ball hO).mem_nhds ⟨0, mem_ball_self one_pos, h0⟩)] with t ht
    obtain ⟨z, hz, hzt⟩ := ht
    show c j t ∈ closure _
    rw [← hzt, mem_closure_component_iff hψ hO (fun w hw => (hax w hw).2) hz
      ((hax z hz).1.1 ⟨t, hzt.symm⟩)]
    exact (mem_closure_component_iff hψ hO (fun w hw => (hax w hw).2) (mem_ball_self one_pos)
      (by simp)).1 (h0 ▸ hs)
  obtain ⟨u, rfl⟩ := hp
  have huniv : {s | c j s ∈ closure (connectedComponentIn Wᶜ x)} = univ :=
    IsClopen.eq_univ ⟨isClosed_closure.preimage hcont, hopen⟩ ⟨u, hpx⟩
  exact range_subset_iff.2 fun s => huniv.symm.subset (mem_univ s)

/-- At most two components are beside a circle. -/
theorem component_eq_or_of_adjacent {x y z : S}
    (hxj : range (c j) ⊆ closure (connectedComponentIn Wᶜ x))
    (hyj : range (c j) ⊆ closure (connectedComponentIn Wᶜ y))
    (hzj : range (c j) ⊆ closure (connectedComponentIn Wᶜ z))
    (hne : connectedComponentIn Wᶜ x ≠ connectedComponentIn Wᶜ y) :
    connectedComponentIn Wᶜ z = connectedComponentIn Wᶜ x ∨
      connectedComponentIn Wᶜ z = connectedComponentIn Wᶜ y := by
  obtain ⟨ψ, O, hψ, hO, h0, -, hax⟩ :=
    exists_disc_axis_walls hc hd hnear (mem_range_self 1) (univ_mem (f := 𝓝 (c j 1)))
  have h : ∀ {q : S}, range (c j) ⊆ closure (connectedComponentIn Wᶜ q) →
      connectedComponentIn Wᶜ q = connectedComponentIn Wᶜ (ψ (1 / 2)) ∨
        connectedComponentIn Wᶜ q = connectedComponentIn Wᶜ (ψ (-1 / 2)) := fun hqj =>
    (mem_closure_component_iff hψ hO (fun w hw => (hax w hw).2) (mem_ball_self one_pos)
      (by simp)).1 (h0 ▸ hqj (mem_range_self 1))
  rcases h hxj with e₁ | e₁ <;> rcases h hyj with e₂ | e₂ <;>
    rcases h hzj with e₃ | e₃ <;> simp_all

end Sutured

end
