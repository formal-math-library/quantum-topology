import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Topology.Plane.LogBranch
import Mathlib.Topology.Separation.Lemmas

/-!
# Normal rims

A sheet is turning on the sutures when on each suture that is not filled its map to the circle
misses one or along some parameter has an angle that takes each value over one only once. Sheets
with more copies of `R₊` turn alike, and a turning sheet without trivial circle in `R₊` or `R₋` has
a normal rim when it is coherent at the filled sutures and no suture that is not filled bounds a
disc in the edge off the filled ones: along an arc of a suture in a disc of the edge the angle
takes different values at two crossings with the rim.

## Main definitions

* `Canon.Sutured.Piece.IsTurningOnSutures`

## Main results

* `Canon.Sutured.Piece.IsShifted.isTurningOnSutures`
* `Canon.Sutured.Piece.IsTurningOnSutures.not_hasBigon`,
  `Canon.Sutured.Piece.IsTurningOnSutures.hasNormalRim`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- On each suture that is not filled the map misses one, or along a parameter it has an angle
that takes each value over one only once. -/
def IsTurningOnSutures (P : Piece N) (φ : N → ℂ) : Prop :=
  ∀ x ∈ P.sutures \ P.filled, (∀ y ∈ connectedComponentIn P.sutures x, φ y ≠ 1) ∨
    ∃ (h : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧
      (∀ t, (Circle.exp (θ t) : ℂ) = φ (h.symm (Circle.exp t))) ∧
      ∀ s t, θ s = θ t → φ (h.symm (Circle.exp s)) = 1 → s = t

variable {P : Piece N} {φ₀ φ : N → ℂ} {δ : ℝ} {o : N → ℝ} {k : ℕ}

/-- Turning depends only on the values on the sutures. -/
theorem IsTurningOnSutures.congr (h : P.IsTurningOnSutures φ₀) (he : EqOn φ φ₀ P.sutures) :
    P.IsTurningOnSutures φ := fun x hx => (h x hx).imp
  (fun h' y hy => he (connectedComponentIn_subset _ _ hy) ▸ h' y hy) fun h' => by
    obtain ⟨c, θ, hθ, hθe, h1⟩ := h'
    have hc : ∀ t, φ (c.symm (Circle.exp t)) = φ₀ (c.symm (Circle.exp t)) := fun t =>
      he (connectedComponentIn_subset _ _ (c.symm (Circle.exp t)).2)
    exact ⟨c, θ, hθ, fun t => (hθe t).trans (hc t).symm,
      fun s t hst hs => h1 s t hst (hc s ▸ hs)⟩

/-- Copies of `R₊` keep it. -/
theorem IsShifted.isTurningOnSutures (hφ : P.IsShifted φ₀ δ o k φ) (ho : P.IsSideChoice δ o)
    (hδ : 0 ≤ δ) (h : P.IsTurningOnSutures φ₀) : P.IsTurningOnSutures φ :=
  h.congr (hφ.eq_on_sutures ho hδ)

/-- A map of norm one on a disc has an angle. -/
theorem exists_angle_of_isDiscMap {g : ℂ → N} (hg : IsDiscMap g) (hφ : P.IsSheet φ)
    (hgU : MapsTo g (closedBall 0 1) P.edge) :
    ∃ θ : ℂ → ℝ, ContinuousOn θ (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (Circle.exp (θ z) : ℂ) = φ (g z) := by
  have hn : ∀ z ∈ closedBall (0 : ℂ) 1, ‖φ (g z)‖ = 1 := fun z hz =>
    hφ.norm_eq_one _ (edge_subset_side (hgU hz))
  obtain ⟨L, hL, hLe⟩ := hasLogOn_of_convex (convex_closedBall (0 : ℂ) 1)
    (hφ.contMDiff.continuous.comp_continuousOn hg.continuousOn) fun z hz h0 => by
      have := hn z hz
      rw [comp_apply] at h0
      rw [h0, norm_zero] at this
      exact zero_ne_one this
  refine ⟨fun z => (L z).im, Complex.continuous_im.comp_continuousOn hL, fun z hz => ?_⟩
  have hre : (L z).re = 0 := by
    have h := hn z hz
    rw [show φ (g z) = Complex.exp (L z) from (hLe z hz).symm, Complex.norm_exp] at h
    simpa using h
  rw [Circle.coe_exp, show φ (g z) = Complex.exp (L z) from (hLe z hz).symm]
  exact congrArg Complex.exp (Complex.ext (by simp [hre]) (by simp))

/-- Two angles of one map on a connected set differ by a constant. -/
private theorem sub_eq_sub_of_exp_eq {X : Type*} [TopologicalSpace X] {θ θ' : X → ℝ} {S : Set X}
    (hS : IsPreconnected S) (hθ : ContinuousOn θ S) (hθ' : ContinuousOn θ' S)
    (he : ∀ z ∈ S, Circle.exp (θ z) = Circle.exp (θ' z)) {z w : X} (hz : z ∈ S) (hw : w ∈ S) :
    θ z - θ' z = θ w - θ' w := by
  have hcount : ((fun z => θ z - θ' z) '' S).Countable :=
    (Set.countable_range fun i : ℤ => (i : ℝ) * (2 * π)).mono <| by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := Circle.exp_eq_one.1
        (show Circle.exp (θ y - θ' y) = 1 by rw [Circle.exp_sub, he y hy, div_self'])
      exact ⟨i, hi.symm⟩
  exact hcount.isTotallyDisconnected _ subset_rfl (hS.image _ (hθ.sub hθ'))
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- A suture that meets the rim and along which the angle takes each value over one once misses
the open disc of a circle of the rim: on an arc of it across the disc the angle would take one value
at both ends. -/
private theorem disjoint_component_image_ball {g : ℂ → N} (hg : IsDiscMap g)
    (hgU : MapsTo g (closedBall 0 1) P.edge) (hgS : MapsTo g (sphere 0 1) (P.rim φ))
    (hφ : P.IsSheet φ) {x : N} (h : connectedComponentIn P.sutures x ≃ₜ Circle) {θ : ℝ → ℝ}
    (hθ : Continuous θ)
    (hθe : ∀ t, (Circle.exp (θ t) : ℂ) = φ (h.symm (Circle.exp t)))
    (h1 : ∀ s t, θ s = θ t → φ (h.symm (Circle.exp s)) = 1 → s = t)
    (hone : ∃ y ∈ connectedComponentIn P.sutures x, φ y = 1) :
    Disjoint (connectedComponentIn P.sutures x) (g '' ball 0 1) := by
  obtain ⟨α, hα, hαe⟩ := exists_angle_of_isDiscMap hg hφ hgU
  obtain ⟨O, hO, hOe⟩ := hg.exists_isOpen_inter_eq P.hasPlaneCharts_edge hgU
  set R := invFunOn g (closedBall 0 1)
  have hRm : ∀ y ∈ g '' closedBall 0 1, R y ∈ closedBall (0 : ℂ) 1 ∧ g (R y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hR : ContinuousOn (α ∘ R) (g '' closedBall 0 1) :=
    hα.comp (continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn)
      fun y hy => (hRm y hy).1
  set c : ℝ → N := fun t => (h.symm (Circle.exp t) : N)
  have hc : Continuous c :=
    continuous_subtype_val.comp (h.symm.continuous.comp Circle.exp.continuous)
  have hcO : ∀ t, c t ∈ O → c t ∈ g '' ball 0 1 := fun t ht =>
    hOe.le ⟨(connectedComponentIn_subset _ _ (h.symm (Circle.exp t)).2).1, ht⟩
  have hper : ∀ (t : ℝ) (n : ℤ), c (t + n * (2 * π)) = c t := fun t n => by
    simp only [c, Circle.exp_eq_exp.2 ⟨n, rfl⟩]
  -- the angle of the disc less the angle of the suture is constant on intervals in the disc
  have hdiff : ∀ {S : Set ℝ}, IsPreconnected S → MapsTo c S (g '' closedBall 0 1) →
      ∀ s ∈ S, ∀ t ∈ S, α (R (c s)) - θ s = α (R (c t)) - θ t := fun hS hcS s hs t ht =>
    sub_eq_sub_of_exp_eq hS (hR.comp hc.continuousOn hcS) hθ.continuousOn (fun u hu =>
      Subtype.ext (by
        show (Circle.exp (α (R (c u))) : ℂ) = Circle.exp (θ u)
        rw [hαe _ (hRm _ (hcS hu)).1, (hRm _ (hcS hu)).2, hθe])) hs ht
  refine Set.disjoint_left.2 fun y hyC hyB => ?_
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (h ⟨y, hyC⟩)
  have hc₀ : c t₀ = y := by simp only [c, ht₀, h.symm_apply_apply]
  have hyO : c t₀ ∈ O := hc₀ ▸ (hOe.ge hyB).2
  by_cases hall : ∀ t, c t ∈ O
  · -- a suture inside the disc has a periodic angle, so a constant one
    obtain ⟨w, hwC, hw⟩ := hone
    obtain ⟨t₁, ht₁⟩ := Circle.exp_surjective (h ⟨w, hwC⟩)
    have hd := hdiff isPreconnected_univ
      (fun t _ => image_mono ball_subset_closedBall (hcO t (hall t))) t₁ trivial
      (t₁ + ((1 : ℤ) : ℝ) * (2 * π)) trivial
    rw [hper t₁ 1] at hd
    have := h1 t₁ (t₁ + ((1 : ℤ) : ℝ) * (2 * π)) (by linarith)
      (by rw [ht₁, h.symm_apply_apply]; exact hw)
    simp [Real.pi_ne_zero] at this
  push Not at hall
  obtain ⟨t₂, ht₂⟩ := hall
  -- the first exits on both sides
  set Z : Set ℝ := c ⁻¹' Oᶜ
  have hZ : IsClosed Z := hO.isClosed_compl.preimage hc
  have hπ := Real.two_pi_pos
  obtain ⟨n, hn⟩ : ∃ n : ℤ, t₂ + n * (2 * π) < t₀ :=
    ⟨⌊(t₀ - t₂) / (2 * π)⌋ - 1, by
      have := (le_div_iff₀ hπ).1 (Int.floor_le ((t₀ - t₂) / (2 * π)))
      push_cast
      linarith⟩
  obtain ⟨m, hm'⟩ : ∃ m : ℤ, t₀ < t₂ + m * (2 * π) :=
    ⟨⌊(t₀ - t₂) / (2 * π)⌋ + 1, by
      have := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one ((t₀ - t₂) / (2 * π)))
      push_cast
      linarith⟩
  obtain ⟨a, ⟨haZ, ha⟩, hamax⟩ := (isCompact_Icc.inter_left hZ).exists_isGreatest
    (s := Z ∩ Icc (t₂ + n * (2 * π)) t₀)
    ⟨_, show c (t₂ + n * (2 * π)) ∈ Oᶜ by rwa [hper], le_rfl, hn.le⟩
  obtain ⟨b, ⟨hbZ, hb⟩, hbmin⟩ := (isCompact_Icc.inter_left hZ).exists_isLeast
    (s := Z ∩ Icc t₀ (t₂ + m * (2 * π)))
    ⟨_, show c (t₂ + m * (2 * π)) ∈ Oᶜ by rwa [hper], hm'.le, le_rfl⟩
  have hat : a < t₀ := ha.2.lt_of_ne fun e => haZ (e ▸ hyO)
  have htb : t₀ < b := hb.1.lt_of_ne fun e => hbZ (e ▸ hyO)
  have hin : MapsTo c (Icc a b) (g '' closedBall 0 1) := by
    have hcl : IsClosed (c ⁻¹' (g '' closedBall 0 1)) := hg.isCompact_image.isClosed.preimage hc
    have hsub : Ioo a b ⊆ c ⁻¹' (g '' closedBall 0 1) := fun t ht => by
      refine image_mono ball_subset_closedBall (hcO t (by_contra fun hto => ?_))
      rcases le_total t t₀ with h' | h'
      · exact ht.1.not_ge (hamax ⟨hto, ha.1.trans ht.1.le, h'⟩)
      · exact ht.2.not_ge (hbmin ⟨hto, h', ht.2.le.trans hb.2⟩)
    have := closure_minimal hsub hcl
    rwa [closure_Ioo (hat.trans htb).ne] at this
  have hend : ∀ t ∈ Icc a b, t ∈ Z → φ (c t) = 1 ∧ α (R (c t)) = α 1 := fun t ht htZ => by
    obtain ⟨hR1, hR2⟩ := hRm _ (hin ht)
    have hs : R (c t) ∈ sphere (0 : ℂ) 1 := by
      refine mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hR1).eq_or_lt.resolve_right
        fun hlt => htZ ?_)
      exact (hOe.ge ⟨R (c t), mem_ball_zero_iff.2 hlt, hR2⟩).2
    refine ⟨hR2 ▸ (hgS hs).2, ?_⟩
    have := sub_eq_sub_of_exp_eq (isPreconnected_sphere (by simp) 0 1)
      (hα.mono sphere_subset_closedBall) (continuousOn_const (c := (0 : ℝ))) (fun z hz =>
        Subtype.ext (by rw [hαe z (sphere_subset_closedBall hz), (hgS hz).2, Circle.exp_zero,
          Circle.coe_one])) hs (show (1 : ℂ) ∈ sphere 0 1 by simp)
    linarith
  have haI : a ∈ Icc a b := left_mem_Icc.2 (hat.trans htb).le
  have hbI : b ∈ Icc a b := right_mem_Icc.2 (hat.trans htb).le
  have hd := hdiff isPreconnected_Icc hin a haI b hbI
  rw [(hend a haI haZ).2, (hend b hbI hbZ).2, sub_right_inj] at hd
  exact (hat.trans htb).ne (h1 a b hd (hend a haI haZ).1)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The rim of a turning sheet has no bigon with the sutures: the angle would take one value at
both corners. -/
theorem IsTurningOnSutures.not_hasBigon (h : P.IsTurningOnSutures φ) (hφ : P.IsSheet φ) :
    ¬ HasBigon (P.edge \ P.filled) (P.rim φ) (P.sutures \ P.filled) := by
  rintro ⟨g, hg, hgU⟩
  have hgE : MapsTo g (closedBall 0 1) P.edge := fun z hz => (hgU hz).1
  obtain ⟨α, hα, hαe⟩ := exists_angle_of_isDiscMap hg.isDiscMap hφ hgE
  set e : ℝ → ℂ := fun t => (Circle.exp t : ℂ)
  have he : Continuous e := continuous_subtype_val.comp Circle.exp.continuous
  have hem : ∀ t, e t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have heI : ∀ t ∈ Icc (-π) 0, e t ∈ {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} := fun t ht =>
    ⟨Circle.norm_coe _, by
      simp only [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1⟩
  have he0 : e 0 = 1 := by simp [e]
  have hepi : e (-π) = -1 := by simp [e, Complex.exp_neg, Complex.exp_pi_mul_I]
  have hπ : -π < 0 := neg_neg_of_pos Real.pi_pos
  -- the lower arc lies in one suture
  have hlow : ∀ t ∈ Icc (-π) 0, g (e t) ∈ P.sutures \ P.filled := fun t ht => hg.lower (heI t ht)
  have hI0 : (0 : ℝ) ∈ Icc (-π) 0 := right_mem_Icc.2 hπ.le
  have hIπ : -π ∈ Icc (-π) 0 := left_mem_Icc.2 hπ.le
  have hgc : ContinuousOn (g ∘ e) (Icc (-π) 0) :=
    hg.isDiscMap.continuousOn.comp he.continuousOn fun t _ => hem t
  have hC : ∀ t ∈ Icc (-π) 0, g (e t) ∈ connectedComponentIn P.sutures (g (e 0)) := fun t ht =>
    (isPreconnected_Icc.image _ hgc).subset_connectedComponentIn (mem_image_of_mem _ hI0)
      (by rintro _ ⟨s, hs, rfl⟩; exact (hlow s hs).1) (mem_image_of_mem _ ht)
  have hrim : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → φ (g z) = 1 := fun z hz hi =>
    (hg.upper ⟨hz, hi⟩).2
  rcases h _ (hlow 0 hI0) with hmiss | ⟨c, θ, hθ, hθe, h1⟩
  · exact hmiss _ (hC 0 hI0) (hrim _ (by simp [he0]) (by simp [he0]))
  -- the arc read in the parameter of the suture
  classical
  set u : ℝ → ℂ := fun t => if ht : t ∈ Icc (-π) 0 then c ⟨g (e t), hC t ht⟩ else 1
  have hu : ContinuousOn u (Icc (-π) 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (c.continuous.comp
      (hgc.domRestrict.subtype_mk fun t => hC _ t.2))).congr fun t => by
        show _ = u t.1
        simp only [u]
        rw [dif_pos t.2]
        rfl
  obtain ⟨L, hL, hLe⟩ := hasLogOn_of_convex (convex_Icc (-π) 0) hu fun t ht h0 => by
    simp only [u, dif_pos ht] at h0
    exact Circle.coe_ne_zero _ h0
  set s : ℝ → ℝ := fun t => (L t).im
  have hs : ∀ t (ht : t ∈ Icc (-π) 0), Circle.exp (s t) = c ⟨g (e t), hC t ht⟩ := fun t ht => by
    have hLt := hLe t ht
    simp only [u, dif_pos ht] at hLt
    have hre : (L t).re = 0 := by
      have := congrArg norm hLt
      rw [Complex.norm_exp, Circle.norm_coe] at this
      simpa using this
    refine Subtype.ext ?_
    rw [Circle.coe_exp, ← hLt]
    exact congrArg Complex.exp (Complex.ext (by simp [hre]) (by simp [s]))
  have hcs : ∀ t ∈ Icc (-π) 0, (c.symm (Circle.exp (s t)) : N) = g (e t) := fun t ht => by
    rw [hs t ht, c.symm_apply_apply]
  have hsc : ContinuousOn s (Icc (-π) 0) := Complex.continuous_im.comp_continuousOn hL
  have hd := sub_eq_sub_of_exp_eq isPreconnected_Icc (hα.comp he.continuousOn fun t _ => hem t)
    (hθ.comp_continuousOn hsc) (fun t ht => Subtype.ext (by
      rw [comp_apply, hαe _ (hem t), comp_apply, hθe, hcs t ht])) hIπ hI0
  -- both corners have one angle
  have hup : IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} := by
    suffices heq : e '' Icc 0 π = {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} from
      heq ▸ (isPreconnected_Icc (a := (0 : ℝ)) (b := π)).image e he.continuousOn
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Circle.norm_coe _, by
        simp only [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2⟩
    · rintro ⟨hz, hi⟩
      refine ⟨z.arg, ⟨Complex.arg_nonneg_iff.2 hi, Complex.arg_le_pi z⟩, ?_⟩
      simpa [e, hz] using Complex.norm_mul_exp_arg_mul_I z
  have hends := sub_eq_sub_of_exp_eq hup (hα.mono fun z hz => mem_closedBall_zero_iff.2 hz.1.le)
    (continuousOn_const (c := (0 : ℝ))) (fun z hz => Subtype.ext (by
      rw [hαe z (mem_closedBall_zero_iff.2 hz.1.le), hrim z hz.1 hz.2, Circle.exp_zero,
        Circle.coe_one]))
    (show e (-π) ∈ _ by simp [hepi]) (show e 0 ∈ _ by simp [he0])
  simp only [comp_apply] at hd
  have hss : s (-π) = s 0 := h1 _ _ (by linarith) (by
    rw [hcs _ hIπ, hepi]
    exact hrim _ (by simp) (by simp))
  have hge : g (e (-π)) = g (e 0) := (hcs _ hIπ).symm.trans
    ((congrArg (fun r => (c.symm (Circle.exp r) : N)) hss).trans (hcs _ hI0))
  have := hg.isDiscMap.injOn (hem _) (hem _) hge
  rw [hepi, he0] at this
  norm_num at this

/-- A turning sheet without trivial circle in `R₊` or `R₋` has a normal rim, when no suture that is
not filled bounds a disc in the edge off the filled ones. -/
theorem IsTurningOnSutures.hasNormalRim (h : P.IsTurningOnSutures φ) (hφ : P.IsSheet φ)
    (ht : ¬ P.HasTrivialCircle (P.rim φ))
    (hs : NoTrivialCircle (P.edge \ P.filled) (P.sutures \ P.filled))
    (hc : P.HasCoherentRim φ) : P.HasNormalRim φ := by
  refine ⟨fun g hg hgU hgS => ?_, h.not_hasBigon hφ, hc⟩
  have hgE : MapsTo g (closedBall 0 1) P.edge := fun z hz => (hgU hz).1
  by_cases hmeet : ∃ y ∈ g '' ball 0 1, P.sign y = 0
  · obtain ⟨y, hyB, hy0⟩ := hmeet
    have hyU := hgU.image_subset (image_mono ball_subset_closedBall hyB)
    have hy : y ∈ P.sutures := ⟨hyU.1, hy0⟩
    by_cases hone : ∃ z ∈ connectedComponentIn P.sutures y, φ z = 1
    · obtain ⟨z, hz, hz1⟩ := hone
      rcases h y ⟨hy, hyU.2⟩ with hmiss | ⟨c, θ, hθ, hθe, h1⟩
      · exact hmiss z hz hz1
      · exact Set.disjoint_left.1 (disjoint_component_image_ball hg hgE hgS hφ c hθ hθe h1
          ⟨z, hz, hz1⟩) (mem_connectedComponentIn hy) hyB
    have hmiss : ∀ z ∈ connectedComponentIn P.sutures y, φ z ≠ 1 := fun z hz hz1 =>
      hone ⟨z, hz, hz1⟩
    -- the suture misses the rim, so lies in the open disc and bounds a disc there
    set C := connectedComponentIn P.sutures y
    obtain ⟨O, hO, hOe⟩ := hg.exists_isOpen_inter_eq P.hasPlaneCharts_edge hgE
    have hCO : C ⊆ O := by
      refine (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn O
        (g '' closedBall 0 1)ᶜ hO hg.isCompact_image.isClosed.isOpen_compl ?_ ?_).resolve_right
          fun hK => hK (mem_connectedComponentIn hy) (image_mono ball_subset_closedBall hyB)
      swap
      · refine eq_empty_of_forall_notMem fun z hz => hz.2.2 (image_mono ball_subset_closedBall
          (hOe.le ⟨(connectedComponentIn_subset _ _ hz.1).1, hz.2.1⟩))
      · intro z hz
        by_cases hzg : z ∈ g '' closedBall 0 1
        · obtain ⟨w, hw, rfl⟩ := hzg
          rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
          · exact Or.inl (hOe.ge (mem_image_of_mem g (mem_ball_zero_iff.2 hlt))).2
          · exact absurd (hgS (mem_sphere_zero_iff_norm.2 heq)).2 (hmiss _ hz)
        · exact Or.inr hzg
    have hCb : C ⊆ g '' ball 0 1 := fun z hz =>
      hOe.le ⟨(connectedComponentIn_subset _ _ hz).1, hCO hz⟩
    obtain ⟨e⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hy
    have : Nonempty N := ⟨y⟩
    classical
    set γ : ℂ → N := fun z => if hz : z ∈ sphere (0 : ℂ) 1 then (e.symm ⟨z, hz⟩ : N) else y
    have hγ : ∀ (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1), γ z = (e.symm ⟨z, hz⟩ : N) :=
      fun z hz => dif_pos hz
    obtain ⟨G, hG, hGs, hGb⟩ := hg.exists_isDiscMap_of_mapsTo_ball (γ := γ) (by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp e.symm.continuous).congr fun z => (hγ z z.2).symm)
      (fun z hz w hw he => by
        rw [hγ z hz, hγ w hw] at he
        exact congrArg Subtype.val (e.symm.injective (Subtype.ext he)))
      (fun z hz => by rw [hγ z hz]; exact hCb (e.symm ⟨z, hz⟩).2)
    refine hs G hG (fun z hz => hgU.image_subset
      (image_mono ball_subset_closedBall (hGb (mem_image_of_mem G hz)))) fun z hz => ?_
    obtain ⟨w, hw, hwz⟩ := hGs.le (mem_image_of_mem G hz)
    rw [← hwz, hγ w hw]
    have hwC : (e.symm ⟨w, hw⟩ : N) ∈ C := (e.symm ⟨w, hw⟩).2
    refine ⟨connectedComponentIn_subset _ _ hwC, fun hf => hyU.2 ?_⟩
    exact P.filled_components _ hf
      (show y ∈ connectedComponentIn P.sutures _ from
        connectedComponentIn_eq hwC ▸ mem_connectedComponentIn hy)
  · -- no suture inside: the disc lies in one part
    push Not at hmeet
    have hsgn : ContinuousOn (fun z => P.sign (g z)) (closedBall 0 1) :=
      P.continuous_sign.comp_continuousOn hg.continuousOn
    have hne : ∀ z ∈ ball (0 : ℂ) 1, P.sign (g z) ≠ 0 := fun z hz => hmeet _ (mem_image_of_mem g hz)
    have hclos : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
    refine ht ⟨g, hg.continuousOn, hg.injOn, ?_, hgS.image_subset⟩
    have hsb := hsgn.mono ball_subset_closedBall
    have hpos : (∀ z ∈ ball (0 : ℂ) 1, 0 < P.sign (g z)) ∨
        ∀ z ∈ ball (0 : ℂ) 1, P.sign (g z) < 0 := by
      by_contra! hcon
      obtain ⟨⟨z, hz, hz0⟩, w, hw, hw0⟩ := hcon
      obtain ⟨u, hu, hu0⟩ := isPreconnected_ball.intermediate_value hz hw hsb ⟨hz0, hw0⟩
      exact hne u hu hu0
    have hall : ∀ z ∈ closedBall (0 : ℂ) 1,
        P.sign (g z) ∈ closure ((fun w => P.sign (g w)) '' ball 0 1) := fun z hz =>
      ((hsgn z hz).mono ball_subset_closedBall).mem_closure_image (hclos.symm ▸ hz)
    rcases hpos with hp | hn
    · exact Or.inl fun z hz => ⟨hgE hz, closure_minimal
        (by rintro _ ⟨w, hw, rfl⟩; exact (hp w hw).le) isClosed_Ici (hall z hz)⟩
    · exact Or.inr fun z hz => ⟨hgE hz, closure_minimal
        (by rintro _ ⟨w, hw, rfl⟩; exact (hn w hw).le) isClosed_Iic (hall z hz)⟩

end Canon.Sutured.Piece

end
