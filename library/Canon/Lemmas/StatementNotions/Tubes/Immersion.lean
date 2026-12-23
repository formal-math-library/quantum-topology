/-
A topological tube made an immersion along its core.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.RelativeKirby.FibreShift
import Canon.Lemmas.StatementNotions.Tubes.Chart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Immersing a tube along its core

A map of `ℝ × ℂ` to space, injective and smooth about a segment of the axis and independent in the
direction of the axis and the real direction of the disc, is in suitable coordinates a family of
increasing functions of the imaginary direction.  A shift along these lines, supported near the
segment and fixed on the real plane, makes the derivatives of the functions positive, so it makes
the map an immersion along the segment.

## Main results

* `StatementNotions.Tubes.exists_immersion_shift`
-/

open Set Filter Topology Function Real
open scoped ContDiff

noncomputable section

open FiniteTypeFoundations FiniteTypeFoundations.RelativeKirby

namespace StatementNotions.Tubes

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The coordinates: the real plane and the imaginary direction. -/
private abbrev Q := (ℝ × ℝ) × ℝ

/-- The coordinates of `ℝ × ℂ`. -/
private def coords : Q ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.equivRealProdCLM.symm)

private theorem coords_im (q : Q) : (coords q).2.im = q.2 := by
  simp [coords, Complex.equivRealProdCLM_symm_apply]

private theorem coords_axis : coords ((1, 0), 0) = (1, 0) ∧ coords ((0, 1), 0) = (0, 1) ∧
    ∀ t : ℝ, coords ((t, 0), 0) = (t, 0) := by
  refine ⟨?_, ?_, fun t => ?_⟩ <;> simp [coords, Complex.equivRealProdCLM_symm_apply]

private theorem quad_decomp (v : Q) :
    v = v.1.1 • ((1, 0), 0) + v.1.2 • ((0, 1), 0) + v.2 • ((0, 0), 1) := by
  ext <;> simp

/-- The cross product in space. -/
private def cross (u v : E) : E := WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

private theorem contDiff_cross : ContDiff ℝ ∞ fun p : E × E => cross p.1 p.2 := by
  have h : ∀ i, ContDiff ℝ ∞ fun p : E × E => (cross p.1 p.2) i := fun i => by
    fin_cases i <;> simp only [cross, cross_apply] <;> simp <;> fun_prop
  exact contDiff_euclidean.2 h

private theorem eq_zero_of_combination {u v : E} (h : LinearIndependent ℝ ![u, v]) {x y z : ℝ}
    (e : x • u + y • v + z • cross u v = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h' : LinearIndependent ℝ ![u.ofLp, v.ofLp] := LinearIndependent.pair_iff.2 fun s t hst =>
    LinearIndependent.pair_iff.1 h s t (WithLp.ofLp_injective 2 hst)
  have hne : crossProduct u.ofLp v.ofLp ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.2 h'
  have e' : x • u.ofLp + y • v.ofLp + z • crossProduct u.ofLp v.ofLp = 0 := congrArg WithLp.ofLp e
  have hz : z = 0 := by
    have h2 := congrArg (fun w => dotProduct (crossProduct u.ofLp v.ofLp) w) e'
    simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h2
    rw [dotProduct_comm _ u.ofLp, dot_self_cross, dotProduct_comm _ v.ofLp, dot_cross_self] at h2
    have h3 : dotProduct (crossProduct u.ofLp v.ofLp) (crossProduct u.ofLp v.ofLp) ≠ 0 :=
      fun h0 => hne (dotProduct_self_eq_zero.1 h0)
    simpa [h3] using h2
  subst hz
  rw [zero_smul, add_zero] at e
  exact ⟨(LinearIndependent.pair_iff.1 h x y e).1, (LinearIndependent.pair_iff.1 h x y e).2, rfl⟩

/-- The segment of the axis in the coordinates. -/
private def segmentSet (a b : ℝ) : Set Q := (Icc a b ×ˢ {0}) ×ˢ {0}

private theorem isCompact_segmentSet (a b : ℝ) : IsCompact (segmentSet a b) :=
  (isCompact_Icc.prod isCompact_singleton).prod isCompact_singleton

/-- The map has the form of a graph over the real plane. -/
private structure IsGraphForm (K : Q → E) (a b : ℝ) (D : Set Q) (C : Q → E) (WC : Set Q)
    (φ : Q → Q) (W : Set Q) (G : Q → ℝ) : Prop where
  isOpen : IsOpen W
  subset : segmentSet a b ⊆ W ∧ W ⊆ D
  chart_isOpen : IsOpen (C '' WC)
  chart_injOn : InjOn C WC
  chart_smooth : ContDiffOn ℝ ∞ C WC
  chart_inv : ContDiffOn ℝ ∞ (invFunOn C WC) (C '' WC)
  chart_open_source : IsOpen WC
  chart_bijective : ∀ q ∈ WC, Bijective (fderiv ℝ C q)
  smooth : ContDiffOn ℝ ∞ φ W
  injOn : InjOn φ W
  image_isOpen : IsOpen (φ '' W)
  inv : ContDiffOn ℝ ∞ (invFunOn φ W) (φ '' W)
  bijective : ∀ q ∈ W, Bijective (fderiv ℝ φ q)
  height : ∀ q, (φ q).2 = q.2
  graph : ContDiffOn ℝ ∞ G (φ '' W)
  mem : ∀ q ∈ W, ((φ q).1, G (φ q)) ∈ WC
  apply : ∀ q ∈ W, K q = C ((φ q).1, G (φ q))
  plane : ∀ q ∈ W, q.2 = 0 → φ q = q ∧ G q = 0

/-- The graph form about a segment. -/
private theorem exists_graphForm {K : Q → E} {a b : ℝ} {D : Set Q} (hD : IsOpen D)
    (hAD : segmentSet a b ⊆ D) (hinj : InjOn K D)
    (hK : ∀ᶠ q in 𝓝ˢ (segmentSet a b), ContDiffAt ℝ ∞ K q)
    (hind : ∀ q ∈ segmentSet a b,
      LinearIndependent ℝ ![fderiv ℝ K q ((1, 0), 0), fderiv ℝ K q ((0, 1), 0)]) :
    ∃ C WC φ W G, IsGraphForm K a b D C WC φ W G := by
  let pl : Q →L[ℝ] Q :=
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod 0)
  let ax : Q →L[ℝ] Q := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod 0).prod 0
  have hpl : ∀ q : Q, pl q = (q.1, 0) := fun q => rfl
  have hax : ∀ q : Q, ax q = ((q.1.1, 0), 0) := fun q => rfl
  have hfix : ∀ q ∈ segmentSet a b, pl q = q ∧ ax q = q := by
    rintro ⟨⟨t, x⟩, s⟩ ⟨⟨-, hx⟩, hs⟩
    obtain rfl : x = 0 := hx
    obtain rfl : s = 0 := hs
    exact ⟨rfl, rfl⟩
  let C : Q → E := fun q => K (pl q) +
    q.2 • cross (fderiv ℝ K (ax q) ((1, 0), 0)) (fderiv ℝ K (ax q) ((0, 1), 0))
  have hA := isCompact_segmentSet a b
  have hev : ∀ q ∈ segmentSet a b, ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ K p := fun q hq =>
    eventually_nhdsSet_iff_forall.1 hK q hq
  have hCev : ∀ᶠ q in 𝓝ˢ (segmentSet a b), ContDiffAt ℝ ∞ C q := by
    refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
    have h1 : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ K (pl p) :=
      pl.continuous.continuousAt.eventually (by rw [(hfix q hq).1]; exact hev q hq)
    have h2 : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ K (ax p) :=
      ax.continuous.continuousAt.eventually (by rw [(hfix q hq).2]; exact hev q hq)
    filter_upwards [h1, h2] with p h1 h2
    have hd : ∀ v : Q, ContDiffAt ℝ ∞ (fun p => fderiv ℝ K (ax p) v) p := fun v =>
      (((h2.fderiv_right (m := ∞) (by simp)).comp p ax.contDiff.contDiffAt).clm_apply
        contDiffAt_const)
    exact (h1.comp p pl.contDiff.contDiffAt).add (contDiffAt_snd.smul
      (contDiff_cross.contDiffAt.comp p ((hd _).prodMk (hd _))))
  have hCplane : ∀ q : Q, q.2 = 0 → C q = K q := fun q hq => by
    simp only [C, hq, zero_smul, add_zero, hpl]
    rw [← hq]
  -- derivatives on the plane agree
  have hdir : ∀ (f g : Q → E) (q : Q), q.2 = 0 → DifferentiableAt ℝ f q → DifferentiableAt ℝ g q →
      (∀ᶠ p in 𝓝 q, p.2 = 0 → f p = g p) → ∀ v : Q, v.2 = 0 →
        fderiv ℝ f q v = fderiv ℝ g q v := fun f g q hq hf hg he v hv => by
    have hl : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have h1 := (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
    have h2 := (hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    have := hl.continuousAt.eventually (show ∀ᶠ p in 𝓝 (q + (0 : ℝ) • v), p.2 = 0 → f p = g p by
      simpa using he)
    filter_upwards [this] with r hr
    exact hr (by simp [hq, hv])
  have hbij : ∀ q ∈ segmentSet a b, Bijective (fderiv ℝ C q) := fun q hq => by
    have hq0 : q.2 = 0 := hq.2
    have hC1 : DifferentiableAt ℝ C q :=
      (hCev.self_of_nhdsSet q hq).differentiableAt (by simp)
    have hK1 : DifferentiableAt ℝ K q := (hK.self_of_nhdsSet q hq).differentiableAt (by simp)
    have hi : fderiv ℝ C q ((0, 0), 1) =
        cross (fderiv ℝ K q ((1, 0), 0)) (fderiv ℝ K q ((0, 1), 0)) := by
      have hl : HasDerivAt (fun r : ℝ => q + r • ((0, 0), 1)) (((0, 0), 1) : Q) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((0, 0), 1) : Q)).const_add q
      have h1 := hC1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      set n := cross (fderiv ℝ K q ((1, 0), 0)) (fderiv ℝ K q ((0, 1), 0)) with hn
      have h2 : HasDerivAt (fun r : ℝ => K q + r • n) n 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add (K q)
      refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
      have e1 : pl (q + r • (((0, 0), 1) : Q)) = q := by
        rw [hpl]; ext <;> simp [hq0]
      have e2 : ax (q + r • (((0, 0), 1) : Q)) = q := by
        rw [← (hfix q hq).2, hax, hax]; ext <;> simp
      show C (q + r • (((0, 0), 1) : Q)) = K q + r • n
      simp only [C, e1, e2, hn]
      simp [hq0]
    have he : ∀ v : Q, v.2 = 0 → fderiv ℝ C q v = fderiv ℝ K q v := fun v hv =>
      hdir C K q hq0 hC1 hK1 (Eventually.of_forall fun p hp => hCplane p hp) v hv
    have hinj : Injective (fderiv ℝ C q) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [quad_decomp v, map_add, map_add, map_smul, map_smul, map_smul, he _ rfl, he _ rfl,
        hi] at hv
      obtain ⟨h1, h2, h3⟩ := eq_zero_of_combination (hind q hq) hv
      exact Prod.ext (Prod.ext h1 h2) h3
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ C q).toLinearMap) (by simp)).1 hinj⟩
  have hCA : InjOn C (segmentSet a b) := fun q hq q' hq' e =>
    hinj (hAD hq) (hAD hq') (by rw [← hCplane q hq.2, e, hCplane q' hq'.2])
  obtain ⟨WC, hWC, hAWC, -, hWCi, hWCo, hWCs, hWCinv, hWCb⟩ :=
    exists_chart_nhdsSet hA hCev hbij hCA hD hAD
  -- the map in the chart
  let f : Q → Q := fun q => invFunOn C WC (K q)
  let φ : Q → Q := fun q => ((f q).1, q.2)
  obtain ⟨W₀, hW₀, hAW₀, hW₀p⟩ := eventually_nhdsSet_iff_exists.1
    ((hK.and (show ∀ᶠ q in 𝓝ˢ (segmentSet a b), q ∈ WC from hWC.mem_nhdsSet.2 hAWC)).and
      ((show ∀ᶠ q in 𝓝ˢ (segmentSet a b), q ∈ D from hD.mem_nhdsSet.2 hAD).and
      (eventually_nhdsSet_iff_forall.2 fun q hq =>
        (hev q hq).self_of_nhds.continuousAt.eventually (hWCo.mem_nhds
          ⟨q, hAWC hq, hCplane q hq.2⟩) :
            ∀ᶠ q in 𝓝ˢ (segmentSet a b), K q ∈ C '' WC)))
  have hfs : ∀ q ∈ W₀, ContDiffAt ℝ ∞ f q := fun q hq =>
    (hWCinv.contDiffAt (hWCo.mem_nhds (hW₀p q hq).2.2)).comp q (hW₀p q hq).1.1
  have hfplane : ∀ q ∈ W₀, q.2 = 0 → f q = q := fun q hq hq0 => by
    show invFunOn C WC (K q) = q
    rw [← hCplane q hq0, hWCi.leftInvOn_invFunOn (hW₀p q hq).1.2]
  have hφs : ∀ q ∈ W₀, ContDiffAt ℝ ∞ φ q := fun q hq => (hfs q hq).fst.prodMk contDiffAt_snd
  have hφplane : ∀ q ∈ W₀, q.2 = 0 → φ q = q := fun q hq hq0 => by
    show ((f q).1, q.2) = q
    rw [hfplane q hq hq0]
  have hφb : ∀ q ∈ segmentSet a b, Bijective (fderiv ℝ φ q) := fun q hq => by
    have hq0 : q.2 = 0 := hq.2
    have hqW := hAW₀ hq
    have hd : DifferentiableAt ℝ φ q := (hφs q hqW).differentiableAt (by simp)
    have hsnd : ∀ v, (fderiv ℝ φ q v).2 = v.2 := fun v => by
      have := (hasFDerivAt_snd.comp q hd.hasFDerivAt).fderiv
      rw [show (Prod.snd ∘ φ) = Prod.snd from rfl, fderiv_snd] at this
      exact (congrArg (fun L : Q →L[ℝ] ℝ => L v) this).symm
    have he : ∀ v : Q, v.2 = 0 → fderiv ℝ φ q v = v := fun v hv => by
      have hl : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
      have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      refine h1.unique (hl.congr_of_eventuallyEq ?_)
      filter_upwards [hl.continuousAt.eventually
        (show ∀ᶠ p in 𝓝 (q + (0 : ℝ) • v), p ∈ W₀ by simpa using hW₀.mem_nhds hqW)] with r hr
      exact hφplane _ hr (by simp [hq0, hv])
    have hinj : Injective (fderiv ℝ φ q) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv2 : v.2 = 0 := by rw [← hsnd v, hv]; rfl
      rwa [he v hv2] at hv
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ φ q).toLinearMap) rfl).1 hinj⟩
  obtain ⟨W, hW, hAW, hWW₀, hWi, hWo, hWs, hWinv, hWb⟩ := exists_chart_nhdsSet (f := φ) hA
    (eventually_nhdsSet_iff_exists.2 ⟨W₀, hW₀, hAW₀, hφs⟩) hφb
    (fun q hq q' hq' e => by rwa [hφplane q (hAW₀ hq) hq.2, hφplane q' (hAW₀ hq') hq'.2] at e)
    hW₀ hAW₀
  refine ⟨C, WC, φ, W, fun y => (f (invFunOn φ W y)).2, ⟨hW, ⟨hAW, fun q hq =>
    (hW₀p q (hWW₀ hq)).2.1⟩, hWCo, hWCi, hWCs, hWCinv, hWC, hWCb, hWs, hWi, hWo, hWinv, hWb,
    fun q => rfl, ?_, fun q hq => ?_, fun q hq => ?_, fun q hq hq0 => ?_⟩⟩
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := hy
    refine ((hfs _ (hWW₀ (invFunOn_mem ⟨q, hq, rfl⟩))).snd.comp _
      (hWinv.contDiffAt (hWo.mem_nhds ⟨q, hq, rfl⟩))).contDiffWithinAt
  · show ((f q).1, (f (invFunOn φ W (φ q))).2) ∈ WC
    rw [hWi.leftInvOn_invFunOn hq, Prod.mk.eta]
    exact invFunOn_mem (hW₀p q (hWW₀ hq)).2.2
  · show K q = C ((f q).1, (f (invFunOn φ W (φ q))).2)
    rw [hWi.leftInvOn_invFunOn hq, Prod.mk.eta]
    exact (invFunOn_eq (hW₀p q (hWW₀ hq)).2.2).symm
  · have h := hφplane q (hWW₀ hq) hq0
    refine ⟨h, ?_⟩
    show (f (invFunOn φ W q)).2 = 0
    rw [show invFunOn φ W q = q by conv_lhs => rw [← h, hWi.leftInvOn_invFunOn hq],
      hfplane q (hWW₀ hq) hq0, hq0]

/-- A map in graph form is an immersion where the derivative of the graph does not vanish. -/
private theorem bijective_fderiv_graph {C : Q → E} {φ : Q → Q} {F : Q → ℝ} {q : Q}
    (hφ : DifferentiableAt ℝ φ q) (hφb : Bijective (fderiv ℝ φ q))
    (hF : DifferentiableAt ℝ F (φ q)) (hC : DifferentiableAt ℝ C ((φ q).1, F (φ q)))
    (hCb : Bijective (fderiv ℝ C ((φ q).1, F (φ q)))) :
    Bijective (fderiv ℝ (fun p => C ((φ p).1, F (φ p))) q) ↔
      fderiv ℝ F (φ q) ((0, 0), 1) ≠ 0 := by
  have h : HasFDerivAt (fun y : Q => (y.1, F y))
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (fderiv ℝ F (φ q))) (φ q) :=
    hasFDerivAt_fst.prodMk hF.hasFDerivAt
  have h' : HasFDerivAt (fun p => C ((φ p).1, F (φ p))) ((fderiv ℝ C ((φ q).1, F (φ q))).comp
      (((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (fderiv ℝ F (φ q))).comp (fderiv ℝ φ q))) q :=
    hC.hasFDerivAt.comp q (h.comp q hφ.hasFDerivAt)
  rw [h'.fderiv, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp,
    hCb.of_comp_iff', Bijective.of_comp_iff _ hφb]
  refine ⟨fun hb h0 => ?_, fun h0 => ?_⟩
  · have := hb.1 (a₁ := (((0, 0), 1) : Q)) (a₂ := 0) (by simp [h0])
    simp [Prod.ext_iff] at this
  · have hinj : Injective ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (fderiv ℝ F (φ q))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : v.1 = 0 := congrArg Prod.fst hv
      have h2 : fderiv ℝ F (φ q) v = 0 := congrArg Prod.snd hv
      have h3 : v = v.2 • (((0, 0), 1) : Q) := by
        conv_lhs => rw [quad_decomp v, h1]
        simp
      rw [h3, map_smul] at h2
      exact Prod.ext h1 ((smul_eq_zero.1 h2).resolve_right h0)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (fderiv ℝ F (φ q))).toLinearMap) rfl).1
        hinj⟩

/-- The derivative along a vertical line. -/
private theorem hasDerivAt_vertical {F : Q → ℝ} {y : ℝ × ℝ} {s : ℝ}
    (hF : DifferentiableAt ℝ F (y, s)) :
    HasDerivAt (fun r => F (y, r)) (fderiv ℝ F (y, s) ((0, 0), 1)) s := by
  have hl : HasDerivAt (fun r : ℝ => ((y, r) : Q)) (((0, 0), 1) : Q) s :=
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  exact hF.hasFDerivAt.comp_hasDerivAt s hl

/-- A blend with a line below and above, on a symmetric interval. -/
private theorem strictMonoOn_symmetric_blend {f u : ℝ → ℝ} {c d : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hf : StrictMonoOn f (Icc (-d) d)) (heven : ∀ s, u (-s) = u s)
    (hu : AntitoneOn u (Icc 0 d)) (hu01 : ∀ s, u s ∈ Icc (0 : ℝ) 1)
    (hfull : ∀ s ∈ Icc 0 (d / 2), u s = 1) (hup : ∀ s ∈ Icc (d / 2) d, c * s ≤ f s)
    (hdown : ∀ s ∈ Icc (d / 2) d, f (-s) ≤ -(c * s)) :
    StrictMonoOn (fun s => (1 - u s) * f s + u s * (c * s)) (Icc (-d) d) := by
  have hL : StrictMono fun s : ℝ => c * s := fun x y h => mul_lt_mul_of_pos_left h hc
  have hsub : Icc 0 d ⊆ Icc (-d) d := Icc_subset_Icc (by linarith) le_rfl
  have h1 := strictMonoOn_blend (r := d / 2) (hf.mono hsub) hL hu (fun s _ => hu01 s)
    (fun s hs hr => hfull s ⟨hs.1, hr⟩) fun s hs hr => hup s ⟨hr, hs.2⟩
  have h2 := strictMonoOn_blend (f := fun s => -f (-s)) (r := d / 2) (I := Icc 0 d)
    (fun x hx y hy hxy => neg_lt_neg (hf ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith))) hL hu (fun s _ => hu01 s)
    (fun s hs hr => hfull s ⟨hs.1, hr⟩) fun s hs hr => by linarith [hdown s ⟨hr, hs.2⟩]
  rw [← Icc_union_Icc_eq_Icc (by linarith : -d ≤ 0) hd.le]
  refine StrictMonoOn.union (fun x hx y hy hxy => ?_) h1 (isGreatest_Icc (by linarith))
    (isLeast_Icc hd.le)
  have := h2 (a := -y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (b := -x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  simp only [neg_neg, heven] at this
  linarith

/-- A plateau over an interval, zero beyond a margin. -/
private theorem exists_plateau {a b d : ℝ} (hd : 0 < d) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ t, p t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ∈ Icc a b, p t = 1) ∧
      ∀ t, t ≤ a - d ∨ b + d ≤ t → p t = 0 :=
  ⟨fun t => smoothTransition ((t - (a - d)) / d) * smoothTransition ((b + d - t) / d),
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)),
    fun t => ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩,
    fun t ht => by
      show smoothTransition _ * smoothTransition _ = 1
      rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul] <;>
        rw [one_le_div hd] <;> linarith [ht.1, ht.2],
    fun t ht => by
      show smoothTransition _ * smoothTransition _ = 0
      rcases ht with h | h
      · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
          zero_mul]
      · rw [smoothTransition.zero_of_nonpos (x := (b + d - t) / d)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_zero]⟩

/-- A weight that is one on half of a symmetric interval and falls to zero before its ends. -/
theorem exists_weight {d : ℝ} (hd : 0 < d) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ s, u (-s) = u s) ∧ AntitoneOn u (Icc 0 d) ∧
      (∀ s, u s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, |s| ≤ d / 2 → u s = 1) ∧ ∀ s, d ≤ |s| → u s = 0 := by
  refine ⟨fun s => smoothTransition (2 - (2 * s / d) ^ 2),
    smoothTransition.contDiff.comp
      (contDiff_const.sub (((contDiff_const.mul contDiff_id).div_const _).pow 2)),
    fun s => by simp [mul_div_assoc, neg_div], fun x hx y hy hxy => smoothTransition.monotone ?_,
    fun s => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun s hs => smoothTransition.one_of_one_le ?_, fun s hs => smoothTransition.zero_of_nonpos ?_⟩
  · have : (2 * x / d) ^ 2 ≤ (2 * y / d) ^ 2 :=
      pow_le_pow_left₀ (by have := hx.1; positivity) (by gcongr) 2
    linarith
  · have h : |2 * s / d| ≤ 1 := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos hd, div_le_one hd]
      linarith
    nlinarith [sq_abs (2 * s / d), abs_nonneg (2 * s / d)]
  · have h : 2 ≤ |2 * s / d| := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos hd, le_div_iff₀ hd]
      linarith
    nlinarith [sq_abs (2 * s / d)]

/-- The shift in the coordinates. -/
private theorem exists_shift_of_graphForm {K : Q → E} {a b : ℝ} {D : Set Q} {C : Q → E}
    {WC : Set Q} {φ : Q → Q} {W : Set Q} {G : Q → ℝ} (hab : a ≤ b) (hinj : InjOn K D)
    (hg : IsGraphForm K a b D C WC φ W G) :
    ∃ (H : E ≃ₜ E) (S : Set Q) (F : Q → ℝ), IsCompact S ∧ S ⊆ W ∧ (∀ x ∉ K '' S, H x = x) ∧
      ContDiffOn ℝ ∞ F (φ '' W) ∧ (∀ q ∈ W, ((φ q).1, F (φ q)) ∈ WC) ∧
      (∀ q ∈ W, H (K q) = C ((φ q).1, F (φ q))) ∧ (∀ q ∈ W, q.2 = 0 → F q = 0) ∧
      ∀ q ∈ W, q.2 = 0 → (q ∈ segmentSet a b ∨ fderiv ℝ G q ((0, 0), 1) ≠ 0) →
        fderiv ℝ F q ((0, 0), 1) ≠ 0 := by
  obtain ⟨hAW, hWD⟩ := hg.subset
  have hAV : segmentSet a b ⊆ φ '' W := fun q hq =>
    ⟨q, hAW hq, (hg.plane q (hAW hq) hq.2).1⟩
  obtain ⟨d, hd, hdV⟩ := (isCompact_segmentSet a b).exists_cthickening_subset_open
    hg.image_isOpen hAV
  let C₀ : Set (ℝ × ℝ) := Icc (a - d) (b + d) ×ˢ Icc (-d) d
  have hC₀ : IsCompact C₀ := isCompact_Icc.prod isCompact_Icc
  have hbox : C₀ ×ˢ Icc (-d) d ⊆ φ '' W := by
    rintro ⟨⟨t, x⟩, s⟩ ⟨⟨ht, hx⟩, hs⟩
    refine hdV (Metric.mem_cthickening_of_dist_le _ ((max a (min b t), 0), 0) _ _
      ⟨⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, rfl⟩, rfl⟩ ?_)
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
    refine ⟨⟨?_, abs_le.2 ⟨hx.1, hx.2⟩⟩, abs_le.2 ⟨hs.1, hs.2⟩⟩
    rw [abs_le]
    constructor <;> rcases max_cases a (min b t) with h | h <;>
      rcases min_cases b t with h' | h' <;> linarith [ht.1, ht.2]
  have hGc : ContinuousOn G (C₀ ×ˢ Icc (-d) d) := hg.graph.continuousOn.mono hbox
  -- each line is monotone
  have hline : ∀ y ∈ C₀, StrictMonoOn (fun s => G (y, s)) (Icc (-d) d) ∨
      StrictAntiOn (fun s => G (y, s)) (Icc (-d) d) := fun y hy => by
    refine (hGc.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
      ⟨hy, hs⟩).strictMonoOn_of_injOn_Icc' (by linarith) fun s hs s' hs' e => ?_
    obtain ⟨q, hq, hqe⟩ := hbox (mk_mem_prod hy hs)
    obtain ⟨q', hq', hqe'⟩ := hbox (mk_mem_prod hy hs')
    have : q = q' := hinj (hWD hq) (hWD hq') (by
      rw [hg.apply q hq, hg.apply q' hq', hqe, hqe']
      exact congrArg C (Prod.ext rfl e))
    rw [this, hqe'] at hqe
    exact congrArg Prod.snd hqe.symm
  obtain ⟨ε, hε, hmono⟩ : ∃ ε : ℝ, ε * ε = 1 ∧
      ∀ y ∈ C₀, StrictMonoOn (fun s => ε * G (y, s)) (Icc (-d) d) := by
    have hdd : d ∈ Icc (-d) d := ⟨by linarith, le_rfl⟩
    have hdd' : -d ∈ Icc (-d) d := ⟨le_rfl, by linarith⟩
    have hpc : IsPreconnected C₀ := (isPreconnected_Icc).prod isPreconnected_Icc
    let w : ℝ × ℝ → ℝ := fun y => G (y, d) - G (y, -d)
    have hwc : ContinuousOn w C₀ :=
      (hGc.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, hdd⟩).sub
        (hGc.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, hdd'⟩)
    have hw0 : ∀ y ∈ C₀, w y ≠ 0 := fun y hy e => by
      have hne : -d ≠ d := by linarith
      rcases hline y hy with h | h
      · exact hne (h.injOn hdd' hdd (sub_eq_zero.1 e).symm)
      · exact hne (h.injOn hdd' hdd (sub_eq_zero.1 e).symm)
    by_cases hpos : ∀ y ∈ C₀, 0 < w y
    · refine ⟨1, one_mul 1, fun y hy => ?_⟩
      rcases hline y hy with h | h
      · simpa using h
      · exact absurd (h hdd' hdd (by linarith))
          (by have := hpos y hy; simp only [w] at this; linarith)
    · push Not at hpos
      obtain ⟨y₀, hy₀, hw⟩ := hpos
      have hneg : ∀ y ∈ C₀, w y < 0 := fun y hy => by
        by_contra h
        obtain ⟨z, hz, hz0⟩ := hpc.intermediate_value hy₀ hy hwc ⟨hw, not_lt.1 h⟩
        exact hw0 z hz hz0
      refine ⟨-1, by norm_num, fun y hy => ?_⟩
      rcases hline y hy with h | h
      · exact absurd (h hdd' hdd (by linarith))
          (by have := hneg y hy; simp only [w] at this; linarith)
      · simpa using h.neg
  have hG0 : ∀ y ∈ C₀, G (y, 0) = 0 := fun y hy => by
    obtain ⟨q, hq, hqe⟩ := hbox (mk_mem_prod hy (show (0 : ℝ) ∈ Icc (-d) d from
      ⟨by linarith, hd.le⟩))
    have hq0 : q.2 = 0 := by rw [← hg.height q, hqe]
    rw [← hqe, (hg.plane q hq hq0).1]
    exact (hg.plane q hq hq0).2
  -- the slope
  have hd2 : d / 2 ∈ Icc (-d) d := ⟨by linarith, by linarith⟩
  have hd2' : -(d / 2) ∈ Icc (-d) d := ⟨by linarith, by linarith⟩
  have h0d : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, hd.le⟩
  obtain ⟨c, hc, hcy⟩ : ∃ c > 0, ∀ y ∈ C₀,
      c * d ≤ ε * G (y, d / 2) ∧ c * d ≤ -(ε * G (y, -(d / 2))) := by
    obtain ⟨m, hm, hle⟩ := hC₀.exists_forall_le'
      (f := fun y => min (ε * G (y, d / 2)) (-(ε * G (y, -(d / 2)))))
      (continuous_min.comp_continuousOn ((continuousOn_const.mul (hGc.comp
        (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, hd2⟩)).prodMk
          (continuousOn_const.mul (hGc.comp
            (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, hd2'⟩)).neg)) (a := 0)
      fun y hy => by
        have h1 := hmono y hy h0d hd2 (half_pos hd)
        have h2 := hmono y hy hd2' h0d (neg_neg_of_pos (half_pos hd))
        simp only [hG0 y hy, mul_zero] at h1 h2
        exact lt_min h1 (neg_pos.2 h2)
    exact ⟨m / d, div_pos hm hd, fun y hy => by
      rw [div_mul_cancel₀ _ hd.ne']
      exact ⟨(hle y hy).trans (min_le_left _ _), (hle y hy).trans (min_le_right _ _)⟩⟩
  obtain ⟨p, hp, hp01, hp1, hp0⟩ := exists_plateau (a := a) (b := b) hd
  obtain ⟨q₀, hq₀, hq01, hq1, hq0⟩ := exists_plateau (a := (0 : ℝ)) (b := 0) hd
  obtain ⟨u, hu, hueven, huanti, hu01, hu1, hu0⟩ := exists_weight hd
  let σ : ℝ × ℝ → ℝ := fun y => p y.1 * q₀ y.2
  have hσ : ∀ y, σ y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨mul_nonneg (hp01 _).1 (hq01 _).1, mul_le_one₀ (hp01 _).2 (hq01 _).1 (hq01 _).2⟩
  have hσ0 : ∀ y ∉ interior C₀, σ y = 0 := fun y hy => by
    rw [interior_prod_eq, interior_Icc, interior_Icc] at hy
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    exact hy ⟨⟨lt_of_not_ge fun e => h1 (hp0 _ (.inl e)),
        lt_of_not_ge fun e => h1 (hp0 _ (.inr e))⟩,
      lt_of_not_ge fun e => h2 (hq0 _ (.inl (by linarith))),
      lt_of_not_ge fun e => h2 (hq0 _ (.inr (by linarith)))⟩
  let F : Q → ℝ := fun q => G q + σ q.1 * u q.2 * (ε * (c * q.2) - G q)
  have hFG : ∀ q, q ∉ C₀ ×ˢ Icc (-d) d → F q = G q := fun q hq => by
    by_cases h : q.1 ∈ C₀
    · have : d ≤ |q.2| := by
        by_contra h'
        exact hq ⟨h, (abs_lt.1 (not_le.1 h')).1.le, (abs_lt.1 (not_le.1 h')).2.le⟩
      simp [F, hu0 _ this]
    · simp [F, hσ0 _ fun h' => h (interior_subset h')]
  have hFs : ContDiffOn ℝ ∞ F (φ '' W) :=
    hg.graph.add (((((hp.comp contDiff_fst).mul (hq₀.comp contDiff_snd)).comp contDiff_fst).mul
      (hu.comp contDiff_snd)).contDiffOn.mul
        ((contDiff_const.mul (contDiff_const.mul contDiff_snd)).contDiffOn.sub hg.graph))
  have hhmono : ∀ y ∈ C₀, StrictMonoOn (fun s => ε * F (y, s)) (Icc (-d) d) := fun y hy => by
    have hb : StrictMonoOn (fun s => (1 - u s) * (ε * G (y, s)) + u s * (c * s)) (Icc (-d) d) := by
      refine strictMonoOn_symmetric_blend hd hc (hmono y hy) hueven huanti hu01
        (fun s hs => hu1 s (by rw [abs_of_nonneg hs.1]; exact hs.2)) (fun s hs => ?_) fun s hs => ?_
      · calc c * s ≤ c * d := mul_le_mul_of_nonneg_left hs.2 hc.le
          _ ≤ ε * G (y, d / 2) := (hcy y hy).1
          _ ≤ _ := (hmono y hy).monotoneOn hd2 ⟨by linarith [hs.1], hs.2⟩ hs.1
      · calc ε * G (y, -s) ≤ ε * G (y, -(d / 2)) :=
              (hmono y hy).monotoneOn ⟨by linarith [hs.2], by linarith [hs.1]⟩ hd2'
                (by linarith [hs.1])
          _ ≤ -(c * d) := by linarith [(hcy y hy).2]
          _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hs.2 hc.le]
    intro s hs t ht hst
    have e : ∀ r, ε * F (y, r) = (1 - σ y) * (ε * G (y, r)) +
        σ y * ((1 - u r) * (ε * G (y, r)) + u r * (c * r)) := fun r => by
      simp only [F]
      linear_combination (σ y * u r * (c * r)) * hε
    show ε * F (y, s) < ε * F (y, t)
    rw [e, e]
    rcases (hσ y).1.eq_or_lt with h | h
    · rw [← h]; simpa using hmono y hy hs ht hst
    · nlinarith [mul_lt_mul_of_pos_left (hb hs ht hst) h,
        mul_le_mul_of_nonneg_left (hmono y hy hs ht hst).le (sub_nonneg.2 (hσ y).2)]
  -- the homeomorphism
  have hends : ∀ y ∈ C₀, ε * F (y, -d) = ε * G (y, -d) ∧ ε * F (y, d) = ε * G (y, d) :=
    fun y _ => by
    constructor <;> simp [F, hu0 _ (show d ≤ |(-d)| by rw [abs_neg, abs_of_pos hd]),
      hu0 _ (show d ≤ |d| by rw [abs_of_pos hd])]
  obtain ⟨Λ, hΛ1, hΛ, hΛfix⟩ := exists_fibreShift (g := fun q => ε * G q) (h := fun q => ε * F q)
    (by linarith : -d ≤ d) hC₀ (continuousOn_const.mul hGc)
    (continuousOn_const.mul (hFs.continuousOn.mono hbox)) hmono hhmono hends
    fun y _ hy s _ => by
      rw [closure_compl] at hy
      simp [F, hσ0 y hy]
  have hflip : Function.Involutive fun q : Q => (q.1, ε * q.2) := fun q =>
    Prod.ext rfl (by show ε * (ε * q.2) = q.2; rw [← mul_assoc, hε, one_mul])
  let J : Q ≃ₜ Q :=
    { toEquiv := hflip.toPerm
      continuous_toFun := continuous_fst.prodMk (continuous_const.mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_const.mul continuous_snd) }
  let Λ' : Q ≃ₜ Q := J.trans (Λ.trans J)
  let B : Set Q := C₀ ×ˢ Icc (-d) d
  have hB : IsCompact B := hC₀.prod isCompact_Icc
  let S' : Set Q := (fun q : Q => (q.1, G q)) '' B
  have hS'W : S' ⊆ WC := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hbox hq
    exact hg.mem x hx
  have hΛ'app : ∀ q ∈ B, Λ' (q.1, G q) = (q.1, F q) := fun q hq => by
    show J (Λ (q.1, ε * G q)) = _
    rw [hΛ q.1 hq.1 q.2 hq.2]
    exact Prod.ext rfl (by show ε * (ε * F q) = F q; rw [← mul_assoc, hε, one_mul])
  have hΛ'fix : ∀ y ∉ S', Λ' y = y := fun y hy => by
    show J (Λ (J y)) = y
    rw [hΛfix (J y) ?_]
    · exact hflip y
    · rintro ⟨q, hq, e⟩
      refine hy ⟨q, hq, ?_⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
      refine Prod.ext h1 (mul_left_cancel₀ (fun h : ε = 0 => by simp [h] at hε) h2)
  obtain ⟨H, hH, hHfix⟩ := exists_homeomorph_carried_chart hg.chart_smooth.continuousOn
    hg.chart_injOn hg.chart_isOpen hg.chart_inv.continuousOn
    (hB.image_of_continuousOn (continuousOn_fst.prodMk hGc)) hS'W Λ' hΛ'fix
  have hkey : ∀ q ∈ W, Λ' ((φ q).1, G (φ q)) = ((φ q).1, F (φ q)) := fun q hq => by
    by_cases h : φ q ∈ B
    · exact hΛ'app _ h
    · rw [hFG _ h]
      refine hΛ'fix _ fun ⟨y, hy, e⟩ => h ?_
      obtain ⟨q', hq', rfl⟩ := hbox hy
      have : q' = q := hinj (hWD hq') (hWD hq) (by
        rw [hg.apply q' hq', hg.apply q hq]; exact congrArg C e)
      exact this ▸ hy
  refine ⟨H, invFunOn φ W '' B, F, hB.image_of_continuousOn (hg.inv.continuousOn.mono hbox),
    fun x ⟨y, hy, e⟩ => e ▸ invFunOn_mem (hbox hy), fun x hx => hHfix x ?_, hFs, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine hx ⟨invFunOn φ W y, mem_image_of_mem _ hy, ?_⟩
    rw [hg.apply _ (invFunOn_mem (hbox hy)), invFunOn_eq (hbox hy)]
  · intro q hq
    rw [← hkey q hq]
    by_cases hm : ((φ q).1, G (φ q)) ∈ S'
    · refine hS'W (not_not.1 fun h => h ?_)
      rwa [Λ'.injective (hΛ'fix _ h)]
    · rw [hΛ'fix _ hm]
      exact hg.mem q hq
  · intro q hq
    rw [hg.apply q hq, hH _ (hg.mem q hq), hkey q hq]
  · intro q hq hq0
    by_cases h : q.1 ∈ C₀
    · simp [F, hq0, (hg.plane q hq hq0).2]
    · simp [F, (hg.plane q hq hq0).2, hσ0 _ fun h' => h (interior_subset h')]
  · rintro ⟨y, s⟩ hq (hs : s = 0) hgood
    subst hs
    have hyV : ((y, (0 : ℝ)) : Q) ∈ φ '' W := ⟨_, hq, (hg.plane _ hq rfl).1⟩
    have hV := hg.image_isOpen.mem_nhds hyV
    have hFd := hasDerivAt_vertical ((hFs.contDiffAt hV).differentiableAt (by simp))
    have hGd := hasDerivAt_vertical ((hg.graph.contDiffAt hV).differentiableAt (by simp))
    set g' := fderiv ℝ G (y, (0 : ℝ)) ((0, 0), 1) with hg'
    have hFd' : HasDerivAt (fun r => F (y, r)) (g' + σ y * (ε * c - g')) 0 := by
      have hl : HasDerivAt (fun r : ℝ => ε * (c * r)) (ε * c) 0 := by
        simpa [mul_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_mul ε
      refine (hGd.add ((hl.sub hGd).const_mul (σ y))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hd)] with r hr
      rw [Metric.mem_ball, dist_zero_right] at hr
      simp [F, hu1 r hr.le]
    rw [hFd.unique hFd']
    by_cases hy : y ∈ C₀
    · have hpos : 0 ≤ ε * g' := by
        refine ((hGd.const_mul ε).hasDerivWithinAt (s := Icc (-d) d)).derivWithin
          (uniqueDiffOn_Icc (by linarith) 0 h0d) ▸ ?_
        exact (hmono y hy).monotoneOn.derivWithin_nonneg
      have key : ε * (g' + σ y * (ε * c - g')) = (1 - σ y) * (ε * g') + σ y * c := by
        linear_combination (σ y * c) * hε
      intro h
      rw [h, mul_zero] at key
      rcases hgood with hA | hne
      · have h1 : σ y = 1 := by
          obtain ⟨⟨ht, hx⟩, -⟩ := hA
          simp only [σ]
          rw [hp1 _ ht, show y.2 = 0 from hx, hq1 0 ⟨le_rfl, le_rfl⟩, one_mul]
        rw [h1] at key
        linarith
      · have hne' : ε * g' ≠ 0 := mul_ne_zero (fun e => by simp [e] at hε) hne
        rcases (hσ y).1.eq_or_lt with e | e
        · rw [← e] at key; exact hne' (by linarith [key])
        · nlinarith [mul_pos e hc, mul_nonneg (sub_nonneg.2 (hσ y).2) hpos]
    · rcases hgood with hA | hne
      · obtain ⟨⟨ht, hx⟩, -⟩ := hA
        exact absurd ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
          (show y.2 = 0 from hx) ▸ h0d⟩ hy
      · simpa [hσ0 y fun h => hy (interior_subset h)] using hne

/-- **A tube is made an immersion along a segment of its core.** -/
theorem exists_immersion_shift {K : ℝ × ℂ → E} {a b : ℝ} {D : Set (ℝ × ℂ)} (hab : a ≤ b)
    (hD : IsOpen D) (hAD : Icc a b ×ˢ {0} ⊆ D) (hinj : InjOn K D)
    (hK : ∀ᶠ p in 𝓝ˢ (Icc a b ×ˢ {(0 : ℂ)}), ContDiffAt ℝ ∞ K p)
    (hind : ∀ t ∈ Icc a b,
      LinearIndependent ℝ ![fderiv ℝ K (t, 0) (1, 0), fderiv ℝ K (t, 0) (0, 1)]) :
    ∃ (H : E ≃ₜ E) (W S : Set (ℝ × ℂ)),
      IsOpen W ∧ W ⊆ D ∧ IsCompact S ∧ S ⊆ W ∧ (∀ x ∉ K '' S, H x = x) ∧
      ContDiffOn ℝ ∞ (H ∘ K) W ∧ Icc a b ×ˢ {0} ⊆ W ∧
      (∀ p ∈ W, p.2.im = 0 → H (K p) = K p) ∧
      (∀ t, ((t, 0) : ℝ × ℂ) ∈ W → (t ∈ Icc a b ∨ Bijective (fderiv ℝ K (t, 0))) →
        Bijective (fderiv ℝ (H ∘ K) (t, 0))) := by
  have hpre : coords ⁻¹' (Icc a b ×ˢ {(0 : ℂ)}) = segmentSet a b := by
    ext ⟨⟨t, x⟩, s⟩
    simp [segmentSet, coords, Complex.equivRealProdCLM_symm_apply, Complex.ext_iff, and_assoc]
  have hA' : coords '' segmentSet a b = Icc a b ×ˢ {(0 : ℂ)} := by
    rw [← hpre, image_preimage_eq _ coords.surjective]
  obtain ⟨O, hO, hAO, hOK⟩ := eventually_nhdsSet_iff_exists.1 hK
  have hK' : ∀ᶠ q in 𝓝ˢ (segmentSet a b), ContDiffAt ℝ ∞ (K ∘ coords) q :=
    eventually_nhdsSet_iff_exists.2 ⟨coords ⁻¹' O, hO.preimage coords.continuous,
      hpre ▸ preimage_mono hAO, fun q hq =>
        (hOK _ hq).comp q coords.contDiff.contDiffAt⟩
  have hder : ∀ (f : ℝ × ℂ → E) (q : Q),
      fderiv ℝ (f ∘ coords) q = (fderiv ℝ f (coords q)).comp (coords : Q →L[ℝ] ℝ × ℂ) :=
    fun f q => coords.comp_right_fderiv
  have hderb : ∀ (f : ℝ × ℂ → E) (q : Q),
      Bijective (fderiv ℝ (f ∘ coords) q) ↔ Bijective (fderiv ℝ f (coords q)) := fun f q => by
    rw [hder, ContinuousLinearMap.coe_comp]
    exact Bijective.of_comp_iff _ coords.bijective
  obtain ⟨C, WC, φ, W, G, hg⟩ := exists_graphForm (K := K ∘ coords)
    (hD.preimage coords.continuous) (hpre ▸ preimage_mono hAD)
    (fun x hx y hy e => coords.injective (hinj hx hy e)) hK' fun q hq => by
      obtain ⟨⟨t, x⟩, s⟩ := q
      obtain ⟨⟨ht, hx⟩, hs⟩ := hq
      obtain rfl : x = 0 := hx
      obtain rfl : s = 0 := hs
      rw [hder, coords_axis.2.2 t]
      simpa [coords_axis.1, coords_axis.2.1] using hind t ht
  obtain ⟨H, S, F, hS, hSW, hfix, hF, hmem, happ, hF0, hFb⟩ := exists_shift_of_graphForm hab
    (fun x hx y hy e => coords.injective (hinj hx hy e)) hg
  obtain ⟨hAW, hWD⟩ := hg.subset
  refine ⟨H, coords '' W, coords '' S, coords.toHomeomorph.isOpenMap _ hg.isOpen,
    image_subset_iff.2 hWD, hS.image coords.continuous, image_mono hSW,
    fun x hx => hfix x (by
      rwa [show (fun q => K (coords q)) '' S = K '' (coords '' S) from
        (image_image K coords S).symm]),
    ?_, hA' ▸ image_mono hAW, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun q => C ((φ q).1, F (φ q))) W :=
      hg.chart_smooth.comp (hg.smooth.fst.prodMk (hF.comp hg.smooth fun q hq =>
        mem_image_of_mem φ hq)) hmem
    refine ((h1.comp coords.symm.contDiff.contDiffOn fun p hp => ?_).congr fun p hp => ?_)
    · obtain ⟨q, hq, rfl⟩ := hp
      simpa using hq
    · obtain ⟨q, hq, rfl⟩ := hp
      simpa using happ q hq
  · rintro _ ⟨q, hq, rfl⟩ him
    rw [coords_im] at him
    rw [show H (K (coords q)) = _ from happ q hq, show K (coords q) = _ from hg.apply q hq,
      (hg.plane q hq him).1, hF0 q hq him, (hg.plane q hq him).2]
  · intro t ht hgood
    have hmemW : (((t, 0), 0) : Q) ∈ W := by
      obtain ⟨q, hq, e⟩ := ht
      rwa [coords.injective (e.trans (coords_axis.2.2 t).symm)] at hq
    rw [← coords_axis.2.2 t, ← hderb]
    set q : Q := ((t, 0), 0) with hqdef
    have hqφ : φ q = q := (hg.plane q hmemW rfl).1
    have hV : φ '' W ∈ 𝓝 (φ q) := hg.image_isOpen.mem_nhds (mem_image_of_mem φ hmemW)
    have hiff : ∀ (G' : Q → ℝ), ContDiffOn ℝ ∞ G' (φ '' W) → ((φ q).1, G' (φ q)) ∈ WC →
        (Bijective (fderiv ℝ (fun p => C ((φ p).1, G' (φ p))) q) ↔
          fderiv ℝ G' q ((0, 0), 1) ≠ 0) := fun G' hG' hm => by
      have := bijective_fderiv_graph
        ((hg.smooth.contDiffAt (hg.isOpen.mem_nhds hmemW)).differentiableAt (by simp))
        (hg.bijective q hmemW) ((hG'.contDiffAt hV).differentiableAt (by simp))
        ((hg.chart_smooth.contDiffAt (hg.chart_open_source.mem_nhds hm)).differentiableAt (by simp))
        (hg.chart_bijective _ hm)
      rwa [hqφ] at this
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := (H ∘ K) ∘ coords)
      (f := fun p => C ((φ p).1, F (φ p)))
      (Filter.eventuallyEq_of_mem (hg.isOpen.mem_nhds hmemW) happ), hiff F hF (hmem q hmemW)]
    refine hFb q hmemW rfl ?_
    rcases hgood with h | h
    · exact .inl ⟨⟨h, rfl⟩, rfl⟩
    · refine .inr ?_
      rw [← coords_axis.2.2 t, ← hderb, Filter.EventuallyEq.fderiv_eq (f₁ := K ∘ coords)
        (f := fun p => C ((φ p).1, G (φ p)))
        (Filter.eventuallyEq_of_mem (hg.isOpen.mem_nhds hmemW) hg.apply)] at h
      exact (hiff G hg.graph (hg.mem q hmemW)).1 h

end StatementNotions.Tubes

end
