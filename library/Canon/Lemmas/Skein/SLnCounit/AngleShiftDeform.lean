/-
Deforming pictures at one vertex.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftBent
import Canon.Lemmas.Skein.SLnCounit.Value

/-!
# Deforming the legs of one vertex

The value of a resolved drawing with a picture at one vertex is constant along smooth families of
good pictures, and it does not see changes of the times of the curves before the distance `5`.

## Main definitions

* `Skein.SLnCounit.bentVal`: the value.
* `Skein.SLnCounit.IsSmoothPictureFamily`: pictures depending smoothly on a parameter in `[0, 1]`.

## Main results

* `Skein.SLnCounit.BentFits.bentVal_eq_of_family`: invariance along families.
* `Skein.SLnCounit.BentFits.bentVal_eq_of_retime`: invariance under changes of times.
* `Skein.SLnCounit.eventually_bentFits`: small sizes leave room for pictures.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N : Net n}

open Classical in
/-- The value of the diagram with a picture at one vertex, zero if there is none. -/
def bentVal (D : Drawing N) (C : Choice N) (η : ℝ) (c : Fin N.vertices) (P : LegPicture n)
    (μ : ℝ) : ValHom v N :=
  if h : ∃ T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N),
      T.shape = bentShape v D C η c P μ then
    h.choose.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
      (isCentred_topBoundary v N)
  else 0

/-- The value is that of every diagram with these data. -/
theorem bentVal_eq {D : Drawing N} {C : Choice N} {η : ℝ} {c : Fin N.vertices} {P : LegPicture n}
    {μ : ℝ} {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = bentShape v D C η c P μ) :
    bentVal v D C η c P μ = T.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
      (isCentred_topBoundary v N) := by
  have h : ∃ T' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N),
      T'.shape = bentShape v D C η c P μ := ⟨T, hT⟩
  rw [bentVal, dif_pos h]
  congr 1
  exact Diagram.shape_injective (h.choose_spec.trans hT.symm)

/-- Pictures that depend smoothly on a parameter in `[0, 1]`. -/
structure IsSmoothPictureFamily (P : ℝ → LegPicture n) : Prop where
  corner : ContDiffOn ℝ ∞ (fun t => (P t).corner) (Icc 0 1)
  width : ContDiffOn ℝ ∞ (fun t => (P t).width) (Icc 0 1)
  height : ContDiffOn ℝ ∞ (fun t => (P t).height) (Icc 0 1)
  start : ∀ k, ContDiffOn ℝ ∞ (fun t => (P t).start k) (Icc 0 1)
  curve : ∀ k, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (P p.1).curve k p.2) (Icc (0 : ℝ) 1 ×ˢ univ)

variable {D : Drawing N} {C : Choice N} {η δ : ℝ} {c : Fin N.vertices} {r : Fin N.vertices → ℝ}

namespace IsSmoothPictureFamily

variable {P : ℝ → LegPicture n} (hP : IsSmoothPictureFamily P) {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ)
include hP hμ

omit [NeZero n] in
/-- The legs of a family depend smoothly on the parameter and the time. -/
theorem contDiffOn_leg (η ρ z : ℝ) (k : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (P p.1).leg η ρ z (μ p.1) k p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  have h1 : MapsTo (fun p : ℝ × ℝ => p.1) S (Icc 0 1) := fun p hp => hp.1
  have ha : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (P p.1).start k) S :=
    (hP.start k).comp contDiff_fst.contDiffOn h1
  have hu : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.2) S := contDiff_snd.contDiffOn
  have hst : ∀ a b : ℝ, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => smoothStep a b p.2) S := fun a b =>
    (contDiff_smoothStep a b).comp_contDiffOn hu
  have hT : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => legTime η ρ ((P p.1).start k) p.2) S :=
    (ha.mul (contDiffOn_const.sub (hst 0 η))).add ((contDiffOn_const.mul hu).div_const _)
  have hcv : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => (P p.1).curve k (legTime η ρ ((P p.1).start k) p.2)) S :=
    (hP.curve k).comp (contDiff_fst.contDiffOn.prodMk hT) fun p hp => ⟨hp.1, mem_univ _⟩
  have hm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => μ p.1) S := (hμ.comp contDiff_fst).contDiffOn
  exact (contDiffOn_const.mul hcv.fst).prodMk ((contDiffOn_const.mul hcv.snd).prodMk
    (contDiffOn_const.mul (((contDiffOn_const.sub hm).mul (hu.mul (hst 0 η))).add
      (hm.mul (contDiffOn_const.mul (hT.mul ((contDiff_smoothStep 5 6).comp_contDiffOn hT)))))))

end IsSmoothPictureFamily

namespace BentFits

variable (h : BentFits D C η c δ r)
include h

/-- **The value is constant along smooth families of good pictures.** -/
theorem bentVal_eq_of_family {P : ℝ → LegPicture n} (hP : IsSmoothPictureFamily P) {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ ∞ μ)
    (hgood : ∀ t ∈ Icc (0 : ℝ) 1, (P t).IsGood (C.legDirection c) ∧ μ t ∈ Icc (0 : ℝ) 1) :
    bentVal v D C η c (P 0) (μ 0) = bentVal v D C η c (P 1) (μ 1) := by
  have hdiag := fun t ht => h.exists_diagram v (hgood t ht).1 (μ := μ t) (hgood t ht).2
  obtain ⟨T₀, hT₀⟩ := hdiag 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨T₁, hT₁⟩ := hdiag 1 (right_mem_Icc.2 zero_le_one)
  rw [bentVal_eq v hT₀, bentVal_eq v hT₁]
  refine Diagram.IsDeformableTo.presentedVal_eq _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ?_))
  have hT₀' : T₀ = T₀.ofShape _ hT₀ := (T₀.ofShape_eq _ hT₀).symm
  rw [hT₀']
  let γ : Fin (N.loops + N.edges) → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    Fin.addCases (fun i => D.loop i)
      (fun j σ => bentEdge D C η c (P p.1) (μ p.1) j (edgeTime D j σ)) r p.2
  let ν : Fin (N.loops + N.edges) → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    Fin.addCases (fun i => D.loopFraming i)
      (fun j σ => resolvedFraming D η j (edgeTime D j σ)) r p.2
  let κ : Fin N.vertices → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun c' p =>
    bentPlaque D C η c (P p.1) c' p.2
  refine ⟨γ, ν, κ, fun r => ?_, fun r => ?_, fun c' => ?_,
    fun t ht => (hdiag t ht).imp fun T hT => Diagram.data_eq_of_shape_eq hT, rfl,
    Diagram.data_eq_of_shape_eq hT₁⟩
  · induction r using Fin.addCases with
    | left i =>
      simp only [γ, Fin.addCases_left]
      exact ((h.fits.good.loop_contDiff i).comp contDiff_snd).contDiffOn
    | right j =>
      simp only [γ, Fin.addCases_right]
      rintro ⟨t, σ⟩ ⟨ht, -⟩
      have hcont : Continuous (edgeTime D j) := by unfold edgeTime; fun_prop
      have htime : ContDiff ℝ ∞ (edgeTime D j) := by unfold edgeTime; fun_prop
      by_cases h1 : ∃ b, N.attach (j, b) = .inr c ∧ intoTime b (edgeTime D j σ) < 2 * η
      · obtain ⟨b, hb, hlt⟩ := h1
        have hi : ContDiff ℝ ∞ fun σ => intoTime b (edgeTime D j σ) := by
          unfold intoTime
          fun_prop
        have hl := (hP.contDiffOn_leg hμ η (legSpeed D C c (j, b)) (legLift D C c (j, b))
          ((C.legOrder c).symm ⟨(j, b), hb⟩)).comp
          (contDiff_fst.prodMk (hi.comp contDiff_snd)).contDiffOn
          (t := Icc (0 : ℝ) 1 ×ˢ univ) (s := Icc (0 : ℝ) 1 ×ˢ univ) (by
            intro p hp
            exact ⟨hp.1, mem_univ _⟩)
        have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
            bentPiece D C η c (P p.1) (μ p.1) (j, b) (intoTime b (edgeTime D j p.2)))
            (Icc (0 : ℝ) 1 ×ˢ univ) := by
          simp only [bentPiece_of_attach hb, chartPoint]
          exact ((contDiffOn_const.add (hl.fst.smul contDiffOn_const)).add
            (hl.snd.fst.smul contDiffOn_const)).add (hl.snd.snd.smul contDiffOn_const)
        refine (hs (t, σ) ⟨ht, mem_univ _⟩).congr_of_eventuallyEq ?_ ?_
        · refine eventually_nhdsWithin_of_eventually_nhds ?_
          filter_upwards [((hi.continuous.comp continuous_snd).continuousAt (x := (t, σ))).eventually
            (eventually_lt_nhds hlt)] with p hp
          have e := h.bentEdge_intoTime (P := P p.1) (μ := μ p.1) hb hp
          simp only [Function.comp_apply, intoTime_intoTime] at e
          exact e
        · have e := h.bentEdge_intoTime (P := P t) (μ := μ t) hb hlt
          simp only [intoTime_intoTime] at e
          exact e
      · have h1 : ∀ b, N.attach (j, b) = .inr c → 2 * η ≤ intoTime b (edgeTime D j σ) :=
          fun b hb => not_lt.1 fun hlt => h1 ⟨b, hb, hlt⟩
        have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, σ), ∀ b, N.attach (j, b) = .inr c →
            η < intoTime b (edgeTime D j p.2) := by
          simp only [eventually_all]
          intro b hb
          have hc : Continuous fun p : ℝ × ℝ => intoTime b (edgeTime D j p.2) := by
            unfold intoTime
            fun_prop
          exact hc.continuousAt.eventually (eventually_gt_nhds (lt_of_lt_of_le
            (by linarith [h.fits.pos]) (h1 b hb)))
        refine ((((h.fits.contDiff_resolvedEdge j).1.comp htime).comp contDiff_snd).contDiffOn
          (s := Icc (0 : ℝ) 1 ×ˢ univ) (t, σ) ⟨ht, mem_univ _⟩).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hev]
            with p hp hp'
          exact h.bentEdge_of_le (hgood p.1 hp.1).1 fun b hb => (hp' b hb).le
        · exact h.bentEdge_of_le (hgood t ht).1 fun b hb => (hev.self_of_nhds b hb).le
  · induction r using Fin.addCases with
    | left i =>
      simp only [ν, Fin.addCases_left]
      exact ((h.fits.good.loopFraming_contDiff i).comp contDiff_snd).contDiffOn
    | right j =>
      simp only [ν, Fin.addCases_right]
      have htime : ContDiff ℝ ∞ fun p : ℝ × ℝ => edgeTime D j p.2 := by unfold edgeTime; fun_prop
      exact ((h.fits.contDiff_resolvedEdge j).2.comp htime).contDiffOn
  · set S : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
    have h1 : MapsTo (fun p : ℝ × ℝ × ℝ => p.1) S (Icc 0 1) := fun p hp => hp.1
    have hc := hP.corner.comp contDiff_fst.contDiffOn h1
    have hw := hP.width.comp contDiff_fst.contDiffOn h1
    have hh := hP.height.comp contDiff_fst.contDiffOn h1
    simp only [κ, bentPlaque, LegPicture.box]
    split_ifs
    · simp only [chartPoint]
      exact ((contDiffOn_const.add ((contDiffOn_const.mul (hc.fst.add
        (hw.mul contDiff_snd.fst.contDiffOn))).smul contDiffOn_const)).add
          ((contDiffOn_const.mul (hc.snd.add
            (hh.mul contDiff_snd.snd.contDiffOn))).smul contDiffOn_const)).add
              contDiffOn_const
    · unfold resolvedPlaque chartPoint
      fun_prop

omit h [NeZero n] in
/-- A time of an edge read from an end. -/
theorem exists_edgeTime_eq (hD : D.IsShaped) (j : Fin N.edges) (b : Bool) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : ∃ σ ∈ Icc (0 : ℝ) 1, intoTime b (edgeTime D j σ) = u := by
  have hL := Fits.edgeSpeed_pos hD j
  have h0 := Fits.startTime_nonpos hD (j, false)
  have h1 := Fits.startTime_nonpos hD (j, true)
  set L := 1 - startTime D (j, true) - startTime D (j, false) with hLdef
  refine ⟨(intoTime b u - startTime D (j, false)) / L, ⟨?_, ?_⟩, ?_⟩
  · refine div_nonneg ?_ hL.le
    cases b <;> simp only [intoTime_false, intoTime_true] <;> linarith [hu.1, hu.2]
  · rw [div_le_one hL]
    cases b <;> simp only [intoTime_false, intoTime_true] <;> linarith [hu.1, hu.2]
  · rw [edgeTime, ← hLdef, div_mul_cancel₀ _ hL.ne', add_sub_cancel, intoTime_intoTime]

/-- The velocity of a ribbon near an end at the vertex. -/
theorem hasDerivAt_bentEdge {P : LegPicture n} {μ : ℝ} (hP : P.IsGood (C.legDirection c))
    {j : Fin N.edges} {b : Bool} (hb : N.attach (j, b) = .inr c) {σ : ℝ}
    (hlt : intoTime b (edgeTime D j σ) < 2 * η) :
    HasDerivAt (fun σ => bentEdge D C η c P μ j (edgeTime D j σ))
      (((1 - startTime D (j, true) - startTime D (j, false)) * -outward b) •
        deriv (bentPiece D C η c P μ (j, b)) (intoTime b (edgeTime D j σ))) σ := by
  have hf : bentPiece D C η c P μ (j, b) = fun t =>
      chartPoint (vertexPos D c) (C.up c) (vertexFrame D c)
        (P.leg η (legSpeed D C c (j, b)) (legLift D C c (j, b)) μ
          ((C.legOrder c).symm ⟨(j, b), hb⟩) t) := funext (bentPiece_of_attach hb)
  have hd : HasDerivAt (bentPiece D C η c P μ (j, b))
      (deriv (bentPiece D C η c P μ (j, b)) (intoTime b (edgeTime D j σ)))
      (intoTime b (edgeTime D j σ)) := by
    refine DifferentiableAt.hasDerivAt ?_
    rw [hf]
    exact (hasDerivAt_chartPoint ((hP.contDiff_leg.differentiable (by simp) _).hasDerivAt) _ _
      _).differentiableAt
  have ht : HasDerivAt (edgeTime D j) (1 - startTime D (j, true) - startTime D (j, false)) σ := by
    show HasDerivAt (fun σ => startTime D (j, false) +
      σ * (1 - startTime D (j, true) - startTime D (j, false))) _ σ
    simpa using (((hasDerivAt_id σ).mul_const
      (1 - startTime D (j, true) - startTime D (j, false))).const_add (startTime D (j, false)))
  have hev : ∀ᶠ t in 𝓝 (edgeTime D j σ),
      bentEdge D C η c P μ j t = bentPiece D C η c P μ (j, b) (intoTime b t) := by
    have hc : Continuous (intoTime b) := by unfold intoTime; fun_prop
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds hlt)] with t ht
    have := h.bentEdge_intoTime (P := P) (μ := μ) hb ht
    rwa [intoTime_intoTime] at this
  exact (((hd.scomp (edgeTime D j σ) (hasDerivAt_intoTime b _)).congr_of_eventuallyEq hev).scomp σ
    ht).congr_deriv (smul_smul _ _ _)

omit h [NeZero n] in
/-- Two increasing functions with the same ends take the same values. -/
theorem exists_eq_of_ends {f g : ℝ → ℝ} (hf : Continuous f) {a b x : ℝ}
    (hg : StrictMonoOn g (Icc a b)) (ha : f a = g a) (hb : f b = g b) (hx : x ∈ Ico a b) :
    ∃ y ∈ Ico a b, f y = g x := by
  have hab : a ≤ b := hx.1.trans hx.2.le
  have hx' : x ∈ Icc a b := Ico_subset_Icc_self hx
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc hab hf.continuousOn
    ⟨ha.le.trans (hg.monotoneOn (left_mem_Icc.2 hab) hx' hx.1),
      (hg.monotoneOn hx' (right_mem_Icc.2 hab) hx.2.le).trans hb.ge⟩
  refine ⟨y, ⟨hy.1, lt_of_le_of_ne hy.2 fun e' => ?_⟩, e⟩
  rw [e', hb] at e
  exact hx.2.ne (hg.injOn hx' (right_mem_Icc.2 hab) e.symm)

/-- Legs with changed times run through the same points in the same directions. -/
theorem bentPiece_retime {P P' : LegPicture n} (hP : P.IsGood (C.legDirection c))
    (hP' : P'.IsGood (C.legDirection c)) {g : Fin n → ℝ → ℝ} (hg : ∀ k, ContDiff ℝ ∞ (g k))
    (hg' : ∀ k s, P'.start k ≤ s → 0 < deriv (g k) s) (hid : ∀ k s, 5 ≤ s → g k s = s)
    (hcurve : ∀ k s, P'.curve k s = P.curve k (g k s)) {x : Fin N.edges × Bool}
    (hx : N.attach x = .inr c) {u u' : ℝ} (hu' : 0 ≤ u')
    (he : legTime η (legSpeed D C c x) (P.start ((C.legOrder c).symm ⟨x, hx⟩)) u =
      g ((C.legOrder c).symm ⟨x, hx⟩)
        (legTime η (legSpeed D C c x) (P'.start ((C.legOrder c).symm ⟨x, hx⟩)) u')) :
    bentPiece D C η c P 1 x u = bentPiece D C η c P' 1 x u' ∧
      ∃ a > (0 : ℝ), deriv (bentPiece D C η c P' 1 x) u' = a • deriv (bentPiece D C η c P 1 x) u := by
  set k := (C.legOrder c).symm ⟨x, hx⟩
  set ρ := legSpeed D C c x
  set τ' := legTime η ρ (P'.start k) u'
  have hτ' : P'.start k ≤ τ' := le_legTime (h.scale x hx) (hP'.start_le k) hu'
  have hinc : StrictMonoOn (g k) (Ici (P'.start k)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) (hg k).continuous.continuousOn
      fun s hs => hg' k s (interior_subset hs)
  have hrise : ∀ᶠ s in 𝓝 τ', g k s * smoothStep 5 6 (g k s) = s * smoothStep 5 6 s := by
    have hstart5 : P'.start k < 5 := by linarith [(abs_le.1 (hP'.start_le k)).2]
    have key : ∀ s, g k s ≤ 5 → s ≤ 5 → g k s * smoothStep 5 6 (g k s) = s * smoothStep 5 6 s :=
      fun s h1 h2 => by
        simp [smoothStep_of_le (show (5 : ℝ) < 6 by norm_num) h1,
          smoothStep_of_le (show (5 : ℝ) < 6 by norm_num) h2]
    rcases lt_or_ge τ' 5 with ht | ht
    · have hlt : g k τ' < 5 := by
        simpa [hid k 5 le_rfl] using hinc hτ' (mem_Ici.2 hstart5.le) ht
      filter_upwards [(hg k).continuous.continuousAt.eventually (eventually_lt_nhds hlt),
        eventually_lt_nhds ht] with s h1 h2 using key s h1.le h2.le
    · filter_upwards [eventually_gt_nhds (hstart5.trans_le ht)] with s hs
      rcases le_or_gt 5 s with h5 | h5
      · rw [hid k s h5]
      · exact key s (by simpa [hid k 5 le_rfl] using (hinc hs.le (mem_Ici.2 hstart5.le) h5).le) h5.le
  let K : ℝ → ℝ × ℝ × ℝ := fun τ => chartPoint (vertexPos D c) (C.up c) (vertexFrame D c)
    (η ^ 2 * (P.curve k τ).1, η ^ 2 * (P.curve k τ).2,
      legLift D C c x * (η ^ 2 / ρ * (τ * smoothStep 5 6 τ)))
  have eP : bentPiece D C η c P 1 x = fun u => K (legTime η ρ (P.start k) u) :=
    funext fun t => by
      simp only [bentPiece_of_attach hx, K, LegPicture.leg, legRise]
      congr 1
      simp only [Prod.mk.injEq]
      exact ⟨rfl, rfl, by ring⟩
  have eP' : bentPiece D C η c P' 1 x =ᶠ[𝓝 u']
      fun u => K (g k (legTime η ρ (P'.start k) u)) := by
    filter_upwards [(hasDerivAt_legTime η ρ (P'.start k) u').continuousAt.eventually hrise]
      with t ht
    simp only [bentPiece_of_attach hx, K, LegPicture.leg, legRise, hcurve]
    congr 1
    simp only [Prod.mk.injEq]
    exact ⟨rfl, rfl, by rw [ht]; ring⟩
  have hKs : ContDiff ℝ ∞ K := by
    have := hP.curve_contDiff k
    have := contDiff_smoothStep 5 6
    simp only [K, chartPoint]
    fun_prop
  have hK : HasDerivAt K (deriv K (legTime η ρ (P.start k) u)) (legTime η ρ (P.start k) u) :=
    (hKs.differentiable (by simp) _).hasDerivAt
  have hK' : HasDerivAt K (deriv K (legTime η ρ (P.start k) u))
      (g k (legTime η ρ (P'.start k) u')) := by
    rwa [he] at hK ⊢
  have d1 := hK.scomp u (hasDerivAt_legTime η ρ (P.start k) u)
  have d2 := hK'.scomp u' (h := fun u => g k (legTime η ρ (P'.start k) u))
    (((hg k).differentiable (by simp) _).hasDerivAt.comp u'
      (hasDerivAt_legTime η ρ (P'.start k) u'))
  have p1 := deriv_legTime_pos (h.scale x hx) (hP.start_le k) u
  have p2 := mul_pos (hg' k τ' hτ')
    (deriv_legTime_pos (h.scale x hx) (hP'.start_le k) u')
  refine ⟨?_, _, div_pos p2 p1, ?_⟩
  · rw [eP, eP'.self_of_nhds]
    simp only [he]
    rfl
  · rw [eP, eP'.deriv_eq]
    refine d2.deriv.trans ?_
    rw [show deriv (fun u => K (legTime η ρ (P.start k) u)) u = _ from d1.deriv, smul_smul,
      div_mul_cancel₀ _ p1.ne']

/-- The edges with changed times run through the same points in the same directions, in both
directions. -/
theorem bentEdge_retime {P P' : LegPicture n} (hP : P.IsGood (C.legDirection c))
    (hP' : P'.IsGood (C.legDirection c)) {g : Fin n → ℝ → ℝ} (hg : ∀ k, ContDiff ℝ ∞ (g k))
    (hg' : ∀ k s, P'.start k ≤ s → 0 < deriv (g k) s) (hstart : ∀ k, g k (P'.start k) = P.start k)
    (hid : ∀ k s, 5 ≤ s → g k s = s) (hcurve : ∀ k s, P'.curve k s = P.curve k (g k s))
    (j : Fin N.edges) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (∃ σ' ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
      bentEdge D C η c P' 1 j (edgeTime D j σ) = bentEdge D C η c P 1 j (edgeTime D j σ') ∧
      deriv (fun σ => bentEdge D C η c P' 1 j (edgeTime D j σ)) σ =
        a • deriv (fun σ => bentEdge D C η c P 1 j (edgeTime D j σ)) σ' ∧
      resolvedFraming D η j (edgeTime D j σ) = resolvedFraming D η j (edgeTime D j σ')) ∧
    (∃ σ' ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
      bentEdge D C η c P 1 j (edgeTime D j σ) = bentEdge D C η c P' 1 j (edgeTime D j σ') ∧
      deriv (fun σ => bentEdge D C η c P 1 j (edgeTime D j σ)) σ =
        a • deriv (fun σ => bentEdge D C η c P' 1 j (edgeTime D j σ)) σ' ∧
      resolvedFraming D η j (edgeTime D j σ) = resolvedFraming D η j (edgeTime D j σ')) := by
  have hD := h.fits.good.toIsShaped
  by_cases h1 : ∃ b, N.attach (j, b) = .inr c ∧ intoTime b (edgeTime D j σ) < 2 * η
  · obtain ⟨b, hb, hlt⟩ := h1
    have hsc := h.scale (j, b) hb
    have hη := h.fits.pos
    have h2η : 2 * η ≤ 1 := by linarith [h.fits.margin, h.fits.margin_le]
    have hu0 : 0 ≤ intoTime b (edgeTime D j σ) := by
      have hs := Fits.edgeTime_mem hD j hσ
      have hst : startTime D (j, b) = 0 := by unfold startTime; rw [hb]
      cases b
      · rw [intoTime_false]; linarith [hs.1]
      · rw [intoTime_true]; linarith [hs.2]
    set u := intoTime b (edgeTime D j σ) with hu
    set ρ := legSpeed D C c (j, b)
    set k := (C.legOrder c).symm ⟨(j, b), hb⟩ with hk
    have hm : StrictMonoOn (fun t => g k (legTime η ρ (P'.start k) t)) (Icc 0 (2 * η)) :=
      (strictMonoOn_of_deriv_pos (convex_Ici (P'.start k)) (hg k).continuous.continuousOn
        fun s hs => hg' k s (interior_subset hs)).comp
          ((strictMono_legTime hsc (hP'.start_le k)).strictMonoOn _)
          fun t ht => le_legTime hsc (hP'.start_le k) ht.1
    have hc1 : Continuous (legTime η ρ (P.start k)) := continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_legTime η ρ (P.start k) t).continuousAt
    have hc2 : Continuous fun t => g k (legTime η ρ (P'.start k) t) :=
      (hg k).continuous.comp (continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_legTime η ρ (P'.start k) t).continuousAt)
    have ha : legTime η ρ (P.start k) 0 = g k (legTime η ρ (P'.start k) 0) := by
      rw [legTime_zero hη, legTime_zero hη, hstart]
    have he : legTime η ρ (P.start k) (2 * η) = g k (legTime η ρ (P'.start k) (2 * η)) := by
      have h6 := six_le_legTime (a := P'.start k) hsc (show η ≤ 2 * η by linarith)
      rw [hid k _ (by linarith), legTime_of_le hη (show η ≤ 2 * η by linarith),
        legTime_of_le hη (show η ≤ 2 * η by linarith)]
    have hframe : ∀ σ' : ℝ, intoTime b (edgeTime D j σ') < 2 * η →
        resolvedFraming D η j (edgeTime D j σ') = D.reading.frame (j, b) := fun σ' hlt => by
      have e := (h.fits.resolvedEdge_intoTime (j, b) hlt).2
      rw [intoTime_intoTime] at e
      rw [e, endPieceFraming_of_inr D hb]
    have hpt : ∀ (Q : LegPicture n) (σ' : ℝ), intoTime b (edgeTime D j σ') < 2 * η →
        bentEdge D C η c Q 1 j (edgeTime D j σ') =
          bentPiece D C η c Q 1 (j, b) (intoTime b (edgeTime D j σ')) := fun Q σ' hlt => by
      have e := h.bentEdge_intoTime (P := Q) (μ := 1) hb hlt
      rwa [intoTime_intoTime] at e
    constructor
    · obtain ⟨y, hy, hye⟩ := exists_eq_of_ends hc1 hm ha he (x := u) ⟨hu0, hlt⟩
      obtain ⟨σ', hσ', hσy⟩ := exists_edgeTime_eq hD j b (u := y) ⟨hy.1, by linarith [hy.2]⟩
      obtain ⟨e1, a, ha, e2⟩ := h.bentPiece_retime hP hP' hg hg' hid hcurve hb hu0 hye
      have hlt' : intoTime b (edgeTime D j σ') < 2 * η := hσy ▸ hy.2
      refine ⟨σ', hσ', a, ha, ?_, ?_, by rw [hframe σ hlt, hframe σ' hlt']⟩
      · rw [hpt P' σ hlt, hpt P σ' hlt', hσy, e1]
      · rw [(h.hasDerivAt_bentEdge hP' hb hlt).deriv, (h.hasDerivAt_bentEdge hP hb hlt').deriv,
          hσy, ← hu, e2, smul_smul, smul_smul, mul_comm a]
    · obtain ⟨y, hy, hye⟩ := exists_eq_of_ends hc2
        ((strictMono_legTime hsc (hP.start_le k)).strictMonoOn _) ha.symm he.symm (x := u) ⟨hu0, hlt⟩
      obtain ⟨σ', hσ', hσy⟩ := exists_edgeTime_eq hD j b (u := y) ⟨hy.1, by linarith [hy.2]⟩
      obtain ⟨e1, a, ha, e2⟩ := h.bentPiece_retime hP hP' hg hg' hid hcurve hb hy.1 hye.symm
      have hlt' : intoTime b (edgeTime D j σ') < 2 * η := hσy ▸ hy.2
      refine ⟨σ', hσ', a⁻¹, inv_pos.2 ha, ?_, ?_, by rw [hframe σ hlt, hframe σ' hlt']⟩
      · rw [hpt P σ hlt, hpt P' σ' hlt', hσy, e1]
      · rw [(h.hasDerivAt_bentEdge hP hb hlt).deriv, (h.hasDerivAt_bentEdge hP' hb hlt').deriv,
          hσy, ← hu, e2, smul_smul, smul_smul, mul_comm _ a, mul_inv_cancel_left₀ ha.ne']
  · have h1 : ∀ b, N.attach (j, b) = .inr c → 2 * η ≤ intoTime b (edgeTime D j σ) :=
      fun b hb => not_lt.1 fun hlt => h1 ⟨b, hb, hlt⟩
    have e : ∀ (Q : LegPicture n), Q.IsGood (C.legDirection c) →
        (fun σ => bentEdge D C η c Q 1 j (edgeTime D j σ)) =ᶠ[𝓝 σ]
          fun σ => resolvedEdge D C η j (edgeTime D j σ) := by
      intro Q hQ
      have hev : ∀ᶠ t in 𝓝 σ, ∀ b, N.attach (j, b) = .inr c →
          η < intoTime b (edgeTime D j t) := by
        simp only [eventually_all]
        intro b hb
        have hc : Continuous fun t => intoTime b (edgeTime D j t) := by
          unfold intoTime edgeTime
          fun_prop
        exact hc.continuousAt.eventually
          (eventually_gt_nhds (lt_of_lt_of_le (by linarith [h.fits.pos]) (h1 b hb)))
      exact hev.mono fun t ht => h.bentEdge_of_le hQ fun b hb => (ht b hb).le
    refine ⟨⟨σ, hσ, 1, one_pos, ?_, ?_, rfl⟩, ⟨σ, hσ, 1, one_pos, ?_, ?_, rfl⟩⟩
    · exact (e P' hP').self_of_nhds.trans (e P hP).self_of_nhds.symm
    · rw [one_smul, (e P' hP').deriv_eq, (e P hP).deriv_eq]
    · exact (e P hP).self_of_nhds.trans (e P' hP').self_of_nhds.symm
    · rw [one_smul, (e P hP).deriv_eq, (e P' hP').deriv_eq]

/-- **The value does not see changes of the times of the curves before the distance `5`.** -/
theorem bentVal_eq_of_retime {P P' : LegPicture n} (hP : P.IsGood (C.legDirection c))
    (hP' : P'.IsGood (C.legDirection c)) (hbox : P'.box = P.box) {g : Fin n → ℝ → ℝ}
    (hg : ∀ k, ContDiff ℝ ∞ (g k)) (hg' : ∀ k s, P'.start k ≤ s → 0 < deriv (g k) s)
    (hstart : ∀ k, g k (P'.start k) = P.start k) (hid : ∀ k s, 5 ≤ s → g k s = s)
    (hcurve : ∀ k s, P'.curve k s = P.curve k (g k s)) :
    bentVal v D C η c P 1 = bentVal v D C η c P' 1 := by
  obtain ⟨T, hT⟩ := h.exists_diagram v hP (μ := 1) ⟨zero_le_one, le_rfl⟩
  obtain ⟨T', hT'⟩ := h.exists_diagram v hP' (μ := 1) ⟨zero_le_one, le_rfl⟩
  rw [bentVal_eq v hT, bentVal_eq v hT']
  have e : T.ofShape _ hT = T := T.ofShape_eq _ hT
  obtain e' : T'.ofShape _ hT' = T' := T'.ofShape_eq _ hT'
  rw [← e, ← e']
  have hl : ∀ (Q : LegPicture n) i,
      (bentShape v D C η c Q 1).strand (Fin.castAdd N.edges i) = D.loop i :=
    fun Q i => (Fin.addCases_left (m := N.loops) (n := N.edges)
      (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (left := fun i => D.loop i)
      (right := fun j σ => bentEdge D C η c Q 1 j (edgeTime D j σ)) i :)
  have hr : ∀ (Q : LegPicture n) j, (bentShape v D C η c Q 1).strand (Fin.natAdd N.loops j) =
      fun σ => bentEdge D C η c Q 1 j (edgeTime D j σ) :=
    fun Q j => (Fin.addCases_right (m := N.loops) (n := N.edges)
      (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (left := fun i => D.loop i)
      (right := fun j σ => bentEdge D C η c Q 1 j (edgeTime D j σ)) j :)
  have hf : ∀ (Q : LegPicture n) j, (bentShape v D C η c Q 1).framing (Fin.natAdd N.loops j) =
      fun σ => resolvedFraming D η j (edgeTime D j σ) :=
    fun Q j => (Fin.addCases_right (m := N.loops) (n := N.edges)
      (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (left := fun i => D.loopFraming i)
      (right := fun j σ => resolvedFraming D η j (edgeTime D j σ)) j :)
  refine Diagram.presentedVal_eq_of_figure_eq _ _ _ (Prod.ext ?_ ?_)
  · have sub : ∀ (Q Q' : LegPicture n),
        (∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, ∃ σ' ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
          bentEdge D C η c Q 1 j (edgeTime D j σ) = bentEdge D C η c Q' 1 j (edgeTime D j σ') ∧
          deriv (fun σ => bentEdge D C η c Q 1 j (edgeTime D j σ)) σ =
            a • deriv (fun σ => bentEdge D C η c Q' 1 j (edgeTime D j σ)) σ' ∧
          resolvedFraming D η j (edgeTime D j σ) = resolvedFraming D η j (edgeTime D j σ')) →
        ∀ (S S' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N))
          (hS : S.shape = bentShape v D C η c Q 1) (hS' : S'.shape = bentShape v D C η c Q' 1),
          (S.ofShape _ hS).strandFigure ⊆ (S'.ofShape _ hS').strandFigure := by
      intro Q Q' hkey S S' hS hS'
      rintro z ⟨(q : Fin (N.loops + N.edges)), s, hs, a, ha, b, hb, e, rfl⟩
      induction q using Fin.addCases with
      | left i =>
        refine ⟨Fin.castAdd N.edges i, s, hs, a, ha, b, hb, e, ?_⟩
        simp only [Diagram.ofShape, hl]
        rfl
      | right j =>
        obtain ⟨s', hs', l, hl', e1, e2, e3⟩ := hkey j s hs
        refine ⟨Fin.natAdd N.loops j, s', hs', a * l, mul_pos ha hl', b, hb, e * l, ?_⟩
        simp only [Diagram.ofShape, hr, hf, e1, e2, e3, smul_smul]
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
        show _ • _ = _ • _
        congr 1
        exact mul_right_comm a _ l
    exact Set.Subset.antisymm
      (sub P P' (fun j σ hσ => (h.bentEdge_retime hP hP' hg hg' hstart hid hcurve j hσ).2)
        T T' hT hT')
      (sub P' P (fun j σ hσ => (h.bentEdge_retime hP hP' hg hg' hstart hid hcurve j hσ).1)
        T' T hT' hT)
  · show Diagram.couponFigure _ = Diagram.couponFigure _
    have hpl : bentPlaque D C η c P' = bentPlaque D C η c P := funext fun _ => funext fun _ => by
      simp only [bentPlaque, hbox]
    exact congrArg (fun κ : Fin N.vertices → ℝ × ℝ → ℝ × ℝ × ℝ => range fun c' =>
      (unitSquare.domRestrict (κ c'), Arrow.mk ((resolvedColouring (R := R) v C).coupon c')))
        hpl.symm

end BentFits

/-- **Small sizes leave room for pictures at a vertex.** -/
theorem eventually_bentFits {D : Drawing N} {C : Choice N} {δ : ℝ} {r : Fin N.vertices → ℝ}
    (hfit : ∀ᶠ e in 𝓝[>] (0 : ℝ), Fits D C e δ r) (c : Fin N.vertices) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), BentFits D C e c δ r := by
  obtain ⟨e₀, h₀⟩ := hfit.exists
  have hr : 0 < r c := by
    set x := (N.legEquiv c 0).1
    have hx : N.attach x = .inr c := (N.legEquiv c 0).2
    have h1 := h₀.piece_mem x c hx 0 ⟨le_rfl, h₀.pos.le⟩
    refine lt_of_lt_of_le (dist_pos.2 fun e => ?_) (Metric.mem_closedBall.1 h1)
    rw [h₀.endPiece_vertex hx, Choice.slope, spiderPoint_zero h₀.pos (spiderSlope_mem _ _)] at e
    have h0 : chartPoint (vertexPos D c) (C.up c) (vertexFrame D c) 0 = vertexPos D c := by
      simp [chartPoint]
    have := congrArg (fun p => p.2.1)
      (chartPoint_injective (h₀.cross_vertex_ne_zero c) _ (e.trans h0.symm))
    simp [h₀.pos.ne'] at this
  have hlim : ∀ B G : ℝ, 0 < G → ∀ᶠ e in 𝓝[>] (0 : ℝ), e * B < G := fun B G hG =>
    ((continuous_id.mul continuous_const).continuousAt.eventually
      (eventually_lt_nhds (show (0 : ℝ) * B < G by simpa using hG))).filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x, N.attach x = .inr c →
      e * (4 * stepBound) < legSpeed D C c x ∧ e * 6 < legSpeed D C c x ∧ e * 1 < 1 ∧
      e * ((‖cross (C.up c) (vertexFrame D c)‖ + ‖C.up c‖ + ‖vertexFrame D c‖) *
        (5 + legSpeed D C c x + 2 * |legLift D C c x|)) < r c := by
    simp only [eventually_all]
    intro x hx
    have hs := h₀.adapted.speed_pos x c hx
    exact (hlim _ _ hs).and ((hlim _ _ hs).and ((hlim _ _ one_pos).and (hlim _ _ hr)))
  filter_upwards [hfit, hall] with e he h
  refine ⟨he, fun x hx => ⟨he.pos, ?_, ?_, ?_⟩, fun x hx => ?_⟩ <;>
    obtain ⟨h1, h2, h3, h4⟩ := h x hx <;> linarith

end Skein.SLnCounit

end
