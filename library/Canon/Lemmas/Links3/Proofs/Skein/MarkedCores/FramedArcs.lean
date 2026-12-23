import Canon.Bridge.Proofs.Skein.Marked.Germs
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Germs
import Canon.Lemmas.MixedLemmas.Skein.Proofs.Untwisted

/-!
# Untwisted framed arcs of a thickened surface

A framed arc of a thickened surface is untwisted if it is isotopic, with its ends fixed, to an arc
with framing parallel to the surface.  Untwisted rectangles are those along untwisted arcs.

## Main definitions and results

* `Published3.Links.MarkedCores.IsFramedArc`: embedded framed arcs from boundary to boundary.
* `Published3.Links.MarkedCores.IsUntwistedArc`: the untwisted ones among them.
* `Published3.Links.MarkedCores.framedLine`: the lines of levels of a rectangle, framed across it.
* `Published3.Links.MarkedCores.isUntwistedArc_framedLine`: in an untwisted rectangle they are
  untwisted.
* `Published3.Links.MarkedCores.isUntwistedBand_of_isUntwistedArc`: a rectangle is untwisted if an
  arc with the same ends is.
-/

open Set Filter Function Canon Canon.Skein Skein.MarkedBridge MixedLemmas.Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.MarkedCores

open Published3.Links.Tangles

/-- The determinant of two independent vectors of the plane does not vanish. -/
theorem cross_ne_zero {v w : EuclideanSpace ℝ (Fin 2)} (h : LinearIndependent ℝ ![v, w]) :
    SmoothDisc.cross v w ≠ 0 := fun h0 => by
  have key : ∀ i, w i • v + -(v i) • w = 0 := fun i => by
    ext j
    simp only [SmoothDisc.cross] at h0
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  refine h.ne_zero 1 (PiLp.ext fun i => ?_)
  exact (LinearIndependent.pair_iff.1 h _ _ (key i)).1

/-- A positive multiple of the second vector keeps independence. -/
private theorem linearIndependent_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {v w : V} {r : ℝ}
    (hr : 0 < r) (h : LinearIndependent ℝ ![v, w]) : LinearIndependent ℝ ![v, r • w] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [smul_smul] at hab
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ hab
  exact ⟨h1, (mul_eq_zero.1 h2).resolve_right hr.ne'⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The framing of an arc is *parallel to the surface* if the velocity of the arc and its framing
project to independent vectors of the surface. -/
def IsParallelArc (γ : ℝ → FramedPoint F) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![(arcVelocity (fun u => (γ u).proj) t).1, (γ t).vector.1]

/-- A line of levels of a rectangle, from the level `e false` at the beginning to the level `e true`
at the end, framed by the velocities across the rectangle. -/
def framedLine (g : ℝ × ℝ → F × ℝ) (e : Bool → ℝ) (t : ℝ) : FramedPoint F :=
  ⟨g (t, levelLine (e false) (e true) t), bandAcross g (t, levelLine (e false) (e true) t)⟩

variable {g : ℝ × ℝ → F × ℝ} {e : Bool → ℝ}

/-- The velocity along a line of levels. -/
theorem arcVelocity_framedLine (hg : IsRectBand (𝓡∂ 2) g) (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : arcVelocity (fun u => (framedLine g e u).proj) t =
      bandVel g (t, levelLine (e false) (e true) t) + (e true - e false) •
        (framedLine g e t).vector :=
  arcVelocity_of_line hg.smooth he (fun _ _ => rfl) ht

/-- Lines of levels of flat rectangles have framing parallel to the surface. -/
theorem isParallelArc_framedLine (hg : IsRectBand (𝓡∂ 2) g) (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1)
    (hf : Skein.IsFlatBand (𝓡∂ 2) g) : IsParallelArc (framedLine g e) := by
  intro t ht
  have hm : ((t, levelLine (e false) (e true) t) : ℝ × ℝ) ∈ Skein.bandRect :=
    ⟨ht, levelLine_mem he ht⟩
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2)
    (fun q => (g q).1) Skein.bandRect (t, levelLine (e false) (e true) t)
  have hinj : Injective D := hf _ hm
  have hD : ∀ v : ℝ × ℝ, D v = (v.1 • bandVel g (t, levelLine (e false) (e true) t) +
      v.2 • (framedLine g e t).vector).1 := fun v => by
    have h1 := ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ)) (g _)).comp_hasMFDerivWithinAt _
      ((hg.smooth.mdifferentiableOn (by simp)) _ hm).hasMFDerivWithinAt).mfderivWithin
      (uniqueDiffOn_rect _ hm).uniqueMDiffWithinAt
    exact (DFunLike.congr_fun h1 v).trans (congrArg Prod.fst (band_apply g _ v))
  rw [arcVelocity_framedLine hg he ht]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 : D (a, a * (e true - e false) + b) = D 0 := by
    rw [map_zero, hD, ← hab, add_smul, mul_smul]
    simp [add_assoc]
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj h0)
  have h1' : a = 0 := h1
  have h2' : a * (e true - e false) + b = 0 := h2
  exact ⟨h1', by simpa [h1'] using h2'⟩

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- A *framed arc* of the thickened surface is embedded, lies over the boundary of the surface
exactly at its two ends, and its framing is nowhere tangent to it. -/
structure IsFramedArc (γ : ℝ → FramedPoint F) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ (Icc 0 1)
  injOn : InjOn (fun t => (γ t).proj) (Icc 0 1)
  boundary_iff : ∀ t ∈ Icc (0 : ℝ) 1, ((𝓡∂ 2).IsBoundaryPoint (γ t).proj.1 ↔ t = 0 ∨ t = 1)
  independent : ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![arcVelocity (fun u => (γ u).proj) t, (γ t).vector]

/-- A framed arc is *untwisted* if it is isotopic, with its framed ends fixed, to an arc with
framing parallel to the surface. -/
def IsUntwistedArc (γ : ℝ → FramedPoint F) : Prop :=
  ∃ Ψ : ℝ × ℝ → FramedPoint F,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ Ψ (univ ×ˢ Icc 0 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsFramedArc fun t => Ψ (u, t)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ b, Ψ (u, endTime b) = γ (endTime b)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Ψ (0, t) = γ t) ∧ IsParallelArc fun t => Ψ (1, t)

/-- The factor between two smooth fields without zeros is smooth. -/
theorem contDiffOn_factor {γ : ℝ → FramedPoint F} {κ : ℝ → ℝ} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ s)
    (hκ : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (fun t => scale (κ t) (γ t)) s)
    (h0 : ∀ t ∈ s, (γ t).vector ≠ 0) : ContDiffOn ℝ ∞ κ s := by
  intro t₀ ht₀
  have h1 := Bundle.contMDiffWithinAt_totalSpace.1 (hγ t₀ ht₀)
  have h2 := Bundle.contMDiffWithinAt_totalSpace.1 (hκ t₀ ht₀)
  set e := trivializationAt Vec3 (TangentSpace thickeningModel : F × ℝ → Type _) (γ t₀).proj with he
  have hbase : (γ t₀).proj ∈ e.baseSet := mem_baseSet_trivializationAt Vec3 _ _
  have hA0 : (e (γ t₀)).2 ≠ 0 := fun h =>
    h0 t₀ ht₀ ((e.linearEquivAt ℝ (γ t₀).proj hbase).map_eq_zero_iff.1 h)
  obtain ⟨f, hf⟩ : ∃ f : Vec3 →L[ℝ] ℝ, f (e (γ t₀)).2 ≠ 0 := SeparatingDual.exists_ne_zero hA0
  have h3 : ContDiffWithinAt ℝ ∞ (fun t => f (e (γ t)).2) s t₀ :=
    (f.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt t₀ h1.2).contDiffWithinAt
  have h4 : ContDiffWithinAt ℝ ∞ (fun t => f (e (scale (κ t) (γ t))).2) s t₀ :=
    (f.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt t₀ h2.2).contDiffWithinAt
  have hmul : ∀ t, (γ t).proj ∈ e.baseSet →
      f (e (scale (κ t) (γ t))).2 = κ t * f (e (γ t)).2 := fun t ht =>
    (congrArg f ((e.linear ℝ ht).map_smul (κ t) (γ t).2)).trans (map_smul f _ _)
  refine (h4.div h3 hf).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [h1.1.continuousWithinAt.eventually_mem (e.open_baseSet.mem_nhds hbase),
      h3.continuousWithinAt.eventually_ne hf] with t ht hft
    rw [Pi.div_apply, hmul t ht, mul_div_cancel_right₀ _ hft]
  · rw [Pi.div_apply, hmul t₀ hbase, mul_div_cancel_right₀ _ hf]

/-- Smooth positive multiples of the framing of an arc give framed arcs. -/
theorem IsFramedArc.rescale {γ : ℝ → FramedPoint F} (h : IsFramedArc γ) {κ : ℝ → ℝ}
    (hκ : ContDiffOn ℝ ∞ κ (Icc 0 1)) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < κ t) :
    IsFramedArc fun t => scale (κ t) (γ t) :=
  ⟨fun t ht => contMDiffWithinAt_scale (hκ.contMDiffOn t ht) (h.smooth t ht), h.injOn,
    h.boundary_iff, fun t ht => linearIndependent_smul (hpos t ht) (h.independent t ht)⟩

/-- **Smooth positive multiples of the framing** of an untwisted arc give untwisted arcs. -/
theorem IsUntwistedArc.rescale {γ : ℝ → FramedPoint F} (h : IsUntwistedArc γ) {κ : ℝ → ℝ}
    (hκ : ContDiffOn ℝ ∞ κ (Icc 0 1)) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < κ t) :
    IsUntwistedArc fun t => scale (κ t) (γ t) := by
  obtain ⟨Ψ, hΨ, hΨu, hend, h0, hp⟩ := h
  exact ⟨fun z => scale (κ z.2) (Ψ z), fun z hz => contMDiffWithinAt_scale
      ((hκ.comp contDiffOn_snd fun z hz => hz.2).contMDiffOn z hz) (hΨ z hz),
    fun u hu => (hΨu u hu).rescale hκ hpos, fun u hu b => congrArg (scale (κ (endTime b)))
      (hend u hu b), fun t ht => congrArg (scale (κ t)) (h0 t ht),
    fun t ht => linearIndependent_smul (hpos t ht) (hp t ht)⟩

/-- Lines of levels of rectangles are framed arcs. -/
theorem isFramedArc_framedLine (hg : IsRectBand (𝓡∂ 2) g) (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1) :
    IsFramedArc (framedLine g e) := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((t, levelLine (e false) (e true) t) : ℝ × ℝ) ∈ Skein.bandRect :=
    fun t ht => ⟨ht, levelLine_mem he ht⟩
  refine ⟨?_, fun s hs t ht h => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun t : ℝ => (t, levelLine (e false) (e true) t) := by
      unfold levelLine
      fun_prop
    exact (contMDiffOn_bandDir_self hg.smooth (0, 1)).comp h1.contMDiff.contMDiffOn hm
  · exact congrArg Prod.fst (hg.injOn (hm s hs) (hm t ht) h)
  · exact Skein.TangleStack.mem_boundary_prod_real_iff.symm.trans (hg.boundary_iff _ (hm t ht))
  · rw [arcVelocity_framedLine hg he ht]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1
      (linearIndependent_bandVel_bandAcross hg (hm t ht)) a (a * (e true - e false) + b) (by
        rw [← hab, smul_add, add_smul, smul_smul, add_assoc]
        rfl)
    exact ⟨h1, by simpa [h1] using h2⟩

/-- **The lines of levels of untwisted rectangles are untwisted.** -/
theorem isUntwistedArc_framedLine (hg : IsRectBand (𝓡∂ 2) g) (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1)
    (hu : Skein.IsUntwistedBand (𝓡∂ 2) g) : IsUntwistedArc (framedLine g e) := by
  obtain ⟨G, hG, hb, hend, h0, hf⟩ := hu
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((t, levelLine (e false) (e true) t) : ℝ × ℝ) ∈ Skein.bandRect :=
    fun t ht => ⟨ht, levelLine_mem he ht⟩
  have hR : ∀ u ∈ Icc (0 : ℝ) 1, IsRectBand (𝓡∂ 2) (G u 0) := fun u hu =>
    isBandSystem_single_iff.1 (hb u hu)
  have hpar := isParallelArc_framedLine (hR 1 (right_mem_Icc.2 zero_le_one)) he hf
  refine ⟨fun z => framedLine (G z.1 0) e z.2, ?_, fun u hu => isFramedArc_framedLine (hR u hu) he,
    fun u hu b => ?_, fun t ht => ?_, hpar⟩
  · have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, z.2, levelLine (e false) (e true) z.2) := by
      unfold levelLine
      fun_prop
    exact contMDiffOn_bandDir (A := fun u => G u 0) (hG.2 0) h1.contDiffOn
      (fun z hz => hm z.2 hz.2) (0, 1)
  · have hp := hm (endTime b) (by cases b <;> simp [endTime])
    have hpe : endTime b = 0 ∨ endTime b = 1 := by cases b <;> simp [endTime]
    exact _root_.Skein.MarkedBridge.framedPoint_ext (hend u hu _ hp hpe)
      (bandAcross_eq_of_eqOn (hR u hu) hg hp fun s hs => hend u hu (endTime b, s) ⟨hp.1, hs⟩ hpe)
  · exact _root_.Skein.MarkedBridge.framedPoint_ext (h0 _ (hm t ht)) (bandAcross_eq_of_eqOn
      (hR 0 (left_mem_Icc.2 zero_le_one)) hg (hm t ht) fun s hs => h0 (t, s) ⟨ht, hs⟩)

variable (o : ManifoldOrientation (𝓡∂ 2) F)

/-- The speed of the framing along the boundary, with the sign of the orientation. -/
def framingSpeed (p : FramedPoint F) : ℝ := chartSign o p.proj.1 * p.vector.1 1

/-- **The framings at the two ends of an arc with framing parallel to the surface run in opposite
directions** along the boundary. -/
theorem IsParallelArc.framingSpeed_mul_neg {γ : ℝ → FramedPoint F} (h : IsFramedArc γ)
    (hp : IsParallelArc γ) (ht : ∀ b, (γ (endTime b)).vector.1 0 = 0) :
    framingSpeed o (γ 0) * framingSpeed o (γ 1) < 0 := by
  have hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => (γ t).proj) (Icc 0 1) :=
    (Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn h.smooth
  have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun p : ℝ × ℝ => (γ p.1).proj)
      Skein.bandRect := hγ.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1
  set v : ℝ → Vec3 := fun t => arcVelocity (fun u => (γ u).proj) t with hv
  have hvol : ∀ t, vol o (γ t).proj.1 (v t) (γ t).vector (0, 1) =
      chartSign o (γ t).proj.1 * SmoothDisc.cross (v t).1 (γ t).vector.1 := fun t => vol_up o _ _ _
  have key := vol_mul_pos_of_isPreconnected o (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    (A := fun t => (⟨(γ t).proj, v t⟩ : FramedPoint F)) (B := γ)
    (C := fun t => (⟨(γ t).proj, ((0, 1) : Vec3)⟩ : FramedPoint F))
    (contMDiffOn_arcVelocityField hγ).continuousOn h.smooth.continuousOn
    (contMDiffOn_vertPoint (contMDiff_fst.comp_contMDiffOn hγ) (contMDiff_snd.comp_contMDiffOn hγ)
      contMDiffOn_const).continuousOn
    (fun _ _ => rfl) (fun _ _ => rfl) (fun t ht => by
      refine (hvol t).trans_ne (mul_ne_zero (chartSign_ne_zero o _) ?_)
      exact cross_ne_zero (hp t ht))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hend : ∀ b, vol o (γ (endTime b)).proj.1 (v (endTime b)) (γ (endTime b)).vector (0, 1) =
      (v (endTime b)).1 0 * framingSpeed o (γ (endTime b)) := fun b => by
    rw [hvol, SmoothDisc.cross, ht b, framingSpeed]
    ring
  have hn : ∀ b, 0 ≤ (1 - 2 * endTime b) * (v (endTime b)).1 0 := fun b => by
    have hb : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
    have e : v (endTime b) = bandVel (fun p : ℝ × ℝ => (γ p.1).proj) (endTime b, 0) := by
      simpa [levelLine] using arcVelocity_of_line hg (e := 0) (γ := fun u => (γ u).proj)
        (fun _ => by simp) (fun _ _ => rfl) hb
    rw [e]
    exact bandVel_normal_sign hg (p := (endTime b, 0)) ⟨hb, by norm_num⟩
      ((h.boundary_iff _ hb).2 (by cases b <;> simp [endTime]))
  have h0 := hend false
  have h1 := hend true
  have n0 := hn false
  have n1 := hn true
  simp only [endTime, cond_false, cond_true] at h0 h1 n0 n1
  change 0 < vol o _ (v 0) _ (0, 1) * vol o _ (v 1) _ (0, 1) at key
  rw [h0, h1] at key
  norm_num at n0 n1
  by_contra hneg
  nlinarith [mul_nonneg (mul_nonneg n0 (neg_nonneg.2 n1)) (not_lt.1 hneg)]

include o in
/-- **A rectangle is untwisted as soon as a framed arc with the same framed ends is untwisted**, up
to positive multiples of the framings. -/
theorem isUntwistedBand_of_isUntwistedArc [T2Space F] (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ Skein.bandRect, ∀ q ∈ Skein.bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
      (g p).2 = (g q).2) (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1) {γ : ℝ → FramedPoint F}
    (hγ : ∀ b, ∃ κ > (0 : ℝ), γ (endTime b) = scale κ (framedLine g e (endTime b)))
    (hu : IsUntwistedArc γ) : Skein.IsUntwistedBand (𝓡∂ 2) g := by
  obtain ⟨Ψ, -, hΨ, hend, -, hp⟩ := hu
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hb : ∀ b, ((endTime b, e b) : ℝ × ℝ) ∈ Skein.bandRect ∧ (endTime b = 0 ∨ endTime b = 1) :=
    fun b => ⟨⟨by cases b <;> simp [endTime], he b⟩, by cases b <;> simp [endTime]⟩
  have hline : ∀ b, framedLine g e (endTime b) =
      ⟨g (endTime b, e b), bandAcross g (endTime b, e b)⟩ := fun b => by
    rw [framedLine, levelLine_endTime]
  choose κ hκ hγ using hγ
  have hv : ∀ b, (γ (endTime b)).vector = κ b • bandAcross g (endTime b, e b) := fun b => by
    rw [hγ, hline]
    rfl
  have hs : ∀ b, framingSpeed o (γ (endTime b)) = κ b * endSpeed o g (endTime b, e b) := fun b => by
    rw [framingSpeed, hv, hγ, hline, endSpeed, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _
  have h1 := hp.framingSpeed_mul_neg o (hΨ 1 h1I) fun b => by
    rw [hend 1 h1I, hv, Prod.smul_fst, PiLp.smul_apply,
      (bandAcross_end hg hh (hb b).1 (hb b).2).1, smul_zero]
  refine (isUntwistedBand_iff_endSpeed_mul_neg o hg hh (he false) (he true)).2 ?_
  have e0 := hs false
  have e1 := hs true
  have h2 := hend 1 h1I false
  have h3 := hend 1 h1I true
  simp only [endTime, cond_false, cond_true] at e0 e1 h2 h3
  rw [h2, h3, e0, e1] at h1
  by_contra hn
  nlinarith [mul_nonneg (mul_pos (hκ false) (hκ true)).le (not_lt.1 hn)]

end Published3.Links.MarkedCores
