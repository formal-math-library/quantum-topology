import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Thickenings
import Canon.Bridge.Proofs.Skein.BandLink

/-!
# The core of a tangle of bands

A parametrised tangle of annuli and rectangles, whose rectangles leave the boundary transversally,
has a *core*: the framed tangle of the middle lines of the bands, framed by the velocities across
the bands.  The bands are a thickening of their core.

## Main definitions and results

* `Published3.Links.Tangles.crossFrame κ f`: the middle point of a transversal `f`, with `κ` times
  its velocity.
* `Published3.Links.Tangles.isFramedTangle_core`: the core is a framed tangle.
* `Published3.Links.Tangles.coreTangle`: the core, with signs at its ends.
* `Published3.Links.Tangles.isThickening_coreTangle`: the bands thicken the core.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Skein.KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The middle point of a transversal `f` of a band, with `κ` times the velocity of `f` there. -/
def crossFrame (κ : ℝ) (f : ℝ → F × ℝ) : FramedPoint F :=
  tangentMap 𝓘(ℝ) thickeningModel f ⟨0, κ⟩

@[simp]
theorem proj_crossFrame (κ : ℝ) (f : ℝ → F × ℝ) : (crossFrame κ f).proj = f 0 := rfl

/-- The vector of the middle point of a transversal. -/
theorem vector_crossFrame (κ : ℝ) (f : ℝ → F × ℝ) :
    (crossFrame κ f).vector = κ • (differential 𝓘(ℝ) thickeningModel f 0 1 :
      EuclideanSpace ℝ (Fin 2) × ℝ) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := mfderiv 𝓘(ℝ) thickeningModel f 0
  show L κ = κ • L 1
  rw [← map_smul]
  simp

/-- The framed middle point depends on the transversal near its middle only. -/
theorem crossFrame_congr {f g : ℝ → F × ℝ} (h : f =ᶠ[𝓝 0] g) (κ : ℝ) :
    crossFrame κ f = crossFrame κ g :=
  Bundle.TotalSpace.ext h.eq_of_nhds (heq_of_eq (DFunLike.congr_fun h.mfderiv_eq κ))

/-- Transversals which agree on `[-1, 1]` have one framed middle point. -/
theorem crossFrame_congr_Icc {f g : ℝ → F × ℝ} (h : ∀ s ∈ Icc (-1 : ℝ) 1, f s = g s) (κ : ℝ) :
    crossFrame κ f = crossFrame κ g :=
  crossFrame_congr (eventually_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) h) κ

/-- The vector of a transversal which stands over one point. -/
theorem vector_crossFrame_of_vertical {f : ℝ → F × ℝ} {x : F} {h : ℝ → ℝ} {d : ℝ}
    (hf : f =ᶠ[𝓝 0] fun s => (x, h s)) (hd : HasDerivAt h d 0) (κ : ℝ) :
    (crossFrame κ f).vector = (0, κ * d) := by
  rw [crossFrame_congr hf]
  have e := ((hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) (x := (0 : ℝ)) (c := x)).prodMk
    hd.hasFDerivAt.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun e κ).trans (Prod.ext rfl ?_)
  show (ContinuousLinearMap.toSpanSingleton ℝ d : ℝ →L[ℝ] ℝ) κ = κ * d
  simp

/-- The differential of an annulus takes a vector across it to the framed middle point. -/
theorem tangentMap_across {c : ℝ × ℝ → F × ℝ} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickeningModel c (t, 0)) (κ : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel c ⟨(t, 0), ((0 : ℝ), κ)⟩ =
      crossFrame κ fun s => c (t, s) := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have h := (HasMFDerivAt.comp (g := c) (f := fun s : ℝ => (t, s)) (0 : ℝ) hc.hasMFDerivAt
    (hasFDerivAt_prodMk_right t 0).hasMFDerivAt).mfderiv
  exact (DFunLike.congr_fun h κ).symm

/-- The differential of a rectangle takes a vector across it to the framed middle point. -/
theorem tangentMapWithin_across {a : ℝ × ℝ → F × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel a Skein.bandRect (t, 0)) (κ : ℝ) :
    tangentMapWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel a Skein.bandRect ⟨(t, 0), ((0 : ℝ), κ)⟩ =
      crossFrame κ fun s => a (t, s) := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have h := ((HasMFDerivWithinAt.comp (g := a) (f := fun s : ℝ => (t, s)) (s := Icc (-1) 1)
    (u := Skein.bandRect) (0 : ℝ) ha.hasMFDerivWithinAt
    (hasFDerivAt_prodMk_right t 0).hasFDerivWithinAt.hasMFDerivWithinAt
    fun s hs => ⟨ht, hs⟩).hasMFDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))).mfderiv
  exact (DFunLike.congr_fun h κ).symm

variable {X : Set F} {L : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The velocities along and across a rectangle of a tangle are independent. -/
theorem linearIndependent_arc (h : Skein.IsTangleParam (𝓡∂ 2) X c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![arcVelocity (fun t' => a j (t', 0)) t,
      (differential 𝓘(ℝ) thickeningModel (fun s => a j (t, s)) 0 1 :
        EuclideanSpace ℝ (Fin 2) × ℝ)] := by
  have hg := h.isTangleGerm_clampArc
  let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (clampArc a j) (Icc 0 1 ×ˢ univ) (t, 0)
  have hA : Injective A := hg.injective_mfderivWithin j t ht
  have e : ∀ v, A v = v.1 • arcVelocity (fun t' => a j (t', 0)) t +
      v.2 • differential 𝓘(ℝ) thickeningModel (fun s => a j (t, s)) 0 1 := fun v => by
    have h1 := mfderivWithin_strip_apply (G := clampArc a j) ht
      ((hg.contMDiffOn j _ ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp)) v
    have h2 : (fun s => clampArc a j (t, s)) =ᶠ[𝓝 0] fun s => a j (t, s) := by
      filter_upwards [Icc_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
      exact clampArc_of_abs_le a j t (abs_le.2 hs)
    rw [show (fun t' => clampArc a j (t', 0)) = fun t' => a j (t', 0) from
      funext fun t' => clampArc_zero a j t'] at h1
    exact h1.trans (by rw [show differential 𝓘(ℝ) thickeningModel (fun s => clampArc a j (t, s)) 0
      = differential 𝓘(ℝ) thickeningModel (fun s => a j (t, s)) 0 from h2.mfderiv_eq])
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have := hA ((e (x, y)).trans (hxy.trans (map_zero A).symm))
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- A multiple of the second vector keeps independence. -/
theorem linearIndependent_smul_right {E : Type*} [AddCommGroup E] [Module ℝ E] {v w : E}
    (h : LinearIndependent ℝ ![v, w]) {κ : ℝ} (hκ : κ ≠ 0) : LinearIndependent ℝ ![v, κ • w] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  obtain ⟨hx, hy⟩ := h x (y * κ) (by rw [← hxy, smul_smul])
  exact ⟨hx, (mul_eq_zero.1 hy).resolve_right hκ⟩

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The cores of annuli, framed across them, form a framed link. -/
theorem isFramedLinkBand_core (hc : Skein.IsBandGerm thickeningModel c) {κ : ℝ} (hκ : κ ≠ 0) :
    IsFramedLinkBand fun (i : Fin n) t => crossFrame κ fun s => c i (t, s) where
  smooth i := by
    have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun t : ℝ =>
        (⟨(t, 0), ((0 : ℝ), κ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun p : ℝ × ℝ =>
          (⟨p, ((0 : ℝ), κ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
        contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
      exact h2.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (ContDiff.contMDiff (by fun_prop))
    refine (((hc.1 i).contMDiff_tangentMap (by simp)).comp h1).congr fun t => ?_
    exact (tangentMap_across ((hc.1 i).mdifferentiableAt (by simp)) κ).symm
  periodic i t := congrArg (crossFrame κ) (funext fun s => hc.2.1 i t s)
  injective i j s t h := hc.2.2.2.1 i j s t h
  independent i t := by
    have h := Skein.OtherBridge.linearIndependent_core hc i t
    rw [Skein.OtherBridge.coreVel_eq_curveVelocity i (hc.1 i) t] at h
    have e : Skein.OtherBridge.coreWidth (I := thickeningModel) c i t =
        differential 𝓘(ℝ) thickeningModel (fun s => c i (t, s)) 0 1 :=
      congrArg FramedPoint.vector
        (tangentMap_across ((hc.1 i).mdifferentiableAt (by simp)) 1 (t := t))
    have h' := linearIndependent_smul_right h hκ
    rw [e, ← vector_crossFrame] at h'
    exact h'

/-- **The core of a tangle of bands** which leave the boundary transversally is a framed tangle. -/
theorem isFramedTangle_core (h : Skein.IsTangleParam (𝓡∂ 2) X c a)
    (htr : ∀ j b, (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    IsFramedTangle X (fun i t => crossFrame κ fun s => c i (t, s))
      fun j t => crossFrame κ fun s => a j (t, s) := by
  have hg := h.isTangleGerm_clampArc
  have hend : ∀ b : Bool, endTime b ∈ Icc (0 : ℝ) 1 ∧ endTime b ∈ ({0, 1} : Set ℝ) := fun b => by
    cases b <;> simp [endTime]
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (a j (t, 0)).1 ↔ t = 0 ∨ t = 1 :=
    fun j t ht => by
      have := hg.mem_boundary_iff j t ht 0
      rw [clampArc_zero, ModelWithCorners.boundary_of_boundaryless_right] at this
      exact (and_iff_left (mem_univ _)).symm.trans this
  refine ⟨isFramedLinkBand_core hg.closed hκ.ne', fun j => ?_, fun i j s hs t ht e => ?_,
    fun i j s t ht => ?_, fun i t => ?_, fun j t ht => ?_, fun j b => ?_, fun j b => ?_, htr,
    fun j t ht => ?_, fun j b => ?_, fun p q => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun t : ℝ =>
        (⟨(t, 0), ((0 : ℝ), κ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun p : ℝ × ℝ =>
          (⟨p, ((0 : ℝ), κ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
        contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
      exact h2.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (ContDiff.contMDiff (by fun_prop))
    refine (((h.1.2.1 j).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      Skein.uniqueDiffOn_bandRect.uniqueMDiffOn).comp h1.contMDiffOn
        fun t ht => ⟨ht, by norm_num⟩).congr fun t ht => ?_
    exact (tangentMapWithin_across ht ((h.1.2.1 j (t, 0) ⟨ht, by norm_num⟩).mdifferentiableWithinAt
      (by simp)) κ).symm
  · exact hg.arc_injective i j s hs t ht (by simpa using e)
  · simpa using hg.closed_ne_arc i s j t ht
  · exact Skein.Height.mem_interior_prod_real_iff.1 (hg.closed.2.2.2.2 i t)
  · refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    rcases (hbd j t ⟨ht.1.le, ht.2.le⟩).1 hb with e | e
    exacts [ht.1.ne' e, ht.2.ne e]
  · exact (hbd j _ (hend b).1).2 (by cases b <;> simp [endTime])
  · simpa using (hg.end_vertical j _ (hend b).2 0).2
  · rw [vector_crossFrame]
    exact linearIndependent_smul_right (linearIndependent_arc h j ht) hκ.ne'
  · obtain ⟨x, hx⟩ : ∃ x, ∀ s, clampArc a j (endTime b, s) = (x, (clampArc a j (endTime b, s)).2) :=
      ⟨_, fun s => Prod.ext (hg.end_vertical j _ (hend b).2 s).1 rfl⟩
    have hd := hg.end_upward j _ (hend b).2
    refine ⟨_, mul_pos hκ hd, vector_crossFrame_of_vertical (x := x)
      (h := fun s => (clampArc a j (endTime b, s)).2) ?_ (differentiableAt_of_deriv_ne_zero
        hd.ne').hasDerivAt κ⟩
    filter_upwards [Icc_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    rw [← hx s]
    exact (clampArc_of_abs_le a j _ (abs_le.2 hs)).symm
  · intro h1 h2
    have h3 := hg.end_height p.1 q.1 _ (hend p.2).2 _ (hend q.2).2
    simp only [clampArc_zero] at h3
    obtain ⟨e1, e2⟩ := h3 h1 h2
    refine Prod.ext e1 ?_
    cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq, endTime] at e2 ⊢

/-- A framed tangle with ends over the whole boundary and heights in the unit interval is a tangle
over `F`. -/
theorem IsFramedTangle.isTangleBand {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsFramedTangle ((𝓡∂ 2).boundary F) loop arc)
    (hl : ∀ i t, (loop i t).height ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).height ∈ Ioo (0 : ℝ) 1) : IsTangleBand loop arc where
  loops := h.loops
  smooth := h.smooth
  injective := h.injective
  disjoint := h.disjoint
  loop_height := hl
  arc_height := ha
  loop_interior := h.loop_interior
  arc_interior := h.arc_interior
  end_boundary := h.end_boundary
  transverse := h.transverse
  independent := h.independent
  vertical := h.vertical
  heights_ne p q hpq hs e := hpq (h.end_height p q (connectedComponentIn_eq hs) e)

section CoreTangle

variable {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
  (htr : ∀ j b, (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0)
  (hh : ∀ x, ∀ t ∈ coreDom x, (core c a x t).2 ∈ Ioo (0 : ℝ) 1) {κ : ℝ} (hκ : 0 < κ)
  (σ : Fin m → Bool → ℤˣ)

/-- The *core* of a parametrised tangle of annuli and rectangles with heights in the unit interval,
whose rectangles leave the boundary transversally: the middle lines of the bands, framed by `κ`
times the velocities across them, with the signs `σ` at the ends. -/
def coreTangle : Canon.Skein.StatedTangle F where
  numLoops := n
  numArcs := m
  loop i t := crossFrame κ fun s => c i (t, s)
  arc j t := crossFrame κ fun s => a j (t, s)
  isTangleBand := (isFramedTangle_core h htr hκ).isTangleBand
    (fun i t => hh (.inl i) t (mem_univ _))
    fun j t ht => hh (.inr j) t ht
  state p := σ p.1 p.2

/-- The framed points of the core. -/
theorem support_coreTangle : (coreTangle h htr hh hκ σ).support =
    {z | ∃ x, ∃ t ∈ coreDom x, crossFrame κ (fun s => Sum.elim c a x (t, s)) = z} := by
  ext z
  simp only [Tangle.support, mem_union, mem_iUnion, mem_ofPred_eq, Sum.exists, coreDom_inl,
    coreDom_inr, Sum.elim_inl, Sum.elim_inr, mem_univ, true_and]
  rfl

/-- The signed ends of the core. -/
theorem statedEnds_coreTangle : (coreTangle h htr hh hκ σ).statedEnds =
    range fun p : Fin m × Bool => (a p.1 (endTime p.2, 0), σ p.1 p.2) := rfl

/-- **The bands thicken their core.** -/
theorem isThickening_coreTangle :
    IsThickening (coreTangle h htr hh hκ σ) (Skein.StatedTangle.ofParam h σ) :=
  ⟨c, a, h, rfl, fun i t => ⟨κ, hκ, tangentMap_across ((h.1.1.1 i).mdifferentiableAt (by simp)) κ⟩,
    fun j t ht => ⟨κ, hκ, tangentMapWithin_across ht
      ((h.1.2.1 j (t, 0) ⟨ht, by norm_num⟩).mdifferentiableWithinAt (by simp)) κ⟩⟩

end CoreTangle

end Published3.Links.Tangles
