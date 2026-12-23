/-
Stated tangles given by framed curves and by bands.
-/
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.Skein.Wall.FramingHomotopy
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Other.Proofs.Skein.Stated.Tangle

/-!
# Stated tangles given by framed curves and by bands

A stated tangle of a surface `F` with boundary is presented in two ways: in `Canon.Skein` by loops
and arcs of `F × (0, 1)` which carry a framing, in `Skein` by bands of `F × ℝ`.  A tangle of bands
thickens a tangle of framed curves when its bands have these curves as cores and leave them on the
side to which the framing points.

## Main definitions

* `Links5.bandWidth b t`: the velocity at the core of the transversal of a band.
* `Links5.IsBeside u v w`: the vector `v` can be moved straight to `w` without becoming tangent
  to `u`.
* `Links5.IsAlong loop arc c a`: the bands `c`, `a` run along the framed loops and arcs.
* `Links5.Thickens α T`: the tangle of bands `T` thickens the tangle of framed curves `α`.
* `Links5.IsInner c a`: the cores have heights in `(0, 1)` and meet the boundary transversally.
* `Links5.coreTangle h h'`: the tangle of the cores of such bands, framed by their widths.
-/

noncomputable section

open Set Function Filter Skein
open Canon (curveVelocity)
open Canon.Skein (FramedPoint IsTangleBand SameBoundaryEdge arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The width of a band at the parameter `t` of its core: the velocity at the core of the
transversal `s ↦ b (t, s)`. -/
def bandWidth (b : ℝ × ℝ → F × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  curveVelocity thickeningModel (fun s => b (t, s)) 0

/-- The vector `v` can be moved straight to the vector `w` without becoming a multiple of `u`. -/
def IsBeside (u v w : EuclideanSpace ℝ (Fin 2) × ℝ) : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![u, (1 - θ) • v + θ • w]

/-- The width of a band as a value of its differential. -/
theorem bandWidth_eq {b : ℝ × ℝ → F × ℝ} {R : Set (ℝ × ℝ)} {t : ℝ}
    (hR : ∀ᶠ s in 𝓝 (0 : ℝ), (t, s) ∈ R)
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel b R (t, 0)) :
    bandWidth b t =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel b R (t, 0) ((0 : ℝ), (1 : ℝ)) := by
  have hι : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (t, s)) {s | (t, s) ∈ R} 0
      (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    (hasFDerivAt_prodMk_right t (0 : ℝ)).hasMFDerivAt.hasMFDerivWithinAt
  have h := (HasMFDerivWithinAt.comp (0 : ℝ) hb.hasMFDerivWithinAt hι subset_rfl).hasMFDerivAt hR
  exact DFunLike.congr_fun h.mfderiv (1 : ℝ)

/-- The velocity of the core of a band with ends as a value of its differential. -/
theorem arcVelocity_core {b : ℝ × ℝ → F × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel b (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) :
    arcVelocity (fun u => b (u, 0)) t = mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel b
      (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) ((1 : ℝ), (0 : ℝ)) :=
  (KRel.modelDerivWithin_core (n := 0) (m := 1) (I := 𝓡∂ 2) (.inr 0) ht hb).symm

/-- The width of a band whose transversal is a vertical line is vertical. -/
theorem bandWidth_of_vertical {b : ℝ × ℝ → F × ℝ} {t : ℝ}
    (hb : ∀ s, (b (t, s)).1 = (b (t, 0)).1) (hd : DifferentiableAt ℝ (fun s => (b (t, s)).2) 0) :
    bandWidth b t = (0, deriv (fun s => (b (t, s)).2) 0) := by
  have h := (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) (b (t, 0)).1 (0 : ℝ)).prodMk
    hd.hasDerivAt.hasFDerivAt.hasMFDerivAt
  rw [show (fun s => ((b (t, 0)).1, (b (t, s)).2)) = fun s => b (t, s) from
    funext fun s => Prod.ext (hb s).symm rfl] at h
  refine (DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans ?_
  exact Prod.ext rfl (one_smul ℝ _)

/-- The boundary of the thickened surface lies over that of the surface. -/
theorem mem_boundary_thickening {x : F × ℝ} :
    x ∈ thickeningModel.boundary (F × ℝ) ↔ x.1 ∈ (𝓡∂ 2).boundary F := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨And.left, fun h => ⟨h, mem_univ _⟩⟩

/-- The cores of the bands `c`, `a` are *inner* when their heights are in `(0, 1)` and the bands
with ends meet the boundary transversally. -/
structure IsInner {n m : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) : Prop where
  /-- The heights of the closed cores. -/
  loop_height : ∀ i t, (c i (t, 0)).2 ∈ Ioo (0 : ℝ) 1
  /-- The heights of the cores with ends. -/
  arc_height : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (a j (t, 0)).2 ∈ Ioo (0 : ℝ) 1
  /-- The cores meet the boundary transversally. -/
  transverse : ∀ j b, (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0

/-- The bands `c`, `a` run *along* the framed loops and arcs `loop`, `arc`: these are their cores,
and the widths of the bands can be moved straight to the framings without becoming tangent to the
curves. -/
structure IsAlong {n m : ℕ} (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F)
    (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) : Prop where
  /-- The cores of the closed bands are the loops. -/
  loop_core : ∀ i t, c i (t, 0) = (loop i t).proj
  /-- The cores of the bands with ends are the arcs. -/
  arc_core : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) = (arc j t).proj
  /-- The closed bands are on the side of the framing. -/
  loop_side : ∀ i t, IsBeside (curveVelocity thickeningModel (fun u => (loop i u).proj) t)
    (loop i t).vector (bandWidth (c i) t)
  /-- The bands with ends are on the side of the framing. -/
  arc_side : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, IsBeside (arcVelocity (fun u => (arc j u).proj) t)
    (arc j t).vector (bandWidth (a j) t)

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The tangle of bands `T` *thickens* the tangle of framed curves `α`: some bands of `T` run along
`α`, and the ends have the same states. -/
def Thickens (α : Canon.Skein.StatedTangle F) (T : StatedSurfaceTangle (𝓡∂ 2) F) : Prop :=
  ∃ (c : Fin α.numLoops → ℝ × ℝ → F × ℝ) (a : Fin α.numArcs → ℝ × ℝ → F × ℝ),
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a ∧ IsAlong α.loop α.arc c a ∧
      T.1 = (bandSystemSet c a, bandEnds a fun j b => α.state (j, b))

/-! ### The tangle of the cores -/

/-- The point of the core of a band at the parameter `t`, with the width of the band there. -/
def coreFrame (b : ℝ × ℝ → F × ℝ) (t : ℝ) : FramedPoint F :=
  ⟨b (t, 0), bandWidth b t⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An interior point of the thickened surface lies over an interior point. -/
theorem isInteriorPoint_fst {x : F × ℝ} (hx : thickeningModel.IsInteriorPoint x) :
    (𝓡∂ 2).IsInteriorPoint x.1 := by
  have h : x ∈ thickeningModel.interior (F × ℝ) := hx
  rw [ModelWithCorners.interior_prod] at h
  exact h.1

/-- The framed cores of a smooth family of bands form a smooth family of framed curves. -/
theorem contMDiffOn_coreFrame {R : Set ℝ} (hR : UniqueDiffOn ℝ R) {B : ℝ → ℝ × ℝ → F × ℝ}
    (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun q : ℝ × ℝ × ℝ => B q.1 q.2)
      (univ ×ˢ (R ×ˢ univ))) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun p : ℝ × ℝ => coreFrame (B p.1) p.2) (univ ×ˢ R) := by
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ (R ×ˢ (univ : Set ℝ))) :=
    uniqueDiffOn_univ.prod (hR.prod uniqueDiffOn_univ)
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ fun p : ℝ × ℝ =>
      (⟨(p.1, p.2, 0), ((0 : ℝ), (0 : ℝ), (1 : ℝ))⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ × ℝ × ℝ =>
      ((0 : ℝ), (0 : ℝ), (1 : ℝ))).2 contDiff_const).comp
        (f := fun p : ℝ × ℝ => ((p.1, p.2, 0) : ℝ × ℝ × ℝ)) (ContDiff.contMDiff (by fun_prop))
  refine ((hB.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hu.uniqueMDiffOn).comp
    hs.contMDiffOn fun p hp => ⟨hp.1, hp.2, mem_univ _⟩).congr fun p hp =>
      Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have hι : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s : ℝ => (p.1, p.2, s)) univ 0
      ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) :=
    (HasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_right p.1 (p.2, (0 : ℝ)))
      (hasFDerivAt_prodMk_right p.2 (0 : ℝ))).hasMFDerivAt.hasMFDerivWithinAt
  have hm : ∀ s : ℝ, ((p.1, p.2, s) : ℝ × ℝ × ℝ) ∈ univ ×ˢ (R ×ˢ (univ : Set ℝ)) :=
    fun s => ⟨hp.1, hp.2, mem_univ _⟩
  have h := (HasMFDerivWithinAt.comp (0 : ℝ) ((hB _ (hm 0)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt hι fun s _ => hm s).hasMFDerivAt univ_mem
  exact DFunLike.congr_fun h.mfderiv (1 : ℝ)

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The framed cores of the bands of a tangle germ with inner cores form a tangle. -/
theorem isTangleBand_coreFrame (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (h : IsInner c a) : IsTangleBand (fun i => coreFrame (c i)) (fun j => coreFrame (a j)) := by
  have hend : ∀ b, endTime b ∈ ({0, 1} : Set ℝ) := fun b => by cases b <;> simp [endTime]
  have hd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j)
      (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) := fun j t ht =>
    (hg.contMDiffOn j).mdifferentiableOn (by simp) _ ⟨ht, mem_univ _⟩
  have hw : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, bandWidth (a j) t = mfderivWithin 𝓘(ℝ, ℝ × ℝ)
      thickeningModel (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) ((0 : ℝ), (1 : ℝ)) := fun j t ht =>
    bandWidth_eq (Eventually.of_forall fun s => ⟨ht, mem_univ _⟩) (hd j t ht)
  refine ⟨?_, fun j => ?_, fun i j s hs t ht e => hg.arc_injective i j s hs t ht e,
    fun i j s t ht => hg.closed_ne_arc i s j t ht, h.loop_height, h.arc_height,
    fun i t => isInteriorPoint_fst (hg.closed.2.2.2.2 i t), fun j t ht => ?_, fun j b => ?_,
    h.transverse, fun j t ht => ?_, fun j b => ?_, fun p q hpq hpq' hh => ?_⟩
  · obtain ⟨hl, -⟩ := OtherBridge.exists_isGermOf_of_isBandGerm hg.closed
    refine cast (congrArg _ (funext₂ fun i t => ?_)) hl
    refine (OtherBridge.tangentMap_core_eq_iff c i t _).2 ⟨rfl, ?_⟩
    have e := bandWidth_eq (R := univ) (b := c i) (t := t) (by simp)
      ((hg.closed.1 i).mdifferentiable (by simp) _).mdifferentiableWithinAt
    rw [mfderivWithin_univ] at e
    exact e.symm
  · have hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun q : ℝ × ℝ × ℝ => a j q.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      (hg.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
    exact (contMDiffOn_coreFrame (B := fun _ => a j) (uniqueDiffOn_Icc zero_lt_one) hB).comp
      (f := fun t : ℝ => ((0 : ℝ), t)) (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨mem_univ _, ht⟩
  · refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    rcases (hg.mem_boundary_iff j t (Ioo_subset_Icc_self ht) 0).1 (mem_boundary_thickening.2 hb)
      with rfl | rfl <;> simp at ht
  · exact (hg.end_vertical j _ (hend b) 0).2
  · let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
    have hD : Injective D := hg.injective_mfderivWithin j t ht
    show LinearIndependent ℝ ![arcVelocity (fun u => a j (u, 0)) t, bandWidth (a j) t]
    rw [arcVelocity_core ht (hd j t ht), hw j t ht]
    refine LinearIndependent.pair_iff.2 fun x y (hxy : x • D (1, 0) + y • D (0, 1) = 0) => ?_
    have := hD (a₁ := (x, y)) (a₂ := 0) (by
      rw [map_zero, ← hxy, ← map_smul, ← map_smul, ← map_add]
      simp)
    simpa using this
  · refine ⟨_, hg.end_upward j _ (hend b), bandWidth_of_vertical
      (fun s => (hg.end_vertical j _ (hend b) s).1) ?_⟩
    exact differentiableAt_of_deriv_ne_zero (hg.end_upward j _ (hend b)).ne'
  · obtain ⟨h1, h2⟩ := hg.end_height p.1 q.1 _ (hend p.2) _ (hend q.2)
      (connectedComponentIn_eq hpq') hh
    refine hpq (Prod.ext h1 ?_)
    cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq, endTime] at h2 ⊢

/-- The tangle of the cores of the bands `c`, `a`, framed by their widths. -/
def coreTangle (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (h : IsInner c a) :
    Canon.Skein.Tangle F :=
  ⟨n, m, fun i => coreFrame (c i), fun j => coreFrame (a j), isTangleBand_coreFrame hg h⟩

end Links5
