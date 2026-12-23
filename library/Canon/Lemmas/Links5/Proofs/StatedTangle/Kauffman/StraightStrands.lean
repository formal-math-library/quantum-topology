/-
Stated tangles made affine along the strands of a crossing.
-/
import Canon.Bridge.Proofs.Skein.Marked.StraightCurves

/-!
# Straight strands of stated tangles

A stated tangle of framed curves whose points in an open cube of a chart of the thickened surface
are the cores of the two strands of the standard crossing has the framed points and the signed ends
of one whose parameters are affine along these cores.

## Main result

* `Links5.exists_straight_strands`: the other parameters.
-/

open Set Function Skein
open Canon.Skein (IsTangleBand arcVelocity endTime thickeningModel)
open Skein.KRel (coreDom coreDom_inr)
open Skein.MarkedBridge (IsMarkedCurves IsWindows curvePoint crossStrip exists_straight_curves)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The curves of a tangle are framed curves with ends over the boundary. -/
theorem isMarkedCurves_of_isTangleBand {n m : ℕ} {loop : Fin n → ℝ → Canon.Skein.FramedPoint F}
    {arc : Fin m → ℝ → Canon.Skein.FramedPoint F} (h : IsTangleBand loop arc) :
    IsMarkedCurves ((𝓡∂ 2).boundary F) loop arc where
  loops := h.loops
  smooth := h.smooth
  injective := h.injective
  disjoint := h.disjoint
  loop_interior := h.loop_interior
  arc_interior := h.arc_interior
  end_boundary := h.end_boundary
  end_mem := h.end_boundary
  transverse := h.transverse
  independent := h.independent
  vertical := h.vertical

/-- **Straight strands.**  A stated tangle whose points in a cube of a chart are the cores of the
two strands of the standard crossing has the framed points and signed ends of one whose parameters
are affine along these cores. -/
theorem exists_straight_strands [T2Space F] (α : Canon.Skein.StatedTangle F)
    {χ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hemb : Topology.IsOpenEmbedding χ)
    (hsm : ContMDiff (𝓡 3) thickeningModel ∞ χ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel χ p))
    (hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (χ p).1)
    (hlines : ∀ x ∈ α.support, ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < 4) →
      x.proj = χ p → ∃ w X, p = crossStrip w (X, 0))
    (hmid : ∀ w, ∃ x ∈ α.support, x.proj = χ (crossStrip w (0, 0))) :
    ∃ β : Canon.Skein.StatedTangle F, β.support = α.support ∧ β.statedEnds = α.statedEnds ∧
      ∃ ι τ v, IsWindows χ (curvePoint β.loop β.arc) ι τ v := by
  have hα := α.isTangleBand
  obtain ⟨loop, arc, hT, -, hl, ha, hw⟩ := exists_straight_curves
    ⟨α.numLoops, α.numArcs, α.loop, α.arc, isMarkedCurves_of_isTangleBand hα⟩ hemb hsm hbij hint
    (fun k t ht => by
      cases k with
      | inl i => exact hlines _ (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))
      | inr j => exact hlines _ (Or.inr (mem_iUnion.2 ⟨j, t, coreDom_inr j ▸ ht, rfl⟩)))
    (fun w => by
      obtain ⟨x, hx | hx, e⟩ := hmid w
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
        exact ⟨Sum.inl i, t, trivial, e⟩
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact ⟨Sum.inr j, t, (coreDom_inr (n := α.numLoops) j).symm ▸ ht, e⟩)
  change ∀ i, range (loop i) = range (α.loop i) at hl
  change ∀ j, arc j '' Icc 0 1 = α.arc j '' Icc 0 1 at ha
  -- the ends are the old ones
  have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := by rintro (_ | _) <;> simp [endTime]
  have hex (j : Fin α.numArcs) (b : Bool) : ∃ b', arc j (endTime b) = α.arc j (endTime b') := by
    obtain ⟨t, ht, e⟩ := (ha j).subset ⟨_, hend b, rfl⟩
    have hb := hT.end_boundary j b
    rw [← e] at hb
    have h01 : t = 0 ∨ t = 1 := by
      by_contra! h
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hα.arc_interior j t ⟨ht.1.lt_of_ne' h.1, ht.2.lt_of_ne h.2⟩) hb
    obtain rfl | rfl := h01
    exacts [⟨false, e.symm⟩, ⟨true, e.symm⟩]
  choose f hf using hex
  have hinj (j : Fin α.numArcs) : Injective (f j) := fun b b' e => by
    have := (hT.injective j j _ (hend b) _ (hend b')
      (congrArg _ ((hf j b).trans ((congrArg _ (congrArg _ e)).trans (hf j b').symm)))).2
    cases b <;> cases b' <;> simp [endTime] at this ⊢
  let E : Fin α.numArcs × Bool → Fin α.numArcs × Bool := fun p => (p.1, f p.1 p.2)
  have hE : Injective E := fun p q e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨i, b⟩ := p
    obtain ⟨j, b'⟩ := q
    obtain rfl : i = j := e₁
    exact Prod.ext rfl (hinj i e₂)
  have hband : IsTangleBand loop arc :=
    { loops := hT.loops
      smooth := hT.smooth
      injective := hT.injective
      disjoint := hT.disjoint
      loop_height i t := by
        obtain ⟨s, e⟩ := (hl i).subset ⟨t, rfl⟩
        exact e ▸ hα.loop_height i s
      arc_height j t ht := by
        obtain ⟨s, hs, e⟩ := (ha j).subset ⟨t, ht, rfl⟩
        exact e ▸ hα.arc_height j s hs
      loop_interior := hT.loop_interior
      arc_interior := hT.arc_interior
      end_boundary := hT.end_boundary
      transverse := hT.transverse
      independent := hT.independent
      vertical := hT.vertical
      heights_ne p q hpq h := by
        rw [hf, hf] at h ⊢
        exact hα.heights_ne (E p) (E q) (hE.ne hpq) h }
  refine ⟨⟨⟨_, _, loop, arc, hband⟩, fun p => α.state (E p)⟩, ?_, ?_, hw⟩
  · exact congrArg₂ (· ∪ ·) (iUnion_congr hl) (iUnion_congr ha)
  · refine Eq.trans (congrArg range (funext fun p => ?_))
      ((Finite.injective_iff_surjective.1 hE).range_comp fun p => ((α.endPoint p).proj, α.state p))
    exact congrArg (fun x : Canon.Skein.FramedPoint F => (x.proj, α.state (E p))) (hf p.1 p.2)

end Links5
