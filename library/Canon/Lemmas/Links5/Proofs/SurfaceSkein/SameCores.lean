/-
Ribbon diagrams over a surface with a common figure have the same cores and coupons.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Figure
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Reframe
import Canon.Lemmas.FurtherNotions.CouponTurn.SurfaceTurn
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Reparameter
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.PictureParameter
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Collar

/-!
# Ribbon diagrams over a surface with a common figure

When one figure belongs to the pictures of two ribbon diagrams given by band vectors, the diagrams
have the same coupons up to their parameters, their ribbons have the same cores, and the vectors in
their bands are on the same side of a common normal.

## Main results

* `Links5.SurfaceSkein.exists_common_normal`: the ribbons at a point.
* `Links5.SurfaceSkein.exists_isSameCoupon`: the coupons.
* `Links5.SurfaceSkein.coresLie_of_isFigureOf`, `Links5.SurfaceSkein.loop_ne_edge_start`: the cores.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram EmbeddedRibbonGraph)
open FurtherNotions.CouponTurn
open RibbonGraphB (SurfaceFigure IsSameCoupon det3 unitSquare)
open RibbonSkein.OtherBridge (labelArrow portPoint_mem unitSquare_eq)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {T T' : SkeinDiagram X Y} {F : SurfaceFigure M V}

/-- The differentials of two coupons that differ by a change of parameters. -/
theorem differential_coupon_eq {c : Fin T.graph.numCoupons} {c' : Fin T'.graph.numCoupons}
    {ρ : ℝ × ℝ → ℝ × ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (h : ∀ q ∈ unitSquare, T'.graph.coupon c' q = T.graph.coupon c (ρ q)) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    (Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (T'.graph.coupon c') q v :
      (ℝ × ℝ) × ℝ) = Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (T.graph.coupon c)
        (ρ q) (fderiv ℝ ρ q v) := by
  have hu := EmbeddedRibbonGraph.uniqueMDiffOn_unitSquare q (unitSquare_eq ▸ hq)
  refine Eq.trans ?_ (T.graph.differential_coupon_comp c (hρ.differentiable (by simp)) q v)
  exact DFunLike.congr_fun ((mfderivWithin_eq_mfderiv hu
    ((T'.graph.smooth_coupon c').mdifferentiable (by simp) q)).symm.trans
    ((mfderivWithin_congr (f₁ := T'.graph.coupon c') (f := T.graph.coupon c ∘ ρ)
      (fun q hq => h q (unitSquare_eq ▸ hq)) (h q hq)).trans
      (mfderivWithin_eq_mfderiv hu (((T.graph.smooth_coupon c).comp
        (contMDiff_iff_contDiff.2 hρ)).mdifferentiable (by simp) q)))) v

variable (h : IsFigureOf T.picture F) (h' : IsFigureOf T'.picture F)
include h h'

/-- **At a point of a ribbon of the first diagram runs a ribbon of the second one**, with the same
colour and direction and with a common normal. -/
theorem exists_common_normal (e : T.graph.Strand) {t : ℝ} (ht : t ∈ T.graph.domain e) :
    ∃ (e' : T'.graph.Strand) (t' : ℝ), t' ∈ T'.graph.domain e' ∧
      T'.graph.curve e' t' = T.graph.curve e t ∧
      T'.graph.strandColour e' = T.graph.strandColour e ∧
      (∃ r : ℝ, 0 < r ∧
        (T.graph.velocity e t : (ℝ × ℝ) × ℝ) = r • T'.graph.velocity e' t') ∧
      ∃ n, 0 < det3 (triple (T.graph.velocity e t)) (triple (bandVector T e t)) n ∧
        0 < det3 (triple (T.graph.velocity e t)) (triple (bandVector T' e' t')) n := by
  obtain ⟨z, hz, h₁, h₂, h₃, h₄⟩ := h.exists_normal
    (T.graph.band e t, ⟨T.graph.curve e t, (1 : ℝ) • T.graph.velocity e t⟩, T.graph.strandColour e)
    ⟨e, t, ht, 1, one_pos, rfl⟩
  obtain ⟨_, ⟨e', t', ht', r, hr, rfl⟩, h₁', h₂', h₃', h₄'⟩ := h'.exists_ribbon z hz
  have hv : triple (T.graph.velocity e t) = z.2.1 :=
    (congrArg triple (one_smul ℝ (T.graph.velocity e t : (ℝ × ℝ) × ℝ))).symm.trans h₂
  exact ⟨e', t', ht', h₁'.trans h₁.symm, h₃'.trans h₃.symm,
    ⟨r, hr, triple.injective (hv.trans h₂'.symm)⟩, z.2.2.1, hv ▸ h₄, hv ▸ h₄'⟩

/-- **The ribbons of the two diagrams have the same cores.** -/
theorem coresLie_of_isFigureOf : EmbeddedRibbonGraph.CoresLie T.graph T'.graph := fun e _ ht =>
  let ⟨e', t', ht', hc, hX, hr, _⟩ := exists_common_normal h h' e ht
  ⟨e', t', ht', hc, hX, hr⟩

/-- **Every coupon of the first diagram is one of the second diagram** with the same colour, up to
its parameters. -/
theorem exists_isSameCoupon (c : Fin T.graph.numCoupons) : ∃ c' : Fin T'.graph.numCoupons,
    labelArrow (T.graph.label c) = labelArrow (T'.graph.label c') ∧
      IsSameCoupon (unitSquare.domRestrict (T.graph.coupon c))
        (unitSquare.domRestrict (T'.graph.coupon c')) := by
  obtain ⟨_, ⟨_, ⟨c', rfl⟩, rfl⟩, h₁, h₂⟩ := (forgetParameters_eq_iff_isSameCoupon.1
    (h.coupons_eq.trans h'.coupons_eq.symm)).2.1 _ ⟨_, ⟨c, rfl⟩, rfl⟩
  exact ⟨c', h₁, h₂⟩

/-- The initial ends of the arcs of one diagram are off the closed strands of the other. -/
theorem loop_ne_edge_start (i : Fin T.graph.numEdges) (k : Fin T'.graph.numLoops) (s : ℝ) :
    (T'.graph.loop k s).proj ≠ (T.graph.edge i 0).proj := by
  intro e
  obtain ⟨η, hη⟩ := T'.collar
  obtain ⟨h₁, h₂⟩ := SkeinDiagram.IsCollarWidth.loop_mem hη k s
  rw [e] at h₁ h₂
  rcases hx : T.graph.endpoint (i, 0) with ⟨c, q⟩ | b
  · obtain ⟨-, -, hat, -⟩ := T.graph.attached i 0 c q hx
    obtain ⟨c', -, ρ, hρ, -⟩ := exists_isSameCoupon h h' c
    obtain ⟨x, hx'⟩ := ρ.surjective ⟨_, (portPoint_mem q).1⟩
    refine T'.graph.loop_notMem_coupon k s c' ⟨x, unitSquare_eq ▸ x.2, (hρ x).trans ?_⟩
    rw [hx', e]
    simpa using hat.symm
  · rcases T.free_end i 0 b hx with h0 | h0 <;> simp only [Fin.val_zero, Nat.cast_zero] at h0 <;>
      linarith [hη.1]

end Links5.SurfaceSkein

end
