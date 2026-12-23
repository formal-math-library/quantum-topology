/-
Near members of a family of ribbon diagrams over a surface are shown by isotopic diagrams.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.NormalFamily
import Canon.Published5.RibbonIsotopy

/-!
# Near members of a family of ribbon diagrams

Let the coupons of a member of a smooth family of ribbon diagrams given by band vectors climb from
bottom base to top base. Then this member and the near ones are shown by isotopic diagrams given by
normals, with the same squares.

## Main results

* `Links5.SurfaceSkein.exists_ribbonIsotopyStep`: the isotopy.
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram)
open Canon.SkeinDiagram (IsDiagramFamily)
open Published5 (IsRibbonIsotopy RibbonIsotopyStep)
open RibbonGraphB (IsOrientedAtlas SurfaceDiagram unitSquare)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M} [T2Space M] [IsOrientedAtlas M] {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → M × ℝ}

omit [T2Space M] [IsOrientedAtlas M] in
/-- Coupons that climb at a time climb at all near times. -/
theorem eventually_isClimbing (hf : IsDiagramFamily T loop edge coupon) {s₀ : ℝ}
    (h : IsClimbing (hf.member s₀)) : ∀ᶠ s in 𝓝 s₀, IsClimbing (hf.member s) := by
  show ∀ᶠ s in 𝓝 s₀, ∀ c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (coupon c (s, p)).2) q (0, 1)
  have hK : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  refine eventually_all.2 fun c => hK.eventually_forall_of_forall_eventually fun q hq => ?_
  have hc : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ × ℝ => (coupon c (z.1.1, z.2)).2 :=
    (hf.smooth_coupon c).snd.contDiff.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd : ContDiff ℝ 0 fun z : ℝ × ℝ × ℝ =>
      fderiv ℝ (fun p => (coupon c (z.1, p)).2) z.2 ((0 : ℝ), (1 : ℝ)) :=
    (ContDiff.fderiv (f := fun z p => (coupon c (z.1, p)).2) hc contDiff_snd (by simp)).clm_apply
      contDiff_const
  exact hd.continuous.continuousAt.eventually (lt_mem_nhds (h c q hq))

/-- **Near a time at which its coupons climb, the members of a family of ribbon diagrams given by
band vectors are shown by isotopic diagrams given by normals**, with the same squares. -/
theorem exists_ribbonIsotopyStep (hf : IsDiagramFamily T loop edge coupon) {s₀ : ℝ}
    (h : IsClimbing (hf.member s₀)) : ∀ᶠ s in 𝓝 s₀,
      ∃ S S' : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y), RibbonIsotopyStep S S' ∧
        (IsFigureOf (hf.member s₀).picture S.figure ∧ IsFigureOf (hf.member s).picture S'.figure) ∧
        (∃ σ : Fin S.graph.coupons ≃ Fin T.graph.numCoupons, ∀ c q,
          S.plaque c q = coupon (σ c) (s₀, q)) ∧
        ∃ σ : Fin S'.graph.coupons ≃ Fin T.graph.numCoupons, ∀ c q,
          S'.plaque c q = coupon (σ c) (s, q) := by
  obtain ⟨γ, ν, hγν⟩ := exists_isNormalFraming hf s₀
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hγν.and (eventually_isClimbing hf h))
  filter_upwards [Metric.ball_mem_nhds s₀ hr] with s hs
  have hclock : ∀ t ∈ Icc (0 : ℝ) 1, dist (s₀ + t * (s - s₀)) s₀ < r := fun t ht => by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hs
  obtain ⟨D, hD, hfig, hpl⟩ : ∃ D : unitInterval → SurfaceDiagram (⊤ : Opens M) (boundaryOf X)
      (boundaryOf Y), IsRibbonIsotopy D ∧
      (∀ t : unitInterval, IsFigureOf (hf.member (s₀ + t * (s - s₀))).picture (D t).figure) ∧
      ∀ t : unitInterval, ∃ σ : Fin (D t).graph.coupons ≃ Fin T.graph.numCoupons, ∀ c q,
        (D t).plaque c q = coupon (σ c) (s₀ + t * (s - s₀), q) := by
    refine ⟨fun t => (hball (hclock t t.2)).1.2.diagram (hball (hclock t t.2)).2,
      ⟨_, openColouring (steadyMember hf s₀ s₀).graph, fun ρ p =>
        γ ((steadyMember hf s₀ s₀).graph.ribbonEquiv.symm ρ) (s₀ + p.1 * (s - s₀), p.2), fun ρ p =>
        ν ((steadyMember hf s₀ s₀).graph.ribbonEquiv.symm ρ) (s₀ + p.1 * (s - s₀), p.2), fun c p =>
        coupon c (s₀ + p.1 * (s - s₀), p.2), fun ρ => ?_, fun c => ?_, fun t => rfl⟩, fun t => ?_,
      fun t => ⟨Equiv.refl _, fun _ _ => rfl⟩⟩
    · set e := (steadyMember hf s₀ s₀).graph.ribbonEquiv.symm ρ
      have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (s₀ + p.1 * (s - s₀), p.2) := by fun_prop
      have key := fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ univ) =>
        (hball (hclock p.1 hp.1)).1.1 e p.2
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · exact (((contMDiffWithinAt_univ.1 (key p hp).1.base).prodMk (key p hp).2.contMDiffAt).comp p
          hg.contMDiff.contMDiffAt).contMDiffWithinAt
      · exact ((contMDiffWithinAt_univ.1 (key p hp).1.horizontal).comp p
          hg.contMDiff.contMDiffAt).contMDiffWithinAt
      · exact ((contDiffWithinAt_univ.1 (key p hp).1.vertical).comp p
          hg.contDiffAt).contDiffWithinAt
    · have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (s₀ + p.1 * (s - s₀), p.2) := by fun_prop
      exact ((hf.smooth_coupon c).comp hg.contMDiff).contMDiffOn
    · exact (hball (hclock t t.2)).1.2.isFigureOf (hball (hclock t t.2)).2
  refine ⟨D 0, D 1, ⟨D, hD, rfl, rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using hfig 0
  · simpa using hfig 1
  · simpa using hpl 0
  · simpa using hpl 1

end Links5.SurfaceSkein

end
