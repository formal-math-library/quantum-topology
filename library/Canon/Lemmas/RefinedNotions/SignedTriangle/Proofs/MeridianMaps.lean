/-
Maps of the surface of the surgery triangle to the circle that wind around the meridian.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.PairReadings
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.InfiniteCores
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DualCircles

/-!
# Maps that wind around the meridian

Let the last pair of the surgery triangle lie in a closed three-manifold such that the meridian of
the frame is homotopic to a knot of infinite order.  Then some map of the manifold to the circle
winds around the knot.  On the surface it winds around the meridian, but not around the circles that
bound discs.

## Main results

* `RefinedNotions.SignedNaturality.exists_meridian_map_of_hasInfiniteCore`: the map.
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.TwoHandle FloerAnalysis.Surgery
open Bruschlinsky Manifold3 FurtherProofs.FloerNaturality
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A class that vanishes along some circles vanishes on the span of their windings. -/
theorem apply_eq_zero_of_mem_windingSpan {S : Type} [TopologicalSpace S] {d : ℕ}
    {c : Fin d → Circle → S} (hc : ∀ i, IsEmbedding (c i)) {a : H1 S}
    (h : ∀ i, degree ⟨c i, (hc i).continuous⟩ a = 0) {l : H1 S →ₗ[ℤ] ℤ}
    (hl : l ∈ windingSpan (range (range ∘ c))) : l a = 0 := by
  obtain ⟨p, rfl⟩ := (mem_windingSpan_iff hc).1 hl
  simp [FloerTheory.AbsoluteGrading.circleSum, h]

/-- A map to the circle has a logarithm along a loop that bounds a disc. -/
theorem isNull_comp_of_disc {M : Type*} [TopologicalSpace M] (f : C(M, Circle)) {γ : C(Circle, M)}
    {D : Metric.closedBall (0 : ℂ) 1 → M} (hD : Continuous D)
    (h : ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = γ u) :
    IsNull (f.comp γ) := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have h0 := (isNull_of_contractibleSpace (f.comp ⟨D, hD⟩)).comp
    (⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, by fun_prop⟩ :
      C(Circle, Metric.closedBall (0 : ℂ) 1))
  convert h0 using 1
  exact ContinuousMap.ext fun u => congrArg f (h _ u rfl).symm

/-- The ends of a periodic family of loops are homotopic. -/
theorem homotopic_of_periodic {M : Type*} [TopologicalSpace M] {h : I × ℝ → M} (hh : Continuous h)
    (hp : ∀ r s, h (r, s + 1) = h (r, s)) {c γ : C(Circle, M)}
    (h0 : ∀ s, h (0, s) = c (Circle.exp (2 * π * s)))
    (h1 : ∀ s, h (1, s) = γ (Circle.exp (2 * π * s))) : c.Homotopic γ := by
  have hper (r : I) : Periodic (fun φ => h (r, φ / (2 * π))) (2 * π) := fun φ => by
    simp only [add_div, div_self Real.two_pi_pos.ne', hp]
  let H : C(I × Circle, M) :=
    { toFun := fun p => Manifold.circleDescent (fun φ => h (p.1, φ / (2 * π))) p.2
      continuous_toFun := continuous_iff_continuousAt.2 fun p => by
        simp only [fun r : I => Manifold.circleDescent_eq_comp_circleSection (hper r) p.2]
        have := (Manifold.contMDiffAt_circleSection (n := 0) p.2).continuousAt
        exact hh.continuousAt.comp (f := fun q : I × Circle =>
          (q.1, Manifold.circleSection p.2 q.2 / (2 * π)))
            (continuousAt_fst.prodMk ((this.comp continuousAt_snd).div_const _)) }
  refine ⟨⟨H, fun u => (h0 _).trans ?_, fun u => (h1 _).trans ?_⟩⟩ <;>
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ}
  {hε : 0 < ε} {hε' : ε ≤ 1} {hs : F.IsSmall Q K circ lo hi ch q hε hε'}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  {Δ : MultiAnalyticData (F.quadruple hs hS hc)} {m : Fin (F.quadruple hs hS hc).k}

/-- **A map that winds around the meridian**, but around no lower circle and no tunnel, from a
knot of infinite order to which the meridian is homotopic. -/
theorem exists_meridian_map_of_hasInfiniteCore {Y : BasedThreeManifold}
    {C : Knot.Link (𝓡 3) Y.carrier 1} (hC : HasInfiniteCore C)
    (E : PairEmbedding (reversed Y) Δ m (show (0 : Fin 4) < 3 by decide))
    (hE : ∃ (a : ℝ) (h : ℝ × ℝ → Y.carrier), Continuous h ∧ (∀ r s, h (r, s + 1) = h (r, s)) ∧
      ∀ s, h (0, s) = C 0 (a - 2 * π * s) ∧ h (1, s) = E.inclusion (F.torus (0, s))) :
    ∃ V : C(S, Circle), (∀ l ∈ windingSpan (range (range ∘ F.lower)), l (cls V) = 0) ∧
      (∀ l ∈ windingSpan (range fun i => range (graphCircle (F.band i) 0)), l (cls V) = 0) ∧
      ∃ l ∈ windingSpan {range (graphCircle F.meridianChart 0)}, l (cls V) ≠ 0 := by
  obtain ⟨a, h, hh, hp, hh'⟩ := hE
  let c : C(Circle, Y.carrier) := ⟨Manifold.circleDescent (C 0),
    (Manifold.contMDiff_circleDescent (C.contMDiff' 0) (C.periodic' 0)).continuous⟩
  have hcC (t) : c (Circle.exp t) = C 0 t := Manifold.circleDescent_exp (C.periodic' 0) t
  have hinf := hC c hcC
  rw [isOfFinAddOrder_iff_isNull, not_forall] at hinf
  obtain ⟨f, hf⟩ := hinf
  let ι : C(S, Y.carrier) := ⟨E.inclusion, E.isDiagram.complexStructure.isEmbedding.continuous⟩
  have hm := F.isSmoothEmbedding_meridianChart.isEmbedding
  let γ : C(Circle, S) := ⟨graphCircle F.meridianChart 0, hm.continuous⟩
  refine ⟨f.comp ι, fun l hl => ?_, fun l hl => ?_, degree γ, degree_mem_windingSpan hm rfl,
    fun h0 => hf ?_⟩
  · refine apply_eq_zero_of_mem_windingSpan (fun i => (F.lower_isSmoothEmbedding i).isEmbedding)
      (fun i => ?_) hl
    obtain ⟨D, hD, -, -, hD'⟩ := E.isDiagram.isPointed.lower_bounds i
    exact isNull_iff_degree_eq_zero.1 (isNull_comp_of_disc f (γ := ι.comp ⟨F.lower i,
      (F.lower_isSmoothEmbedding i).isEmbedding.continuous⟩) hD.continuous hD')
  · have hb (i : Fin t) : IsEmbedding (graphCircle (F.band i) 0) := by
      simpa [TriangleFrame.meridianSystem] using
        (F.isSmoothEmbedding_meridianSystem i.castSucc).isEmbedding
    refine apply_eq_zero_of_mem_windingSpan hb (fun i => isNull_iff_degree_eq_zero.1 ?_) hl
    obtain ⟨D, hD, -, -, hD'⟩ := E.isDiagram.isPointed.upper_bounds i.castSucc
    have h1 := isNull_comp_of_disc f (γ := ι.comp ⟨F.longitudeSystem ε i.castSucc,
      (F.isSmoothEmbedding_longitudeSystem hε hs.lt_half _).isEmbedding.continuous⟩)
        hD.continuous hD'
    refine (isNull_iff_of_homotopic (u := f.comp (ι.comp ⟨graphCircle (F.band i) 0,
      (hb i).continuous⟩)) ((ContinuousMap.Homotopic.refl f).comp
        ((ContinuousMap.Homotopic.refl ι).comp ?_))).2 h1
    refine homotopic_of_periodic (h := fun p => F.band i (2 * π * p.2,
      p.1 * (2 * ε * Real.sin (2 * π * p.2 - π / 3)))) ?_ (fun r s => ?_) (fun s => ?_) fun s => ?_
    · exact (F.isBand i).contMDiff.continuous.comp (by fun_prop)
    · rw [mul_add, mul_one, add_sub_right_comm, Real.sin_add_two_pi, (F.isBand i).periodic]
    · refine Eq.trans ?_ (Manifold.circleDescent_exp ((F.isBand i).periodic_graph fun _ => rfl)
        _).symm
      simp
    · simp only [TriangleFrame.longitudeSystem, Fin.snoc_castSucc, ContinuousMap.coe_mk]
      refine Eq.trans ?_ (Manifold.circleDescent_exp ((F.isBand i).periodic_graph fun s => ?_)
        _).symm
      · simp
      · rw [add_sub_right_comm, Real.sin_add_two_pi]
  · let ρ : C(Circle, Circle) := ⟨fun u => Circle.exp a * u⁻¹, by fun_prop⟩
    have e1 : (c.comp ρ).Homotopic (ι.comp γ) := by
      refine homotopic_of_periodic (h := fun p => h (p.1, p.2)) (by fun_prop) (fun r => hp r)
        (fun s => (hh' s).1.trans ?_) fun s => (hh' s).2.trans ?_
      · rw [← hcC, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg]
        rfl
      · have hper : Periodic (fun φ => F.meridianChart (φ, (0 : ℝ → ℝ) φ)) (2 * π) := fun φ => by
          simp only [TriangleFrame.meridianChart, Pi.zero_apply, add_div,
            div_self Real.two_pi_pos.ne']
          simpa using F.torus_periodic ((0 : ℝ), φ / (2 * π)) 0 1
        refine congrArg E.inclusion (Eq.trans ?_ (Manifold.circleDescent_exp hper _).symm)
        rw [TriangleFrame.meridianChart, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
        rfl
    rw [degree_cls, ← isNull_iff_degree_eq_zero] at h0
    have e2 := ((isNull_iff_of_homotopic ((ContinuousMap.Homotopic.refl f).comp e1)).2 h0).comp ρ
    convert e2 using 1
    exact ContinuousMap.ext fun u => congrArg (f ∘ c) (by simp [ρ])

end RefinedNotions.SignedNaturality
