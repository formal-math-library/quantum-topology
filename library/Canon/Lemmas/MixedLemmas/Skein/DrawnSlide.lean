/-
The ends of the diagram of a link slide to given places after the marked points.
-/
import Canon.Lemmas.MixedLemmas.Skein.DrawnEnds
import Canon.Lemmas.MixedLemmas.Skein.EndFlow
import Canon.Lemmas.MixedLemmas.Skein.FlowSlide
import Canon.Lemmas.MixedLemmas.Skein.SlideEnds

/-!
# Sliding the ends of the diagram of a link after the marked points

The ends of the diagram of a link of a marked surface are reached from the marked points by a flow
which moves these forward along the boundary.  Back along the flow the ends slide to places just
after the marked points, those first which take the shortest time.  The boundary components with
marked points may be lines.

## Main results

* `FurtherNotions.MarkedLinks.eventually_mem_parking`: a forward flow begins just after the marked
  points.
* `FurtherNotions.MarkedLinks.exists_isotopicB_levelPoints`: the diagram with the given ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein _root_.Skein.RelFibred MixedLemmas.Skein

noncomputable section

namespace FurtherNotions.MarkedLinks

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {r : ℕ} {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {φ : ℝ → F → F}

/-- **A forward flow begins just after the marked points.**  For a short time a marked point is at a
place just after it. -/
theorem eventually_mem_parking (hκ : IsEndCharts o B κ) (hφ : IsForwardFlow o B φ) {b : F}
    (hb : b ∈ B) : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t b ∈ parking κ := by
  obtain ⟨φ', hφ', h⟩ := hκ.exists_isForwardFlow one_pos
  obtain ⟨i, rfl⟩ := hκ.range_eq.ge hb
  have he : φ' 0 ((κ i).symm (halfPoint 0 0)) = φ 0 ((κ i).symm (halfPoint 0 0)) :=
    (hφ'.2.1 _).trans (hφ.2.1 _).symm
  obtain ⟨θ, hθ0, hθ, hθe⟩ := exists_reparam_near (hφ'.contMDiff_apply _) (hφ.contMDiff_apply _)
    (hφ'.isBoundaryPoint hb) (hφ.isBoundaryPoint hb) he (hφ'.edgeSpeed_ne_zero hb 0)
  have hpos : 0 < edgeSpeed (fun s => φ s ((κ i).symm (halfPoint 0 0))) 0 /
      edgeSpeed (fun s => φ' s ((κ i).symm (halfPoint 0 0))) 0 :=
    div_pos_iff.2 (mul_pos_iff.1 (hφ.edgeSpeed_mul_pos hφ' hb hb he.symm))
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (hθ.deriv ▸ hpos) hθ0
  have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), θ t < 1 :=
    hθ.continuousAt.eventually_lt_const (hθ0.trans_lt one_pos)
  filter_upwards [self_mem_nhdsWithin, (hsign.and (hlt.and hθe)).filter_mono nhdsWithin_le_nhds]
    with t ht ⟨h1, h2, h3⟩
  rw [sub_zero, sign_pos (mem_Ioi.1 ht), sign_eq_one_iff] at h1
  refine ⟨i, θ t, ⟨h1, h2⟩, ?_⟩
  rw [show φ t _ = φ' (θ t) _ from h3, h i (θ t) 0 0 ⟨h1.le, h2.le⟩ ⟨le_rfl, two_pos.le⟩ (by simp),
    zero_add]

/-- **The ends of the diagram of a link slide to the places after the marked points.**  Every
diagram without crossings of a link of a marked surface is isotopic to one whose ends are the
centres of the framed points after the marked points. -/
theorem exists_isotopicB_levelPoints (hκ : IsEndCharts o B κ) {L : MarkedLink (𝓡∂ 2) B}
    {D : SurfaceDiagram B} (hL : IsDrawnBy o L D) (hD : D.crossings = ∅) :
    ∃ (k : ℕ) (β : Fin k → Fin r), Monotone β ∧ ∃ D' : SurfaceDiagram B, D.IsotopicB D' ∧
      D'.crossings = ∅ ∧ D'.carrier ∩ (𝓡∂ 2).boundary F = levelPoints κ β := by
  obtain ⟨φ, hφ, -, hE⟩ := hL.exists_push_ends
  have hB : B.Finite := hκ.range_eq ▸ finite_range _
  have hfin := finite_carrier_inter_boundary D
  have hends : ∀ x ∈ D.carrier ∩ (𝓡∂ 2).boundary F, ∃ p : F × ℝ, (p.1 ∈ B ∧ 0 < p.2) ∧
      φ p.2 p.1 = x := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hE.le hx
    exact ⟨(q.1, Real.exp q.2), ⟨hq.2, Real.exp_pos _⟩, rfl⟩
  choose! p hp hpx using hends
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x ∈ D.carrier ∩ (𝓡∂ 2).boundary F,
      φ (c * (p x).2) (p x).1 ∈ parking κ := (eventually_all_finite hfin).2 fun x hx => by
    have h1 : Tendsto (fun c : ℝ => c * (p x).2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const (p x).2).tendsto' 0 0 (zero_mul _)).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun c hc => mul_pos hc (hp x hx).2⟩
    exact h1.eventually (eventually_mem_parking hκ hφ (hp x hx).1)
  obtain ⟨c, hcp, hc⟩ := (hev.and (Ioc_mem_nhdsGT one_pos)).exists
  classical
  obtain ⟨σ, hσ, h⟩ := exists_isSlide_apply_eq hφ hB hc (hfin.toFinset.image p) (by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
    exact hp x (hfin.mem_toFinset.1 hx)) finite_empty fun _ _ _ _ => notMem_empty _
  refine exists_isotopicB_levelPoints_of_isSlide hκ hD (hσ.mono subset_union_left) ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 := h (p x) (Finset.mem_image_of_mem p (hfin.mem_toFinset.2 hx))
  rw [hpx x hx] at h1
  exact h1 ▸ hcp x hx

end FurtherNotions.MarkedLinks
