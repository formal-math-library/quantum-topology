/-
The tuples of one point as a framed section, from a filling over a disc.
-/
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.FramedFilling
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.DiscCharts
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.OuterFrames

/-!
# Adding a crossing to all tuples of one point

A surface is carried, without a disc, to another one, and two curves there meet once, in `c`.
Adding `c` to a point is defined off the disc only.  If this map extends over the disc, by any
smooth map, and there are spheres with every number of turns, then it extends together with its
frame, and the tuples of one point are a framed section.

## Main results

* `RefinedNotions.SignedNaturality.exists_isFramedSection`: the framed section.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Stab FarFloer.Signs Supplements.ContactIndependence

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'} {a b : Fin 1 → Set S}
  {Tα Tβ : Set (SymmetricProductSpace S' (1 + 1))} {ξ η : S' → ℂ} {θ : ℝ}
  {κ : OpenPartialHomeomorph S ℂ}

/-- **The framed section.**  The map that adds the crossing to a point off the disc, and its frame,
extend to all points. -/
theorem exists_isFramedSection (h : IsGluedCrossing θ e W A B c a b Tα Tβ ξ η)
    (F : FramedTori (d := 1) (torus a) (torus b)) [T2Space (SymmetricProductSpace S 1)]
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hb : ball 0 1 ⊆ κ.target)
    (he : ∀ q ∉ κ.symm '' closedBall 0 (1 / 4), q ∈ e.source)
    (ha : ∀ i, ∀ q ∈ a i, q ∉ κ.symm '' ball 0 1) (hb' : ∀ i, ∀ q ∈ b i, q ∉ κ.symm '' ball 0 1)
    {H : ℝ × ℝ → SymmetricProductSpace S' (1 + 1)}
    (hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ∞ H)
    (hHe : ∀ p, 5 ≤ ‖p‖ →
      H p = gluePoint e (SymmetricProductSpace.mk fun _ : Fin 1 => κ.symm (discNumber p), c))
    (hS : ∀ (k : ℤ) (B : (Fin (1 + 1) → ℂ) →L[ℝ] (Fin (1 + 1) → ℂ)), IsUnit B →
      Commute B (Gauge.mulI (1 + 1)) →
      ∃ (v : ℝ × ℝ → SymmetricProductSpace S' (1 + 1))
        (Ψ : ℝ × ℝ → (Fin (1 + 1) → ℂ) →L[ℝ] (Fin (1 + 1) → ℂ)),
        (∀ p, IsFrameAt v Ψ p) ∧ (∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ 1 ≤ |p.2| → v p = H 0) ∧
        ∀ p : ℝ × ℝ, 2 ≤ |p.1| ∨ p.2 ≤ -2 ∨ 3 ≤ p.2 → Ψ p = B * halfTurn (1 + 1) k p) :
    ∃ (j : C(SymmetricProductSpace S 1, SymmetricProductSpace S' (1 + 1)))
      (E : SymmetricProductSpace S 1 → (Fin (1 + 1) → ℂ) →L[ℝ] (Fin (1 + 1) → ℂ)),
      IsFramedSection θ j E (torus a) (torus b) Tα Tβ ∧
        ∀ z, (∀ q ∈ points z, q ∉ κ.symm '' ball 0 1) →
          j z = gluePoint e (z, c) ∧ E z = outerFrame e c (η c) z := by
  have hc : c ∈ A ∧ c ∈ B := (Set.mem_inter_iff _ _ _).1 (h.inter_eq ▸ mem_singleton c)
  have hη : η c ≠ 0 := by
    obtain ⟨ψ, hψ₀, -, -, hψd, -⟩ := h.flat_upper c hc.2
    exact fun h0 => one_ne_zero (α := ℂ) ((hψd c ⟨hψ₀, hc.2⟩ (1 : ℂ)).symm.trans (by
      rw [h0, zero_mul]
      exact map_zero _))
  have hout : ∀ z : SymmetricProductSpace S 1, (∀ q ∈ points z, q ∈ e.source) →
      IsSectionFrameAt (fun z => gluePoint e (z, c)) (outerFrame e c (η c)) z := fun z hz =>
    isSectionFrameAt_outerFrame h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
      (h.lower_new hc.1) hη hz
  have hK := chart_mem_maximalAtlas hκ
  -- the frame on the ring
  have hring : ∀ p, 5 < ‖p‖ → IsSectionFrameAt (fun z => gluePoint e (z, c))
      (outerFrame e c (η c)) ((planeCoord κ).symm p) := fun p hp => by
    refine hout _ fun q hq => he q ?_
    rw [planeCoord_symm_apply hb] at hq
    obtain ⟨-, rfl⟩ := mem_points_mk.1 hq
    rintro ⟨w, hw, hwp⟩
    have h1 := κ.symm.injOn (hb (closedBall_subset_ball (by norm_num) hw))
      (hb (mem_ball_zero_iff.2 (norm_discNumber_lt p))) hwp
    exact (lt_norm_discNumber hp).not_ge (h1 ▸ mem_closedBall_zero_iff.1 hw)
  have hE₀ : ∀ p, 5 < ‖p‖ → IsFrameAt H
      (planeFrame (SymmetricProductSpace.chart κ) (planeCoord κ) (outerFrame e c (η c))) p :=
    fun p hp => by
      refine (isFrameAt_planeFrame hK planeCoord_source_subset (planeCoord_target hb)
        (contMDiff_planeCoord_symm hb hκ) hring hp).congr ?_
      filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hp] with q hq
      exact ⟨(hHe q (le_of_lt hq)).trans (by rw [planeCoord_symm_apply hb]), rfl⟩
  have hoff : ∀ z ∉ (planeCoord κ).source, ∀ q ∈ points z, q ∈ e.source := fun z hz q hq => by
    refine he q ?_
    rintro ⟨w, hw, rfl⟩
    obtain ⟨x, rfl⟩ := bijective_mk_const.2 z
    obtain ⟨-, hx⟩ := mem_points_mk.1 hq
    exact hz (hx ▸ mem_planeCoord_source hb (closedBall_subset_ball (by norm_num) hw))
  obtain ⟨G, F', hG, hGE⟩ := exists_framedFilling hH hE₀ hS
  have : ProperSpace (ℝ × ℝ) := inferInstance
  obtain ⟨j, E, hE, hj⟩ := exists_gluedFrame hK planeCoord_source_subset (planeCoord_target hb)
    (contMDiffOn_planeCoord hκ) (s := 9) (j := fun z => gluePoint e (z, c))
    (E := outerFrame e c (η c)) (fun z hz => hout z (hoff z hz)) hG fun p hp => by
      obtain ⟨h1, h2⟩ := hGE p hp
      exact ⟨h1.trans ((hHe p (by linarith)).trans (by rw [planeCoord_symm_apply hb])), h2⟩
  have hj' : ∀ z, (∀ q ∈ points z, q ∉ κ.symm '' ball 0 1) →
      j z = gluePoint e (z, c) ∧ E z = outerFrame e c (η c) z := fun z hz =>
    hj z fun h1 => absurd h1 (notMem_planeCoord_source hb hz)
  have hT : ∀ {a : Fin 1 → Set S}, (∀ i, ∀ q ∈ a i, q ∉ κ.symm '' ball 0 1) →
      ∀ z ∈ torus a, ∀ q ∈ points z, q ∉ κ.symm '' ball 0 1 := by
    rintro a ha _ ⟨p, hp, rfl⟩ q hq
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
    exact ha k _ (hp k)
  refine ⟨⟨j, continuous_iff_continuousAt.2 fun z => (hE z).contMDiffAt_map.continuousAt⟩, E,
    ⟨hE, h.isGeneric, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩, hj'⟩
  · show j z ∈ Tα
    rw [(hj' z (hT ha z hz)).1, h.torus_lower, torus_cons]
    exact ⟨(z, c), ⟨hz, hc.1⟩, rfl⟩
  · show j z ∈ Tβ
    rw [(hj' z (hT hb' z hz)).1, h.torus_upper, torus_cons]
    exact ⟨(z, c), ⟨hz, hc.2⟩, rfl⟩
  · show tangentVectors Tα (j z) = _
    rw [(hj' z (hT ha z hz)).1, (hj' z (hT ha z hz)).2]
    exact tangentVectors_fst h F hz
  · show tangentVectors Tβ (j z) = _
    rw [(hj' z (hT hb' z hz)).1, (hj' z (hT hb' z hz)).2]
    exact tangentVectors_snd h F hz

end RefinedNotions.SignedNaturality
