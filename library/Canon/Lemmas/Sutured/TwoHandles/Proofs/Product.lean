/-
The product of the surface of a balanced diagram and an interval, smooth in the interior.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Sutured.TwoHandles.Basic
import Canon.Lemmas.Sutured.TwoHandles.FlowProduct
import Canon.Lemmas.Sutured.TwoHandles.Proofs.InteriorSmoothing
import Canon.Lemmas.Sutured.TwoHandles.Straight

/-!
# The smooth product of a balanced diagram

The manifold of a balanced diagram is a product of the surface and an interval with two-handles.
This product can be chosen so that it is smooth in the interior and preserves the orientation.

## Main results

* `Sutured.BalancedDiagram.IsOn.exists_product`
-/

open Checks.Handles Filter Function Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace Sutured.BalancedDiagram.IsOn

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {m n : ℕ} {oS : Manifold.Orientation (𝓡∂ 2) S}
  {α : Fin m → Circle → S} {β : Fin n → Circle → S}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {e : S → M} (h : D.IsOn oS α β e)

/-- The unit interval as the interval from `-1` to `1`. -/
def stretch : I ≃ₜ Icc (-1 : ℝ) 1 := (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm

theorem coe_stretch (t : I) : (stretch t : ℝ) = 2 * t - 1 := by
  rw [stretch, iccHomeoI_symm_apply_coe]
  ring

include h

/-- The given surface is the closed surface of the diagram. -/
def toClosure : S ≃ₜ closure (range D.inclusion) :=
  h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.range_eq)

theorem coe_toClosure (x : S) : (h.toClosure x : M) = e x := rfl

/-- The interior of the surface is its part in the interior of the manifold. -/
theorem mem_interior_iff (x : S) : e x ∈ (𝓡∂ 3).interior M ↔ x ∈ (𝓡∂ 2).interior S := by
  rw [← ModelWithCorners.compl_boundary, ← ModelWithCorners.compl_boundary, mem_compl_iff,
    mem_compl_iff, h.mem_boundary_iff]

/-- **The smooth product.** -/
theorem exists_product [CompactSpace S] : ∃ (Φ : closure (range D.inclusion) × Icc (-1 : ℝ) 1 → M)
    (lo up : Fin D.size → Metric.closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 → M) (b : S × I → M),
    IsHandleSum D Φ lo up ∧ IsClosedEmbedding b ∧ range b = range Φ ∧
      (∀ p, p ∈ ((𝓡∂ 2).prod (𝓡∂ 1)).boundary (S × I) ∨ (p.2 : ℝ) = 1 / 2 →
        b p = Φ (h.toClosure p.1, stretch p.2)) ∧
      ∀ x ∈ (𝓡∂ 2).interior S, ∀ t ∈ Ioo (0 : I) 1,
        IsLocalDiffeomorphAt ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ b (x, t) ∧
          (oS.prod (Manifold.Orientation.icc 0 1)).PreservesAt o b (x, t) := by
  obtain ⟨Φ₀, lo, up, hΦ₀⟩ := exists_twoHandles D
  obtain ⟨Φ, v, Θ, ε, hε, hε1, hΘ, hv, hΦ, hs⟩ := hΦ₀.exists_straight
  have : T2Space S := h.isEmbedding.t2Space
  let b₀ : S × I → M := fun p => Φ (h.toClosure p.1, stretch p.2)
  have hb₀ : IsClosedEmbedding b₀ :=
    hΦ.isClosedEmbedding.comp (h.toClosure.prodCongr stretch).isClosedEmbedding
  have hb₀s : ∀ p : S × I, |2 * (p.2 : ℝ) - 1| ≤ ε → b₀ p = Θ (2 * (p.2 : ℝ) - 1) (e p.1) :=
    fun p hp => by
      have h1 := hs (h.toClosure p.1, stretch p.2) (by rwa [coe_stretch])
      rwa [coe_stretch, coe_toClosure] at h1
  have hc : Continuous fun p : S × I => |2 * (p.2 : ℝ) - 1| := by fun_prop
  have hnear : ∀ {p : S × I}, |2 * (p.2 : ℝ) - 1| ≤ ε / 2 →
      b₀ =ᶠ[𝓝 p] fun p => Θ (2 * (p.2 : ℝ) - 1) (e p.1) := fun {p} hp => by
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (hp.trans_lt (half_lt_self hε)))]
      with q hq using hb₀s q hq.le
  have hflow : ∀ x ∈ (𝓡∂ 2).interior S, ∀ t ∈ Ioo (0 : I) 1,
      IsLocalDiffeomorphAt ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞
          (fun p : S × I => Θ (2 * ((p.2 : ℝ) - t)) (e p.1)) (x, t) ∧
        (oS.prod (Manifold.Orientation.icc 0 1)).PreservesAt o
          (fun p : S × I => Θ (2 * ((p.2 : ℝ) - t)) (e p.1)) (x, t) := fun x hx t ht => by
    obtain ⟨b, hb, hf⟩ := h.positive x hx
    refine hΘ.isLocalDiffeomorphAt_product h.contMDiffAt
      (fun y hy => (h.mem_interior_iff y).2 hy) hx ht hb ?_
    have h0 : D.height (e x) = 0 := IsHandleSum.height_eq_zero (h.toClosure x)
    rwa [hv _ (by rw [h0, abs_zero]; norm_num)]
  have hint : ∀ p : S × I, ((𝓡∂ 2).prod (𝓡∂ 1)).IsInteriorPoint p ↔
      p.1 ∈ (𝓡∂ 2).interior S ∧ p.2 ∈ Ioo (0 : I) 1 := fun p => by
    rw [show ((𝓡∂ 2).prod (𝓡∂ 1)).IsInteriorPoint p ↔
      p ∈ ((𝓡∂ 2).prod (𝓡∂ 1)).interior (S × I) from Iff.rfl, ModelWithCorners.interior_prod,
      Manifold.interior_Icc_eq_setOf]
    rfl
  let P : Set (S × I) := {p | |2 * (p.2 : ℝ) - 1| ≤ ε / 2}
  obtain ⟨T, hTP, hT⟩ : ∃ T : S × I ≃ₜ S × I,
      EqOn T id (((𝓡∂ 2).prod (𝓡∂ 1)).boundary (S × I) ∪ P) ∧
        ∀ p, ((𝓡∂ 2).prod (𝓡∂ 1)).IsInteriorPoint p →
          IsLocalDiffeomorphAt ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ (b₀ ∘ T) p := by
    refine exists_isLocalDiffeomorphAt_interior (by simp) hb₀.continuous hb₀.injective
      (isClosed_le hc continuous_const) fun p hp hpi => ?_
    obtain ⟨hx, ht⟩ := (hint p).1 hpi
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ (hnear hp).symm
    convert IsLocalDiffeomorphAt.comp (𝓡∂ 3) M (hflow p.1 hx p.2 ht).1
      (hΘ.isLocalDiffeomorphAt_time (2 * (p.2 : ℝ) - 1)
        ((hΘ.mem_interior_iff _ _).2 ((h.mem_interior_iff _).2 hx))) using 1
    funext q
    rw [comp_apply, ← hΘ.map_add]
    ring_nf
  have hmid : ∀ {p : S × I}, (p.2 : ℝ) = 1 / 2 → p ∈ P := fun {p} hp => by
    rw [mem_ofPred_eq, hp]
    norm_num
    exact (half_pos hε).le
  refine ⟨Φ, lo, up, b₀ ∘ T, hΦ, hb₀.comp T.isClosedEmbedding, ?_, fun p hp => ?_,
    fun x hx t ht => ⟨hT _ ((hint _).2 ⟨hx, ht⟩), ?_⟩⟩
  · rw [T.surjective.range_comp]
    exact (h.toClosure.prodCongr stretch).surjective.range_comp Φ
  · rw [comp_apply, hTP (hp.imp_right hmid)]
    rfl
  · let c : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hc0 : c ∈ Ioo (0 : I) 1 := ⟨by norm_num [c, ← Subtype.coe_lt_coe],
      by norm_num [c, ← Subtype.coe_lt_coe]⟩
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (U := {x} ×ˢ Ioo (0 : I) 1) ?_ ?_ (x₀ := (x, c)) ⟨rfl, hc0⟩ ?_ ⟨rfl, ht⟩
    · exact isPreconnected_singleton.prod isPreconnected_Ioo
    · rintro ⟨y, s⟩ ⟨rfl, hs⟩
      exact hT _ ((hint _).2 ⟨hx, hs⟩)
    · refine (hflow x hx c hc0).2.congr_of_eventuallyEq ?_
      have h0 : |2 * (c : ℝ) - 1| < ε / 2 := by norm_num [c, hε]
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with p hp
      rw [comp_apply, hTP (Or.inr hp.le), id, hb₀s p (hp.le.trans (half_le_self hε.le))]
      norm_num [c, mul_sub]

end Sutured.BalancedDiagram.IsOn
