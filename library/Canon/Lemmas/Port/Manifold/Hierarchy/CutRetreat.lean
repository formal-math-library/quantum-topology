import Canon.Lemmas.Port.Manifold.Hierarchy.DiscInjective
import Canon.Lemmas.Port.Manifold.Hierarchy.DiscRetreat
import Canon.Lemmas.Port.Manifold.Hierarchy.Shrink

/-!
# Discs retreat along cuts

Discs retreat from a compact side into one inside its open part when they retreat between the open
parts, as each side is pushed into its open part along its slab; so they retreat from a side into
the side cut along a meridian disc at a small height.

## Main results

* `Port.Chartwise.IsCompactSide.discsRetreat_of_open`
* `Port.Chartwise.IsHandleCut.discsRetreat`
* `Port.Chartwise.IsHandleCut.discsRetreat_side`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Port.Chartwise

variable {N : Type*} [TopologicalSpace N]

/-- The property of a height `ε` that a homeomorphism homotopic to the identity without lowering
`h` carries the side of `h` onto the side at height `ε`. -/
def IsShrinkHeight (h : N → ℝ) (ε : ℝ) : Prop :=
  ∃ (e : N ≃ₜ N) (F : ContinuousMap.Homotopy (ContinuousMap.id N) (e : C(N, N))),
    (∀ v x, h x ≤ h (F (v, x))) ∧ (∀ x, ε ≤ h (e x) ↔ 0 ≤ h x) ∧ ∀ x, ε < h (e x) ↔ 0 < h x

variable {h h' : N → ℝ} {ε : ℝ}

/-- Discs retreat from the open side into the open side at a shrinking height. -/
theorem IsShrinkHeight.discsRetreat (hs : IsShrinkHeight h ε) :
    DiscsRetreat {x | 0 < h x} {x | ε < h x} := by
  obtain ⟨e, F, hF, -, he⟩ := hs
  refine .of_nullhomotopic fun γ γ' heq hnull => ?_
  let push : C({x | 0 < h x}, {x | ε < h x}) := ⟨fun x => ⟨e x, (he x).2 x.2⟩, by fun_prop⟩
  have h1 : γ.Homotopic (push.comp γ') := ⟨{
    toFun := fun q => ⟨F (q.1, γ q.2), (show ε < h (γ q.2) from (γ q.2).2).trans_le (hF _ _)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (F.apply_zero _)
    map_one_left := fun z => Subtype.ext ((F.apply_one _).trans (congrArg e (heq z))) }⟩
  obtain ⟨y, hy⟩ := hnull.comp_right push
  exact ⟨y, h1.trans hy⟩

variable [T2Space N] [SigmaCompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Discs retreat from a side into a side in its open part when they retreat between the open
parts. -/
theorem IsCompactSide.discsRetreat_of_open (hh : IsCompactSide h) (hh' : IsCompactSide h')
    (hsub : {x | 0 ≤ h' x} ⊆ {x | 0 < h x})
    (hr : DiscsRetreat {x | 0 < h x} {x | 0 < h' x}) :
    DiscsRetreat {x | 0 ≤ h x} {x | 0 ≤ h' x} := by
  obtain ⟨δ, hδ, hs⟩ := hh.exists_shrink
  obtain ⟨e, F, hF, he, -⟩ := hs δ hδ.le le_rfl
  obtain ⟨δ', hδ', hs'⟩ := hh'.exists_shrink
  obtain ⟨e', F', hF', he', -⟩ := hs' δ' hδ'.le le_rfl
  refine hr.of_pushes hsub (fun x (hx : 0 < h' x) => show 0 ≤ h' x from hx.le)
    ⟨fun q => ⟨F (q.1, q.2), (show 0 ≤ h q.2 from q.2.2).trans (hF _ _)⟩, by fun_prop⟩
    (fun x => Subtype.ext (F.apply_zero _)) (fun x => ?_)
    (fun t x hx => (show 0 < h x from hx).trans_le (hF _ _))
    ⟨fun q => ⟨F' (q.1, q.2), (show 0 ≤ h' q.2 from q.2.2).trans (hF' _ _)⟩, by fun_prop⟩
    (fun x => Subtype.ext (F'.apply_zero _)) (fun x => ?_)
  · show 0 < h (F (1, x))
    rw [F.apply_one]
    exact hδ.trans_le ((he x).2 x.2)
  · show 0 < h' (F' (1, x))
    rw [F'.apply_one]
    exact hδ'.trans_le ((he' x).2 x.2)

variable {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ} {h₁ : N → ℝ}

/-- Discs retreat from a side into the side cut along a meridian disc at a shrinking height. -/
theorem IsHandleCut.discsRetreat (hc : IsHandleCut (fun x => h x - ε) e τ h₁)
    (he : IsMeridianChart (fun x => h x - ε) e) (hh : IsCompactSide h) (hh₁ : IsCompactSide h₁)
    (hε : 0 < ε) (hs : IsShrinkHeight h ε) :
    {x | 0 ≤ h₁ x} ⊆ {x | 0 < h x} ∧ DiscsRetreat {x | 0 ≤ h x} {x | 0 ≤ h₁ x} := by
  have hsub : {x | 0 ≤ h₁ x} ⊆ {x | 0 < h x} := fun x hx =>
    hε.trans_le (sub_nonneg.1 (hc.nonneg_of_nonneg he hx))
  refine ⟨hsub, hh.discsRetreat_of_open hh₁ hsub ?_⟩
  have hpos : ∀ x, 0 < h₁ x → ε < h x := fun x hx => sub_pos.1 (hc.pos_of_pos he hx)
  refine hs.discsRetreat.trans ?_ hpos
  rw [show {x | ε < h x} = {x | 0 < h x - ε} from Set.ext fun x => (sub_pos (a := h x)).symm]
  exact .of_injective _ (fun x => rfl) (hc.fundamentalGroup_map_injective he)

end Port.Chartwise

end
