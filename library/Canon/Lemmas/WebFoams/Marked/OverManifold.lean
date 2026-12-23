/-
Isomorphisms of bundles over orbifolds, as functions on the manifold over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnCover

/-!
# Isomorphisms over the identity of the manifold

An isomorphism of two bundles of quaternion algebras over an open part of an orbifold is given by
maps of the fibres.  Over the singular points the isotropy may turn these maps.  If they are chosen
anew there, then they are an isomorphism over the identity of the manifold over the orbifold.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_comp_proj`: isomorphisms over the
  identity of the manifold.
-/

open scoped ContDiff Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T T' : MetricFrame I X n} {O : Set X}
  {hO : IsOpen O} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- An isomorphism over the identity of the manifold does not depend on the point over a given one
if this is so at the regular points. -/
private theorem apply_lift_proj (hO : IsOpen O) {Φ : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hΦ : F.cover.IsCovered F'.cover (.ofSet _ (hO.preimage continuous_proj)) Φ)
    (h : ∀ y ∈ regular, proj y ∈ O → Φ y = U (proj y)) {y : Cover I X} (hy : proj y ∈ O) :
    Φ (lift (proj y)) = Φ y := by
  set z : Cover I X := lift (proj y) with hz
  set m := base y
  have hm : IsMatched m z := isMatched_base y
  have hmz : move m z = y := move_base y
  have hk := T.cover.mem_source_index z
  have hl := T'.cover.mem_source_index z
  set k := T.cover.index z
  set l := T'.cover.index z
  have hzO : proj z ∈ O := by rwa [hz, proj_lift]
  set R := F.cover.readMap F'.cover (.ofSet _ (hO.preimage continuous_proj)) Φ
  have hR {w : Cover I X} (hw : IsMatched m w) (hkw : w ∈ T.cover.source k)
      (hlw : w ∈ T'.cover.source l) (v : ℍ[ℝ]) : R (T'.carry m l) (T.carry m k) (move m w) v =
        F'.cover.turn l w (Φ (move m w) ((F.cover.turn k w).symm v)) := by
    rw [← F.turn_carry hw hkw, ← F'.turn_carry hw hlw]
    rfl
  have h1 : R l k z = R (T'.carry m l) (T.carry m k) (move m z) := by
    refine tendsto_nhds_unique_of_frequently_eq (hΦ l k z hzO hl hk).continuousAt
      ((hΦ _ _ (move m z) (by rwa [hmz]) (T'.mem_source_carry hm.1 hl)
        (T.mem_source_carry hm.1 hk)).continuousAt.comp ((move m).continuousAt hm.1)) ?_
    refine (mem_closure_iff_frequently.1 (dense_regular z)).mp ?_
    filter_upwards [(T.cover.isOpen_source k).mem_nhds hk, (T'.cover.isOpen_source l).mem_nhds hl,
      (move m).open_source.mem_nhds hm.1, (hO.preimage continuous_proj).mem_nhds hzO]
      with w hkw hlw hmw hwO hr
    refine ContinuousLinearMap.ext fun v => Eq.symm ((hR ⟨hmw, .inl hr⟩ hkw hlw v).trans ?_)
    rw [h _ ((move_mem_regular_iff m hmw).2 hr) (by rwa [proj_move m hmw]), proj_move m hmw,
      ← h w hr hwO]
    rfl
  refine LinearIsometryEquiv.ext fun v => (F'.cover.turn l z).injective ?_
  have h2 := (DFunLike.congr_fun h1 (F.cover.turn k z v)).trans (hR hm hk hl _)
  rw [hmz, LinearIsometryEquiv.symm_apply_apply] at h2
  rw [← h2]
  exact congrArg (fun v => F'.cover.turn l z (Φ z v)) ((F.cover.turn k z).symm_apply_apply v).symm

/-- **Isomorphisms over the identity of the manifold.**  At the regular points they are the given
ones. -/
theorem exists_isCovered_comp_proj (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F.toMetricBundle.IsCovered F'.toMetricBundle (.ofSet O hO) U) :
    ∃ U' : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U' x (p * q) = U' x p * U' x q) ∧
      F.cover.IsCovered F'.cover (.ofSet _ (hO.preimage continuous_proj)) (U' ∘ proj) ∧
        ∀ x ∈ O, lift x ∈ (regular : Set (Cover I X)) → U' x = U x := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_isCovered_onCover (F := F') (F' := F) hmul hU
  refine ⟨fun x => Φ (lift x), fun x => h1 (lift x), fun k l y hy hk hl => ?_, fun x hx hr => ?_⟩
  · refine (h2 k l y hy hk hl).congr_of_eventuallyEq ?_
    filter_upwards [(hO.preimage continuous_proj).mem_nhds hy] with w hw
    have h4 := apply_lift_proj hO h2 h3 hw
    simp only [InstantonKnot.MetricBundle.readMap, Function.comp_apply, h4]
    rfl
  · exact (h3 _ hr (by rwa [proj_lift])).trans (congrArg U (proj_lift x))

end FurtherProofs.Orbifold.QuaternionBundle
