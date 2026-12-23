/-
Extension of local solutions along deformation retractions.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Extension of sections

A set `S` of pairs `(b, y)` is near each of its points the graph of a function, and over compact
sets it is compact.  Then it is a covering of its base, and a continuous function with a graph in
`S` extends along deformation retractions.

## Main results

* `Topology.isCoveringMap_of_forall_eventually`: the covering.
* `Topology.exists_continuous_extension`: the extension.
* `Topology.exists_continuousOn_puncturedBall`: the extension from a sphere to a punctured ball.
-/

open Filter Metric Set
open scoped Topology unitInterval

namespace Topology

variable {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y] [T2Space B] [T2Space Y]
  {S : Set (B × Y)}

/-- **Local graphs** that are proper over the base form a covering. -/
theorem isCoveringMap_of_forall_eventually
    (hloc : ∀ q ∈ S, ∃ s : B → Y, ContinuousAt s q.1 ∧ s q.1 = q.2 ∧
      ∀ᶠ q' in 𝓝 q, q' ∈ S ↔ q'.2 = s q'.1)
    (hprop : ∀ (F : Ultrafilter (B × Y)) (b : B), S ∈ F →
      Tendsto Prod.fst (F : Filter (B × Y)) (𝓝 b) → ∃ y, (b, y) ∈ S ∧ ↑F ≤ 𝓝 (b, y)) :
    IsCoveringMap fun q : S => q.1.1 := by
  have hc : Continuous fun q : S => q.1.1 := continuous_fst.comp continuous_subtype_val
  have hinj (q : S) : ∃ U, IsOpen U ∧ q ∈ U ∧ InjOn (fun q : S => q.1.1) U := by
    obtain ⟨s, -, -, hs⟩ := hloc q q.2
    obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1 hs
    refine ⟨Subtype.val ⁻¹' U, hUo.preimage continuous_subtype_val, hqU, fun a ha b hb hab => ?_⟩
    refine Subtype.ext (Prod.ext hab ?_)
    rw [(hU _ ha).1 a.2, (hU _ hb).1 b.2]
    exact congrArg s hab
  have hopen : IsOpenMap fun q : S => q.1.1 := by
    refine isOpenMap_iff_nhds_le.2 fun q N hN => ?_
    obtain ⟨s, hsc, hsq, hs⟩ := hloc q q.2
    have h1 : Tendsto (fun b => (b, s b)) (𝓝 q.1.1) (𝓝 q.1) := by
      have h2 := continuousAt_id.prodMk hsc
      rwa [ContinuousAt, id, hsq] at h2
    obtain ⟨W, hW, hWN⟩ := mem_nhds_subtype _ _ _ |>.1 (mem_map.1 hN)
    filter_upwards [h1.eventually hs, h1.eventually hW] with b hb hbW
    exact hWN (a := ⟨(b, s b), hb.2 rfl⟩) hbW
  have hhom : IsLocalHomeomorph fun q : S => q.1.1 :=
    isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun q => by
      obtain ⟨U, hU, hqU, hUi⟩ := hinj q
      exact ⟨U, hU.mem_nhds hqU, .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val)
        (injOn_iff_injective.1 hUi) (hopen.comp hU.isOpenMap_subtype_val)⟩
  have hp : IsProperMap fun q : S => q.1.1 := by
    refine isProperMap_iff_ultrafilter.2 ⟨hc, fun F b hF => ?_⟩
    obtain ⟨y, hy, hFy⟩ := hprop (F.map Subtype.val) b
      (univ_mem' (f := (F : Filter S)) fun q => q.2) hF
    refine ⟨⟨(b, y), hy⟩, rfl, ?_⟩
    rw [nhds_subtype_eq_comap]
    exact map_le_iff_le_comap.1 hFy
  refine isCoveringMap_iff_isCoveringMapOn_univ.2
    (hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun b _ => ?_) hhom.isLocalHomeomorphOn)
  exact (hp.isCompact_preimage isCompact_singleton).finite (.of_openPartialHomeomorph _ subset_rfl
    fun q _ => let ⟨e, he, h⟩ := hhom q; ⟨e, he, h.symm⟩)

/-- **Continuous functions** with a graph in a proper set of local graphs extend along deformation
retractions. -/
theorem exists_continuous_extension
    (hloc : ∀ q ∈ S, ∃ s : B → Y, ContinuousAt s q.1 ∧ s q.1 = q.2 ∧
      ∀ᶠ q' in 𝓝 q, q' ∈ S ↔ q'.2 = s q'.1)
    (hprop : ∀ (F : Ultrafilter (B × Y)) (b : B), S ∈ F →
      Tendsto Prod.fst (F : Filter (B × Y)) (𝓝 b) → ∃ y, (b, y) ∈ S ∧ ↑F ≤ 𝓝 (b, y))
    {K : Set B} {H : I × B → B} (hH : Continuous H) (h0 : ∀ b, H (0, b) ∈ K)
    (h1 : ∀ b, H (1, b) = b) (hK : ∀ b ∈ K, ∀ t, H (t, b) = b) {f : B → Y} (hf : ContinuousOn f K)
    (hfS : ∀ b ∈ K, (b, f b) ∈ S) :
    ∃ g : B → Y, Continuous g ∧ (∀ b, (b, g b) ∈ S) ∧ EqOn g f K := by
  have cov := isCoveringMap_of_forall_eventually hloc hprop
  have hH0 : Continuous fun b => H (0, b) := hH.comp (.prodMk_right 0)
  let f' : C(B, S) := ⟨fun b => ⟨(H (0, b), f (H (0, b))), hfS _ (h0 b)⟩,
    (hH0.prodMk (hf.comp_continuous hH0 h0)).subtype_mk _⟩
  let G : C(I × B, S) := cov.liftHomotopy ⟨H, hH⟩ f' fun _ => rfl
  have hG (q : I × B) : (G q).1.1 = H q := congrFun (cov.liftHomotopy_lifts ..) q
  have hG1 (b : B) : (G (1, b)).1 = (b, (G (1, b)).1.2) := Prod.ext ((hG _).trans (h1 b)) rfl
  refine ⟨fun b => (G (1, b)).1.2, continuous_snd.comp (continuous_subtype_val.comp
    (G.continuous.comp (.prodMk_right 1))), fun b => hG1 b ▸ (G (1, b)).2, fun b hb => ?_⟩
  have h2 : G (1, b) = G (0, b) := cov.const_of_comp (g := fun t => G (t, b))
    (G.continuous.comp (.prodMk_left b)) (fun t t' => by rw [hG, hG, hK b hb, hK b hb]) 1 0
  dsimp only
  rw [h2, show G (0, b) = f' b from cov.liftHomotopy_zero ..]
  exact congrArg f (hK b hb 0)

/-- **Continuous functions** on a sphere with a graph in a proper set of local graphs extend over
the punctured ball. -/
theorem exists_continuousOn_puncturedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E} {r : ℝ} (hr : 0 < r) {S : Set (E × Y)}
    (hloc : ∀ q ∈ S, q.1 ∈ closedBall c r \ {c} → ∃ s : E → Y, ContinuousAt s q.1 ∧ s q.1 = q.2 ∧
      ∀ᶠ q' in 𝓝 q, q' ∈ S ↔ q'.2 = s q'.1)
    (hprop : ∀ (F : Ultrafilter (E × Y)), ∀ b ∈ closedBall c r \ {c}, S ∈ F →
      Tendsto Prod.fst (F : Filter (E × Y)) (𝓝 b) → ∃ y, (b, y) ∈ S ∧ ↑F ≤ 𝓝 (b, y))
    {f : E → Y} (hf : ContinuousOn f (sphere c r)) (hfS : ∀ b ∈ sphere c r, (b, f b) ∈ S) :
    ∃ g : E → Y, ContinuousOn g (closedBall c r \ {c}) ∧
      (∀ b ∈ closedBall c r \ {c}, (b, g b) ∈ S) ∧ EqOn g f (sphere c r) := by
  set D := closedBall c r \ {c}
  have hD (b : D) : 0 < ‖b.1 - c‖ := norm_pos_iff.2 (sub_ne_zero.2 b.2.2)
  have hk (q : I × D) : 0 < (1 - q.1 : ℝ) * r + q.1 * ‖q.2.1 - c‖ ∧
      (1 - q.1 : ℝ) * r + q.1 * ‖q.2.1 - c‖ ≤ r := by
    obtain ⟨⟨t, ht⟩, b⟩ := q
    have h1 : ‖b.1 - c‖ ≤ r := mem_closedBall_iff_norm.1 b.2.1
    refine ⟨?_, by nlinarith [ht.1]⟩
    rcases ht.1.eq_or_lt with rfl | h
    · simpa
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hr.le) (mul_pos h (hD b))
  -- the radial retraction
  let k (q : I × D) : ℝ := (1 - q.1) * (r / ‖q.2.1 - c‖) + q.1
  have hk' (q : I × D) : ‖k q • (q.2.1 - c)‖ = (1 - q.1) * r + q.1 * ‖q.2.1 - c‖ := by
    have h1 : 0 ≤ k q := add_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2)
      (div_nonneg hr.le (norm_nonneg _))) q.1.2.1
    rw [norm_smul, Real.norm_of_nonneg h1, add_mul, mul_assoc, div_mul_cancel₀ _ (hD q.2).ne']
  let H (q : I × D) : D := ⟨c + k q • (q.2.1 - c), mem_closedBall_iff_norm.2 (by
    rw [add_sub_cancel_left, hk']
    exact (hk q).2), fun h => (hk q).1.ne' (by
    rw [← hk', add_eq_left.1 h, norm_zero])⟩
  have hH : Continuous H := by
    refine (continuous_const.add (Continuous.smul ?_ (by fun_prop))).subtype_mk _
    refine .add (.mul (by fun_prop) (continuous_const.div (by fun_prop) fun q => (hD q.2).ne')) ?_
    fun_prop
  have hsph (b : E) (hb : b ∈ sphere c r) : b ∈ D :=
    ⟨sphere_subset_closedBall hb, fun h => hr.ne' (by
      rw [← mem_sphere_iff_norm.1 hb, h, sub_self, norm_zero])⟩
  have hval : IsInducing (Prod.map Subtype.val id : D × Y → E × Y) :=
    IsInducing.subtypeVal.prodMap .id
  let S' : Set (D × Y) := {q | (q.1.1, q.2) ∈ S}
  have hloc' (q : D × Y) (hq : q ∈ S') : ∃ s : D → Y, ContinuousAt s q.1 ∧ s q.1 = q.2 ∧
      ∀ᶠ q' in 𝓝 q, q' ∈ S' ↔ q'.2 = s q'.1 := by
    obtain ⟨s, h1, h2, h3⟩ := hloc (q.1.1, q.2) hq q.1.2
    exact ⟨fun b => s b, ContinuousAt.comp (g := s) (f := Subtype.val) h1 continuousAt_subtype_val,
      h2, (hval.continuous.tendsto q).eventually h3⟩
  have hprop' (F : Ultrafilter (D × Y)) (b : D) (hS : S' ∈ F)
      (hb : Tendsto Prod.fst (F : Filter (D × Y)) (𝓝 b)) : ∃ y, (b, y) ∈ S' ∧ ↑F ≤ 𝓝 (b, y) := by
    obtain ⟨y, hy, hF⟩ := hprop (F.map (Prod.map Subtype.val id)) b b.2 hS
      (continuousAt_subtype_val.tendsto.comp hb)
    refine ⟨y, hy, ?_⟩
    rw [hval.nhds_eq_comap]
    exact map_le_iff_le_comap.1 hF
  obtain ⟨g, hg, hgS, hgf⟩ := exists_continuous_extension hloc' hprop' (f := fun b => f b)
    (K := {b : D | b.1 ∈ sphere c r}) hH (fun b => mem_sphere_iff_norm.2 (by
      rw [add_sub_cancel_left, hk']
      simp)) (fun b => Subtype.ext (by simp [H, k])) (fun b hb t => Subtype.ext (by
      simp [H, k, mem_sphere_iff_norm.1 hb, hr.ne']))
    (hf.comp continuous_subtype_val.continuousOn fun b hb => hb) fun b hb => hfS b hb
  refine ⟨Function.extend Subtype.val g f, ?_, fun b hb => ?_, fun b hb => ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2 (hg.congr fun b =>
      (Subtype.val_injective.extend_apply g f b).symm)
  · exact (congrArg (fun y => (b, y) ∈ S) (Subtype.val_injective.extend_apply g f ⟨b, hb⟩)).mpr
      (hgS ⟨b, hb⟩)
  · exact (Subtype.val_injective.extend_apply g f ⟨b, hsph b hb⟩).trans (hgf hb)

end Topology
