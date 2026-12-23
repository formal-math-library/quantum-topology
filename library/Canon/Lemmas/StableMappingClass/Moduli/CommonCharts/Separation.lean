/-
Maps near the inclusion stay away from the special points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Necks
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.NearInclusion

/-!
# Separation

Maps near the inclusion between nodal curves with common coordinates carry the points away from the
special points to points that are no branches and have no small coordinates.

## Main results

* `StableMappingClass.Moduli.TendsToInclusion.eventually_notMem_branchSet`
* `StableMappingClass.Moduli.IsCommonSystem.eventually_notMem_node`
* `StableMappingClass.Moduli.IsCommonSystem.eventually_notMem_mark`
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A property that holds near each point of a compact set from some index on holds on the set from
some index on. -/
theorem eventually_forall_of_isCompact {α X : Type*} [TopologicalSpace X] {l : Filter α} {K : Set X}
    (hK : IsCompact K) {q : α → X → Prop} (h : ∀ x ∈ K, ∀ᶠ p in l ×ˢ 𝓝 x, q p.1 p.2) :
    ∀ᶠ a in l, ∀ x ∈ K, q a x :=
  eventually_prod_principal_iff.1 <| prod_mono le_rfl principal_le_nhdsSet <|
    hK.mem_prod_nhdsSet_of_forall h

section Surfaces

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α} {E : Type*}
  [TopologicalSpace E] {i : X → E} {j : ∀ a, Y a → E} {O : Set E} {u : E → ℂ}
  {z : OpenPartialHomeomorph X ℂ} {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ}

/-- The points with coordinate near a given one are near the point with this coordinate. -/
theorem IsCommonChart.eventually_mem (hc : IsCommonChart l i j O u z φ) {x : X} (hx : x ∈ z.source)
    {N : Set E} (hN : N ∈ 𝓝 (i x)) :
    ∀ᶠ p in l ×ˢ 𝓝 (z x), ∀ y, j p.1 y ∈ O → u (j p.1 y) = p.2 → j p.1 y ∈ N := by
  filter_upwards [hc.tendsto_symm x hx N hN, tendsto_fst.eventually hc.eventually_chart]
    with p hp ⟨_, hs, hφ⟩ y hy he
  have hys : y ∈ (φ p.1).source := hs ▸ hy
  rw [← he, ← hφ y hys, (φ p.1).left_inv hys] at hp
  exact hp.2

/-- Maps that tend to the inclusion on a compact set carry it away from points whose coordinates
stay in a compact set, if the points with these coordinates are not in the set. -/
theorem eventually_notMem_of_tendsToInclusion [T2Space E] {h : ∀ a, X → Y a} {K₀ : Set X}
    (hK₀ : IsCompact K₀) (hh : ∀ x ∈ K₀, TendsToInclusion l i j h x) {V : Type*}
    [TopologicalSpace V] {F : E → V} {K : Set V} (hK : IsCompact K)
    (hF : ∀ v ∈ K, (∀ᶠ p in l ×ˢ 𝓝 v, ∀ y, j p.1 y ∈ O → F (j p.1 y) ≠ p.2) ∨
      ∃ e ∉ i '' K₀, ∀ N ∈ 𝓝 e, ∀ᶠ p in l ×ˢ 𝓝 v, ∀ y, j p.1 y ∈ O → F (j p.1 y) = p.2 →
        j p.1 y ∈ N) :
    ∀ᶠ a in l, ∀ x ∈ K₀, j a (h a x) ∈ O → F (j a (h a x)) ∉ K := by
  refine eventually_forall_of_isCompact hK₀ fun x hx => ?_
  have h1 := (tendsto_fst.prodMk (hh x hx).tendsto).eventually <|
    eventually_notMem_of_isCompact (O := O) (e₀ := i x) (j := j) (F := F) (l := l) hK fun v hv =>
      (hF v hv).imp_right fun ⟨e, he, h⟩ => ⟨e, fun h0 => he ⟨x, hx, h0.symm⟩, h⟩
  exact h1.mono fun p hp => hp _ rfl

end Surfaces

variable {g n : ℕ} {C : StableNodalCurve g n} {α : Type*} {l : Filter α}
  {D : α → StableNodalCurve g n} {E : Type*} [TopologicalSpace E] {i : C.carrier → E}
  {j : ∀ a, (D a).carrier → E} {h : ∀ a, C.carrier → (D a).carrier}

/-- There are no branches in a common chart. -/
theorem IsCommonChart.eventually_notMem_branchSet {O : Set E} {u : E → ℂ}
    {z : OpenPartialHomeomorph C.carrier ℂ} {φ : ∀ a, OpenPartialHomeomorph (D a).carrier ℂ}
    (hc : IsCommonChart l i j O u z φ)
    (hj : ∀ᶠ a in l, ∀ x y, j a x = j a y ↔ (D a).toGlued x = (D a).toGlued y) :
    ∀ᶠ a in l, ∀ y, j a y ∈ O → y ∉ (D a).branchSet := by
  filter_upwards [hc.eventually_chart, hj] with a ⟨_, hs, hφ⟩ hja y hy hb
  obtain ⟨_, hz, y', rfl⟩ := mem_branchSet_iff.1 hb
  have he := (hja _ _).2 (toGlued_eq_of_mem_nodePairs hz)
  have h1 : y ∈ (φ a).source := hs ▸ hy
  have h2 : y' ∈ (φ a).source := hs ▸ show j a y' ∈ O from he ▸ hy
  exact not_isDiag_of_mem_nodePairs hz ((φ a).injOn h1 h2 (by rw [hφ _ h1, hφ _ h2, he]))

/-- Maps that tend to the inclusion carry the points to points that are no branches. -/
theorem TendsToInclusion.eventually_notMem_branchSet {x : C.carrier}
    (hx : TendsToInclusion l i j h x)
    (hj : ∀ᶠ a in l, ∀ x y, j a x = j a y ↔ (D a).toGlued x = (D a).toGlued y) :
    ∀ᶠ p in l ×ˢ 𝓝 x, h p.1 p.2 ∉ (D p.1).branchSet := by
  obtain ⟨O, u, z, φ, hc, hxz, -⟩ := hx.exists_chart
  filter_upwards [hx.tendsto (hc.isOpen.mem_nhds (hc.mem_of_mem x hxz)),
    tendsto_fst.eventually (hc.eventually_notMem_branchSet hj)] with p hp hb using hb _ hp

namespace IsCommonSystem

variable [T2Space E]
  {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ} {O : Fin C.nodes → Set E}
  {u : Fin C.nodes → Bool → E → ℂ} {t : Fin C.nodes → α → ℂ} {P : Fin n → Set E}
  {v : Fin n → E → ℂ} {φ : Fin n → ∀ a, OpenPartialHomeomorph (D a).carrier ℂ}
  (H : IsCommonSystem l i j z O u t P v φ)
  (hi : ∀ x y, i x = i y ↔ C.toGlued x = C.toGlued y)
  (hh : ∀ x ∉ range (specialPoint C), TendsToInclusion l i j h x)

include H hi hh

/-- The points away from the special points are not mapped near a node. -/
theorem eventually_notMem_node (k : Fin C.nodes) :
    ∀ᶠ a in l, ∀ x ∈ core z (1 / 2), j a (h a x) ∈ O k →
      ¬ ∀ β, ‖u k β (j a (h a x))‖ ≤ 1 / 4 := by
  have := C.compactSpace
  have hz := H.isCoordinateSystem
  have hs : ∀ x ∈ core z (1 / 2), x ∉ range (specialPoint C) := fun x hx =>
    disjoint_left.1 (hz.disjoint_core_range (by norm_num)) hx
  have hk := H.isCommonNode k
  have key := eventually_notMem_of_tendsToInclusion (O := O k) (F := fun e β => u k β e)
    (hz.isClosed_core (r := 1 / 2) (by norm_num)).isCompact (fun x hx => hh x (hs x hx))
    (isCompact_closedBall (0 : Bool → ℂ) (1 / 4)) fun w hw => ?_
  · refine key.mono fun a ha x hx hO hle => ha x hx hO ?_
    rwa [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)] at hw
  by_cases h0 : w false * w true = 0
  · obtain ⟨x', hx', hv⟩ := hk.isNodeCoordinate.exists_eq w
      (fun β => (hw β).trans (by norm_num)) h0
    refine .inr ⟨i x', ?_, fun N hN => ?_⟩
    · rintro ⟨x, hx, he⟩
      obtain rfl := eq_of_toGlued_eq (fun hb => hs x hx (range_specialPoint C ▸ .inl hb))
        ((hi _ _).1 he)
      obtain ⟨β, hβ⟩ := (H.isBranchChart k).cover x hx'
      have h1 := (H.isBranchChart k).symm_apply hβ
      rw [hv β] at h1
      have h2 := (hz.symm_mem_core_iff (s := .inl (k, β)) (by norm_num)
        ((hw β).trans (by norm_num))).1 (h1 ▸ hx)
      linarith [hw β]
    · have h1 := hk.eventually_mem x' hx' N hN
      simp only [hv] at h1
      exact h1.mono fun p hp y hy he => hp y hy fun β => congrFun he β
  · have h1 : Tendsto (fun p : α × (Bool → ℂ) => p.2 false * p.2 true) (l ×ˢ 𝓝 w)
        (𝓝 (w false * w true)) :=
      (((continuous_apply false).mul (continuous_apply true)).tendsto w).comp tendsto_snd
    refine .inl ?_
    filter_upwards [(h1.sub (hk.tendsto_zero.comp tendsto_fst)).eventually_ne (sub_ne_zero.2 h0),
      tendsto_fst.eventually hk.eventually_isNodeCoordinate] with p hp hn y hy he
    exact hp (sub_eq_zero.2 (he ▸ hn.mul_eq y hy))

/-- The points away from the special points are not mapped near a mark. -/
theorem eventually_notMem_mark (m : Fin n) :
    ∀ᶠ a in l, ∀ x ∈ core z (1 / 2), j a (h a x) ∈ P m → 1 / 3 < ‖v m (j a (h a x))‖ := by
  have := C.compactSpace
  have hz := H.isCoordinateSystem
  have hs : ∀ x ∈ core z (1 / 2), x ∉ range (specialPoint C) := fun x hx =>
    disjoint_left.1 (hz.disjoint_core_range (by norm_num)) hx
  have key := eventually_notMem_of_tendsToInclusion (O := P m) (F := v m)
    (hz.isClosed_core (r := 1 / 2) (by norm_num)).isCompact (fun x hx => hh x (hs x hx))
    (isCompact_closedBall (0 : ℂ) (1 / 3)) fun w hw => ?_
  · refine key.mono fun a ha x hx hO => ?_
    simpa only [mem_closedBall_zero_iff, not_le] using ha x hx hO
  rw [mem_closedBall_zero_iff] at hw
  have hT : w ∈ (z (.inr m)).target :=
    (hz.1 _).2.2.2 (mem_closedBall_zero_iff.2 (hw.trans (by norm_num)))
  refine .inr ⟨i ((z (.inr m)).symm w), ?_, fun N hN => ?_⟩
  · rintro ⟨x, hx, he⟩
    obtain rfl := eq_of_toGlued_eq (fun hb => hs x hx (range_specialPoint C ▸ .inl hb))
      ((hi _ _).1 he)
    linarith [(hz.symm_mem_core_iff (by norm_num) (hw.trans (by norm_num))).1 hx]
  · have h1 := (H.isCommonChart m).eventually_mem ((z (.inr m)).map_target hT) hN
    rwa [(z (.inr m)).right_inv hT] at h1

end IsCommonSystem

end StableMappingClass.Moduli
