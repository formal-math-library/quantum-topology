/-
Two systems of coordinates on one window that agree near its boundary differ by a homeomorphism of
the manifold.
-/
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Published5.EdgeCut

/-!
# Two systems of coordinates on one window

Two injective open maps with the same image, which agree outside a compact set, differ by a
homeomorphism of the target that is the identity outside the image of the compact set.  This applies
to the two systems of coordinates in the cut of an edge of a clasper, `Published5.IsEdgeCut`.

## Main results

* `Published5.exists_homeomorph_of_eqOn`: the homeomorphism for two such maps.
* `Published5.IsWindowChart.exists_homeomorph`: the one for two systems of coordinates.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published5

section maps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {W K : Set X} {κ κ' : X → Y}

/-- The map which is `κ ∘ κ'⁻¹` on the common image of `W` and the identity elsewhere. -/
private noncomputable def change (W : Set X) (κ κ' : X → Y) : Y → Y :=
  extend (W.domRestrict κ') (W.domRestrict κ) id

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem change_apply (h : InjOn κ' W) {p : X} (hp : p ∈ W) : change W κ κ' (κ' p) = κ p :=
  (injOn_iff_injective.1 h).extend_apply (W.domRestrict κ) id ⟨p, hp⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem change_of_notMem {y : Y} (hy : y ∉ κ' '' W) : change W κ κ' y = y :=
  extend_apply' _ _ _ fun ⟨p, h⟩ => hy ⟨p, p.2, h⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem change_eq_self (h : InjOn κ' W) (heq : EqOn κ κ' (W \ K)) {y : Y}
    (hy : y ∉ κ' '' K) : change W κ κ' y = y := by
  by_cases hW : y ∈ κ' '' W
  · obtain ⟨p, hp, rfl⟩ := hW
    rw [change_apply h hp, heq ⟨hp, fun h => hy (mem_image_of_mem _ h)⟩]
  · exact change_of_notMem hW

private theorem continuous_change [T2Space Y] (hκ : ContinuousOn κ W) (hκ' : ContinuousOn κ' W)
    (h : InjOn κ' W) (hW : IsOpen W) (ho : ∀ U ⊆ W, IsOpen U → IsOpen (κ' '' U)) (hK : IsCompact K)
    (hKW : K ⊆ W) (heq : EqOn κ κ' (W \ K)) : Continuous (change W κ κ') := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ κ' '' W
  · obtain ⟨p, hp, rfl⟩ := hy
    intro s hs
    rw [change_apply h hp] at hs
    obtain ⟨U, hUs, hU, hpU⟩ := mem_nhds_iff.1
      (inter_mem ((hκ.continuousAt (hW.mem_nhds hp)).preimage_mem_nhds hs) (hW.mem_nhds hp))
    refine mem_map.2 (mem_of_superset
      ((ho U (fun q hq => (hUs hq).2) hU).mem_nhds (mem_image_of_mem _ hpU)) ?_)
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_preimage, change_apply h (hUs hq).2]
    exact (hUs hq).1
  · have hcl : IsClosed (κ' '' K) := (hK.image_of_continuousOn (hκ'.mono hKW)).isClosed
    refine continuousAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds fun h => hy (image_mono hKW h)] with z hz
    exact change_eq_self h heq hz

/-- Two injective open maps on an open set `W` with the same image, which agree outside a compact
subset `K` of `W`, differ by a homeomorphism that is the identity outside the image of `K`. -/
theorem exists_homeomorph_of_eqOn [T2Space Y] (hκ : ContinuousOn κ W) (hκ' : ContinuousOn κ' W)
    (h : InjOn κ W) (h' : InjOn κ' W) (hW : IsOpen W) (ho : ∀ U ⊆ W, IsOpen U → IsOpen (κ '' U))
    (ho' : ∀ U ⊆ W, IsOpen U → IsOpen (κ' '' U)) (him : κ '' W = κ' '' W) (hK : IsCompact K)
    (hKW : K ⊆ W) (heq : EqOn κ κ' (W \ K)) :
    ∃ Φ : Y ≃ₜ Y, (∀ p ∈ W, Φ (κ' p) = κ p) ∧ ∀ y ∉ κ '' K, Φ y = y := by
  have inv : ∀ {a b : X → Y}, InjOn a W → InjOn b W → a '' W = b '' W →
      LeftInverse (change W a b) (change W b a) := fun {a b} ha hb hab y => by
    by_cases hy : y ∈ a '' W
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [change_apply ha hp, change_apply hb hp]
    · rw [change_of_notMem hy, change_of_notMem (hab ▸ hy)]
  let Φ : Y ≃ₜ Y :=
    { toFun := change W κ κ'
      invFun := change W κ' κ
      left_inv := inv h' h him.symm
      right_inv := inv h h' him
      continuous_toFun := continuous_change hκ hκ' h' hW ho' hK hKW heq
      continuous_invFun := continuous_change hκ' hκ h hW ho hK hKW heq.symm }
  refine ⟨Φ, fun p hp => change_apply h' hp, fun y hy => ?_⟩
  refine Φ.symm.injective ?_
  rw [Φ.symm_apply_apply]
  exact (change_eq_self h heq.symm hy).symm

end maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Coordinates on a window map open subsets of it to open sets. -/
theorem IsWindowChart.isOpen_image {κ : ℝ × ℂ → M} (h : IsWindowChart o κ) {U : Set (ℝ × ℂ)}
    (hU : U ⊆ cutWindow) (ho : IsOpen U) : IsOpen (κ '' U) :=
  Manifold.isOpen_image_of_preservesAt _ o ho
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (h.1.mono hU) fun p hp => h.2.2 p (hU hp)

/-- Two systems of coordinates on one window, which agree outside a compact part of it, differ by a
homeomorphism of the manifold that is the identity outside this part. -/
theorem IsWindowChart.exists_homeomorph [T2Space M] {κ κ' : ℝ × ℂ → M} (h : IsWindowChart o κ)
    (h' : IsWindowChart o κ') (him : κ '' cutWindow = κ' '' cutWindow) {K : Set (ℝ × ℂ)}
    (hK : IsCompact K) (hKW : K ⊆ cutWindow) (heq : EqOn κ κ' (cutWindow \ K)) :
    ∃ Φ : M ≃ₜ M, (∀ S ⊆ cutWindow, Φ '' (κ' '' S) = κ '' S) ∧ ∀ x ∉ κ '' K, Φ x = x := by
  have hW : IsOpen cutWindow := by
    have h1 : Continuous fun p : ℝ × ℂ => |p.1| := by fun_prop
    have h2 : Continuous fun p : ℝ × ℂ => |p.2.re| := by fun_prop
    have h3 : Continuous fun p : ℝ × ℂ => |p.2.im| := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter
      ((isOpen_lt h2 continuous_const).inter (isOpen_lt h3 continuous_const))
  obtain ⟨Φ, hΦ, hΦK⟩ := exists_homeomorph_of_eqOn h.1.continuousOn h'.1.continuousOn h.2.1 h'.2.1
    hW (fun _ => h.isOpen_image) (fun _ => h'.isOpen_image) him hK hKW heq
  refine ⟨Φ, fun S hS => ?_, hΦK⟩
  rw [image_image]
  exact image_congr fun p hp => hΦ p (hS hp)

end Published5
