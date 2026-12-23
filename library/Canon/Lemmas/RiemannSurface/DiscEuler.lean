/-
The Euler characteristic of the part of a branched cover of the disc over a convex set.
-/
import Canon.Lemmas.RiemannSurface.DiscBranchedCover
import Canon.Lemmas.SingularHomology.EulerBranchedCover

/-!
# Riemann–Hurwitz for covers of the disc

Let `f` be a branched cover of the closed disc of degree `d` and let `e` take a compact convex set
`C` injectively into the disc.  The part of the source over `e '' C` is a branched cover of `C`,
so its Euler characteristic is `d` less, for each point of `C`, the number of preimages missing
over it.

## Main results

* `DiscBranchedCover.IsDiscMap.eventually_exists_preimage`: a cover is open onto the disc.
* `DiscBranchedCover.IsDiscMap.eulerCharacteristic_part`: the count.
-/

open Set Metric Filter Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace DiscBranchedCover

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {f : X → ℂ}

namespace IsDiscMap

variable (hf : IsDiscMap f) (hnc : IsNowhereConstant f)
include hf hnc

/-- Near any point every nearby value in the disc is taken. -/
theorem eventually_exists_preimage (q : X) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∀ᶠ w in 𝓝 (f q), ‖w‖ ≤ 1 → ∃ p ∈ N, f p = w := by
  obtain ⟨n, hn, h⟩ := hf.exists_local_fibres hnc q
  obtain ⟨U, hUN, -, hqU, -, -, hev⟩ := h N hN
  filter_upwards [hev] with w hw hle
  by_cases hne : w = f q
  · exact ⟨q, mem_of_mem_nhds hN, hne.symm⟩
  · obtain ⟨p, hp, hpw⟩ := nonempty_of_ncard_ne_zero (by rw [(hw hle hne).1]; omega)
    exact ⟨p, hUN hp, hpw⟩

variable [CompactSpace X]

/-- Off finitely many values no preimage is missing. -/
theorem finite_missing {d : ℕ}
    (hd : ∀ w : ℂ, ‖w‖ ≤ 1 → (∀ q, f q = w → IsSimplePoint f q) → (f ⁻¹' {w}).ncard = d) :
    {w : ℂ | ‖w‖ ≤ 1 ∧ (f ⁻¹' {w}).ncard ≠ d}.Finite :=
  ((hf.finite_not_isSimplePoint hnc).image f).subset fun w hw => by
    by_contra h
    exact hw.2 (hd w hw.1 fun q hq => by_contra fun hs => h ⟨q, hs, hq⟩)

/-- **Riemann–Hurwitz over a convex set.**  The part over the image of a compact convex set has
Euler characteristic the degree less the preimages missing over it. -/
theorem eulerCharacteristic_part {d : ℕ}
    (hd : ∀ w : ℂ, ‖w‖ ≤ 1 → (∀ q, f q = w → IsSimplePoint f q) → (f ⁻¹' {w}).ncard = d)
    {C : Set ℂ} (hC : Convex ℝ C) (hCc : IsCompact C) (hCne : C.Nonempty) {e : ℂ → ℂ}
    (he : ContinuousOn e C) (hei : InjOn e C) (hle : MapsTo e C (closedBall 0 1)) :
    eulerCharacteristic ↥(f ⁻¹' (e '' C)) =
      d - ∑ᶠ w ∈ C, ((d : ℤ) - (f ⁻¹' {e w}).ncard) := by
  classical
  set Y := f ⁻¹' (e '' C)
  have : CompactSpace Y := isCompact_iff_compactSpace.1
    (((hCc.image_of_continuousOn he).isClosed).preimage hf.continuous).isCompact
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  have he' : Continuous fun c : C => (⟨e c, c, c.2, rfl⟩ : e '' C) :=
    (he.domRestrict).subtype_mk _
  let h : C ≃ₜ e '' C := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨fun a b hab => Subtype.ext (hei a.2 b.2 (congrArg Subtype.val hab)),
      fun ⟨_, c, hc, hce⟩ => ⟨⟨c, hc⟩, Subtype.ext hce⟩⟩) he'
  let G : Y → C := fun y => h.symm ⟨f y, y.2⟩
  have hG : Continuous G :=
    h.symm.continuous.comp ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
  have hGf : ∀ y : Y, e (G y : ℂ) = f y := fun y =>
    congrArg Subtype.val (h.apply_symm_apply ⟨f y, y.2⟩)
  have hGw : ∀ (w : C) (y : Y), G y = w ↔ f y = e w := fun w y =>
    ⟨fun hy => by rw [← hy, hGf], fun hy => Subtype.ext (hei (G y).2 w.2 (by rw [hGf, hy]))⟩
  have hfibre : ∀ w ∈ C, {y : Y | (G y : ℂ) = w}.ncard = (f ⁻¹' {e w}).ncard := fun w hw => by
    rw [← ncard_image_of_injective _ Subtype.val_injective]
    refine congrArg ncard (ext fun q => ⟨?_, fun hq => ?_⟩)
    · rintro ⟨y, hy, rfl⟩
      exact (hGw ⟨w, hw⟩ y).1 (Subtype.ext hy)
    · exact ⟨⟨q, w, hw, (mem_singleton_iff.1 hq).symm⟩,
        congrArg Subtype.val ((hGw ⟨w, hw⟩ ⟨q, _⟩).2 (mem_singleton_iff.1 hq)), rfl⟩
  have hfin : ∀ w : ℂ, {y : Y | (G y : ℂ) = w}.Finite := fun w =>
    ((hf.finite_fibre hnc (e w)).preimage Subtype.val_injective.injOn).subset fun y hy => by
      show f y = e w
      rw [← hGf, show (G y : ℂ) = w from hy]
  have hopen : IsOpenMap G := isOpenMap_iff_nhds_le.2 fun y => by
    refine le_map fun W hW => ?_
    obtain ⟨N, hN, hNW⟩ := (mem_nhds_subtype Y y W).1 hW
    have ht : Tendsto (fun c : C => e c) (𝓝 (G y)) (𝓝 (f y)) := by
      rw [← hGf]
      exact (continuous_subtype_val.comp he').continuousAt
    filter_upwards [ht.eventually (hf.eventually_exists_preimage hnc y hN)] with c hc
    obtain ⟨p, hp, hpc⟩ := hc (mem_closedBall_zero_iff.1 (hle c.2))
    exact ⟨⟨p, c, c.2, hpc.symm⟩, hNW hp, (hGw c _).2 hpc⟩
  have hS : {w ∈ C | ∃ q, f q = e w ∧ ¬ IsSimplePoint f q}.Finite := by
    refine Finite.of_finite_image
      (((hf.finite_not_isSimplePoint hnc).image f).subset ?_) (hei.mono fun w hw => hw.1)
    rintro _ ⟨w, ⟨-, q, hq, hs⟩, rfl⟩
    exact ⟨q, hs, hq⟩
  set B := hS.toFinset
  have hsimple : ∀ w ∈ C, w ∉ B → ∀ q, f q = e w → IsSimplePoint f q := fun w hw hwB q hq =>
    by_contra fun hs => hwB (hS.mem_toFinset.2 ⟨hw, q, hq, hs⟩)
  have hloc : IsLocalHomeomorphOn G {y | (G y : ℂ) ∉ B} := by
    refine (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 fun y hy => ?_
    obtain ⟨U, hU, hinj⟩ := hsimple _ (G y).2 hy y (hGf y).symm
    obtain ⟨V, hVU, hV, hyV⟩ := _root_.mem_nhds_iff.1
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU : Subtype.val ⁻¹' U ∈ 𝓝 y)
    refine ⟨V, hV.mem_nhds hyV, .of_continuous_injective_isOpenMap
      (hG.comp continuous_subtype_val) (fun a b hab => ?_) (hopen.comp hV.isOpenMap_subtype_val)⟩
    exact Subtype.ext (Subtype.ext (hinj (hVU a.2) (hVU b.2) (by
      rw [← hGf, ← hGf]; exact congrArg (fun c : C => e c) hab)))
  rw [eulerCharacteristic_of_branchedCover hC hCne hG
    (fun w hw => ((hS.mem_toFinset.1 (Finset.mem_coe.1 hw))).1) hloc hfin fun w hw hwB => by
      rw [hfibre w hw]
      exact hd _ (mem_closedBall_zero_iff.1 (hle hw)) (hsimple w hw hwB),
    finsum_mem_eq_sum_of_subset _ (s := C) (t := B)]
  · exact congrArg _ (Finset.sum_congr rfl fun w hw => by rw [hfibre w (hS.mem_toFinset.1 hw).1])
  · rintro w ⟨hw, hne⟩
    refine Finset.mem_coe.2 (by_contra fun hwB => hne ?_)
    show (d : ℤ) - (f ⁻¹' {e w}).ncard = 0
    rw [hd _ (mem_closedBall_zero_iff.1 (hle hw)) (hsimple w hw hwB), sub_self]
  · exact fun w hw => (hS.mem_toFinset.1 (Finset.mem_coe.1 hw)).1

end IsDiscMap

end DiscBranchedCover
