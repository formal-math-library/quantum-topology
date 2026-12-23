/-
The sheets of a branched cover of the disc over a convex set without branch values.
-/
import Canon.Lemmas.RiemannSurface.DiscBranchedCover
import Canon.Lemmas.RiemannSurface.DoubleCoverRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Sheets over a convex set without branch values

Where a fibre of a branched cover of the closed disc has as many points as the degree, the cover
is near each of them a homeomorphism onto a neighbourhood in the closed disc.  Over the image of
a convex set on which all fibres are such, it therefore consists of as many continuous sections as
its degree.

## Main results

* `DiscBranchedCover.IsDiscMap.exists_injOn_of_ncard_eq`: near a point of a full fibre.
* `DiscBranchedCover.IsDiscMap.exists_sections`: the sheets.
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace DiscBranchedCover

namespace IsDiscMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {f : X → ℂ}
  (hf : IsDiscMap f) (hnc : IsNowhereConstant f) {d : ℕ}
  (hd : ∀ w : ℂ, ‖w‖ ≤ 1 → (f ⁻¹' {w}).ncard ≤ d)
include hf hnc hd

/-- Near a point of a fibre with as many points as the degree the cover is injective and takes
all nearby points of the disc. -/
theorem exists_injOn_of_ncard_eq {q : X} (hq : (f ⁻¹' {f q}).ncard = d) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ InjOn f U ∧
      ∀ᶠ w in 𝓝 (f q), ‖w‖ ≤ 1 → ∃ p ∈ U, f p = w := by
  classical
  set F := (hf.finite_fibre hnc (f q)).toFinset with hF
  have hmem : ∀ p, p ∈ F ↔ f p = f q := fun p => by simp [hF]
  obtain ⟨O, hO, hdisj⟩ := (hf.finite_fibre hnc (f q)).t2_separation
  choose deg hdeg0 hdeg using fun p => hf.exists_local_fibres hnc p
  choose U hUsub hUo hpU _ hUinj hUev using fun p =>
    hdeg p (if p = q then N ∩ O p else O p) (by
      split_ifs with h
      · exact inter_mem (h ▸ hN) ((hO p).2.mem_nhds (hO p).1)
      · exact (hO p).2.mem_nhds (hO p).1)
  have hUO : ∀ p, U p ⊆ O p := fun p => (hUsub p).trans (by split_ifs <;> simp)
  have hev : ∀ᶠ w in 𝓝 (f q), ∀ p ∈ F, ‖w‖ ≤ 1 → w ≠ f q →
      {r ∈ U p | f r = w}.ncard = deg p := (eventually_all_finset F).2 fun p hp => by
    rw [← (hmem p).1 hp]
    filter_upwards [hUev p] with w hw h1 h2 using (hw h1 h2).1
  obtain ⟨w, hw, hw1, hw2⟩ := exists_ne_of_eventually (hf.norm_le q) hev
  have hone : ∀ p ∈ F, deg p = 1 := by
    have hcard : F.card = d := by rw [← hq, ncard_eq_toFinset_card _ (hf.finite_fibre hnc _)]
    have hsum : ∑ p ∈ F, deg p ≤ F.card := by
      rw [hcard]
      refine le_trans (le_of_eq ?_) (hd w hw1)
      have hfib : (⋃ p : F, {r ∈ U p | f r = w}).ncard = ∑ p : F, deg p := by
        rw [ncard_iUnion_of_finite (fun p => (hf.finite_fibre hnc w).subset fun r hr => hr.2)
          (fun p p' hpp => ?_), finsum_eq_sum_of_fintype]
        · exact Finset.sum_congr rfl fun p _ => hw p.1 p.2 hw1 hw2
        · exact (hdisj ((Finite.mem_toFinset _).1 p.2) ((Finite.mem_toFinset _).1 p'.2)
            (Subtype.coe_ne_coe.2 hpp)).mono (fun r hr => hUO _ hr.1) fun r hr => hUO _ hr.1
      rw [← Finset.sum_coe_sort, ← hfib]
      refine le_antisymm (ncard_le_ncard (fun r hr => ?_) (hf.finite_fibre hnc w))
        (le_trans (hd w hw1) ?_)
      · obtain ⟨p, hp⟩ := mem_iUnion.1 hr
        exact hp.2
      · rw [hfib, ← hcard, ← Fintype.card_coe F, ← Finset.card_univ, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun p _ => hdeg0 p.1
    rw [Finset.card_eq_sum_ones] at hsum
    intro p hp
    by_contra hne
    exact hsum.not_gt (Finset.sum_lt_sum (fun r _ => hdeg0 r)
      ⟨p, hp, lt_of_le_of_ne (hdeg0 p) (Ne.symm hne)⟩)
  have hqF : q ∈ F := (hmem q).2 rfl
  refine ⟨U q, fun r hr => ?_, hUo q, hpU q, hUinj q (hone q hqF), ?_⟩
  · have := hUsub q hr
    rw [if_pos rfl] at this
    exact this.1
  filter_upwards [hev] with w hw hwle
  rcases eq_or_ne w (f q) with rfl | hne
  · exact ⟨q, hpU q, rfl⟩
  · obtain ⟨r, hr, hrw⟩ := nonempty_of_ncard_ne_zero (s := {r ∈ U q | f r = w})
      (by rw [hw q hqF hwle hne, hone q hqF]; exact one_ne_zero)
    exact ⟨r, hr, hrw⟩

/-- **The sheets over a convex set.** -/
theorem exists_sections {C : Set ℂ} (hC : Convex ℝ C) (hCne : C.Nonempty) {g : ℂ → ℂ}
    (hg : ContinuousOn g C) (hg1 : ∀ w ∈ C, ‖g w‖ ≤ 1)
    (hfull : ∀ w ∈ C, (f ⁻¹' {g w}).ncard = d) :
    ∃ S : Fin d → ℂ → X, (∀ i, ContinuousOn (S i) C) ∧ (∀ i, ∀ w ∈ C, f (S i w) = g w) ∧
      (∀ w ∈ C, Function.Injective fun i => S i w) ∧
      ∀ w ∈ C, ∀ q, f q = g w → ∃ i, S i w = q := by
  classical
  obtain ⟨w₀, hw₀⟩ := hCne
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun w _ i => i.elim0,
      fun w hw q hq => ?_⟩
    have := hfull w hw
    rw [ncard_eq_zero (hf.finite_fibre hnc _)] at this
    exact absurd (show q ∈ f ⁻¹' {g w} from hq) (by simp [this])
  set π' : ↥(f ⁻¹' (g '' C)) → ↥(g '' C) := fun p => ⟨f p, p.2⟩
  have hπc : Continuous π' := (hf.continuous.comp continuous_subtype_val).subtype_mk _
  have hkey : ∀ p : ↥(f ⁻¹' (g '' C)), ∀ N ∈ 𝓝 (p : X), ∃ U ⊆ N, IsOpen U ∧ (p : X) ∈ U ∧
      InjOn f U ∧ ∀ᶠ w in 𝓝 (f p), ‖w‖ ≤ 1 → ∃ r ∈ U, f r = w := fun p N hN => by
    obtain ⟨w, hw, hwe⟩ := p.2
    exact hf.exists_injOn_of_ncard_eq hnc hd (hwe ▸ hfull w hw) hN
  have hπo : IsOpenMap π' := by
    rw [isOpenMap_iff_nhds_le]
    intro p
    rw [le_map_iff]
    intro W hW
    rw [nhds_subtype_eq_comap, mem_comap] at hW
    obtain ⟨N, hN, hNW⟩ := hW
    obtain ⟨U, hUN, -, -, -, hev⟩ := hkey p N hN
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with y hy
    obtain ⟨_, w, hw, rfl⟩ := y
    obtain ⟨r, hr, hrw⟩ := hy (hg1 w hw)
    exact ⟨⟨r, w, hw, hrw.symm⟩, hNW (hUN hr), Subtype.ext hrw⟩
  have hloc : IsLocalHomeomorph π' := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun p => ?_
    obtain ⟨U, -, hUo, hpU, hinj, -⟩ := hkey p univ univ_mem
    exact ⟨_, (hUo.preimage continuous_subtype_val).mem_nhds hpU,
      IsOpenEmbedding.of_continuous_injective_isOpenMap (hπc.comp continuous_subtype_val)
        (fun a b h => Subtype.ext (Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h))))
        (hπo.comp (hUo.preimage continuous_subtype_val).isOpenMap_subtype_val)⟩
  have hcount : ∀ y, (π' ⁻¹' {y}).ncard = d := fun y => by
    obtain ⟨y, w, hw, rfl⟩ := y
    rw [← hfull w hw, ← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext r
    exact ⟨fun ⟨p, hp, hpr⟩ => hpr ▸ congrArg Subtype.val hp,
      fun hr => ⟨⟨r, w, hw, hr.symm⟩, Subtype.ext hr, rfl⟩⟩
  have hcov := DoubleCover.isCoveringMap_of_forall_ncard_eq hloc hd0 hcount
  have := hC.contractibleSpace ⟨w₀, hw₀⟩
  have := hC.locallyPathConnectedSpace
  set gC : C(C, ↥(g '' C)) := ⟨fun w => ⟨g w, mem_image_of_mem g w.2⟩,
    (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩
  have hfin : (π' ⁻¹' {gC ⟨w₀, hw₀⟩}).Finite := finite_of_ncard_pos (by rw [hcount]; exact hd0)
  have := hfin.to_subtype
  set eqv : Fin d ≃ π' ⁻¹' {gC ⟨w₀, hw₀⟩} :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hcount])).symm
  choose L hL using fun i : Fin d =>
    (hcov.existsUnique_continuousMap_lifts gC ⟨w₀, hw₀⟩ (eqv i).1 (eqv i).2).exists
  have hLf : ∀ i (w : C), f (L i w) = g w := fun i w =>
    congrArg Subtype.val (congrFun (hL i).2 w)
  have hinj : ∀ w : C, Function.Injective fun i => L i w := fun w i j hij => by
    have := congrFun (hcov.eq_of_comp_eq (L i).continuous (L j).continuous
      ((hL i).2.trans (hL j).2.symm) w hij) ⟨w₀, hw₀⟩
    rw [(hL i).1, (hL j).1] at this
    exact eqv.injective (Subtype.ext this)
  refine ⟨fun i w => if hw : w ∈ C then (L i ⟨w, hw⟩ : X) else L i ⟨w₀, hw₀⟩, fun i => ?_,
    fun i w hw => ?_, fun w hw i j hij => hinj ⟨w, hw⟩ (Subtype.ext ?_), fun w hw q hq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp (L i).continuous using 1
    ext w
    simp [Set.domRestrict, w.2]
  · simp only [dif_pos hw]
    exact hLf i _
  · simpa only [dif_pos hw] using hij
  · have := finite_of_ncard_pos (s := π' ⁻¹' {gC ⟨w, hw⟩}) (by rw [hcount]; exact hd0)
    have := this.to_subtype
    obtain ⟨i, hi⟩ := (Function.Injective.bijective_of_nat_card_le
      (f := fun i => (⟨L i ⟨w, hw⟩, congrFun (hL i).2 ⟨w, hw⟩⟩ : π' ⁻¹' {gC ⟨w, hw⟩}))
      (fun i j h => hinj ⟨w, hw⟩ (congrArg Subtype.val h))
      (by rw [Nat.card_coe_set_eq, hcount, Nat.card_fin])).2
      ⟨⟨q, w, hw, hq.symm⟩, Subtype.ext hq⟩
    refine ⟨i, ?_⟩
    simp only [dif_pos hw]
    exact congrArg (Subtype.val ∘ Subtype.val) hi

end IsDiscMap

end DiscBranchedCover
