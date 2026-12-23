/-
A finger move in a space maps loops onto loops and makes two meridians commute.
-/
import Canon.Lemmas.SimplyConnectedFour.Position.FingerBox
import Canon.Lemmas.SimplyConnectedFour.Position.FingerCommute

/-!
# A finger move and the fundamental group of the complement

A finger chart for closed sets `A`, `B`, `B'` is an open embedding of `ℂ × ℂ` in which they are the
two planes and the pushed plane, `B'` being `B` outside the image of the box.  The complements of
`A ∪ B` and `A ∪ B'` then share the complement of the box; its fundamental group is that of the
first and maps onto that of the second.

## Main results

* `SimplyConnectedFour.Finger.IsFingerChart.exists_surjective_hom`: the homomorphism from the
  fundamental group before the move onto the one after it, under which the two meridians at the
  finger get commuting images.
-/

open Set Topology FundamentalGroup

noncomputable section

namespace SimplyConnectedFour

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Surjectivity and injectivity on loops do not depend on the base point. -/
theorem map_bijective_of_path (f : C(X, Y)) {x y : X} (p : Path x y) :
    (Function.Injective (map f x) → Function.Injective (map f y)) ∧
      (Function.Surjective (map f x) → Function.Surjective (map f y)) := by
  have h := fun g => map_fundamentalGroupMulEquivOfPath f p g
  have e : (fun g => map f y (fundamentalGroupMulEquivOfPath p g)) =
      fun g => fundamentalGroupMulEquivOfPath (p.map f.continuous) (map f x g) := funext h
  refine ⟨fun hi g₁ g₂ hg => ?_, fun hs g => ?_⟩
  · obtain ⟨a₁, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective g₁
    obtain ⟨a₂, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective g₂
    rw [h, h] at hg
    exact congrArg _ (hi ((fundamentalGroupMulEquivOfPath (p.map f.continuous)).injective hg))
  · obtain ⟨c, rfl⟩ := (fundamentalGroupMulEquivOfPath (p.map f.continuous)).surjective g
    obtain ⟨a, rfl⟩ := hs c
    exact ⟨_, congrFun e a⟩

/-- An embedding carries the inclusion of two sets to that of their images. -/
theorem map_inclusion_image {e : X → Y} (he : IsEmbedding e) {S T : Set X} (hST : S ⊆ T)
    {S' T' : Set Y} (hS' : S' = e '' S) (hT' : T' = e '' T) (hST' : S' ⊆ T') {x : X} (hx : x ∈ S)
    (hx' : e x ∈ S') :
    (Function.Bijective (map (ContinuousMap.inclusion hST) ⟨x, hx⟩) →
        Function.Bijective (map (ContinuousMap.inclusion hST') ⟨e x, hx'⟩)) ∧
      (Function.Surjective (map (ContinuousMap.inclusion hST) ⟨x, hx⟩) →
        Function.Surjective (map (ContinuousMap.inclusion hST') ⟨e x, hx'⟩)) := by
  subst hS' hT'
  let hS : S ≃ₜ e '' S := he.homeomorphImage S
  let hT : T ≃ₜ e '' T := he.homeomorphImage T
  have sq : (fun g => map (ContinuousMap.inclusion hST') _ (map (hS : C(S, e '' S)) ⟨x, hx⟩ g)) =
      fun g => map (hT : C(T, e '' T)) _ (map (ContinuousMap.inclusion hST) ⟨x, hx⟩ g) :=
    funext fun g => by
      induction g using Quotient.inductionOn with
      | _ l => rfl
  have bS := map_homeomorph_bijective hS ⟨x, hx⟩
  have bT := map_homeomorph_bijective hT (ContinuousMap.inclusion hST ⟨x, hx⟩)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (Function.Bijective.of_comp_iff _ bS).1 ?_
    exact (congrArg Function.Bijective sq).mpr (bT.comp h)
  · refine Function.Surjective.of_comp (g := map (hS : C(S, e '' S)) ⟨x, hx⟩) ?_
    exact (congrArg Function.Surjective sq).mpr (bT.2.comp h)

/-- An open set with connected meet with a connected open set is connected when the union is. -/
theorem isConnected_of_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : IsConnected (U ∩ V)) (h : IsPreconnected (U ∪ V)) : IsConnected U := by
  refine ⟨hUV.1.mono inter_subset_left, fun u v hu hv hUuv hUu hUv => ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  wlog hmeet : U ∩ V ⊆ u generalizing u v
  · refine this v u hv hu (union_comm u v ▸ hUuv) hUv hUu (by rwa [inter_comm v u]) ?_
    intro y hy
    by_contra hyv
    obtain ⟨w, hw, hwu⟩ := not_subset.1 hmeet
    obtain ⟨z, hz, hzuv⟩ := hUV.2 u v hu hv (fun a ha => hUuv ha.1)
      ⟨y, hy, (hUuv hy.1).resolve_right hyv⟩ ⟨w, hw, (hUuv hw.1).resolve_left hwu⟩
    exact hne.subset ⟨hz.1, hzuv⟩
  obtain ⟨z, hz, hzv⟩ := hUv
  obtain ⟨w, hw⟩ := hUV.1
  have hwu := hmeet hw
  obtain ⟨y, hy, hy1, hy2⟩ := h ((u ∩ U) ∪ V) (v ∩ U) ((hu.inter hU).union hV) (hv.inter hU)
    (by
      rintro y (hy | hy)
      · exact (hUuv hy).elim (fun h1 => Or.inl (Or.inl ⟨h1, hy⟩)) fun h2 => Or.inr ⟨h2, hy⟩
      · exact Or.inl (Or.inr hy))
    ⟨w, Or.inl hw.1, Or.inr hw.2⟩ ⟨z, Or.inl hz, hzv, hz⟩
  rcases hy1 with hy1 | hy1
  · exact hne.subset ⟨hy2.2, hy1.1, hy2.1⟩
  · exact hne.subset ⟨hy2.2, hmeet ⟨hy2.2, hy1⟩, hy2.1⟩

namespace Finger

variable {M : Type*} [TopologicalSpace M] {A B B' : Set M} {k : ℝ → ℝ → ℝ} {e : ℂ × ℂ → M}

/-- A finger chart: `A`, `B` and `B'` are the two planes and the pushed plane in it, and `B'` is
`B` outside the image of the box. -/
structure IsFingerChart (A B B' : Set M) (k : ℝ → ℝ → ℝ) (e : ℂ × ℂ → M) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  isProfile : IsProfile k
  eq_neg_one : ∀ y, |y| ≤ 1 / 2 → k y 0 = -1
  mem_fst : ∀ z, e z ∈ A ↔ z.1 = 0
  mem_snd : ∀ z, e z ∈ B ↔ z.2.re = 0 ∧ z.1.re = 1
  mem_pushed : ∀ z, e z ∈ B' ↔ z.2.re = 0 ∧ z.1.re = k z.1.im z.2.im
  mem_iff_of_notMem : ∀ x ∉ e '' box, (x ∈ B' ↔ x ∈ B)

/-- The complement of both surfaces away from the box. -/
def outside (A B : Set M) (e : ℂ × ℂ → M) : Set M := (A ∪ B)ᶜ \ e '' box

theorem IsFingerChart.outside_eq (h : IsFingerChart A B B' k e) :
    outside A B' e = outside A B e := by
  refine Set.ext fun x => and_congr_left fun hx => ?_
  show ¬(x ∈ A ∨ x ∈ B') ↔ ¬(x ∈ A ∨ x ∈ B)
  rw [h.mem_iff_of_notMem x hx]

theorem IsFingerChart.outside_subset (h : IsFingerChart A B B' k e) :
    outside A B e ⊆ (A ∪ B')ᶜ :=
  h.outside_eq ▸ sdiff_subset

theorem IsFingerChart.preimage_snd (h : IsFingerChart A B B' k e) :
    e ⁻¹' (A ∪ B)ᶜ = offPlanes fun _ _ => 1 := by
  ext z
  simp [offPlanes, h.mem_fst, h.mem_snd]

theorem IsFingerChart.preimage_pushed (h : IsFingerChart A B B' k e) :
    e ⁻¹' (A ∪ B')ᶜ = offPlanes k := by
  ext z
  simp [offPlanes, h.mem_fst, h.mem_pushed]

theorem IsFingerChart.image_offBox_subset (h : IsFingerChart A B B' k e) :
    e '' offBox ⊆ outside A B e := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨h.preimage_snd.superset hz.1, fun ⟨w, hw, he⟩ =>
    hz.2 (h.isOpenEmbedding.injective he ▸ hw)⟩

/-- The chart on the outside of the box. -/
def IsFingerChart.outsideMap (h : IsFingerChart A B B' k e) : C(offBox, outside A B e) :=
  ⟨fun z => ⟨e z, h.image_offBox_subset (mem_image_of_mem e z.2)⟩,
    (h.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Off the box the complement and the image of the planes' complement meet in that of the
outside of the box. -/
theorem IsFingerChart.outside_inter (h : IsFingerChart A B B' k e) {l : ℝ → ℝ → ℝ}
    {B₁ : Set M} (hl : IsProfile l) (hB₁ : e ⁻¹' (A ∪ B₁)ᶜ = offPlanes l)
    (hout : outside A B₁ e = outside A B e) :
    outside A B e ∩ e '' offPlanes l = e '' offBox ∧
      outside A B e ∪ e '' offPlanes l = (A ∪ B₁)ᶜ := by
  refine ⟨Subset.antisymm ?_ fun x hx => ⟨h.image_offBox_subset hx,
    image_mono hl.offBox_subset hx⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨hx, z, hz, rfl⟩
    exact mem_image_of_mem e (hl.offPlanes_diff_box ▸ ⟨hz, fun hb => hx.2 (mem_image_of_mem e hb)⟩)
  · rintro x (hx | ⟨z, hz, rfl⟩)
    · exact (hout ▸ hx : x ∈ outside A B₁ e).1
    · exact hB₁.superset hz
  · intro x hx
    by_cases hb : x ∈ e '' box
    · obtain ⟨z, hz, rfl⟩ := hb
      exact Or.inr (mem_image_of_mem e (hB₁.subset hx))
    · exact Or.inl (hout ▸ ⟨hx, hb⟩)

/-- **The finger move.**  The loops of the complement before the move map onto those after it,
compatibly with the inclusions of the complement of the box, and the meridians at the finger get
commuting images. -/
theorem IsFingerChart.exists_surjective_hom [T2Space M] [LocallyPathConnectedSpace M]
    (h : IsFingerChart A B B' k e) (hA : IsClosed A) (hB : IsClosed B)
    (hC : IsPathConnected (A ∪ B)ᶜ) :
    let x := h.outsideMap ⟨_, corner_mem⟩
    IsPathConnected (outside A B e) ∧ IsPathConnected (A ∪ B')ᶜ ∧
      Function.Bijective (map (ContinuousMap.inclusion
        (sdiff_subset : outside A B e ⊆ (A ∪ B)ᶜ)) x) ∧
      ∃ φ : FundamentalGroup ↥(A ∪ B)ᶜ ⟨x.1, x.2.1⟩ →*
          FundamentalGroup ↥(A ∪ B')ᶜ ⟨x.1, h.outside_subset x.2⟩,
        Function.Surjective φ ∧
        (∀ g, φ (map (ContinuousMap.inclusion sdiff_subset) x g) =
          map (ContinuousMap.inclusion h.outside_subset) x g) ∧
        Commute
          (φ (map ((ContinuousMap.inclusion sdiff_subset).comp h.outsideMap) ⟨_, corner_mem⟩
            (fromPath (Path.Homotopic.Quotient.mk meridianFst))))
          (φ (map ((ContinuousMap.inclusion sdiff_subset).comp h.outsideMap) ⟨_, corner_mem⟩
            (fromPath (Path.Homotopic.Quotient.mk meridianSnd)))) := by
  intro x
  have he := h.isOpenEmbedding
  have hbox : IsClosed (e '' box) := (isCompact_box.image he.continuous).isClosed
  have hUo : IsOpen (outside A B e) := ((hA.union hB).isOpen_compl).sdiff hbox
  have hbase : pt (1 / 2) 5 5 5 ∈ offBox :=
    ⟨⟨by simp [pt, Complex.ext_iff], fun h => absurd h (by simp [pt])⟩,
      fun h => absurd h.2.2.2 (by norm_num [pt])⟩
  obtain ⟨hVc, hVs⟩ := h.isProfile.surjective_offBox hbase
  obtain ⟨hV1c, -⟩ := isProfile_one.surjective_offBox hbase
  have hb1 := bijective_offBox hbase
  let γ := (isPathConnected_offBox.joinedIn _ hbase _ corner_mem)
  let γ' : Path (⟨_, hbase⟩ : offBox) ⟨_, corner_mem⟩ :=
    { toFun := fun t => ⟨γ.somePath t, γ.somePath_mem t⟩
      continuous_toFun := γ.somePath.continuous.subtype_mk _
      source' := Subtype.ext γ.somePath.source
      target' := Subtype.ext γ.somePath.target }
  have hb1' : Function.Bijective
      (map (ContinuousMap.inclusion isProfile_one.offBox_subset) ⟨_, corner_mem⟩) :=
    ⟨(map_bijective_of_path _ γ').1 hb1.1, (map_bijective_of_path _ γ').2 hb1.2⟩
  have hVs' := (map_bijective_of_path _ γ').2 hVs
  obtain ⟨hi1, hu1⟩ := h.outside_inter isProfile_one h.preimage_snd rfl
  obtain ⟨hi2, hu2⟩ := h.outside_inter h.isProfile h.preimage_pushed h.outside_eq
  have hM : IsPathConnected (e '' offBox) := isPathConnected_offBox.image he.continuous
  have hV1 : IsPathConnected (e '' offPlanes fun _ _ => 1) := hV1c.image he.continuous
  have hV1o : IsOpen (e '' offPlanes fun _ _ => 1) :=
    he.isOpenMap _ isProfile_one.isOpen_offPlanes
  have hV2o : IsOpen (e '' offPlanes k) := he.isOpenMap _ h.isProfile.isOpen_offPlanes
  have hUc : IsPathConnected (outside A B e) :=
    hUo.isConnected_iff_isPathConnected.1 (isConnected_of_union hUo hV1o
      (hi1 ▸ hM.isConnected)
      (hu1.symm ▸ hC.isConnected.isPreconnected))
  have hcU : e (pt (1 / 2) 0 1 5) ∈ outside A B e := x.2
  have k1 := bijective_inclusion_union hUo hV1o hUc hV1 (hi1 ▸ hM) hcU
    (mem_image_of_mem e (isProfile_one.offBox_subset corner_mem))
    ((map_inclusion_image he.isEmbedding isProfile_one.offBox_subset hi1 rfl _ corner_mem
      _).1 hb1')
  have k2 := surjective_inclusion_union hUo hV2o hUc (hVc.image he.continuous) (hi2 ▸ hM) hcU
    (mem_image_of_mem e (h.isProfile.offBox_subset corner_mem))
    ((map_inclusion_image he.isEmbedding h.isProfile.offBox_subset hi2 rfl _ corner_mem _).2
      hVs')
  have hC' : IsPathConnected (A ∪ B')ᶜ := hu2 ▸ hUc.union (hVc.image he.continuous)
    ⟨_, hcU, mem_image_of_mem e (h.isProfile.offBox_subset corner_mem)⟩
  have k1' : Function.Bijective (map (ContinuousMap.inclusion
      (sdiff_subset : outside A B e ⊆ (A ∪ B)ᶜ)) x) := by
    have key : ∀ (T : Set M) (hT : outside A B e ∪ e '' offPlanes (fun _ _ => 1) = T)
        (hs : outside A B e ⊆ T), Function.Bijective (map (ContinuousMap.inclusion hs) x) := by
      rintro T rfl hs
      exact k1
    exact key _ hu1 _
  have k2' : Function.Surjective (map (ContinuousMap.inclusion h.outside_subset) x) := by
    have key : ∀ (T : Set M) (hT : outside A B e ∪ e '' offPlanes k = T)
        (hs : outside A B e ⊆ T), Function.Surjective (map (ContinuousMap.inclusion hs) x) := by
      rintro T rfl hs
      exact k2
    exact key _ hu2 _
  refine ⟨hUc, hC', k1', (map (ContinuousMap.inclusion h.outside_subset) x).comp
    (MulEquiv.ofBijective _ k1').symm.toMonoidHom, k2'.comp (MulEquiv.surjective _), ?_, ?_⟩
  · exact fun g => congrArg (map (ContinuousMap.inclusion h.outside_subset) x)
      ((MulEquiv.ofBijective _ k1').symm_apply_apply g)
  · let f : C(↥(offPlanes k), ↥(A ∪ B')ᶜ) :=
      ⟨fun z => ⟨e z, h.preimage_pushed.superset z.2⟩,
        (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have key : ∀ g : FundamentalGroup offBox ⟨_, corner_mem⟩,
        (map (ContinuousMap.inclusion h.outside_subset) x).comp
          (MulEquiv.ofBijective _ k1').symm.toMonoidHom
            (map ((ContinuousMap.inclusion sdiff_subset).comp h.outsideMap) ⟨_, corner_mem⟩ g) =
          map f _ (map (ContinuousMap.inclusion h.isProfile.offBox_subset) ⟨_, corner_mem⟩ g) := by
      intro g
      rw [show map ((ContinuousMap.inclusion sdiff_subset).comp h.outsideMap) ⟨_, corner_mem⟩ g =
        map (ContinuousMap.inclusion sdiff_subset) x (map h.outsideMap ⟨_, corner_mem⟩ g) from
        map_comp_apply _ _ _ g]
      refine (congrArg (map (ContinuousMap.inclusion h.outside_subset) x)
        ((MulEquiv.ofBijective _ k1').symm_apply_apply _)).trans ?_
      induction g using Quotient.inductionOn with
      | _ l => rfl
    erw [key, key]
    exact (h.isProfile.commute_meridians h.eq_neg_one).map _

end Finger

end SimplyConnectedFour
