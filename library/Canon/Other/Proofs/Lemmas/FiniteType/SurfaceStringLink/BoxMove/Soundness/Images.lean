import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PushTaming
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Shadow
import Canon.Other.Proofs.Lemmas.Manifold.Link.Move
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Criterion

/-!
# Images of tangles under a slab map

A slab map carries every tangle to a string link and isotopic tangles to isotopic string links:
inside, it is an embedding into the interior of the cylinder, and near the ends the arcs are the
straight ones.

## Main results

* `Canon.SlabMap.exists_isImage`
* `Canon.SlabMap.isIsotopic_of_isImage`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

open SurfaceStringLink (cylinderPoint)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n h : ℕ}
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {x : Fin n → S}

namespace SlabMap

variable (F : SlabMap o x h)

/-- A slab map is a push of the slab without the fixed lines. -/
theorem isOpenPush : IsOpenPush (standardOrientation 3) o (slabDomain n h) F.toFun :=
  F.isPositiveEmbeddingOn.isOpenPush (isOpen_slabDomain n h)

/-- A slab map lands in the interior of the cylinder. -/
theorem isInteriorPoint_apply {p : V} (hp : p ∈ slabDomain n h) :
    (surfaceCylinderModel I).IsInteriorPoint (F.toFun p) :=
  F.isPositiveEmbeddingOn.isInteriorPoint (isOpen_slabDomain n h) hp

/-- The vertical line over the point `(i + 1, 0)` lies in the slab without the fixed lines. -/
theorem line_mem_slabDomain (i : Fin n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    !₂[(i : ℝ) + 1, 0, t] ∈ slabDomain n h := by
  refine ⟨by simpa using ht, ?_⟩
  rintro ⟨j, hj, -⟩
  have : (i : ℕ) = n + j := by exact_mod_cast (by simpa using hj : (i : ℝ) = (n + j : ℕ))
  omega

include F in
/-- The end points of a slab map are interior points of the surface. -/
theorem isInteriorPoint_end (i : Fin n) : I.IsInteriorPoint (x i) := by
  obtain ⟨δ, hδ, hs⟩ := F.straight
  have ht : min (δ / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have := SurfaceStringLink.isInteriorPoint_fst
    (F.isInteriorPoint_apply (line_mem_slabDomain (h := h) i ht))
  rwa [hs i _ (Ioo_subset_Icc_self ht)
    (Or.inl ((min_le_left _ _).trans_lt (by linarith)))] at this

include F in
/-- The end points of a slab map are distinct. -/
theorem injective_end : Injective x := fun i j e => by
  obtain ⟨δ, hδ, hs⟩ := F.straight
  have ht : min (δ / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hlt : min (δ / 2) (1 / 2) < δ := (min_le_left _ _).trans_lt (by linarith)
  have := F.isPositiveEmbeddingOn.injOn (line_mem_slabDomain (h := h) i ht)
    (line_mem_slabDomain (h := h) j ht)
    (by rw [hs i _ (Ioo_subset_Icc_self ht) (Or.inl hlt),
      hs j _ (Ioo_subset_Icc_self ht) (Or.inl hlt), e])
  exact Fin.ext (by simpa using congrArg (fun p : V => p 0) this)

/-- A tangle goes to arcs that are straight near their ends. -/
theorem exists_straight (γ : SlabTangle n h) : ∃ δ > (0 : ℝ), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    t < δ ∨ 1 - δ < t → F.toFun (γ.toFun i t) = cylinderPoint (x i) t := by
  obtain ⟨δ, hδ, hs⟩ := F.straight
  obtain ⟨δ', hδ', hv⟩ := γ.vertical
  refine ⟨min δ δ', lt_min hδ hδ', fun i t ht hte => ?_⟩
  rw [hv i t (hte.imp (fun h => h.trans_le (min_le_right _ _))
    fun h => by linarith [min_le_right δ δ'])]
  exact hs i t ht (hte.imp (fun h => h.trans_le (min_le_left _ _))
    fun h => by linarith [min_le_left δ δ'])

/-- The images of the arcs of a family of tangles, uniformly vertical near the ends, form a smooth
family. -/
theorem contMDiffOn_family {Ψ : ℝ → SlabTangle n h}
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2) {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ u i t, t < δ ∨ 1 - δ < t → (Ψ u).toFun i t = !₂[(i : ℝ) + 1, 0, t]) (i : Fin n) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (surfaceCylinderModel I) ∞
      (fun q => F.toFun ((Ψ q.1).toFun i q.2)) (univ ×ˢ Icc 0 1) := by
  obtain ⟨ε, hε, hs⟩ := F.straight
  rintro ⟨u, t⟩ ⟨-, ht⟩
  rcases em (t ∈ Ioo (0 : ℝ) 1) with htI | htI
  · exact ((F.isPositiveEmbeddingOn.contMDiffAt (isOpen_slabDomain n h)
      ((Ψ u).mem_slabDomain i htI)).comp (u, t)
      (hΨ i).contMDiff.contMDiffAt).contMDiffWithinAt
  · have hcp : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (surfaceCylinderModel I) ∞
        (fun q : ℝ × ℝ => cylinderPoint (x i) q.2) (univ ×ˢ Icc 0 1) :=
      SurfaceStringLink.contMDiffOn_cylinderPoint contMDiffOn_const
        contDiff_snd.contDiffOn fun q hq => hq.2
    have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, t),
        (q.2 < δ ∨ 1 - δ < q.2) ∧ (q.2 < ε ∨ 1 - ε < q.2) := by
      simp only [mem_Ioo, not_and_or, not_lt] at htI
      have hc : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 (u, t)) (𝓝 t) := continuous_snd.tendsto _
      rcases htI with h0 | h0
      · filter_upwards [hc.eventually_lt_const (h0.trans_lt hδ),
          hc.eventually_lt_const (h0.trans_lt hε)] with q a b using ⟨Or.inl a, Or.inl b⟩
      · filter_upwards [hc.eventually_const_lt (show 1 - δ < t by linarith),
          hc.eventually_const_lt (show 1 - ε < t by linarith)] with q a b
          using ⟨Or.inr a, Or.inr b⟩
    refine (hcp (u, t) ⟨mem_univ _, ht⟩).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with q hq hq'
      simp only [hv q.1 i q.2 hq'.1]
      exact hs i q.2 hq.2 hq'.2
    · simp only [hv u i t hnear.self_of_nhds.1]
      exact hs i t ht hnear.self_of_nhds.2

variable [T2Space S]

/-- The images of the arcs of a tangle form a link. -/
theorem isProperLinkFamily_image (γ : SlabTangle n h) :
    IsProperLinkFamily (surfaceCylinderModel I) (fun i : Fin 0 => i.elim0)
      fun i t => F.toFun (γ.toFun i t) := by
  obtain ⟨δ, hδ, hs⟩ := F.exists_straight γ
  obtain ⟨δ', hδ', hv⟩ := γ.vertical
  obtain ⟨e, he⟩ := SurfaceStringLink.exists_isTrivial F.isInteriorPoint_end F.injective_end
  have hE := e.toProperLink.isProperLinkFamily
  have hsm : ∀ i, ContMDiffOn 𝓘(ℝ) (surfaceCylinderModel I) ∞
      (fun t => F.toFun (γ.toFun i t)) (Icc 0 1) := fun i =>
    (F.contMDiffOn_family (Ψ := fun _ => γ) (fun i => (γ.smooth i).comp contDiff_snd) hδ'
      (fun _ => hv) i).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => show ((0 : ℝ), t) ∈ univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ _, ht⟩
  -- near the ends the arcs are those of the trivial link
  have hend : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (0 : ℝ) 1 →
      F.toFun (γ.toFun i t) = e.toProperLink.arc i t ∧
        (fun s => F.toFun (γ.toFun i s)) =ᶠ[𝓝[Icc 0 1] t] e.toProperLink.arc i := by
    intro i t ht hne
    have key : ∀ s ∈ Icc (0 : ℝ) 1, s < δ ∨ 1 - δ < s →
        F.toFun (γ.toFun i s) = e.toProperLink.arc i s := fun s hs' hse =>
      (hs i s hs' hse).trans (he i hs').symm
    simp only [mem_Ioo, not_and_or, not_lt] at hne
    rcases hne with h0 | h0
    · exact ⟨key t ht (Or.inl (h0.trans_lt hδ)), eventually_nhdsWithin_iff.2
        ((eventually_lt_nhds (h0.trans_lt hδ)).mono fun s a b => key s b (Or.inl a))⟩
    · exact ⟨key t ht (Or.inr (by linarith)), eventually_nhdsWithin_iff.2
        ((eventually_gt_nhds (show 1 - δ < t by linarith)).mono fun s a b => key s b (Or.inr a))⟩
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hsm,
    fun i t ht => ?_, fun i t ht => ?_, fun i t ht => ?_⟩, fun i => i.elim0,
    fun i j s hs' t ht hst => ?_, fun i => i.elim0⟩
  · by_cases htI : t ∈ Ioo (0 : ℝ) 1
    · show mfderivWithin 𝓘(ℝ) _ (F.toFun ∘ γ.toFun i) _ _ _ ≠ 0
      have hu := (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
      have hp := γ.mem_slabDomain i htI
      rw [mfderiv_comp_mfderivWithin t
        ((F.isPositiveEmbeddingOn.contMDiffAt (isOpen_slabDomain n h) hp).mdifferentiableAt
          (by simp))
        ((γ.smooth i).differentiable (by simp) t).mdifferentiableAt.mdifferentiableWithinAt hu]
      intro h0
      have hb : Bijective (mfderiv (𝓡 3) (surfaceCylinderModel I) F.toFun (γ.toFun i t)) :=
        PreservesOrientation.bijective (E := V) (F := V)
          (F.isPositiveEmbeddingOn.preservesOrientationAt hp)
      have hd := hb.1 (h0.trans (map_zero _).symm)
      rw [mfderivWithin_eq_fderivWithin,
        ((γ.smooth i).differentiable (by simp) t).fderivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht)] at hd
      exact γ.deriv_ne_zero i t ht hd
    · rw [(hend i t ht htI).2.mfderivWithin_eq (hend i t ht htI).1]
      exact hE.arc_velocity i t ht
  · by_cases htI : t ∈ Ioo (0 : ℝ) 1
    · refine iff_of_false (fun hb =>
        ((surfaceCylinderModel I).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
          (F.isInteriorPoint_apply (γ.mem_slabDomain i htI))) ?_
      rintro (rfl | rfl)
      exacts [lt_irrefl _ htI.1, lt_irrefl _ htI.2]
    · show (surfaceCylinderModel I).IsBoundaryPoint (F.toFun (γ.toFun i t)) ↔ _
      rw [(hend i t ht htI).1]
      exact hE.arc_boundary i t ht
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have htI : t ∉ Ioo (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    show ¬IsTangentToBoundary (surfaceCylinderModel I) (F.toFun (γ.toFun i t))
      (mfderivWithin 𝓘(ℝ) (surfaceCylinderModel I) (fun s => F.toFun (γ.toFun i s)) (Icc 0 1) t
        (1 : ℝ))
    rw [(hend i t hI htI).2.mfderivWithin_eq (hend i t hI htI).1, (hend i t hI htI).1]
    exact hE.arc_transverse i t ht
  · have hbd : ∀ {i t}, t ∈ Icc (0 : ℝ) 1 → t ∉ Ioo (0 : ℝ) 1 →
        (surfaceCylinderModel I).IsBoundaryPoint (F.toFun (γ.toFun i t)) := fun {i t} ht hne => by
      rw [(hend i t ht hne).1]
      refine (hE.arc_boundary i t ht).2 ?_
      simp only [mem_Ioo, not_and_or, not_lt] at hne
      exact hne.imp (fun a => le_antisymm a ht.1) fun a => le_antisymm ht.2 a
    have hint : ∀ {i t}, t ∈ Ioo (0 : ℝ) 1 →
        (surfaceCylinderModel I).IsInteriorPoint (F.toFun (γ.toFun i t)) := fun {i t} ht =>
      F.isInteriorPoint_apply (γ.mem_slabDomain i ht)
    by_cases a : s ∈ Ioo (0 : ℝ) 1 <;> by_cases b : t ∈ Ioo (0 : ℝ) 1
    · exact γ.injective i j s hs' t ht (F.isPositiveEmbeddingOn.injOn (γ.mem_slabDomain i a)
        (γ.mem_slabDomain j b) hst)
    · exact absurd (hst ▸ hint a) (((surfaceCylinderModel I).isBoundaryPoint_iff_not_isInteriorPoint
        _).1 (hbd ht b))
    · exact absurd (hst.symm ▸ hint b)
        (((surfaceCylinderModel I).isBoundaryPoint_iff_not_isInteriorPoint _).1 (hbd hs' a))
    · rw [(hend i s hs' a).1, (hend j t ht b).1] at hst
      exact hE.arc_injective i j s hs' t ht hst

/-- Every tangle has an image. -/
theorem exists_isImage (γ : SlabTangle n h) : ∃ L, F.IsImage γ L := by
  obtain ⟨δ, hδ, hs⟩ := F.exists_straight γ
  refine ⟨⟨⟨fun i => i.elim0, _, F.isProperLinkFamily_image γ⟩, fun i => ?_, fun i => ?_⟩,
    fun i t _ => rfl⟩
  · show F.toFun (γ.toFun i 0) = _
    rw [hs i 0 (by simp) (Or.inl hδ)]
    exact Prod.ext rfl (projIcc_left zero_le_one)
  · show F.toFun (γ.toFun i 1) = _
    rw [hs i 1 (by simp) (Or.inr (by linarith))]
    exact Prod.ext rfl (projIcc_right zero_le_one)

variable {F}

/-- Isotopic tangles have isotopic images. -/
theorem isIsotopic_of_isImage {γ γ' : SlabTangle n h} {L L' : SurfaceStringLink I x}
    (hγ : γ.IsIsotopic γ') (hL : F.IsImage γ L) (hL' : F.IsImage γ' L') : L.IsIsotopic L' := by
  induction hγ generalizing L L' with
  | rel a b hab =>
    obtain ⟨Ψ, hΨ, ⟨δ, hδ, hv⟩, h01⟩ := hab
    refine SurfaceStringLink.isIsotopic_of_joined
      ⟨fun i q => F.toFun ((Ψ q.1).toFun i q.2), ⟨F.contMDiffOn_family hΨ hδ hv,
        fun u => F.isProperLinkFamily_image (Ψ u), fun i u => ?_, fun i u => ?_⟩,
        fun i t ht => ⟨?_, ?_⟩⟩
    · obtain ⟨L₀, hL₀⟩ := F.exists_isImage (Ψ u)
      exact (hL₀ i 0 (by simp)).symm.trans (L₀.arc_zero i)
    · obtain ⟨L₀, hL₀⟩ := F.exists_isImage (Ψ u)
      exact (hL₀ i 1 (by simp)).symm.trans (L₀.arc_one i)
    · exact (congrArg F.toFun (h01 i t ht).1).trans (hL i t ht).symm
    · exact (congrArg F.toFun (h01 i t ht).2).trans (hL' i t ht).symm
  | refl a =>
    exact ProperLink.isIsotopic_of_eqOn (fun i => i.elim0)
      fun i t ht => (hL i t ht).trans (hL' i t ht).symm
  | symm a b _ ih => exact .symm _ _ (ih hL' hL)
  | trans a b c _ _ ih ih' =>
    obtain ⟨M, hM⟩ := F.exists_isImage b
    exact .trans _ _ _ (ih hL hM) (ih' hM hL')

end SlabMap

end Canon

end
