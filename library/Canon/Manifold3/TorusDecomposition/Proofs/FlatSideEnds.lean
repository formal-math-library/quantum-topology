/-
A flat side less some ends inside it.
-/
import Canon.Other.Proofs.Lemmas.Manifold.FlatSide
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# Flat sides with ends cut off

Finitely many two-sided closed surfaces each bound, on their negative side, a closed end inside a
flat side.  Without the ends the side is again flat, its frontier grows by the surfaces, and the
manifold retracts onto what is left of it by collapsing each end onto its surface.

## Main results

* `Canon.IsFlatSide.sdiff_ends`
* `Canon.TwoSidedCut.exists_retraction_ends`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] {ι : Type*} [Finite ι] (D : ι → TwoSidedCut M)

/-- A flat side less finitely many closed ends inside it is flat, with their surfaces as the new
part of its frontier. -/
theorem IsFlatSide.sdiff_ends {U : Set M} (hU : IsFlatSide U)
    (hs : ∀ i, manifoldInterior 2 (D i).surface = univ)
    (hcl : ∀ i, IsClosed ((D i).collar '' (univ ×ˢ Iic 0)))
    (hDD : Pairwise fun i j =>
      Disjoint ((D i).collar '' (univ ×ˢ Iic 0)) ((D j).collar '' (univ ×ˢ Iic 0)))
    (hDU : ∀ i, (D i).collar '' (univ ×ˢ Iic 0) ⊆ U) :
    IsFlatSide (U \ ⋃ i, (D i).collar '' (univ ×ˢ Iic 0)) ∧
      frontier (U \ ⋃ i, (D i).collar '' (univ ×ˢ Iic 0)) =
        frontier U ∪ ⋃ i, (D i).surface := by
  set E : Set M := ⋃ i, (D i).collar '' (univ ×ˢ Iic 0)
  have hEc : IsClosed E := isClosed_iUnion_of_finite hcl
  have hEU : E ⊆ U := iUnion_subset hDU
  have hsurf : ∀ i, (D i).surface ⊆ (D i).collar '' (univ ×ˢ Iic 0) := fun i x hx =>
    ⟨(⟨x, hx⟩, 0), ⟨trivial, self_mem_Iic⟩, (D i).collar_zero _⟩
  have hfrU : ∀ x ∈ frontier U, x ∉ U := fun x hx => hU.1.frontier_eq ▸ hx |>.2
  -- near a surface the side is the positive side of its collar
  let O : ι → Set M := fun i =>
    range (D i).collar ∩ U ∩ (⋃ j ∈ {j | j ≠ i}, (D j).collar '' (univ ×ˢ Iic 0))ᶜ
  have hO : ∀ i, IsOpen (O i) := fun i =>
    ((D i).isOpenEmbedding.isOpen_range.inter hU.1).inter
      ((toFinite _).isClosed_biUnion fun j _ => hcl j).isOpen_compl
  have hsO : ∀ i, (D i).surface ⊆ O i := fun i x hx => by
    refine ⟨⟨⟨(⟨x, hx⟩, 0), (D i).collar_zero _⟩, hDU i (hsurf i hx)⟩, fun h => ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hDD hj) hxj (hsurf i hx)
  have hside : ∀ i s t, (D i).collar (s, t) ∈ O i → ((D i).collar (s, t) ∈ U \ E ↔ 0 < t) := by
    intro i s t h
    refine ⟨fun hm => not_le.1 fun ht => hm.2 (mem_iUnion_of_mem i ⟨(s, t), ⟨trivial, ht⟩, rfl⟩),
      fun ht => ⟨h.1.2, fun hE => ?_⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hE
    rcases eq_or_ne j i with rfl | hji
    · obtain ⟨p, ⟨-, hp⟩, hpe⟩ := hj
      obtain rfl := (D j).isOpenEmbedding.injective hpe
      exact ht.not_ge hp
    · exact h.2 (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  have hU' : IsOpen (U \ E) := hU.1.sdiff hEc
  have hfr : frontier (U \ E) = frontier U ∪ ⋃ i, (D i).surface := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => ?_) (iUnion_subset
      fun i x hx => ?_))
    · rw [hU'.frontier_eq] at hx
      by_cases hxU : x ∈ U
      · refine .inr ?_
        have hxE : x ∈ E := by_contra fun h => hx.2 ⟨hxU, h⟩
        obtain ⟨i, ⟨⟨s, t⟩, ⟨-, ht : t ≤ 0⟩, rfl⟩⟩ := mem_iUnion.1 hxE
        rcases ht.lt_or_eq with ht | rfl
        · obtain ⟨y, hy, hyU⟩ := _root_.mem_closure_iff.1 hx.1 _
            ((D i).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
            ⟨(s, t), ⟨trivial, ht⟩, rfl⟩
          exact absurd (mem_iUnion_of_mem i (image_mono (prod_mono subset_rfl
            Iio_subset_Iic_self) hy)) hyU.2
        · exact mem_iUnion_of_mem i ((D i).collar_zero s ▸ s.2)
      · exact .inl (hU.1.frontier_eq ▸ ⟨closure_mono sdiff_subset hx.1, hxU⟩)
    · rw [hU'.frontier_eq]
      refine ⟨_root_.mem_closure_iff.2 fun A hA hxA => ?_, fun h => hfrU x hx h.1⟩
      obtain ⟨y, hy, hyU⟩ := _root_.mem_closure_iff.1 (frontier_subset_closure hx) _
        (hA.inter hEc.isOpen_compl) ⟨hxA, fun h => hfrU x hx (hEU h)⟩
      exact ⟨y, hy.1, hyU, hy.2⟩
    · rw [hU'.frontier_eq]
      refine ⟨?_, fun h => h.2 (mem_iUnion_of_mem i (hsurf i hx))⟩
      have hc : Continuous fun u : ℝ => (D i).collar (⟨x, hx⟩, u) :=
        (D i).isOpenEmbedding.continuous.comp (by fun_prop)
      have ht := hc.tendsto' 0 x ((D i).collar_zero _)
      refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ht.eventually ((hO i).mem_nhds (hsO i hx)))] with u hu hu'
      exact (hside i ⟨x, hx⟩ u hu').2 hu
  refine ⟨⟨hU', fun x hx => ?_⟩, hfr⟩
  rcases hfr.subset hx with hx | hx
  · obtain ⟨e, hxe, he⟩ := hU.2 x hx
    exact ⟨e.restrOpen Eᶜ hEc.isOpen_compl, ⟨hxe, fun h => hfrU x hx (hEU h)⟩, fun y hy =>
      ⟨fun h => (he y hy.1).1 h.1, fun h => ⟨(he y hy.1).2 h, hy.2⟩⟩⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
  obtain ⟨c, hc⟩ : (⟨x, hxi⟩ : (D i).surface) ∈ manifoldInterior 2 (D i).surface :=
    hs i ▸ mem_univ _
  have : Nonempty ((D i).surface × ℝ) := ⟨(⟨x, hxi⟩, 0)⟩
  let L : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun a => !₂[a.2, a.1 0, a.1 1]
      invFun := fun v => (!₂[v 1, v 2], v 0)
      left_inv := fun a => Prod.ext (PiLp.ext fun l => by fin_cases l <;> simp) (by simp)
      right_inv := fun v => PiLp.ext fun l => by fin_cases l <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let K := (D i).isOpenEmbedding.toOpenPartialHomeomorph (D i).collar
  refine ⟨(K.symm.trans ((c.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph).trans
    L.toOpenPartialHomeomorph)).restrOpen (O i) (hO i), ?_, ?_⟩
  · have hK : K.symm x = (⟨x, hxi⟩, 0) :=
      (congrArg K.symm ((D i).collar_zero ⟨x, hxi⟩).symm).trans (K.left_inv (mem_univ _))
    refine ⟨⟨⟨(⟨x, hxi⟩, 0), mem_univ _, (D i).collar_zero ⟨x, hxi⟩⟩, ?_⟩, hsO i hxi⟩
    simp only [OpenPartialHomeomorph.symm_symm, mem_preimage]
    rw [hK]
    simp [hc]
  · rintro y ⟨⟨⟨⟨s, t⟩, -, rfl⟩, -⟩, hy⟩
    rw [show (((K.symm.trans ((c.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph).trans
        L.toOpenPartialHomeomorph)).restrOpen (O i) (hO i)) ((D i).collar (s, t))) =
      L (c (K.symm (K (s, t))).1, (K.symm (K (s, t))).2) from rfl, K.left_inv (mem_univ _),
      hside i s t hy]
    simp [L]

namespace TwoSidedCut

/-- A manifold retracts onto what lies off finitely many ends that do not meet, each point of an
end going to a point of its surface. -/
theorem exists_retraction_ends
    (hcl : ∀ i, IsClosed ((D i).collar '' (univ ×ˢ Iic 0)))
    (hDD : Pairwise fun i j =>
      Disjoint ((D i).collar '' (univ ×ˢ Iic 0)) ((D j).collar '' (univ ×ˢ Iic 0))) :
    ∃ r : C(M, M), (∀ y, (∀ i, y ∉ (D i).collar '' (univ ×ˢ Iio 0)) → r y = y) ∧
      ∀ i, ∀ y ∈ (D i).collar '' (univ ×ˢ Iio 0), r y ∈ (D i).surface := by
  classical
  let N : ι → Set M := fun i => (D i).collar '' (univ ×ˢ Iio 0)
  let E : ι → Set M := fun i => (D i).collar '' (univ ×ˢ Iic 0)
  have hNE : ∀ i, N i ⊆ E i := fun i => image_mono (prod_mono subset_rfl Iio_subset_Iic_self)
  let q : ∀ i, range (D i).collar → M := fun i y =>
    ((D i).isOpenEmbedding.isEmbedding.toHomeomorph.symm y).1
  have hq : ∀ i p, q i ⟨(D i).collar p, mem_range_self p⟩ = p.1 := fun i p =>
    congrArg (fun a => (a.1 : M)) ((D i).isOpenEmbedding.isEmbedding.toHomeomorph.symm_apply_apply p)
  let r : M → M := fun y =>
    if h : ∃ i, y ∈ E i then q h.choose ⟨y, image_subset_range _ _ h.choose_spec⟩ else y
  have hr : ∀ i p, p.2 ≤ 0 → r ((D i).collar p) = p.1 := fun i p hp => by
    have h : ∃ j, (D i).collar p ∈ E j := ⟨i, p, ⟨trivial, hp⟩, rfl⟩
    have key : ∀ j (hj : (D i).collar p ∈ E j),
        q j ⟨(D i).collar p, image_subset_range _ _ hj⟩ = p.1 := fun j hj => by
      obtain rfl : j = i := by_contra fun hne =>
        disjoint_left.1 (hDD hne) hj ⟨p, ⟨trivial, hp⟩, rfl⟩
      exact hq j p
    exact (dif_pos h).trans (key _ h.choose_spec)
  have hid : ∀ y, (∀ i, y ∉ N i) → r y = y := fun y hy => by
    by_cases h : ∃ i, y ∈ E i
    · obtain ⟨i, ⟨s, t⟩, ⟨-, ht : t ≤ 0⟩, rfl⟩ := h
      obtain rfl : t = 0 := ht.eq_or_lt.resolve_right fun ht' =>
        hy i ⟨(s, t), ⟨trivial, ht'⟩, rfl⟩
      rw [hr i (s, 0) le_rfl, (D i).collar_zero]
    · exact dif_neg h
  let F : Option ι → Set M := fun k => k.elim (⋃ i, N i)ᶜ E
  have hF : ⋃ k, F k = univ := eq_univ_of_forall fun y => by
    by_cases h : y ∈ ⋃ i, N i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some i, hNE i hi⟩
    · exact mem_iUnion.2 ⟨none, h⟩
  have hc : Continuous r := (locallyFinite_of_finite F).continuous hF
    (fun k => by
      cases k with
      | none => exact (isOpen_iUnion fun i =>
          (D i).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio)).isClosed_compl
      | some i => exact hcl i)
    (fun k => by
      cases k with
      | none => exact (continuousOn_id.congr fun y hy =>
          hid y fun i hi => hy (mem_iUnion_of_mem i hi))
      | some i =>
        rw [continuousOn_iff_continuous_domRestrict]
        have hcq : Continuous (q i) := continuous_subtype_val.comp (continuous_fst.comp
          (D i).isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous)
        refine (hcq.comp (continuous_subtype_val.subtype_mk (fun y : ↥(E i) =>
          image_subset_range _ _ y.2))).congr fun y => ?_
        obtain ⟨_, p, ⟨-, hp⟩, rfl⟩ := y
        exact (hq i p).trans (hr i p hp).symm)
  refine ⟨⟨r, hc⟩, hid, fun i y hy => ?_⟩
  obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hy
  show r ((D i).collar p) ∈ (D i).surface
  exact (hr i p (le_of_lt hp)).symm ▸ p.1.2

end TwoSidedCut

end Canon

end
