/-
Paths of a piece that end on a closed set which the collar of the cut keeps.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.BoundaryTree
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic

/-!
# Paths of a piece to a kept set

A closed set which the collar of a cut keeps, as the boundary of a manifold does, meets a piece
off the band in regions.  A path off the middle that ends on the set is one off the band followed
by one in the set; and a path of the piece between two of its points in the set that is homotopic
to a path in the set is homotopic in the piece to a path in the region.

## Main results

* `LowDimensionalTopology.Chambers.exists_pushed_end`: the path off the band.
* `LowDimensionalTopology.Chambers.exists_region_path`: the path in the region.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Canon (TwoSidedCut IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : TwoSidedCut X) {A : Set X}
  (hcA : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ A ↔ (s : X) ∈ A)

include hcA

/-- **A path off the middle that ends on a kept set** is a path off the band followed by one in
the set. -/
theorem exists_pushed_end {y z : X} (hy : y ∈ cutSet C.collar) (hz : z ∈ A) (η : Path y z)
    (hη : ∀ t, η t ∈ C.surfaceᶜ) :
    ∃ (b : X) (η' : Path y b) (e : Path b z), (∀ t, η' t ∈ cutSet C.collar) ∧
      (∀ t, e t ∈ A) ∧ η.Homotopic (η'.trans e) := by
  by_cases hzc : z ∈ cutSet C.collar
  · obtain ⟨η', h1, h2⟩ := exists_pushed C η hη hy hzc
    exact ⟨z, η', Path.refl z, h1, fun _ => hz,
      h2.symm.trans ⟨(Path.Homotopy.transRefl η').symm⟩⟩
  obtain ⟨⟨s, t⟩, ht, rfl⟩ : z ∈ C.collar '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    by_contra h
    exact hzc h
  have hs : (s : X) ∈ A := (hcA s t).1 hz
  have ht0 : t ≠ 0 := fun h0 =>
    hη 1 (by rw [η.target, h0]; exact C.collar_mem_surface_iff.2 rfl)
  have hb : C.collar (s, outHeight t) ∈ cutSet C.collar := by
    rintro ⟨q, hq, e⟩
    rw [C.isOpenEmbedding.injective e] at hq
    exact absurd (abs_lt.2 hq) (not_lt.2 (one_le_abs_outHeight t))
  let h : I → ℝ := fun u => AffineMap.lineMap (outHeight t) t (u : ℝ)
  let e : Path (C.collar (s, outHeight t)) (C.collar (s, t)) :=
    { toFun := fun u => C.collar (s, h u)
      continuous_toFun := C.isOpenEmbedding.continuous.comp
        (continuous_const.prodMk (AffineMap.lineMap_continuous.comp continuous_subtype_val))
      source' := by simp [h]
      target' := by simp [h] }
  have he : ∀ u, e u ∈ C.surfaceᶜ := fun u hu => by
    have h0 : AffineMap.lineMap (outHeight t) t (u : ℝ) = 0 :=
      C.collar_mem_surface_iff.1 hu
    rw [AffineMap.lineMap_apply_ring'] at h0
    have hu0 := u.2.1
    have hu1 := u.2.2
    rcases hu1.lt_or_eq with hu2 | hu2
    swap
    · exact ht0 (by simpa [hu2] using h0)
    rcases ht0.lt_or_gt with htn | htp
    · rw [outHeight, if_neg (not_lt.2 htn.le)] at h0
      have := min_le_right t (-1 : ℝ)
      nlinarith
    · rw [outHeight, if_pos htp] at h0
      have := le_max_right t (1 : ℝ)
      nlinarith
  obtain ⟨η', h1, h2⟩ := exists_pushed C (η.trans e.symm) (fun u => by
    rw [Path.trans_apply]
    split_ifs
    exacts [hη _, he _]) hy hb
  refine ⟨_, η', e, h1, fun u => (hcA _ _).2 hs, ?_⟩
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 h2,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace A]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  (hA : IsClosed A) (hAinj : IsPi1Injective A) {x : X}
  (hQ : IsPi1Injective (piece C x))
  (hedge : ∀ (u v : A) (d : Path u v) (w : Path (u : X) v), (∀ t, w t ∈ C.surface) →
    (d.map continuous_subtype_val).Homotopic w →
      ∃ r : Path u v, (∀ t, (r t : X) ∈ C.surface) ∧
        (r.map continuous_subtype_val).Homotopic w)
include hloc hA hAinj hQ hedge

/-- **A path of a piece homotopic to one in the kept set is homotopic to one in the region.** -/
theorem exists_region_path {p q : ↥(piece C x)} (hp : (p : X) ∈ A) (hq : (q : X) ∈ A)
    (η : Path p q) (d : Path (⟨p, hp⟩ : A) ⟨q, hq⟩)
    (h : (η.map continuous_subtype_val).Homotopic (d.map continuous_subtype_val)) :
    ∃ r : Path p q, (∀ t, (r t : X) ∈ A) ∧ r.Homotopic η := by
  let u₀ : A := ⟨p, hp⟩
  set F : Set X := connectedComponentIn A p with hF
  have hFA : F ⊆ A := connectedComponentIn_subset _ _
  have hrange : range (inclusion hFA) = connectedComponent u₀ := by
    rw [range_inclusion]
    ext w
    show (w : X) ∈ connectedComponentIn A p ↔ _
    rw [connectedComponentIn_eq_image hp]
    exact Subtype.val_injective.mem_set_image
  have hincl : IsEmbedding (inclusion hFA) := IsEmbedding.inclusion hFA
  have hopen : IsOpenEmbedding (inclusion hFA) :=
    ⟨hincl, hrange ▸ isOpen_connectedComponent⟩
  have : LocallyPathConnectedSpace F := hopen.locallyPathConnectedSpace
  have : ConnectedSpace F := Subtype.connectedSpace
    (isConnected_connectedComponentIn_iff.2 hp)
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hFc : IsClosed F := by
    rw [hF, connectedComponentIn_eq_image hp]
    exact hA.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hmemF : ∀ {u v : A} (r : Path u v), (u : X) ∈ F → ∀ t, (r t : X) ∈ F := fun r hu t => by
    rw [hF, connectedComponentIn_eq hu]
    exact (isPreconnected_range (r.map continuous_subtype_val).continuous
      ).subset_connectedComponentIn ⟨0, (r.map continuous_subtype_val).source⟩
        (range_subset_iff.2 fun u => (r u).2) (mem_range_self t)
  have hcF : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ F ↔ (s : X) ∈ F := fun s t => by
    by_cases hs : (s : X) ∈ A
    · have hline : range (fun r : ℝ => C.collar (s, r)) ⊆ A :=
        range_subset_iff.2 fun r => (hcA s r).2 hs
      have hcont : Continuous fun r : ℝ => C.collar (s, r) :=
        C.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)
      have hsub : ∀ {w : X}, w ∈ range (fun r : ℝ => C.collar (s, r)) → _ := fun {w} hw =>
        (isPreconnected_range hcont).subset_connectedComponentIn hw hline
      constructor <;> intro hm <;> rw [hF, connectedComponentIn_eq hm]
      · exact hsub ⟨t, rfl⟩ ⟨0, C.collar_zero s⟩
      · exact hsub ⟨0, C.collar_zero s⟩ ⟨t, rfl⟩
    · exact iff_of_false (fun hm => hs ((hcA s t).1 (hFA hm))) fun hm => hs (hFA hm)
  have hp0 : (p : X) ∈ F := mem_connectedComponentIn hp
  have hd := hmemF d hp0
  let u : F := ⟨p, hp0⟩
  let v : F := ⟨q, by simpa using hd 1⟩
  let d' : Path u v := ⟨⟨fun t => ⟨d t, hd t⟩, by fun_prop⟩,
    Subtype.ext (by simp [u]), Subtype.ext (by simp [v])⟩
  have hdd : d'.map continuous_subtype_val = d.map continuous_subtype_val := Path.ext rfl
  have hpc : (p : X) ∈ cutSet C.collar := connectedComponentIn_subset _ _ p.2
  have hqc : (q : X) ∈ cutSet C.collar := connectedComponentIn_subset _ _ q.2
  obtain ⟨r, hr, hrh⟩ := exists_trace_path C hFc hcF hloc (hAinj.connectedComponentIn _)
    (fun a b dd w hw hdw => by
      obtain ⟨r, hr, hrw⟩ := hedge (inclusion hFA a) (inclusion hFA b)
        (dd.map (continuous_inclusion hFA)) w hw
        (by rwa [show (dd.map (continuous_inclusion hFA)).map continuous_subtype_val =
          dd.map continuous_subtype_val from Path.ext rfl])
      refine ⟨⟨⟨fun t => ⟨r t, hmemF r a.2 t⟩, by fun_prop⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩, hr, ?_⟩
      convert hrw using 1
      exact Path.ext rfl)
    (a := u) (b := v) hpc hqc d' (η.map continuous_subtype_val)
    (fun t => cutSet_subset_compl C (connectedComponentIn_subset _ _ (η t).2))
    (hdd ▸ h.symm)
  have hmem := mem_piece_of_path p.2 (r.map continuous_subtype_val) hr
  refine ⟨⟨⟨fun t => ⟨r t, hmem t⟩, by fun_prop⟩, Subtype.ext (by simp [u]),
    Subtype.ext (by simp [v])⟩, fun t => hFA (r t).2,
    Canon.homotopic_of_isPi1Injective_range IsEmbedding.subtypeVal
      (by rw [Subtype.range_coe]; exact hQ) _ _ ?_⟩
  convert hrh using 1
  exact Path.ext rfl

end LowDimensionalTopology.Chambers

end
