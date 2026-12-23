/-
Planes in the lone faces of a listed manifold.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.LowDimensionalTopology.Topology.Prism
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.StarList
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.SideCounts

/-!
# Discs in lone faces

The lone faces of a list are its sides, so in a manifold their points are boundary points, and
every boundary point is in one.  The points of a lone face off its edges form an open plane in the
boundary, whose unit disc is the middle disc of the triangle.

## Main definitions and results

* `LowDimensionalTopology.IsLoneFace.exists_mem_sideList`, `exists_isLoneFace_of_mem_boundary`.
* `LowDimensionalTopology.shrinkPlane`, `exists_facePlane`.
-/

open Set Metric Topology Function
open Canon (manifoldBoundary)
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList mem_tetraList sortLabels)

noncomputable section

namespace LowDimensionalTopology

variable {P : ℕ × List (List ℕ)} {f : Finset ℕ} {w : ℕ}

/-- A lone face is a side. -/
theorem IsLoneFace.exists_mem_sideList (hP : IsTetrahedronList P) (hf : IsLoneFace P f w) :
    ∃ u ∈ sideList P, ∀ a, a ∈ u ↔ a ∈ f := by
  refine ⟨f.sort, (mem_sideList_iff hP).2 ⟨(Finset.sortedLT_sort f).pairwise,
    by simp [hf.card_eq], fun a ha => hf.le_of_mem hP ((Finset.mem_sort _).1 ha), ?_⟩,
    fun a => Finset.mem_sort _⟩
  obtain ⟨M, hM, he⟩ := hf.exists_member
  refine Finset.card_eq_one.2 ⟨sortLabels P.1 M, Finset.ext fun l => ?_⟩
  rw [Finset.mem_singleton, mem_membersOver]
  constructor
  · rintro ⟨hl, hsub⟩
    obtain ⟨k, hk, hmem, hinc, -⟩ := exists_member_of_mem_tetraList hP hl
    have hke : k.toFinset = M.toFinset := by
      rw [he]
      exact hf.member_eq k hk fun a ha =>
        List.mem_toFinset.2 ((hmem a).1 (hsub ((Finset.mem_sort _).2 ha)))
    refine eq_of_pairwise_lt hinc (pairwise_sortLabels _ _) fun a => ?_
    rw [hmem, NormalSurfaces.mem_sortLabels, ← List.mem_toFinset, hke, List.mem_toFinset]
    exact ⟨fun h => ⟨((hP M hM).2.2 a h).2, h⟩, fun h => h.2⟩
  · rintro rfl
    refine ⟨mem_tetraList.2 ⟨M, hM, rfl⟩, fun a ha => ?_⟩
    have h := Finset.mem_insert_of_mem (b := w) ((Finset.mem_sort _).1 ha)
    rw [← he, List.mem_toFinset] at h
    exact NormalSurfaces.mem_sortLabels.2 ⟨((hP M hM).2.2 a h).2, h⟩

/-- A side is a lone face. -/
theorem exists_isLoneFace_of_mem_sideList (hP : IsTetrahedronList P) {u : List ℕ}
    (hu : u ∈ sideList P) : ∃ w, IsLoneFace P u.toFinset w := by
  obtain ⟨hpw, h3, hle, h1⟩ := (mem_sideList_iff hP).1 hu
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 h1
  obtain ⟨hlt, hul⟩ := mem_membersOver.1 (hl ▸ Finset.mem_singleton_self l)
  obtain ⟨k, hk, hmem, hinc, h4⟩ := exists_member_of_mem_tetraList hP hlt
  have hsub : u.toFinset ⊆ l.toFinset := fun a ha =>
    List.mem_toFinset.2 (hul (List.mem_toFinset.1 ha))
  have hcard : u.toFinset.card = 3 := by
    rw [List.toFinset_card_of_nodup (hpw.imp fun h => h.ne), h3]
  have hlcard : l.toFinset.card = 4 := by
    rw [List.toFinset_card_of_nodup (hinc.imp fun h => h.ne), h4]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (l.toFinset \ u.toFinset).card = 1 by
    rw [Finset.card_sdiff_of_subset hsub, hlcard, hcard])
  have hwu : w ∉ u.toFinset :=
    (Finset.mem_sdiff.1 (hw ▸ Finset.mem_singleton_self w)).2
  have hins : insert w u.toFinset = l.toFinset := by
    rw [Finset.insert_eq, ← hw, Finset.sdiff_union_of_subset hsub]
  have hkl : k.toFinset = l.toFinset := Finset.ext fun a => by simp [hmem]
  refine ⟨w, hcard, hwu, ⟨k, hk, by rw [hins, hkl]⟩, fun M hM hMu => ?_⟩
  have hMs : ∀ a, a ∈ sortLabels P.1 M ↔ a ∈ M := fun a => by
    rw [NormalSurfaces.mem_sortLabels]
    exact and_iff_right_of_imp fun h => ((hP M hM).2.2 a h).2
  have : sortLabels P.1 M ∈ membersOver P u := mem_membersOver.2 ⟨mem_tetraList.2 ⟨M, hM, rfl⟩,
    fun a ha => (hMs a).2 (List.mem_toFinset.1 (hMu (List.mem_toFinset.2 ha)))⟩
  rw [hl, Finset.mem_singleton] at this
  rw [hins, ← this]
  exact Finset.ext fun a => by simp [hMs]

variable (hP : IsTetrahedronList P)
  (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace P))
include hP hM

/-- The points of a lone face are boundary points. -/
theorem IsLoneFace.mem_manifoldBoundary (hf : IsLoneFace P f w) {p : tetrahedraSpace P}
    (hp : p.1 ∈ labelFace P.1 f) : p ∈ manifoldBoundary 3 (tetrahedraSpace P) := by
  obtain ⟨u, hu, hue⟩ := hf.exists_mem_sideList hP
  have h : p.1 ∈ tetrahedraSpace (P.1, sideList P) := mem_tetrahedraSpace_iff_labelFace.2
    ⟨u, hu, labelFace_mono (fun a ha => List.mem_toFinset.2 ((hue a).2 ha)) hp⟩
  rw [tetrahedraSpace_sideList hM, hM.boundary_eq_other] at h
  obtain ⟨q, hq, he⟩ := h
  rwa [← Subtype.ext he]

/-- A boundary point is in a lone face. -/
theorem exists_isLoneFace_of_mem_boundary {p : tetrahedraSpace P}
    (hp : p ∈ manifoldBoundary 3 (tetrahedraSpace P)) :
    ∃ f w, IsLoneFace P f w ∧ p.1 ∈ labelFace P.1 f := by
  have h : p.1 ∈ tetrahedraSpace (P.1, sideList P) := by
    rw [tetrahedraSpace_sideList hM, hM.boundary_eq_other]
    exact mem_image_of_mem _ hp
  obtain ⟨u, hu, hpu⟩ := mem_tetrahedraSpace_iff_labelFace.1 h
  obtain ⟨w, hw⟩ := exists_isLoneFace_of_mem_sideList hP hu
  exact ⟨_, w, hw, hpu⟩

omit hP hM

/-- The radial scaling of the plane lands in the open unit disc. -/
theorem shrink_mem_ball (z : ℂ) : (1 + max 1 ‖z‖)⁻¹ • z ∈ ball (0 : ℂ) 1 := by
  have hpos : 0 < 1 + max 1 ‖z‖ := by positivity
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
    inv_mul_lt_iff₀ hpos, mul_one]
  linarith [le_max_right 1 ‖z‖]

/-- The radial map of the plane onto the open unit disc that halves the closed unit disc. -/
def shrinkPlane : ℂ ≃ₜ ball (0 : ℂ) 1 where
  toFun z := ⟨(1 + max 1 ‖z‖)⁻¹ • z, shrink_mem_ball z⟩
  invFun u := (min (1 / 2) (1 - ‖(u : ℂ)‖))⁻¹ • (u : ℂ)
  left_inv z := by
    have hpos : 0 < 1 + max 1 ‖z‖ := by positivity
    have hn : ‖(1 + max 1 ‖z‖)⁻¹ • z‖ = (1 + max 1 ‖z‖)⁻¹ * ‖z‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
    show (min (1 / 2) (1 - ‖(1 + max 1 ‖z‖)⁻¹ • z‖))⁻¹ • (1 + max 1 ‖z‖)⁻¹ • z = z
    rw [hn]
    rcases le_total ‖z‖ 1 with h | h
    · rw [max_eq_left h, min_eq_left (by linarith), smul_smul]
      norm_num
    · have e : 1 - (1 + max 1 ‖z‖)⁻¹ * ‖z‖ = (1 + max 1 ‖z‖)⁻¹ := by
        rw [max_eq_right h] at hpos ⊢
        field_simp
        ring
      rw [e, min_eq_right, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [one_div]
      exact inv_anti₀ two_pos (by linarith [le_max_left 1 ‖z‖])
  right_inv u := by
    have hu : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.1 u.2
    refine Subtype.ext ?_
    show (1 + max 1 ‖(min (1 / 2) (1 - ‖(u : ℂ)‖))⁻¹ • (u : ℂ)‖)⁻¹ •
      (min (1 / 2) (1 - ‖(u : ℂ)‖))⁻¹ • (u : ℂ) = u
    rw [norm_smul, norm_inv, smul_smul]
    rcases le_total ‖(u : ℂ)‖ (1 / 2) with h | h
    · rw [min_eq_left (by linarith), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        max_eq_left (by rw [inv_mul_le_iff₀ (by norm_num)]; linarith)]
      norm_num
    · have hd : 0 < 1 - ‖(u : ℂ)‖ := by linarith
      rw [min_eq_right (by linarith), Real.norm_of_nonneg hd.le,
        max_eq_right (by rw [le_inv_mul_iff₀ hd]; linarith)]
      refine (congrArg (· • (u : ℂ)) ?_).trans (one_smul ℝ _)
      field_simp
      ring
  continuous_toFun := Continuous.subtype_mk
    (show Continuous fun z : ℂ => (1 + max 1 ‖z‖)⁻¹ • z from
      ((continuous_const.add (continuous_const.max continuous_norm)).inv₀
        fun z : ℂ => show (1 : ℝ) + max 1 ‖z‖ ≠ 0 by positivity).smul continuous_id)
    shrink_mem_ball
  continuous_invFun := ((continuous_const.min (continuous_const.sub
    (continuous_norm.comp continuous_subtype_val))).inv₀ fun u => (lt_min (by norm_num)
      (sub_pos.2 (mem_ball_zero_iff.1 u.2))).ne').smul continuous_subtype_val

theorem coe_shrinkPlane {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (shrinkPlane z : ℂ) = (1 / 2 : ℝ) • z := by
  show (1 + max 1 ‖z‖)⁻¹ • z = _
  rw [max_eq_left hz]
  norm_num

/-- The weighted triangle embeds the closed unit disc. -/
theorem isEmbedding_corner_disc {N : ℕ} {v : Fin 3 → Fin N} (hv : Injective v) :
    IsEmbedding ((fun y : ℂ => Prism.corner v y) ∘ (Subtype.val : closedBall (0 : ℂ) 1 → ℂ)) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine (Continuous.isClosedEmbedding ?_ fun y y' h => Subtype.ext ?_).isEmbedding
  · exact ((Prism.continuous_weighted v).comp (continuous_pi fun j =>
      (TriangleDisc.continuous_weight j).comp (continuous_const.prodMk continuous_id))).comp
        continuous_subtype_val
  · refine (TriangleDisc.weight_injective (ρ := 1) (ρ' := 1) fun j => ?_).2
    have := congrFun h (v j)
    simpa only [comp_apply, Prism.corner, Prism.weighted_corner hv] using this

/-- The weighted triangle embeds the plane after shrinking. -/
theorem isEmbedding_corner_shrinkPlane {N : ℕ} {v : Fin 3 → Fin N} (hv : Injective v) :
    IsEmbedding fun z : ℂ => Prism.corner v (shrinkPlane z : ℂ) := by
  have h := (isEmbedding_corner_disc hv).comp
    ((IsEmbedding.inclusion (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))).comp
      shrinkPlane.isEmbedding)
  simpa only [comp_def, inclusion] using h

include hP hM in
/-- **The open middle of a lone face is a plane in the boundary**, its unit disc the middle disc of
the triangle. -/
theorem exists_facePlane (hf : IsLoneFace P f w) {v : Fin 3 → Fin (P.1 + 1)} (hv : Injective v)
    (hvf : ∀ a : Fin (P.1 + 1), (a : ℕ) ∈ f ↔ ∃ j, v j = a) :
    ∃ g : ℂ → manifoldBoundary 3 (tetrahedraSpace P), IsOpenEmbedding g ∧
      (∀ z, ‖z‖ ≤ 1 → ((g z : tetrahedraSpace P) : Fin (P.1 + 1) → ℝ) =
        Prism.corner v ((1 / 2 : ℝ) • z)) ∧
      ∀ z (a : Fin (P.1 + 1)),
        ((g z : tetrahedraSpace P) : Fin (P.1 + 1) → ℝ) a ≠ 0 ↔ (a : ℕ) ∈ f := by
  classical
  have hin : ∀ y : ℂ, ‖y‖ ≤ 1 → Prism.corner v y ∈ labelFace P.1 f := fun y hy => by
    refine mem_labelFace.2 ⟨⟨fun a => ?_, ?_⟩, fun a ha => Prism.weighted_off _ fun j hj =>
      ha ((hvf a).2 ⟨j, hj⟩)⟩
    · simp only [Prism.corner, Prism.weighted_apply]
      exact Finset.sum_nonneg fun j _ => by
        split_ifs
        exacts [TriangleDisc.weight_nonneg_iff.2 hy j, le_rfl]
    · simp only [Prism.corner, Prism.weighted_apply]
      rw [Finset.sum_comm]
      simp [TriangleDisc.sum_weight]
  have hmem : ∀ y : ℂ, ‖y‖ ≤ 1 → Prism.corner v y ∈ tetrahedraSpace P := fun y hy => by
    obtain ⟨M, hMem, he⟩ := hf.exists_member
    exact mem_tetrahedraSpace_iff_labelFace.2
      ⟨M, hMem, labelFace_mono (he ▸ Finset.subset_insert _ _) (hin y hy)⟩
  have hnorm : ∀ z, ‖(shrinkPlane z : ℂ)‖ < 1 := fun z => mem_ball_zero_iff.1 (shrinkPlane z).2
  let g : ℂ → manifoldBoundary 3 (tetrahedraSpace P) := fun z =>
    ⟨⟨Prism.corner v (shrinkPlane z), hmem _ (hnorm z).le⟩,
      hf.mem_manifoldBoundary hP hM (hin _ (hnorm z).le)⟩
  have hemb := isEmbedding_corner_shrinkPlane hv
  have hgcont : Continuous g := (hemb.continuous.subtype_mk _).subtype_mk _
  have hsupp : ∀ z (a : Fin (P.1 + 1)), Prism.corner v (shrinkPlane z) a ≠ 0 ↔ (a : ℕ) ∈ f := by
    refine fun z a => ⟨fun h => ?_, fun ha => ?_⟩
    · by_contra ha
      exact h ((mem_labelFace.1 (hin _ (hnorm z).le)).2 a ha)
    · obtain ⟨j, rfl⟩ := (hvf a).1 ha
      rw [Prism.corner, Prism.weighted_corner hv]
      exact fun h => (hnorm z).ne ((TriangleDisc.exists_weight_eq_zero_iff (hnorm z).le).1 ⟨j, h⟩)
  have hrange : range g = {p : manifoldBoundary 3 (tetrahedraSpace P) |
      ∀ j, 0 < ((p : tetrahedraSpace P) : Fin (P.1 + 1) → ℝ) (v j)} := by
    refine subset_antisymm (range_subset_iff.2 fun z j =>
      ((mem_labelFace.1 (hin _ (hnorm z).le)).1.1 _).lt_of_ne
        ((hsupp z (v j)).2 ((hvf _).2 ⟨j, rfl⟩)).symm) ?_
    rintro ⟨⟨x, hx⟩, hxb⟩ hpos
    replace hpos : ∀ j, 0 < x (v j) := hpos
    obtain ⟨f', w', hf', hxf⟩ := exists_isLoneFace_of_mem_boundary hP hM hxb
    have hff : f = f' := Finset.eq_of_subset_of_card_le (fun a ha => by
        by_contra ha'
        obtain ⟨j, hj⟩ := (hvf ⟨a, Nat.lt_succ_of_le (hf.le_of_mem hP ha)⟩).1 ha
        exact (hpos j).ne' ((mem_labelFace.1 hxf).2 _ (by rw [hj]; exact ha')))
      (by rw [hf.card_eq, hf'.card_eq])
    subst hff
    have hzero : ∀ a, (∀ j, v j ≠ a) → x a = 0 := fun a ha =>
      (mem_labelFace.1 hxf).2 a fun h => by
        obtain ⟨j, hj⟩ := (hvf a).1 h
        exact ha j hj
    have hsum : ∑ j, x (v j) = 1 := by
      rw [← (mem_labelFace.1 hxf).1.2, ← Finset.sum_image fun a _ b _ h => hv h]
      exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hzero a fun j hj =>
        ha (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩)
    obtain ⟨y, hy, hyw⟩ := TriangleDisc.exists_weight_eq fun j => (hpos j).le
    rw [hsum] at hy hyw
    have hylt : ‖y‖ < 1 := hy.lt_of_ne fun h => by
      obtain ⟨j, hj⟩ := (TriangleDisc.exists_weight_eq_zero_iff hy).2 h
      exact (hpos j).ne' ((hyw j).symm.trans hj)
    refine ⟨shrinkPlane.symm ⟨y, mem_ball_zero_iff.2 hylt⟩, Subtype.ext (Subtype.ext ?_)⟩
    show Prism.corner v _ = x
    rw [shrinkPlane.apply_symm_apply, ← Prism.weighted_eq_self hv hzero]
    exact congrArg (Prism.weighted v) (funext hyw)
  refine ⟨g, ⟨IsEmbedding.of_comp hgcont
    (continuous_subtype_val.comp continuous_subtype_val) hemb, ?_⟩, fun z hz => ?_, hsupp⟩
  · rw [hrange, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val))
  · show Prism.corner v (shrinkPlane z : ℂ) = _
    rw [coe_shrinkPlane hz]

end LowDimensionalTopology
