import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Notch
import Canon.Other.Proofs.Lemmas.Topology.CircleLift
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# The surface cut at a notch

The surface less the open band about the arc of a notch is a surface whose boundary is what is
left of the old one with the two edges, and its groups inject.

## Main definitions

* `Canon.Carving.Notch.cut`, `Canon.Carving.Notch.cutEdge`
* `Canon.Carving.Notch.cutNhd`, `Canon.Carving.Notch.strip`, `Canon.Carving.Notch.shore`

## Main results

* `Canon.Carving.Notch.isTopologicalManifoldWithBoundary_cut`
* `Canon.Carving.Notch.mem_manifoldBoundary_cut_iff`
* `Canon.Carving.Notch.exists_retraction`, `Canon.Carving.Notch.injective_map_cut`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

namespace Carving.Notch

variable {W : Type} [TopologicalSpace W] {K : Carving W} (n : K.Notch)

/-- The surface less the middle of the band about the arc. -/
def cut : Set K.surface := (n.arc '' (Icc 0 1 ×ˢ Ioo (-2) 2))ᶜ

/-- A neighbourhood of the cut: the surface less a narrower band about the arc. -/
def cutNhd : Set K.surface := (n.arc '' (Icc 0 1 ×ˢ Icc (-1) 1))ᶜ

/-- The open band about the arc. -/
def strip : Set K.surface := n.arc '' (Icc 0 1 ×ˢ Ioo (-2) 2)

/-- The part of the neighbourhood of the cut in the open band on a side. -/
def shore (b : Bool) : Set K.surface :=
  n.arc '' (Icc 0 1 ×ˢ {s | (faceLevel b : ℝ) * s ∈ Ioo 1 2})

/-- The edge of the cut on a side. -/
def cutEdge (b : Bool) : Set K.surface :=
  n.arc '' (Icc 0 1 ×ˢ {2 * (faceLevel b : ℝ)})

theorem arc_mem_cut_iff {p : ℝ × ℝ} (hp : p ∈ arcDomain) : n.arc p ∈ n.cut ↔ 2 ≤ |p.2| := by
  rw [cut, mem_compl_iff, n.injOn_arc.mem_image_iff
    (prod_mono subset_rfl (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))))
    hp, mem_prod, and_iff_right hp.1, ← not_lt, abs_lt, mem_Ioo]

theorem cutEdge_subset_cut (b : Bool) : n.cutEdge b ⊆ n.cut := by
  rintro _ ⟨⟨t, s⟩, ⟨ht, rfl⟩, rfl⟩
  exact (n.arc_mem_cut_iff ⟨ht, by cases b <;> norm_num [faceLevel]⟩).2
    (by rw [abs_mul, abs_faceLevel, abs_two, mul_one])

theorem isPreconnected_cutEdge (b : Bool) : IsPreconnected (n.cutEdge b) :=
  (isPreconnected_Icc.prod isPreconnected_singleton).image _ (n.continuousOn_arc.mono
    (prod_mono subset_rfl (singleton_subset_iff.2 (by cases b <;> norm_num [faceLevel]))))

theorem isClosed_arc_image [T2Space K.surface] {J : Set ℝ} (hJ : IsClosed J)
    (hJ' : J ⊆ Icc (-3) 3) : IsClosed (n.arc '' (Icc 0 1 ×ˢ J)) :=
  ((isCompact_Icc.prod (isCompact_Icc.of_isClosed_subset hJ hJ')).image_of_continuousOn
    (n.continuousOn_arc.mono (prod_mono subset_rfl hJ'))).isClosed

theorem isOpen_arc_image [T2Space K.surface] {J : Set ℝ} (hJ : IsOpen J) (hJ' : J ⊆ Ioo (-3) 3) :
    IsOpen (n.arc '' (Icc 0 1 ×ˢ J)) := by
  have h : n.arc '' (Icc 0 1 ×ˢ J) =
      n.arc '' (Icc 0 1 ×ˢ Ioo (-3) 3) \ n.arc '' (Icc 0 1 ×ˢ (Icc (-3) 3 \ J)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨hp.1, hJ' hp.2⟩, fun ⟨q, hq, he⟩ => ?_⟩
      exact hq.2.2 (n.injOn_arc ⟨hq.1, hq.2.1⟩ ⟨hp.1, Ioo_subset_Icc_self (hJ' hp.2)⟩ he ▸ hp.2)
    · rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
      exact ⟨p, ⟨hp.1, by_contra fun h =>
        hn (mem_image_of_mem _ ⟨hp.1, Ioo_subset_Icc_self hp.2, h⟩)⟩, rfl⟩
  rw [h]
  exact n.isOpen_arc.sdiff (n.isClosed_arc_image (isClosed_Icc.sdiff hJ) sdiff_subset)

theorem isClosed_cut [T2Space K.surface] : IsClosed n.cut :=
  (n.isOpen_arc_image isOpen_Ioo (Ioo_subset_Ioo (by norm_num) (by norm_num))).isClosed_compl

/-- The model of the cut at an edge. -/
private def edgeBox : Set E2 :=
  (fun x : E2 => (x 0, x 1)) ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (2 : ℝ) 4)

private theorem edgeBox_data : Convex ℝ edgeBox ∧ IsClosed edgeBox ∧ IsCompact edgeBox ∧
    (interior edgeBox).Nonempty ∧
    ∀ x ∈ edgeBox, x ∈ frontier edgeBox ↔ x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 2 ∨ x 1 = 4 := by
  set φ : E2 ≃ₜ ℝ × ℝ := ((PiLp.homeomorph 2 fun _ : Fin 2 => ℝ).trans (Homeomorph.piFinTwo _))
  have hφ : (fun x : E2 => (x 0, x 1)) = φ := rfl
  have hcl : IsClosed edgeBox := (isClosed_Icc.prod isClosed_Icc).preimage (by fun_prop)
  refine ⟨?_, hcl, ?_, ?_, fun x hx => ?_⟩
  · exact ((convex_Icc _ _).prod (convex_Icc _ _)).is_linear_preimage
      ⟨fun x y => Prod.ext rfl rfl, fun c x => Prod.ext rfl rfl⟩
  · rw [edgeBox, hφ]
    exact φ.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
  · rw [edgeBox, hφ, ← φ.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
    exact ((nonempty_Ioo.2 zero_lt_one).prod (nonempty_Ioo.2 (by norm_num))).preimage φ.surjective
  · rw [edgeBox, hφ, ← φ.preimage_frontier, mem_preimage, frontier_prod_eq,
      isClosed_Icc.closure_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one,
      frontier_Icc (by norm_num)]
    obtain ⟨h1, h2⟩ := hx
    show (x 0, x 1) ∈ _ ↔ _
    simp only [Set.mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, h1, h2, true_and,
      and_true]
    tauto

/-- Off the edges the cut is open in the surface. -/
private theorem isOpen_offEdges [T2Space K.surface] :
    IsOpen (n.arc '' (Icc 0 1 ×ˢ Icc (-2) 2))ᶜ :=
  (n.isClosed_arc_image isClosed_Icc (Icc_subset_Icc (by norm_num) (by norm_num))).isOpen_compl

/-- At an edge the cut looks like a box at a side. -/
private theorem exists_edgeChart [T2Space K.surface] (b : Bool) :
    ∃ (V : Set edgeBox) (j : V → n.cut), IsOpen V ∧ IsOpenEmbedding j ∧
      (∀ v, (j v : K.surface) = n.arc ((v : edgeBox).1 0, (faceLevel b : ℝ) * (v : edgeBox).1 1)) ∧
      (∀ v : edgeBox, v ∈ V ↔ v.1 1 < 3) := by
  set sg : ℝ := (faceLevel b : ℝ)
  have hsg : sg * sg = 1 := faceLevel_mul_self b
  set V : Set edgeBox := {v | v.1 1 < 3}
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hdom : ∀ v : edgeBox, v.1 1 ≤ 3 → (v.1 0, sg * v.1 1) ∈ arcDomain := fun v hv => by
    refine ⟨v.2.1, abs_le.1 ?_⟩
    rw [abs_mul, show |sg| = 1 from abs_faceLevel b, one_mul, abs_of_nonneg (by linarith [v.2.2.1])]
    exact hv
  have hcut : ∀ v : edgeBox, v.1 1 ≤ 3 → n.arc (v.1 0, sg * v.1 1) ∈ n.cut := fun v hv =>
    (n.arc_mem_cut_iff (hdom v hv)).2 (by
      rw [abs_mul, show |sg| = 1 from abs_faceLevel b, one_mul]
      exact v.2.2.1.trans (le_abs_self _))
  set B' : Set edgeBox := {v | v.1 1 ≤ 3}
  have : CompactSpace edgeBox := isCompact_iff_compactSpace.1 edgeBox_data.2.2.1
  have : CompactSpace B' := isCompact_iff_compactSpace.1
    (isClosed_le (f := fun v : edgeBox => v.1 1) (by fun_prop) continuous_const).isCompact
  let J : B' → n.cut := fun v => ⟨_, hcut v.1 v.2⟩
  have hJ : IsEmbedding J := by
    refine (Continuous.isClosedEmbedding ?_ fun v w h => ?_).isEmbedding
    · exact (n.continuousOn_arc.comp_continuous (by fun_prop) fun v : B' => hdom v.1 v.2).subtype_mk _
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (n.injOn_arc (hdom v.1 v.2) (hdom w.1 w.2)
        (congrArg Subtype.val h))
      refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
      fin_cases i
      · exact h1
      · exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hsg) h2
  let ι : V → B' := fun v => ⟨v.1, (show v.1.1 1 < 3 from v.2).le⟩
  refine ⟨V, J ∘ ι, hV, ⟨hJ.comp (IsEmbedding.inclusion (show V ⊆ B' from fun v hv => (show v.1 1 < 3 from hv).le)),
    ?_⟩,
    fun _ => rfl, fun _ => Iff.rfl⟩
  have hr : range (J ∘ ι) = Subtype.val ⁻¹' (n.arc '' (Icc 0 1 ×ˢ {s | 0 < sg * s ∧ |s| < 3})) := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      have h2 : (2 : ℝ) ≤ v.1.1 1 := v.1.2.2.1
      have h3 : v.1.1 1 < 3 := v.2
      refine mem_image_of_mem n.arc ⟨v.1.2.1, ?_, ?_⟩
      · show 0 < sg * (sg * v.1.1 1)
        rw [← mul_assoc, hsg, one_mul]
        linarith
      · show |sg * v.1.1 1| < 3
        rw [abs_mul, show |sg| = 1 from abs_faceLevel b, one_mul, abs_of_nonneg (by linarith)]
        exact h3
    · rintro ⟨⟨t, s⟩, ⟨ht, hs, hs3⟩, he⟩
      have hs2 : 2 ≤ |s| := (n.arc_mem_cut_iff
        (show (t, s) ∈ arcDomain from ⟨ht, abs_le.1 (le_of_lt hs3)⟩)).1 (he ▸ z.2)
      have habs : |s| = sg * s := by
        rw [← abs_of_pos hs, abs_mul, show |sg| = 1 from abs_faceLevel b, one_mul]
      have hbox : !₂[t, sg * s] ∈ edgeBox := by
        refine ⟨by simpa using ht, ?_, ?_⟩ <;> simp <;> linarith [show |s| < 3 from hs3]
      refine ⟨⟨⟨_, hbox⟩, show (!₂[t, sg * s]) 1 < 3 by simp; linarith [show |s| < 3 from hs3]⟩,
        Subtype.ext ?_⟩
      rw [← he]
      simp [J, ι, ← mul_assoc, hsg]
  rw [hr]
  refine (n.isOpen_arc_image ?_ fun s hs => abs_lt.1 hs.2).preimage continuous_subtype_val
  exact (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
    (isOpen_lt continuous_abs continuous_const)

/-- A point of the cut is off the edges or in the chart at one of them. -/
private theorem cut_cases [T2Space K.surface] (x : n.cut) :
    (x : K.surface) ∈ (n.arc '' (Icc 0 1 ×ˢ Icc (-2) 2))ᶜ ∨
      ∃ (b : Bool) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
        (x : K.surface) = n.arc (t, 2 * (faceLevel b : ℝ)) := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, he⟩ := not_not.1 h
  have h2 := (n.arc_mem_cut_iff (show (t, s) ∈ arcDomain from
    ⟨ht, by linarith [hs.1], by linarith [hs.2]⟩)).1 (he ▸ x.2)
  rcases (abs_eq (two_pos.le (α := ℝ))).1 (le_antisymm (abs_le.2 hs) h2) with rfl | rfl
  · exact ⟨true, t, ht, by simp [faceLevel, he]⟩
  · exact ⟨false, t, ht, by simp [faceLevel, he]⟩

theorem isTopologicalManifoldWithBoundary_cut : IsTopologicalManifoldWithBoundary 2 n.cut := by
  have := K.isSurface.t2Space
  have := K.isSurface.secondCountable
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  rcases n.cut_cases x with hx | ⟨b, t, ht, hx⟩
  · set O : Set K.surface := (n.arc '' (Icc 0 1 ×ˢ Icc (-2) 2))ᶜ
    have hO : IsOpen O := n.isOpen_offEdges
    have hOc : O ⊆ n.cut := compl_subset_compl.2 (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
    obtain ⟨c, hc⟩ := (K.isSurface.of_isOpenEmbedding hO.isOpenEmbedding_subtypeVal).exists_chart
      ⟨(x : K.surface), hx⟩
    have : Nonempty O := ⟨⟨(x : K.surface), hx⟩⟩
    let i : O → n.cut := inclusion hOc
    have hi : IsOpenEmbedding i := ⟨IsEmbedding.inclusion hOc, by
      rw [range_inclusion]
      exact hO.preimage continuous_subtype_val⟩
    refine ⟨(hi.toOpenPartialHomeomorph i).symm.trans c, ?_⟩
    have hxi : x ∈ range i := ⟨⟨x, hx⟩, Subtype.ext rfl⟩
    refine ⟨by simpa using hxi, ?_⟩
    have : (hi.toOpenPartialHomeomorph i).symm x = ⟨x, hx⟩ :=
      (hi.toOpenPartialHomeomorph_left_inv (x := ⟨(x : K.surface), hx⟩))
    show (hi.toOpenPartialHomeomorph i).symm x ∈ c.source
    rw [this]
    exact hc
  · obtain ⟨V, j, hV, hj, hje, hVm⟩ := n.exists_edgeChart b
    have hM := isTopologicalManifoldWithBoundary_of_convex edgeBox_data.1 edgeBox_data.2.1
      edgeBox_data.2.2.2.1 edgeBox_data.2.2.1.isBounded
    set v : edgeBox := ⟨!₂[t, 2], by refine ⟨by simpa using ht, ?_, ?_⟩ <;> norm_num⟩
    have hv : v ∈ V := (hVm v).2 (by simp [v]; norm_num)
    obtain ⟨c, hc⟩ := (hM.of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal).exists_chart ⟨v, hv⟩
    have : Nonempty V := ⟨⟨v, hv⟩⟩
    have hjv : j ⟨v, hv⟩ = x := Subtype.ext (by
      rw [hje, hx]
      simp [v, mul_comm])
    refine ⟨(hj.toOpenPartialHomeomorph j).symm.trans c, ?_, ?_⟩
    · simp [← hjv]
    · show (hj.toOpenPartialHomeomorph j).symm x ∈ c.source
      rw [← hjv, hj.toOpenPartialHomeomorph_left_inv]
      exact hc

/-- The boundary of the cut is what is left of the boundary with the two edges. -/
theorem mem_manifoldBoundary_cut_iff (x : n.cut) :
    x ∈ manifoldBoundary 2 n.cut ↔
      (x : K.surface) ∈ manifoldBoundary 2 K.surface ∨ ∃ b, (x : K.surface) ∈ n.cutEdge b := by
  have := K.isSurface.t2Space
  rcases n.cut_cases x with hx | ⟨b, t, ht, hx⟩
  · set O : Set K.surface := (n.arc '' (Icc 0 1 ×ˢ Icc (-2) 2))ᶜ
    have hO : IsOpen O := n.isOpen_offEdges
    have hOc : O ⊆ n.cut := compl_subset_compl.2 (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
    have hi : IsOpenEmbedding (inclusion hOc) := ⟨IsEmbedding.inclusion hOc, by
      rw [range_inclusion]
      exact hO.preimage continuous_subtype_val⟩
    have h1 := mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 2) hi ⟨x, hx⟩
    have h2 := mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 2)
      hO.isOpenEmbedding_subtypeVal ⟨(x : K.surface), hx⟩
    rw [show inclusion hOc ⟨x, hx⟩ = x from Subtype.ext rfl] at h1
    rw [h1, ← h2]
    refine ⟨Or.inl, fun h => h.resolve_right ?_⟩
    rintro ⟨b, ⟨t, s⟩, ⟨ht, rfl⟩, he⟩
    refine hx ⟨(t, 2 * (faceLevel b : ℝ)), ⟨ht, ?_⟩, he⟩
    cases b <;> norm_num [faceLevel]
  · refine iff_of_true ?_ (.inr ⟨b, hx ▸ mem_image_of_mem _ ⟨ht, rfl⟩⟩)
    obtain ⟨V, j, hV, hj, hje, hVm⟩ := n.exists_edgeChart b
    set v : edgeBox := ⟨!₂[t, 2], by refine ⟨by simpa using ht, ?_, ?_⟩ <;> norm_num⟩
    have hv : v ∈ V := (hVm v).2 (by simp [v]; norm_num)
    have hjv : j ⟨v, hv⟩ = x := Subtype.ext (by
      rw [hje, hx]
      simp [v, mul_comm])
    rw [← hjv, mem_manifoldBoundary_iff_of_isOpenEmbedding hj,
      ← mem_manifoldBoundary_iff_of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal,
      mem_manifoldBoundary_convex_iff edgeBox_data.1 edgeBox_data.2.1 edgeBox_data.2.2.2.1,
      edgeBox_data.2.2.2.2 _ v.2]
    exact .inr (.inr (.inl (by simp [v])))

theorem isOpen_cutNhd [T2Space K.surface] : IsOpen n.cutNhd :=
  (n.isClosed_arc_image isClosed_Icc (Icc_subset_Icc (by norm_num) (by norm_num))).isOpen_compl

theorem isOpen_strip [T2Space K.surface] : IsOpen n.strip :=
  n.isOpen_arc_image isOpen_Ioo (Ioo_subset_Ioo (by norm_num) (by norm_num))

theorem cut_subset_cutNhd : n.cut ⊆ n.cutNhd :=
  compl_subset_compl.2
    (image_mono (prod_mono subset_rfl fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))

theorem cutNhd_union_strip : n.cutNhd ∪ n.strip = univ :=
  eq_univ_of_forall fun z => or_iff_not_imp_left.2 fun h => by
    obtain ⟨q, hq, rfl⟩ := not_not.1 h
    exact mem_image_of_mem _ ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩

private theorem shore_levels (b : Bool) :
    {s : ℝ | (faceLevel b : ℝ) * s ∈ Ioo 1 2} ⊆ Ioo (-2) 2 := fun s hs => by
  cases b <;> norm_num [faceLevel] at hs ⊢ <;> constructor <;> linarith

theorem isOpen_shore [T2Space K.surface] (b : Bool) : IsOpen (n.shore b) :=
  n.isOpen_arc_image (isOpen_Ioo.preimage (continuous_const.mul continuous_id))
    ((shore_levels b).trans (Ioo_subset_Ioo (by norm_num) (by norm_num)))

theorem cutNhd_inter_strip : n.cutNhd ∩ n.strip = n.shore true ∪ n.shore false := by
  have hsub : Icc (-1 : ℝ) 1 ⊆ Icc (-3) 3 := Icc_subset_Icc (by norm_num) (by norm_num)
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨hn, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    by_cases h1 : 1 < s
    · exact .inl (mem_image_of_mem _ ⟨ht, by simpa [faceLevel] using And.intro h1 hs.2⟩)
    by_cases h2 : s < -1
    · exact .inr (mem_image_of_mem _ ⟨ht, by simp [faceLevel]; constructor <;> linarith [hs.1]⟩)
    exact absurd (mem_image_of_mem _ (show (t, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from
      ⟨ht, not_lt.1 h2, not_lt.1 h1⟩)) hn
  all_goals
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    refine ⟨fun ⟨q, hq, he⟩ => ?_, mem_image_of_mem _ ⟨ht, shore_levels _ hs⟩⟩
    rw [n.injOn_arc ⟨hq.1, hsub hq.2⟩ ⟨ht, Ioo_subset_Icc_self.trans
      (Icc_subset_Icc (by norm_num) (by norm_num)) (shore_levels _ hs)⟩ he] at hq
    simp [faceLevel] at hs
    linarith [hq.2.1, hq.2.2, hs.1, hs.2]

theorem disjoint_shore : Disjoint (n.shore true) (n.shore false) := by
  refine disjoint_left.2 fun z ⟨p, hp, hpe⟩ ⟨q, hq, hqe⟩ => ?_
  have h3 : Ioo (-2 : ℝ) 2 ⊆ Icc (-3) 3 :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  rw [n.injOn_arc ⟨hq.1, h3 (shore_levels _ hq.2)⟩ ⟨hp.1, h3 (shore_levels _ hp.2)⟩
    (hqe.trans hpe.symm)] at hq
  have h1 := hp.2
  have h2 := hq.2
  simp [faceLevel] at h1 h2
  linarith [h1.1, h2.1]

/-- A shore is a band over an interval, so simply connected. -/
theorem isSimplyConnected_shore (b : Bool) : IsSimplyConnected (n.shore b) := by
  have : T2Space K.surface := K.isSurface.t2Space
  have : CompactSpace arcDomain := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hinv : IsEmbedding fun p : arcDomain => n.arc p :=
    ((n.continuousOn_arc.comp_continuous continuous_subtype_val fun p => p.2).isClosedEmbedding
      fun p q h => Subtype.ext (n.injOn_arc p.2 q.2 h)).isEmbedding
  set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {s | (faceLevel b : ℝ) * s ∈ Ioo 1 2}
  have hDA : D ⊆ arcDomain := prod_mono subset_rfl ((shore_levels b).trans
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))))
  have hD : Convex ℝ D := (convex_Icc _ _).prod
    ((convex_Ioo (1 : ℝ) 2).is_linear_preimage (IsLinearMap.isLinearMap_smul (faceLevel b : ℝ)))
  have hne : D.Nonempty :=
    ⟨(0, 3 / 2 * faceLevel b), left_mem_Icc.2 zero_le_one, by cases b <;> norm_num [faceLevel]⟩
  rw [shore, show n.arc '' D = (fun p : arcDomain => n.arc p) '' (Subtype.val ⁻¹' D) from by
    rw [← image_image n.arc Subtype.val, Subtype.image_preimage_coe, inter_eq_right.2 hDA]]
  refine (IsEmbedding.isSimplyConnected_image hinv).2 ?_
  have := hD.contractibleSpace hne
  refine (IsEmbedding.subtypeVal.isSimplyConnected_image).1 ?_
  rw [Subtype.image_preimage_coe, inter_eq_right.2 hDA]
  exact (inferInstanceAs (SimplyConnectedSpace D))

/-- The neighbourhood of the cut is drawn back onto the cut. -/
theorem exists_retraction : ∃ R : C(n.cutNhd, n.cut), ∀ (x : n.cut) (hx : (x : K.surface) ∈ n.cutNhd),
    R ⟨x, hx⟩ = x := by
  classical
  have := K.isSurface.t2Space
  set Zn := n.arc '' (Icc 0 1 ×ˢ {s | |s| ∈ Icc 1 2})
  have : CompactSpace arcDomain := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hinv : IsEmbedding fun p : arcDomain => n.arc p :=
    ((n.continuousOn_arc.comp_continuous continuous_subtype_val fun p => p.2).isClosedEmbedding
      fun p q h => Subtype.ext (n.injOn_arc p.2 q.2 h)).isEmbedding
  let push : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, if 0 ≤ p.2 then max p.2 2 else min p.2 (-2))
  let r : n.cutNhd → K.surface := fun z =>
    if h : (z : K.surface) ∈ Zn then n.arc (push h.choose) else z
  have hZdom : ∀ {p}, p ∈ Icc (0 : ℝ) 1 ×ˢ {s : ℝ | |s| ∈ Icc (1 : ℝ) 2} → p ∈ arcDomain :=
    fun {p} hp => ⟨hp.1, by linarith [(abs_le.1 hp.2.2).1], by linarith [(abs_le.1 hp.2.2).2]⟩
  have hpush : ∀ {p}, p ∈ Icc (0 : ℝ) 1 ×ˢ {s : ℝ | |s| ∈ Icc (1 : ℝ) 2} →
      push p ∈ arcDomain ∧ 2 ≤ |(push p).2| ∧ (2 ≤ |p.2| → push p = p) := fun {p} hp => by
    have h12 := abs_le.1 hp.2.2
    by_cases h0 : 0 ≤ p.2
    · simp only [push, if_pos h0]
      refine ⟨⟨hp.1, by linarith [le_max_right p.2 2], max_le (by linarith) (by norm_num)⟩,
        (le_max_right _ _).trans (le_abs_self _), fun h => Prod.ext rfl ?_⟩
      rw [abs_of_nonneg h0] at h
      exact max_eq_left h
    · simp only [push, if_neg h0]
      refine ⟨⟨hp.1, le_min (by linarith) (by norm_num), by linarith [min_le_right p.2 (-2)]⟩,
        ?_, fun h => Prod.ext rfl ?_⟩
      · exact le_trans (by linarith [min_le_right p.2 (-2)]) (neg_le_abs _)
      · rw [abs_of_neg (not_le.1 h0)] at h
        exact min_eq_left (by linarith)
  have hrcut : ∀ z, r z ∈ n.cut := fun z => by
    by_cases h : (z : K.surface) ∈ Zn
    · simp only [r, dif_pos h]
      exact (n.arc_mem_cut_iff (hpush h.choose_spec.1).1).2 (hpush h.choose_spec.1).2.1
    · simp only [r, dif_neg h]
      rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, he⟩
      refine h (he ▸ mem_image_of_mem _ ⟨ht, ?_, (abs_lt.2 hs).le⟩)
      by_contra hlt
      exact z.2 (he ▸ mem_image_of_mem _ ⟨ht, abs_le.1 (not_le.1 hlt).le⟩)
  have hrid : ∀ z : n.cutNhd, (z : K.surface) ∈ n.cut → r z = z := fun z hz => by
    by_cases h : (z : K.surface) ∈ Zn
    · simp only [r, dif_pos h]
      rw [(hpush h.choose_spec.1).2.2 ?_, h.choose_spec.2]
      exact (n.arc_mem_cut_iff (hZdom h.choose_spec.1)).1 (by rw [h.choose_spec.2]; exact hz)
    · simp [r, dif_neg h]
  have hZc : IsClosed Zn := n.isClosed_arc_image
    (isClosed_Icc.preimage continuous_abs)
    fun s hs => ⟨by linarith [(abs_le.1 hs.2).1], by linarith [(abs_le.1 hs.2).2]⟩
  have hrc : Continuous r := by
    rw [← continuousOn_univ, show (univ : Set n.cutNhd) = Subtype.val ⁻¹' Zn ∪ Subtype.val ⁻¹' n.cut from
      (eq_univ_of_forall fun z => by
        by_cases h : (z : K.surface) ∈ Zn
        · exact .inl h
        · exact .inr (by simpa [r, dif_neg h] using hrcut z)).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuous_subtype_val.continuousOn.congr hrid)
      (hZc.preimage continuous_subtype_val) (n.isClosed_cut.preimage continuous_subtype_val)
    rw [continuousOn_iff_continuous_domRestrict]
    let q : (Subtype.val ⁻¹' Zn : Set n.cutNhd) → arcDomain := fun z =>
      ⟨(z.2 : (z.1 : K.surface) ∈ Zn).choose, hZdom (z.2 : (z.1 : K.surface) ∈ Zn).choose_spec.1⟩
    have hq : Continuous q := by
      rw [hinv.continuous_iff, show ((fun p : arcDomain => n.arc p) ∘ q) =
        fun z => (z.1 : K.surface) from funext fun z => (z.2 : (z.1 : K.surface) ∈ Zn).choose_spec.2]
      fun_prop
    have hqm : ∀ z, (q z : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ {s : ℝ | |s| ∈ Icc (1 : ℝ) 2} := fun z =>
      (z.2 : (z.1 : K.surface) ∈ Zn).choose_spec.1
    have hpc : Continuous fun z => push (q z) := by
      have hne : ∀ z, (q z : ℝ × ℝ).2 ≠ 0 := fun z h0 => by
        have := (hqm z).2.1
        rw [h0, abs_zero] at this
        linarith
      have hpushc : ContinuousOn push {p | p.2 ≠ 0} := by
        intro p hp
        rcases lt_or_gt_of_ne (show p.2 ≠ 0 from hp) with h | h
        · refine ContinuousAt.continuousWithinAt (ContinuousAt.congr (f := fun p : ℝ × ℝ =>
            (p.1, min p.2 (-2))) (by fun_prop) ?_)
          filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with w hw
          simp [push, if_neg (not_le.2 hw)]
        · refine ContinuousAt.continuousWithinAt (ContinuousAt.congr (f := fun p : ℝ × ℝ =>
            (p.1, max p.2 2)) (by fun_prop) ?_)
          filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with w hw
          simp [push, if_pos (le_of_lt hw)]
      exact hpushc.comp_continuous (continuous_subtype_val.comp hq) hne
    refine (n.continuousOn_arc.comp_continuous hpc fun z => (hpush (hqm z)).1).congr fun z => ?_
    show n.arc (push (q z)) = r z.1
    simp only [r, q]
    rw [dif_pos (show (z.1 : K.surface) ∈ Zn from z.2)]
  exact ⟨⟨fun z => ⟨r z, hrcut z⟩, hrc.subtype_mk _⟩, fun x hx => Subtype.ext (hrid ⟨x, hx⟩ x.2)⟩

/-- The groups of the cut inject into those of the surface. -/
theorem injective_map_cut (x : n.cut) : Injective (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(n.cut, K.surface)) x) := by
  have := K.isSurface.t2Space
  have hI : ∀ e : (n.cutNhd ∩ n.strip : Set K.surface),
      Subsingleton (FundamentalGroup (n.cutNhd ∩ n.strip : Set K.surface) e) := fun e => by
    refine ⟨fun c d => ?_⟩
    suffices ∀ c : FundamentalGroup (n.cutNhd ∩ n.strip : Set K.surface) e,
        c = FundamentalGroup.fromPath ⟦Path.refl e⟧ from (this c).trans (this d).symm
    intro c
    induction c using Path.Homotopic.Quotient.ind with | mk γ =>
    refine Path.Homotopic.Quotient.eq.2 ?_
    obtain ⟨b, hb⟩ : ∃ b, ∀ t, (γ t : K.surface) ∈ n.shore b := by
      rcases isPreconnected_iff_subset_of_disjoint.1
          (isPreconnected_range (continuous_subtype_val.comp γ.continuous)) _ _
          (n.isOpen_shore true) (n.isOpen_shore false)
          (range_subset_iff.2 fun t => n.cutNhd_inter_strip.subset (γ t).2)
          (eq_empty_of_forall_notMem fun z hz => disjoint_left.1 n.disjoint_shore hz.2.1 hz.2.2)
        with h | h <;> exact ⟨_, fun t => h (mem_range_self t)⟩
    have := (n.isSimplyConnected_shore b).simplyConnectedSpace
    have hsub : n.shore b ⊆ n.cutNhd ∩ n.strip := n.cutNhd_inter_strip.symm ▸ by
      cases b
      exacts [subset_union_right, subset_union_left]
    have he : (e : K.surface) ∈ n.shore b := by simpa using hb 0
    let δ : Path (⟨e, he⟩ : n.shore b) ⟨e, he⟩ :=
      { toFun := fun t => ⟨γ t, hb t⟩
        continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
        source' := Subtype.ext (congrArg Subtype.val γ.source :)
        target' := Subtype.ext (congrArg Subtype.val γ.target :) }
    exact (SimplyConnectedSpace.paths_homotopic δ (Path.refl _)).map
      ⟨inclusion hsub, continuous_inclusion hsub⟩
  have key := fundamentalGroup_map_injective_of_union_subset n.isOpen_cutNhd n.isOpen_strip
    (V := univ) (subset_univ _) (subset_univ _) (fun z _ => n.cutNhd_union_strip.superset (mem_univ z))
    (fun z _ O hO => by
      obtain ⟨N, hNO, hN, hzN, hs⟩ := K.isSurface.exists_isSimplyConnected_nhds z O hO
      exact ⟨N, hN, hzN, hNO, hs.simplyConnectedSpace⟩)
    (fun e => @injective_of_subsingleton _ _ (hI e) _)
    (fun e => @injective_of_subsingleton _ _ (hI e) _) (inclusion n.cut_subset_cutNhd x)
  obtain ⟨R, hR⟩ := n.exists_retraction
  have hid : R.comp ⟨inclusion n.cut_subset_cutNhd, continuous_inclusion n.cut_subset_cutNhd⟩ =
      ContinuousMap.id n.cut := ContinuousMap.ext fun z => hR z _
  intro a b hab
  have h1 := fundamentalGroup_map_injective_of_comp (g := R) (f := ⟨inclusion n.cut_subset_cutNhd,
    continuous_inclusion n.cut_subset_cutNhd⟩) (x := x) (by rw [hid]; exact fundamentalGroup_map_id_injective x)
  refine h1 (key ?_)
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  induction b using Path.Homotopic.Quotient.ind with | mk δ =>
  obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 hab
  exact Path.Homotopic.Quotient.eq.2
    (Path.Homotopic.map ⟨F⟩ ⟨fun z => (⟨z, mem_univ _⟩ : (univ : Set K.surface)), by fun_prop⟩)

end Carving.Notch

end Canon

end
