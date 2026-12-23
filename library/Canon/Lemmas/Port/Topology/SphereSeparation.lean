import Canon.Lemmas.Port.Topology.Plane.Separation
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Separation of the two-sphere

Janiszewski's theorem carried to the sphere by stereographic projection: two closed connected
subsets with disconnected intersection separate it. So the frontier of a connected open set with
connected complement is connected, and of two crossing segments only one has its ends joined off
the level of the crossing on its own side.

## Main statements

* `Port.Sphere2.not_isPreconnected_compl_union`: Janiszewski on the sphere.
* `Port.Sphere2.isPreconnected_frontier`: connected frontiers.
* `Port.Sphere2.not_joined_of_cross`: a crossing is not joined on both sides.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Port

variable {X : Type*} [TopologicalSpace X]

/-- A component of an open set is closed in it. -/
lemma closure_connectedComponentIn_inter_subset_of_isOpen [LocallyConnectedSpace X] {U : Set X}
    (hU : IsOpen U) (x : X) :
    closure (connectedComponentIn U x) ∩ U ⊆ connectedComponentIn U x := fun y ⟨hy, hyU⟩ => by
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy _ hU.connectedComponentIn
    (mem_connectedComponentIn hyU)
  rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hyU

/-- A connected open set stays connected without a closed set if one connected part of what is
left lies around every point taken away. -/
lemma isPreconnected_diff_of_nhds [LocallyConnectedSpace X] {O F G : Set X} (hO : IsOpen O)
    (hOc : IsPreconnected O) (hF : IsClosed F) (hG : IsPreconnected G) (hGs : G ⊆ O \ F)
    (h : ∀ x ∈ O ∩ F, ∃ N ∈ 𝓝 x, N \ F ⊆ G) : IsPreconnected (O \ F) := by
  rcases (O ∩ F).eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · rwa [sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 he)]
  have hd : IsOpen (O \ F) := hO.sdiff hF
  have key : ∀ x ∈ O \ F, (connectedComponentIn (O \ F) x ∩ G).Nonempty := fun x hx => by
    by_contra hne
    have hsub : O ⊆ connectedComponentIn (O \ F) x := by
      refine hOc.subset_of_closure_inter_subset hd.connectedComponentIn
        ⟨x, hx.1, mem_connectedComponentIn hx⟩ fun y ⟨hy, hyO⟩ => ?_
      by_cases hyF : y ∈ F
      · obtain ⟨N, hN, hNG⟩ := h y ⟨hyO, hyF⟩
        obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 hy N hN
        exact absurd ⟨z, hz', hNG ⟨hz, (connectedComponentIn_subset _ _ hz').2⟩⟩ hne
      · exact closure_connectedComponentIn_inter_subset_of_isOpen hd x ⟨hy, hyO, hyF⟩
    exact (connectedComponentIn_subset _ _ (hsub hy₀.1)).2 hy₀.2
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨a, ha, haG⟩ := key x hx
  obtain ⟨b, hb, hbG⟩ := key y hy
  refine ⟨connectedComponentIn (O \ F) x, connectedComponentIn_subset _ _,
    mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
  rw [connectedComponentIn_eq ha, connectedComponentIn_eq
    (hG.subset_connectedComponentIn haG hGs hbG), ← connectedComponentIn_eq hb]
  exact mem_connectedComponentIn hy

/-- A component of the complement of a set is not separated from it in a connected space. -/
lemma exists_mem_closure_connectedComponentIn_compl [PreconnectedSpace X] [LocallyConnectedSpace X]
    {V : Set X} (hV : V.Nonempty) {x : X} (hx : x ∈ Vᶜ) :
    ∃ z, z ∈ closure (connectedComponentIn Vᶜ x) ∧ z ∈ V ∨
      z ∈ connectedComponentIn Vᶜ x ∧ z ∈ closure V := by
  by_contra hne
  push Not at hne
  set C := connectedComponentIn Vᶜ x
  have hC : C ⊆ (closure V)ᶜ := fun z hz => (hne z).2 hz
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have ho : IsOpen C := by
    have e : connectedComponentIn (closure V)ᶜ x = C :=
      ((connectedComponentIn_mono x (compl_subset_compl.2 subset_closure)).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hC))
    exact e ▸ isClosed_closure.isOpen_compl.connectedComponentIn
  have hc : IsClosed C := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hxC) fun z hz => (hne z).1 hz)
  obtain ⟨v, hv⟩ := hV
  have : v ∈ C := by rw [IsClopen.eq_univ ⟨hc, ho⟩ ⟨x, hxC⟩]; exact mem_univ v
  exact connectedComponentIn_subset _ _ this hv

/-- A connected set with a component of its complement is connected. -/
lemma isPreconnected_union_connectedComponentIn_compl [PreconnectedSpace X]
    [LocallyConnectedSpace X] {V : Set X} (hV : IsPreconnected V) (x : X) :
    IsPreconnected (V ∪ connectedComponentIn Vᶜ x) := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [empty_union]
    exact isPreconnected_connectedComponentIn
  by_cases hx : x ∈ Vᶜ
  swap
  · rwa [connectedComponentIn_eq_empty hx, union_empty]
  obtain ⟨z, ⟨hzC, hzV⟩ | ⟨hzC, hzV⟩⟩ := exists_mem_closure_connectedComponentIn_compl hne hx
  · have h : IsPreconnected (insert z (connectedComponentIn Vᶜ x)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hzC subset_closure)
    have := hV.union z hzV (mem_insert z _) h
    rwa [union_insert, insert_eq_of_mem (mem_union_left _ hzV)] at this
  · have h : IsPreconnected (insert z V) :=
      hV.subset_closure (subset_insert _ _) (insert_subset hzV subset_closure)
    have := h.union z (mem_insert z _) hzC isPreconnected_connectedComponentIn
    rwa [insert_union, insert_eq_of_mem (mem_union_right _ hzC)] at this

/-- The complement of a component of the complement of a connected set is connected. -/
lemma isPreconnected_compl_connectedComponentIn_compl [PreconnectedSpace X]
    [LocallyConnectedSpace X] {V : Set X} (hV : IsPreconnected V) (hne : V.Nonempty) (x : X) :
    IsPreconnected (connectedComponentIn Vᶜ x)ᶜ := by
  obtain ⟨v, hv⟩ := hne
  refine isPreconnected_of_forall v fun y hy => ⟨V ∪ connectedComponentIn Vᶜ y,
    union_subset (fun z hz hzC => connectedComponentIn_subset _ _ hzC hz) fun z hz hzC =>
      hy ?_, Or.inl hv, ?_, isPreconnected_union_connectedComponentIn_compl hV y⟩
  · rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩)
  · by_cases h : y ∈ V
    exacts [Or.inl h, Or.inr (mem_connectedComponentIn h)]

/-- The unit sphere of space. -/
abbrev Sphere2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace Sphere2

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

instance : PathConnectedSpace Sphere2 :=
  isPathConnected_iff_pathConnectedSpace.1 <| isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one

instance : LocallyPathConnectedSpace Sphere2 :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) Sphere2

/-- The stereographic projection from `v` onto the complex line. -/
def complexChart (v : Sphere2) : OpenPartialHomeomorph Sphere2 ℂ :=
  (stereographic' 2 v).transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

/-- The chart from `v` misses only `v`. -/
lemma complexChart_source (v : Sphere2) : (complexChart v).source = {v}ᶜ := by
  simp [complexChart]

/-- The chart from `v` is onto the line. -/
lemma complexChart_target (v : Sphere2) : (complexChart v).target = univ := by
  simp [complexChart]

/-- A punctured ball of the complex line is connected. -/
lemma isPreconnected_ball_diff (c : ℂ) (r : ℝ) : IsPreconnected (ball c r \ {c}) := by
  have h : ball c r \ {c} =
      (fun p : ℝ × ℂ => c + p.1 • p.2) '' (Ioo 0 r ×ˢ sphere (0 : ℂ) 1) := by
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
      refine ⟨(‖x - c‖, ‖x - c‖⁻¹ • (x - c)), ⟨⟨hpos, mem_ball_iff_norm.1 hx⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · simp only [smul_inv_smul₀ hpos.ne', add_sub_cancel]
    · rintro ⟨⟨t, u⟩, ⟨⟨ht, htr⟩, hu⟩, rfl⟩
      have hn : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      refine ⟨by simpa [dist_eq_norm, norm_smul, hn, abs_of_pos ht] using htr, fun h => ?_⟩
      have : t • u = 0 := add_eq_left.1 h
      simp [ht.ne', norm_ne_zero_iff.1 (hn ▸ one_ne_zero : ‖u‖ ≠ 0)] at this
  rw [h]
  exact (isPreconnected_Ioo.prod
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1)).image _
    (by fun_prop)

/-- A connected open set of the sphere stays connected without one of its points. -/
theorem isPreconnected_diff_singleton {U : Set Sphere2} (hU : IsOpen U) (hUc : IsPreconnected U)
    (v : Sphere2) : IsPreconnected (U \ {v}) := by
  by_cases hv : v ∈ U
  swap
  · rwa [sdiff_singleton_eq_self hv]
  set e := complexChart (-v) with he
  have hvs : v ∈ e.source := by
    rw [he, complexChart_source]; exact ne_neg_of_mem_unit_sphere ℝ v
  have hnear : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e v) :=
    Filter.inter_mem (e.open_target.mem_nhds (e.map_source hvs))
      ((e.continuousAt_symm (e.map_source hvs)).preimage_mem_nhds
        (by rw [e.left_inv hvs]; exact hU.mem_nhds hv))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hnear
  refine isPreconnected_diff_of_nhds hU hUc isClosed_singleton
    (G := e.symm '' (ball (e v) r \ {e v})) ((isPreconnected_ball_diff _ _).image _
      (e.continuousOn_symm.mono fun x hx => (hrs hx.1).1)) ?_ ?_
  · rintro _ ⟨x, ⟨hx, hxv⟩, rfl⟩
    refine ⟨(hrs hx).2, fun h => hxv ?_⟩
    rw [mem_singleton_iff] at h ⊢
    rw [← e.right_inv (hrs hx).1, h]
  · rintro x ⟨-, rfl⟩
    refine ⟨e.source ∩ e ⁻¹' ball (e x) r, (e.continuousOn.isOpen_inter_preimage e.open_source
      isOpen_ball).mem_nhds ⟨hvs, mem_ball_self hr⟩, fun y ⟨⟨hys, hy⟩, hyx⟩ => ?_⟩
    exact ⟨e y, ⟨hy, fun h => hyx (e.injOn hys hvs h)⟩, e.left_inv hys⟩

/-- The complement of the image of a closed set under a stereographic projection from a point off
it. -/
theorem compl_image_complexChart {A : Set Sphere2} {v : Sphere2} (hv : v ∉ A) :
    (complexChart v '' A)ᶜ = complexChart v '' (Aᶜ \ {v}) := by
  set φ := complexChart v with hφ
  have hA : A ⊆ φ.source := fun x hx => by
    rw [hφ, complexChart_source]; exact fun h => hv ((mem_singleton_iff.1 h) ▸ hx)
  have hAv : Aᶜ \ {v} ⊆ φ.source := fun x hx => by
    rw [hφ, complexChart_source]; exact hx.2
  ext z
  obtain ⟨x, hx, rfl⟩ : z ∈ φ '' φ.source := by
    rw [φ.image_source_eq_target, hφ, complexChart_target]; trivial
  rw [mem_compl_iff, φ.injOn.mem_image_iff hA hx, φ.injOn.mem_image_iff hAv hx]
  have hxv : x ≠ v := by
    rw [hφ, complexChart_source] at hx; exact hx
  simp [hxv]

/-- **Janiszewski's theorem** on the sphere: closed connected sets whose intersection splits in
two closed parts separate it, if they do not cover it. -/
theorem not_isPreconnected_compl_union {A B P Q : Set Sphere2} (hA : IsClosed A) (hB : IsClosed B)
    (hP : IsClosed P) (hQ : IsClosed Q) (hI : A ∩ B = P ∪ Q) (hd : Disjoint P Q) {p q : Sphere2}
    (hp : p ∈ P) (hq : q ∈ Q) (hAc : IsPreconnected A) (hBc : IsPreconnected B) {v : Sphere2}
    (hv : v ∉ A ∪ B) : ¬ IsPreconnected (A ∪ B)ᶜ := by
  intro hc
  set U := (A ∪ B)ᶜ with hU
  have hUo : IsOpen U := (hA.union hB).isOpen_compl
  have hvU : v ∈ U := hv
  have hUv : IsPreconnected (U \ {v}) := isPreconnected_diff_singleton hUo hc v
  set φ := complexChart v with hφ
  have hs : ∀ {C : Set Sphere2}, C ⊆ A ∪ B → C ⊆ φ.source := fun hC => by
    rw [hφ, complexChart_source]
    exact fun x hx h => hv ((mem_singleton_iff.1 h) ▸ hC hx)
  have hcomp : ∀ {C : Set Sphere2}, IsClosed C → C ⊆ A ∪ B → IsCompact (φ '' C) :=
    fun hC hCs => hC.isCompact.image_of_continuousOn (φ.continuousOn.mono (hs hCs))
  have hsubA : A ⊆ A ∪ B := subset_union_left
  have hsubB : B ⊆ A ∪ B := subset_union_right
  have hinter : ∀ {C D : Set Sphere2}, C ⊆ A ∪ B → D ⊆ A ∪ B →
      φ '' (C ∩ D) = φ '' C ∩ φ '' D := fun hC hD =>
    φ.injOn.image_inter (hs hC) (hs hD)
  have hPA : P ⊆ A ∪ B := fun x hx => hsubA (hI.ge (Or.inl hx) : x ∈ A ∩ B).1
  have hQA : Q ⊆ A ∪ B := fun x hx => hsubA (hI.ge (Or.inr hx) : x ∈ A ∩ B).1
  refine Port.not_isPreconnected_compl_union (hcomp hA hsubA) (hcomp hB hsubB)
    (hcomp hP hPA).isClosed (hcomp hQ hQA).isClosed
    (by rw [← hinter hsubA hsubB, hI, image_union]) ?_
    (mem_image_of_mem φ hp) (mem_image_of_mem φ hq)
    (hAc.image _ (φ.continuousOn.mono (hs hsubA))) subset_rfl
    (mem_image_of_mem φ (hI.ge (Or.inl hp) : p ∈ A ∩ B).1)
    (mem_image_of_mem φ (hI.ge (Or.inr hq) : q ∈ A ∩ B).1)
    (hBc.image _ (φ.continuousOn.mono (hs hsubB))) subset_rfl
    (mem_image_of_mem φ (hI.ge (Or.inl hp) : p ∈ A ∩ B).2)
    (mem_image_of_mem φ (hI.ge (Or.inr hq) : q ∈ A ∩ B).2) ?_
  · exact disjoint_image_image fun x hx y hy h => hd.ne_of_mem hx hy
      (φ.injOn (hs hPA hx) (hs hQA hy) h)
  · rw [← image_union]
    rw [compl_image_complexChart hv]
    exact hUv.image _ (φ.continuousOn.mono fun y hy => by
      rw [hφ, complexChart_source]; exact hy.2)

/-- Closed connected sets covering the sphere meet in a connected set. -/
theorem isPreconnected_inter {A B : Set Sphere2} (hA : IsClosed A) (hB : IsClosed B)
    (hAc : IsPreconnected A) (hBc : IsPreconnected B) (hcov : A ∪ B = univ) :
    IsPreconnected (A ∩ B) := by
  rcases (A \ B).eq_empty_or_nonempty with he | ⟨a, haA, haB⟩
  · rwa [inter_eq_left.2 (sdiff_eq_empty.1 he)]
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (hA.inter hB)]
  intro u w hu hw hcuw huw
  by_contra hne
  push Not at hne
  obtain ⟨⟨q, hqI, hqu⟩, ⟨p, hpI, hpw⟩⟩ := And.intro (not_subset.1 hne.1) (not_subset.1 hne.2)
  -- a small disc around `a`, off `B`
  set e := complexChart (-a) with he
  have has : a ∈ e.source := by rw [he, complexChart_source]; exact ne_neg_of_mem_unit_sphere ℝ a
  have hnear : e.target ∩ e.symm ⁻¹' Bᶜ ∈ 𝓝 (e a) :=
    Filter.inter_mem (e.open_target.mem_nhds (e.map_source has))
      ((e.continuousAt_symm (e.map_source has)).preimage_mem_nhds
        (by rw [e.left_inv has]; exact hB.isOpen_compl.mem_nhds haB))
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  set D := e.symm '' ball (e a) r with hD
  have hDo : IsOpen D := e.isOpen_image_symm_of_subset_target isOpen_ball
    fun x hx => (hrs (ball_subset_closedBall hx)).1
  have hcl : ∀ s, s ⊆ closedBall (e a) r → ContinuousOn e.symm s := fun s hs =>
    e.continuousOn_symm.mono fun x hx => (hrs (hs hx)).1
  have hDB : ∀ x ∈ e.symm '' closedBall (e a) r, x ∉ B := by
    rintro _ ⟨x, hx, rfl⟩; exact (hrs hx).2
  have hDA : e.symm '' closedBall (e a) r ⊆ A := fun x hx =>
    ((eq_univ_iff_forall.1 hcov x).resolve_right (hDB x hx))
  have haD : a ∈ D := ⟨e a, mem_ball_self hr, e.left_inv has⟩
  have hDbar : IsClosed (e.symm '' closedBall (e a) r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hcl _ subset_rfl)).isClosed
  set C := e.symm '' sphere (e a) r
  have hCA : C ⊆ A \ D := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hDA ⟨x, sphere_subset_closedBall hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have := e.symm.injOn (hrs (ball_subset_closedBall hy)).1
      (hrs (sphere_subset_closedBall hx)).1 hyx
    exact (sphere_disjoint_ball (x := e a) (ε := r)).ne_of_mem hx hy this.symm
  have hA'c : IsPreconnected (A \ D) := by
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed (hA.sdiff hDo)]
    intro u' w' hu' hw' hcov' hd'
    wlog hCu : C ⊆ u' generalizing u' w'
    · have hCc : IsPreconnected C :=
        (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _).image
        _ (hcl _ sphere_subset_closedBall)
      refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hCc u' w' hu' hw'
        (hCA.trans hcov') (by rw [disjoint_iff_inter_eq_empty.1 hd', inter_empty])).resolve_left
          hCu |> this w' u' hw' hu' (hcov'.trans (union_comm u' w').le) hd'.symm).symm
    have key := (hA.sdiff hDo)
    have hsplit : A ⊆ (u' ∪ e.symm '' closedBall (e a) r) ∪ (w' ∩ (A \ D)) := fun x hx => by
      by_cases hxD : x ∈ D
      · obtain ⟨y, hy, rfl⟩ := hxD
        exact .inl (.inr ⟨y, ball_subset_closedBall hy, rfl⟩)
      · exact (hcov' ⟨hx, hxD⟩).imp Or.inl fun h => ⟨h, hx, hxD⟩
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hAc) _ _ (hu'.union hDbar)
      (hw'.inter key) hsplit (by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨-, hx, hxw, -, hxD⟩
        refine hd'.ne_of_mem ?_ hxw rfl
        rcases hx with hx | ⟨y, hy, rfl⟩
        · exact hx
        · rcases (mem_closedBall.1 hy).lt_or_eq with h | h
          · exact absurd ⟨y, h, rfl⟩ hxD
          · exact hCu ⟨y, h, rfl⟩) with h | h
    · refine Or.inl fun x hx => ?_
      rcases h hx.1 with h' | ⟨y, hy, rfl⟩
      · exact h'
      · rcases (mem_closedBall.1 hy).lt_or_eq with h'' | h''
        · exact absurd ⟨y, h'', rfl⟩ hx.2
        · exact hCu ⟨y, h'', rfl⟩
    · exact absurd haD (h haA).2.2
  have hI : (A \ D) ∩ B = (u ∩ (A ∩ B)) ∪ (w ∩ (A ∩ B)) := by
    rw [← union_inter_distrib_right, inter_eq_right.2 hcuw]
    refine Set.ext fun x => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hDB _ ⟨y, ball_subset_closedBall hy, rfl⟩ h.2
  refine not_isPreconnected_compl_union (hA.sdiff hDo) hB (hu.inter (hA.inter hB))
    (hw.inter (hA.inter hB)) hI (huw.mono inter_subset_left inter_subset_left)
    ⟨(hcuw hpI).resolve_right hpw, hpI⟩ ⟨(hcuw hqI).resolve_left hqu, hqI⟩ hA'c hBc
    (v := a) (by rintro (h | h); exacts [h.2 haD, haB h]) ?_
  have e' : (A \ D ∪ B)ᶜ = D := by
    ext x
    refine ⟨fun h => by_contra fun hx => h ((eq_univ_iff_forall.1 hcov x).imp (⟨·, hx⟩) id),
      fun hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    rintro (h | h)
    exacts [h.2 ⟨y, hy, rfl⟩, hDB _ ⟨y, ball_subset_closedBall hy, rfl⟩ h]
  rw [e']
  exact (convex_ball _ _).isPreconnected.image _ (hcl _ ball_subset_closedBall)

/-- A connected open set with connected complement has connected frontier. -/
theorem isPreconnected_frontier {B : Set Sphere2} (hB : IsOpen B) (hc : IsPreconnected B)
    (hc' : IsPreconnected Bᶜ) : IsPreconnected (frontier B) := by
  rw [hB.frontier_eq, Set.sdiff_eq]
  exact isPreconnected_inter isClosed_closure hB.isClosed_compl hc.closure hc'
    (eq_univ_of_forall fun x => (em (x ∈ B)).imp (fun h => subset_closure h) id)

end Sphere2

end Port

end
