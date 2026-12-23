import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.CircleCrossings
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Shrink
import Canon.Other.Proofs.Lemmas.Topology.SphereTheta

/-!
# An arc back to one face crosses the seam as often as an arc of its rim

In a crossing minimal carving let an arc of the colours run from the rim of a face back to it,
beside the slab. Of the two arcs of the rim between its ends one is crossed by the seam no more
often than the arc, since the other makes with it a circle that parts the faces of the slab.

## Main results

* `Canon.Carving.IsCrossingMinimal.exists_rimArc_ncard_le`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

namespace Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] {K : Carving W}

/-- A point of the body is off the thinned open slabs when it is off the slabs next to their
middles. -/
theorem mem_balls_shrink {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {x : W} (hx : x ∈ K.body)
    (hthin : ∀ l w, x = K.slab l w → r ≤ |(w.2 : ℝ)|) : x ∈ (K.shrink hr).balls := by
  refine ⟨hx, fun hm => ?_⟩
  obtain ⟨l, v, hv, rfl⟩ := mem_iUnion.1 hm
  have h1 := hthin l (v.1, scaleLevel (Ioo_subset_Ioc_self hr) v.2) rfl
  have h2 : |r * (v.2 : ℝ)| < r := by
    rw [abs_mul, abs_of_pos hr.1]
    exact mul_lt_of_lt_one_right hr.1 hv
  exact h2.not_ge h1

/-- Of the two arcs of a rim between the ends of an arc beside its slab one is crossed by the seam
no more often than that arc, if the carving is crossing minimal. -/
theorem IsCrossingMinimal.exists_rimArc_ncard_le (hK : K.IsCrossingMinimal) {j : Fin K.numSlabs}
    {b : Bool} {r L : ℝ} (hr : 0 < r) (hrL : r < L) (hL : L < 1)
    {u v : closedBall (0 : E2) 1} (hu : ‖(u : E2)‖ = 1) (hv : ‖(v : E2)‖ = 1)
    (huc : u ∉ K.crossings j) (hvc : v ∉ K.crossings j)
    {β : Path (K.slab j (u, scaleLevel ⟨hr.trans hrL, hL.le⟩ (faceLevel b)))
      (K.slab j (v, scaleLevel ⟨hr.trans hrL, hL.le⟩ (faceLevel b)))}
    (hβ : Injective β) (hpaint : ∀ t, β t ∈ K.paint)
    (hthin : ∀ t l w, β t = K.slab l w → r < |(w.2 : ℝ)|)
    (hbeside : ∀ t, t ≠ 0 → t ≠ 1 → ∀ w, β t = K.slab j w →
      (faceLevel b : ℝ) * w.2 ∉ Icc r L)
    (hfin : (range β ∩ K.seam).Finite)
    (hchange : ∀ y ∈ range β ∩ K.seam,
      y ∈ closure (range β \ K.outer) ∧ y ∈ closure (range β \ K.bandSides)) :
    ∃ A : Set (closedBall (0 : E2) 1), IsPreconnected A ∧
      A ⊆ {z | ‖(z : E2)‖ = 1} ∧ u ∈ A ∧ v ∈ A ∧
      (A ∩ K.crossings j).ncard ≤ (range β ∩ K.seam).ncard := by
  classical
  have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, hrL.trans hL⟩
  have hL0 : 0 < L := hr.trans hrL
  have h := K.slabsInBody'
  have hfl := abs_faceLevel b
  have ht := hK.isTransverse
  set K' := K.shrink hr' with hK'def
  let lvl := scaleLevel ⟨hL0, hL.le⟩ (faceLevel b)
  -- the face with its collar
  have hM : ∀ p : planeDisc, (0 : ℝ) < max (1 / 2) ‖p.1‖ := fun p =>
    lt_max_of_lt_left one_half_pos
  have hzm : ∀ p : planeDisc, (max (1 / 2) ‖p.1‖)⁻¹ • p.1 ∈ closedBall (0 : E2) 1 := fun p => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hM p).le,
      inv_mul_le_one₀ (hM p)]
    exact le_max_right _ _
  have hsm : ∀ p : planeDisc, r + max 0 (2 * ‖p.1‖ - 1) * (L - r) ∈ Icc r L := fun p => by
    have h1 : max 0 (2 * ‖p.1‖ - 1) ≤ 1 :=
      max_le zero_le_one (by linarith [mem_closedBall_zero_iff.1 p.2])
    have h2 : (0 : ℝ) ≤ max 0 (2 * ‖p.1‖ - 1) := le_max_left _ _
    constructor <;> nlinarith
  have htm : ∀ p : planeDisc,
      (r + max 0 (2 * ‖p.1‖ - 1) * (L - r)) * (faceLevel b : ℝ) ∈ Icc (-1 : ℝ) 1 := fun p => by
    rw [mem_Icc, ← abs_le, abs_mul, hfl, mul_one, abs_of_pos (hr.trans_le (hsm p).1)]
    linarith [(hsm p).2]
  let Z : planeDisc → Slab := fun p => (⟨_, hzm p⟩, ⟨_, htm p⟩)
  have hZc : Continuous Z := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk (by fun_prop) _)
    exact ((continuous_const.max (continuous_norm.comp continuous_subtype_val)).inv₀
      fun p => (hM p).ne').smul continuous_subtype_val
  have hfl0 : (faceLevel b : ℝ) ≠ 0 := fun h0 => by simp [h0] at hfl
  have hZi : Injective Z := fun p q e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e1' := congrArg Subtype.val e1
    have e2' : max 0 (2 * ‖p.1‖ - 1) = max 0 (2 * ‖q.1‖ - 1) :=
      mul_right_cancel₀ (sub_ne_zero.2 hrL.ne')
        (add_left_cancel (mul_right_cancel₀ hfl0 (congrArg Subtype.val e2)))
    have hM' : max (1 / 2) ‖p.1‖ = max (1 / 2) ‖q.1‖ := by
      rcases le_total ‖p.1‖ (1 / 2) with hp | hp <;> rcases le_total ‖q.1‖ (1 / 2) with hq | hq
      · rw [max_eq_left hp, max_eq_left hq]
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at e2'
        rw [max_eq_left hp, max_eq_right hq]
        linarith
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at e2'
        rw [max_eq_right hp, max_eq_left hq]
        linarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)] at e2'
        rw [max_eq_right hp, max_eq_right hq]
        linarith
    simp only [hM'] at e1'
    exact Subtype.ext (smul_right_injective E2 (inv_ne_zero (hM q).ne') e1')
  let E : planeDisc → W := fun p => K.slab j (Z p)
  have hEi : Injective E := (h.isEmbedding j).injective.comp hZi
  have hEc : Continuous E := (h.isEmbedding j).continuous.comp hZc
  have hrim : ∀ {p : planeDisc}, ‖p.1‖ = 1 → Z p = (p, lvl) := fun {p} hp => by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (max (1 / 2) ‖p.1‖)⁻¹ • p.1 = p.1
      rw [hp, max_eq_right (by norm_num), inv_one, one_smul]
    · show (r + max 0 (2 * ‖p.1‖ - 1) * (L - r)) * (faceLevel b : ℝ) = L * (faceLevel b : ℝ)
      rw [hp, max_eq_right (by norm_num)]
      ring
  have hEside : ∀ p, (faceLevel b : ℝ) * (Z p).2 ∈ Icc r L := fun p => by
    show (faceLevel b : ℝ) * ((r + max 0 (2 * ‖p.1‖ - 1) * (L - r)) * faceLevel b) ∈ Icc r L
    rw [mul_left_comm, faceLevel_mul_self, mul_one]
    exact hsm p
  have hEr : ∀ p, r ≤ |((Z p).2 : ℝ)| := fun p => by
    rw [← abs_faceLevel_mul b]
    exact (hEside p).1.trans (le_abs_self _)
  -- the two centres
  set o : closedBall (0 : E2) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  set c := slabFace K'.slab (j, b) o
  set x := slabFace K'.slab (j, !b) o
  have hE0 : E o = c := by
    refine congrArg (K.slab j) (Prod.ext (Subtype.ext (smul_zero _)) (Subtype.ext ?_))
    show (r + max 0 (2 * ‖(0 : E2)‖ - 1) * (L - r)) * (faceLevel b : ℝ) = r * faceLevel b
    simp
  have hEballs : range E ⊆ K'.balls := range_subset_iff.2 fun p =>
    mem_balls_shrink hr' (h.range_subset j (mem_range_self _)) fun l w e => by
      obtain ⟨-, e'⟩ := slab_apply_eq h.isEmbedding h.disjoint e
      exact e' ▸ hEr p
  have : PreconnectedSpace planeDisc :=
    Subtype.preconnectedSpace (convex_closedBall (0 : E2) 1).isPreconnected
  have hEball : range E ⊆ connectedComponentIn K'.balls c :=
    (isPreconnected_range hEc).subset_connectedComponentIn ⟨o, hE0⟩ hEballs
  set S := K'.ballSphere c
  have hES : ∀ p, E p ∈ S := fun p => by
    refine ⟨hEball (mem_range_self p), ?_⟩
    rcases le_total (1 / 2) ‖p.1‖ with hp | hp
    · refine .inl ((h.mem_iff j (Z p)).2 ?_)
      show ‖(max (1 / 2) ‖p.1‖)⁻¹ • p.1‖ = 1
      rw [max_eq_right hp, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    · refine .inr (mem_iUnion.2 ⟨(j, b), (Z p).1, congrArg (K.slab j) (Prod.ext rfl
        (Subtype.ext ?_))⟩)
      show r * (faceLevel b : ℝ) = (r + max 0 (2 * ‖p.1‖ - 1) * (L - r)) * faceLevel b
      rw [max_eq_left (by linarith : 2 * ‖p.1‖ - 1 ≤ 0)]
      ring
  have hxb : x ∈ connectedComponentIn K'.balls c := K'.slabFace_mem_ball j b (!b) o o
  have hxS : x ∈ S := ⟨hxb, .inr (mem_iUnion.2 ⟨(j, !b), mem_range_self o⟩)⟩
  have hxE : x ∉ range E := fun ⟨p, e⟩ => by
    obtain ⟨-, e'⟩ := slab_apply_eq h.isEmbedding h.disjoint e
    have h1 : ((Z p).2 : ℝ) = r * (faceLevel (!b) : ℝ) := congrArg (fun w : Slab => (w.2 : ℝ)) e'
    have h2 := (hEside p).1
    rw [h1] at h2
    cases b <;> simp [faceLevel] at h2 <;> linarith
  have hxβ : x ∉ range β := fun ⟨t, e⟩ => by
    have h1 : r < |r * (faceLevel (!b) : ℝ)| := hthin t j _ e
    rw [abs_mul, abs_faceLevel, mul_one, abs_of_pos hr] at h1
    exact h1.false
  have hEu : E u = K.slab j (u, lvl) := congrArg (K.slab j) (hrim hu)
  have hEv : E v = K.slab j (v, lvl) := congrArg (K.slab j) (hrim hv)
  have hβballs : range β ⊆ K'.balls := range_subset_iff.2 fun t =>
    mem_balls_shrink hr' (h.subset (hpaint t)) fun l w e => (hthin t l w e).le
  have hβball : range β ⊆ connectedComponentIn K'.balls c := by
    rw [connectedComponentIn_eq (hEball (mem_range_self u))]
    exact (isPreconnected_range β.continuous).subset_connectedComponentIn
      ⟨0, β.source.trans hEu.symm⟩ hβballs
  have hβS : ∀ t, β t ∈ S := fun t => ⟨hβball (mem_range_self t), .inl (hpaint t)⟩
  -- the circle
  obtain ⟨χ⟩ := K'.exists_homeomorph_ballSphere (slabFace_mem_balls (K := K') (j, b) o)
  let f : planeDisc → S := fun p => ⟨E p, hES p⟩
  have hfe : IsEmbedding f :=
    IsEmbedding.of_comp (hEc.subtype_mk hES) continuous_subtype_val
      (hEc.isClosedEmbedding hEi).isEmbedding
  let β' : Path (f u) (f v) :=
    { toFun := fun t => ⟨β t, hβS t⟩
      continuous_toFun := β.continuous.subtype_mk _
      source' := Subtype.ext (β.source.trans hEu.symm)
      target' := Subtype.ext (β.target.trans hEv.symm) }
  have hβf : ∀ t, t ≠ 0 → t ≠ 1 → β' t ∉ range f := fun t h0 h1 ⟨p, e⟩ =>
    hbeside t h0 h1 (Z p) (congrArg Subtype.val e).symm (hEside p)
  obtain ⟨A, B, -, hB, hBc, hAB, hmeet, γ, hγ, hγi, hγr, R, hR, hRcl, hxR, hfR⟩ :=
    exists_circle_beside_disc χ hfe hu hv (β := β')
      (fun s t e => hβ (congrArg Subtype.val e))
      hβf
      (x := ⟨x, hxS⟩) (fun ⟨p, e⟩ => hxE ⟨p, congrArg Subtype.val e⟩)
      (fun ⟨t, e⟩ => hxβ ⟨t, congrArg Subtype.val e⟩)
  set J := range fun q => (γ q : W)
  have hJ : J = range β ∪ E '' A := by
    show range (Subtype.val ∘ γ) = _
    rw [range_comp, hγr, image_union, ← range_comp, image_image]
    rfl
  have hArim : A ⊆ {p | ‖p.1‖ = 1} := hAB ▸ subset_union_left
  have hBrim : B ⊆ {p | ‖p.1‖ = 1} := hAB ▸ subset_union_right
  -- it parts the faces
  have hcS : c ∈ S := hE0 ▸ hES o
  have hsep : ∀ Z' : Set W, IsPreconnected Z' → Z' ⊆ S \ J → x ∈ Z' → c ∉ Z' := by
    intro Z' hZ' hsub hx hc
    obtain ⟨O, hO, hOR⟩ := isOpen_induced_iff.1 hR
    have : CompactSpace S := χ.symm.compactSpace
    have hC : IsClosed (Subtype.val '' closure R : Set W) :=
      (isClosed_closure.isCompact.image continuous_subtype_val).isClosed
    have hcov : Z' ⊆ O ∪ (Subtype.val '' closure R)ᶜ := fun z hz => by
      by_cases hzR : (⟨z, (hsub hz).1⟩ : S) ∈ R
      · exact .inl (hOR.ge hzR)
      · refine .inr fun ⟨y, hy, e⟩ => ?_
        obtain rfl : y = ⟨z, (hsub hz).1⟩ := Subtype.ext e
        exact (hRcl hy).elim hzR fun ⟨q, hq⟩ => (hsub hz).2 ⟨q, congrArg Subtype.val hq⟩
    have hc' : c ∉ Subtype.val '' closure R := fun ⟨y, hy, e⟩ => by
      have ey : y = f o := Subtype.ext (e.trans hE0.symm)
      refine (hRcl hy).elim (fun h' => hfR o (by simp [o]) (ey ▸ h')) fun h' => ?_
      obtain ⟨q, hq⟩ := h'
      exact (hsub hc).2 ⟨q, (congrArg Subtype.val hq).trans e⟩
    obtain ⟨z, hz, hz1, hz2⟩ := hZ' O _ hO hC.isOpen_compl hcov
      ⟨x, hx, (hOR.ge hxR : (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' O)⟩ ⟨c, hc, hc'⟩
    exact hz2 ⟨⟨z, (hsub hz).1⟩, subset_closure (hOR.le hz1), rfl⟩
  have hsame : K'.ballSphere (slabFace K'.slab (j, true) o) = S := by
    cases b
    · show connectedComponentIn _ _ ∩ _ = connectedComponentIn _ _ ∩ _
      rw [connectedComponentIn_eq (show slabFace K'.slab (j, true) o ∈
        connectedComponentIn K'.balls c from hxb)]
    · rfl
  -- the seam on it
  have hEseam : ∀ {p}, ‖p.1‖ = 1 → (E p ∈ K.seam ↔ p ∈ K.crossings j) := fun {p} hp => by
    show K.slab j (Z p) ∈ K.seam ↔ _
    rw [hrim hp, ht.slab_mem_seam_iff j p lvl hp]
    exact ⟨fun h' => ⟨hp, h'⟩, fun h' => h'.2⟩
  have hJseam : J ∩ K.seam ⊆ (range β ∩ K.seam) ∪ E '' (A ∩ K.crossings j) := by
    rintro y ⟨hy, hys⟩
    rcases hJ.le hy with hy | ⟨p, hp, rfl⟩
    exacts [.inl ⟨hy, hys⟩, .inr ⟨p, ⟨hp, (hEseam (hArim hp)).1 hys⟩, rfl⟩]
  have hJfin : (J ∩ K.seam).Finite :=
    (hfin.union ((ht.finite_crossings j).inter_of_right A |>.image E)).subset hJseam
  have hlvl1 : |(lvl : ℝ)| < 1 := by
    show |L * (faceLevel b : ℝ)| < 1
    rwa [abs_mul, hfl, mul_one, abs_of_pos hL0]
  have hturn : ∀ y ∈ J ∩ K.seam,
      y ∈ closure (J \ K.outer) ∧ y ∈ closure (J \ K.bandSides) := by
    intro y hy
    rcases hJseam hy with hy | ⟨p, ⟨hpA, hpc⟩, rfl⟩
    · have hsub : range β ⊆ J := hJ ▸ subset_union_left
      exact (hchange y hy).imp (fun h' => closure_mono (sdiff_subset_sdiff_left hsub) h')
        fun h' => closure_mono (sdiff_subset_sdiff_left hsub) h'
    have hp : ‖p.1‖ = 1 := hArim hpA
    set N := (range β ∪ E '' B)ᶜ
    have hN : IsOpen N := ((isCompact_range β.continuous).union
      (hBc.isCompact.image hEc)).isClosed.isOpen_compl
    have hne : p ≠ u ∧ p ≠ v :=
      ⟨fun e => huc (e ▸ hpc), fun e => hvc (e ▸ hpc)⟩
    have hpN : E p ∈ N := by
      rintro (⟨t, e⟩ | ⟨q, hq, e⟩)
      · rcases eq_or_ne t 0 with rfl | h0
        · exact hne.1 (hEi (e.symm.trans (β.source.trans hEu.symm)))
        rcases eq_or_ne t 1 with rfl | h1
        · exact hne.2 (hEi (e.symm.trans (β.target.trans hEv.symm)))
        exact hbeside t h0 h1 (Z p) e (hEside p)
      · rcases (hmeet.le ⟨hpA, hEi e ▸ hq⟩ : p ∈ ({u, v} : Set planeDisc)) with e' | e'
        exacts [hne.1 e', hne.2 e']
    have hmove : ∀ {X : Set W}, E p ∈ closure (K.rim j lvl \ X) → E p ∈ closure (J \ X) := by
      intro X h'
      refine closure_mono ?_ (hN.inter_closure ⟨hpN, h'⟩)
      rintro _ ⟨hyN, ⟨⟨q, s⟩, ⟨hq, rfl⟩, rfl⟩, hyX⟩
      refine ⟨hJ.ge (.inr ?_), hyX⟩
      rcases (hAB.ge hq : q ∈ A ∪ B) with h' | h'
      · exact ⟨q, h', congrArg (K.slab j) (hrim hq)⟩
      · exact absurd ⟨q, h', congrArg (K.slab j) (hrim hq)⟩ fun h'' => hyN (.inr h'')
    have hcl := ht.mem_closure_rim_sdiff hpc hlvl1
    rw [← hrim hp] at hcl
    exact ⟨hmove hcl.2, hmove hcl.1⟩
  -- count
  have hle : (K'.crossings j).ncard ≤ (J ∩ K'.seam).ncard := by
    refine (K.isCrossingMinimal_shrink hr' hK).ncard_crossings_le_of_circle (j := j) (z₀ := o)
      (γ := fun q => (γ q : W)) (continuous_subtype_val.comp hγ)
      (fun q q' e => hγi (Subtype.ext e)) (fun q => hsame.ge (γ q).2) ?_ ?_ hJfin hturn
    · rintro q l ⟨w, hw⟩
      have hw2 : |r * (w.2 : ℝ)| ≤ r := by
        rw [abs_mul, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le (abs_le.2 w.2.2)
      rcases hJ.le ⟨q, rfl⟩ with ⟨t, ht'⟩ | ⟨p, hp, hp'⟩
      · exact (hthin t l _ (ht'.trans hw.symm)).not_ge hw2
      · obtain ⟨-, e⟩ := slab_apply_eq h.isEmbedding h.disjoint (hp'.trans hw.symm)
        rw [hrim (hArim hp)] at e
        have e2 : (lvl : ℝ) = r * w.2 := congrArg (fun w : Slab => (w.2 : ℝ)) e
        rw [← e2, show (lvl : ℝ) = L * faceLevel b from rfl, abs_mul, hfl, mul_one,
          abs_of_pos hL0] at hw2
        linarith
    · rw [hsame]
      intro hmem
      have hne : (connectedComponentIn (S \ J) (slabFace K'.slab (j, true) o)).Nonempty := ⟨_, hmem⟩
      have hself := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
      cases b
      · exact hsep _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
          hself hmem
      · exact hsep _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
          hmem hself
  rw [K.crossings_shrink hr' j, show K'.seam = K.seam from rfl] at hle
  have hu' : u ∈ B := (hmeet.ge (.inl rfl)).2
  have hv' : v ∈ B := (hmeet.ge (.inr rfl)).2
  refine ⟨B, hB, hBrim, hu', hv', ?_⟩
  have hsum : (A ∩ K.crossings j).ncard + (B ∩ K.crossings j).ncard =
      (K.crossings j).ncard := by
    rw [← ncard_union_eq ?_ ((ht.finite_crossings j).inter_of_right A)
      ((ht.finite_crossings j).inter_of_right B), ← union_inter_distrib_right, hAB,
      inter_eq_right.2 fun z hz => hz.1]
    refine disjoint_left.2 fun z hzA hzB => ?_
    rcases (hmeet.le ⟨hzA.1, hzB.1⟩ : z ∈ ({u, v} : Set planeDisc)) with rfl | rfl
    exacts [huc hzA.2, hvc hzA.2]
  have hJle : (J ∩ K.seam).ncard ≤ (range β ∩ K.seam).ncard + (A ∩ K.crossings j).ncard :=
    (ncard_le_ncard hJseam (hfin.union ((ht.finite_crossings j).inter_of_right A |>.image E))).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add_left
        (ncard_image_le ((ht.finite_crossings j).inter_of_right A)) _))
  omega

end Carving

end Canon

end
