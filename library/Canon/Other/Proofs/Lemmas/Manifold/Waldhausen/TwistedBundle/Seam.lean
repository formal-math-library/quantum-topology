import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.OpenImage
import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Carving
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldBoundary
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.ProjIcc

/-!
# The seam of a carving

The two colours of a carving meet in the seam, a closed one-manifold near every point of which
there are points of one colour alone. In a tight carving the open slabs cut the seam into
finitely many arcs, each running from one face of a slab to another.

## Main results

* `Canon.Carving.mem_closure_bandSides_diff`, `Canon.Carving.mem_closure_outer_diff`
* `Canon.Carving.IsTight.exists_seam_arcs`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped unitInterval

namespace Canon.Carving

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {W : Type} [TopologicalSpace W] {K : Carving W}

/-- A point of the band is in the body just on the sides. -/
theorem band_mem_body_iff {q : K.surface × Icc (-1 : ℝ) 1} :
    K.band q ∈ K.body ↔ |(q.2 : ℝ)| = 1 := by
  rw [body, mem_compl_iff, K.isEmbedding_band.injective.mem_set_image, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm (abs_le.2 q.2.2) h, fun h => h.ge⟩

theorem bandSides_subset_body : K.bandSides ⊆ K.body := by
  rintro _ ⟨q, hq, rfl⟩
  exact band_mem_body_iff.2 hq

theorem outer_subset_body : K.outer ⊆ K.body := fun _ h => h.2

theorem seam_subset_bandSides : K.seam ⊆ K.bandSides := image_mono fun _ h => h.1

/-- The colours meet in the seam. -/
theorem bandSides_inter_outer : K.bandSides ∩ K.outer = K.seam := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hb, -⟩
    exact ⟨q, ⟨hq, (K.band_mem_boundary_iff q).1 hb⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hb⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, (K.band_mem_boundary_iff q).2 hb, band_mem_body_iff.2 hq⟩

theorem outer_inter_bandSides : K.outer ∩ K.bandSides = K.seam :=
  (inter_comm _ _).trans bandSides_inter_outer

theorem seam_subset_outer : K.seam ⊆ K.outer := bandSides_inter_outer.ge.trans inter_subset_right

theorem seam_subset_body : K.seam ⊆ K.body := seam_subset_outer.trans outer_subset_body

theorem balls_subset_body : K.balls ⊆ K.body := sdiff_subset

theorem isCompact_bandSides : IsCompact K.bandSides :=
  ((isClosed_eq (by fun_prop) continuous_const).isCompact).image K.isEmbedding_band.continuous

variable [T2Space W]

theorem isClosed_body : IsClosed K.body := K.slabsInBody.isCompact.isClosed

theorem isClosed_outer : IsClosed K.outer := isClosed_manifoldBoundary.inter isClosed_body

theorem isClosed_bandSides : IsClosed K.bandSides := isCompact_bandSides.isClosed

theorem isClosed_seam : IsClosed K.seam :=
  bandSides_inter_outer (K := K) ▸ isCompact_bandSides.isClosed.inter isClosed_outer

theorem isCompact_seam : IsCompact K.seam :=
  isCompact_bandSides.of_isClosed_subset isClosed_seam seam_subset_bandSides

theorem isClosed_balls : IsClosed K.balls := K.slabsInBody.isCompact_slabComplement.isClosed

/-- The seam is covered by open arcs. -/
theorem hasArcs_seam : HasArcs K.seam := by
  rintro ⟨_, ⟨g, s⟩, ⟨hs, hg⟩, rfl⟩
  obtain ⟨γ, hγ, u, hu⟩ := K.isSurface.hasArcs_manifoldBoundary ⟨g, hg⟩
  let j : manifoldBoundary 2 K.surface → K.seam := fun y =>
    ⟨K.band (y, s), ((y : K.surface), s), ⟨hs, y.2⟩, rfl⟩
  have hj : IsEmbedding j := IsEmbedding.of_comp
    ((K.isEmbedding_band.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).subtype_mk _) continuous_subtype_val
    (K.isEmbedding_band.comp ((isEmbedding_prodMkLeft s).comp IsEmbedding.subtypeVal))
  have hjo : IsOpen (range j) := by
    have : range j = (Subtype.val ⁻¹' (K.band '' {q | |(q.2 : ℝ)| = 1 ∧ q.2 ≠ s}))ᶜ := by
      ext ⟨x, q, hq, rfl⟩
      constructor
      · rintro ⟨y, hy⟩ ⟨q', ⟨-, hq'⟩, he⟩
        exact hq' (by
          rw [K.isEmbedding_band.injective (he.trans (congrArg Subtype.val hy).symm)])
      · intro h
        have hqs : q.2 = s := by_contra fun hne => h ⟨q, ⟨hq.1, hne⟩, rfl⟩
        exact ⟨⟨q.1, hq.2⟩, Subtype.ext (congrArg K.band (Prod.ext rfl hqs.symm))⟩
    rw [this]
    refine (IsClosed.preimage continuous_subtype_val ?_).isOpen_compl
    refine ((IsClosed.isCompact ?_).image K.isEmbedding_band.continuous).isClosed
    have hfin : {t : Icc (-1 : ℝ) 1 | |(t : ℝ)| = 1 ∧ t ≠ s}.Finite :=
      ((Set.toFinite {faceLevel true, faceLevel false}).subset fun t ht => by
        obtain ⟨b, rfl⟩ := exists_eq_faceLevel ht.1
        cases b <;> simp)
    exact hfin.isClosed.preimage continuous_snd
  refine ⟨j ∘ γ, (IsOpenEmbedding.mk hj hjo).comp hγ, u, ?_⟩
  exact Subtype.ext (congrArg (fun y : manifoldBoundary 2 K.surface => K.band (y.1, s)) hu)

omit [T2Space W] in
/-- Near the seam there are points of the band sides alone. -/
theorem mem_closure_bandSides_diff {x : W} (hx : x ∈ K.seam) :
    x ∈ closure (K.bandSides \ K.outer) := by
  obtain ⟨⟨g, s⟩, ⟨hs, -⟩, rfl⟩ := hx
  refine closure_mono (s := (fun g => K.band (g, s)) '' manifoldInterior 2 K.surface) ?_
    (image_closure_subset_closure_image
      (K.isEmbedding_band.continuous.comp (continuous_id.prodMk continuous_const))
      ⟨g, K.isSurface.dense_manifoldInterior g, rfl⟩)
  rintro _ ⟨g', hg', rfl⟩
  exact ⟨⟨(g', s), hs, rfl⟩, fun h => (K.band_mem_boundary_iff _).1 h.1 hg'⟩

/-- Near the seam there are points of the boundary alone. -/
theorem mem_closure_outer_diff {x : W} (hx : x ∈ K.seam) :
    x ∈ closure (K.outer \ K.bandSides) := by
  obtain ⟨⟨g, s⟩, ⟨hs, hg⟩, rfl⟩ := hx
  by_contra hcl
  obtain ⟨O, hO, hxO, hsub⟩ : ∃ O : Set W, IsOpen O ∧ K.band (g, s) ∈ O ∧
      ∀ y ∈ O, y ∈ K.outer → y ∈ K.bandSides := by
    rw [_root_.mem_closure_iff] at hcl
    push Not at hcl
    obtain ⟨O, hO, hxO, he⟩ := hcl
    exact ⟨O, hO, hxO, fun y hy hy' => by_contra fun h =>
      eq_empty_iff_forall_notMem.1 he y ⟨hy, hy', h⟩⟩
  have hU := K.slabsInBody.isManifold
  have hmem : (⟨K.band (g, s), band_mem_body_iff.2 hs⟩ : K.body) ∈ manifoldBoundary 3 K.body := by
    obtain ⟨y, hy, he⟩ := K.slabsInBody.boundary_eq.ge (Or.inr ⟨(g, s), hs, rfl⟩)
    exact (Subtype.ext he : y = ⟨K.band (g, s), band_mem_body_iff.2 hs⟩) ▸ hy
  obtain ⟨e, he⟩ : (⟨_, hmem⟩ : manifoldBoundary 3 K.body) ∈
      manifoldInterior 2 (manifoldBoundary 3 K.body) :=
    hU.manifoldInterior_boundary_eq_univ ▸ mem_univ _
  set O' : Set W := (K.band '' {q | |(q.2 : ℝ)| = 1 ∧ q.2 ≠ s})ᶜ
  have hO' : IsOpen O' := by
    refine ((IsClosed.isCompact ?_).image K.isEmbedding_band.continuous).isClosed.isOpen_compl
    have hfin : {t : Icc (-1 : ℝ) 1 | |(t : ℝ)| = 1 ∧ t ≠ s}.Finite :=
      ((Set.toFinite {faceLevel true, faceLevel false}).subset fun t ht => by
        obtain ⟨b, rfl⟩ := exists_eq_faceLevel ht.1
        cases b <;> simp)
    exact hfin.isClosed.preimage continuous_snd
  set B : Set E2 := e.target ∩ e.symm ⁻¹' ((fun y => (y.1.1 : W)) ⁻¹' (O ∩ O'))
  have hBo : IsOpen B := e.isOpen_inter_preimage_symm ((hO.inter hO').preimage (by fun_prop))
  have hband : ∀ v ∈ B, ∃ g', K.band (g', s) = ((e.symm v).1.1 : W) := fun v hv => by
    have hF : ((e.symm v).1.1 : W) ∈ K.outer ∪ K.bandSides :=
      K.slabsInBody.boundary_eq.le ⟨_, (e.symm v).2, rfl⟩
    obtain ⟨⟨g', t⟩, ht, hb⟩ := hF.elim (hsub _ hv.2.1) id
    obtain rfl : t = s := by_contra fun hne => hv.2.2 ⟨(g', t), ⟨ht, hne⟩, hb⟩
    exact ⟨g', hb⟩
  have : Nonempty K.surface := ⟨g⟩
  let j : E2 → K.surface := fun v => invFun (fun g' => K.band (g', s)) ((e.symm v).1.1 : W)
  have hjb : ∀ v ∈ B, K.band (j v, s) = ((e.symm v).1.1 : W) := fun v hv =>
    invFun_eq (hband v hv)
  have hje : IsEmbedding fun g' => K.band (g', s) :=
    K.isEmbedding_band.comp (isEmbedding_prodMkLeft s)
  have hjc : ContinuousOn j B := hje.continuousOn_iff.2
    (((by fun_prop : Continuous fun y : manifoldBoundary 3 K.body => (y.1.1 : W)).comp_continuousOn
      (e.continuousOn_symm.mono inter_subset_left)).congr hjb)
  have hji : InjOn j B := fun a ha b hb h => by
    have h' := congrArg (fun g' => K.band (g', s)) h
    rw [hjb a ha, hjb b hb] at h'
    exact e.symm.injOn ha.1 hb.1 (Subtype.ext (Subtype.ext h'))
  have hbase : e.symm (e ⟨_, hmem⟩) = (⟨_, hmem⟩ : manifoldBoundary 3 K.body) := e.left_inv he
  have hvB : e ⟨_, hmem⟩ ∈ B := by
    refine ⟨e.map_source he, ?_⟩
    simp only [mem_preimage, hbase]
    exact ⟨hxO, fun ⟨q, ⟨_, hq⟩, hqe⟩ => hq (congrArg Prod.snd (K.isEmbedding_band.injective hqe))⟩
  have hj₀ : j (e ⟨_, hmem⟩) = g := hje.injective ((hjb _ hvB).trans (by rw [hbase]))
  exact hg (hj₀ ▸ (K.isSurface.isOpen_image hBo hjc hji).2 (mem_image_of_mem j hvB))

omit [T2Space W] in
/-- In a transverse carving a point of a slab is on the seam just over a crossing. -/
theorem IsTransverse.slab_mem_iff (hK : K.IsTransverse) {i : Fin K.numSlabs}
    {w : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1} :
    K.slab i w ∈ K.seam ↔ w.1 ∈ K.crossings i := by
  refine ⟨fun h => ?_, fun h => (hK.slab_mem_seam_iff i w.1 w.2 h.1).2 h.2⟩
  have hn : ‖(w.1 : E2)‖ = 1 := (K.slabsInBody.mem_iff i w).1 (Or.inl (seam_subset_outer h))
  exact ⟨hn, (hK.slab_mem_seam_iff i w.1 w.2 hn).1 h⟩

/-- Where a slab leaves the seam to a ball, a line in the seam enters the ball. -/
private theorem exists_halfLine (hK : K.IsTransverse) {i : Fin K.numSlabs}
    {z : closedBall (0 : E2) 1} (hz : z ∈ K.crossings i) (b : Bool) :
    ∃ g : ℝ → K.seam, IsOpenEmbedding g ∧ (g 0 : W) = slabFace K.slab (i, b) z ∧
      ∃ δ > 0, ∀ t ∈ Icc (-δ) δ, ((g t : W) ∈ K.balls ↔ 0 ≤ t) ∧
        (0 < t → ∀ p, (g t : W) ∉ range (slabFace K.slab p)) := by
  have hl : ∀ u ∈ Icc (-1 : ℝ) 1, (faceLevel b : ℝ) * u ∈ Icc (-1 : ℝ) 1 := fun u hu => by
    refine abs_le.1 ?_
    rw [abs_mul, abs_faceLevel, one_mul]
    exact abs_le.2 hu
  let seg : ℝ → K.seam := fun u => ⟨K.slab i
    (z, projIcc (-1) 1 (by norm_num) ((faceLevel b : ℝ) * u)), hK.slab_mem_iff.2 hz⟩
  have hsegc : Continuous seg := Continuous.subtype_mk
    ((K.slabsInBody.isEmbedding i).continuous.comp
      (continuous_const.prodMk (continuous_projIcc.comp (by fun_prop)))) _
  have hsegi : InjOn seg (Icc (-1) 1) := fun u hu u' hu' h => by
    have := congrArg Subtype.val (congrArg Prod.snd
      ((K.slabsInBody.isEmbedding i).injective (congrArg Subtype.val h)))
    simp only [projIcc_of_mem _ (hl u hu), projIcc_of_mem _ (hl u' hu')] at this
    exact mul_left_cancel₀ (fun h0 => by simpa [h0] using abs_faceLevel b) this
  have hsegint : ∀ u ∈ Ioo (-1 : ℝ) 1, (seg u : W) ∉ K.balls := fun u hu h => by
    obtain ⟨b', hb'⟩ := (slab_mem_slabComplement_iff K.slabsInBody.isEmbedding
      K.slabsInBody.range_subset K.slabsInBody.disjoint).1 h
    have h1 := congrArg (fun s : Icc (-1 : ℝ) 1 => |(s : ℝ)|) hb'
    simp only [projIcc_of_mem _ (hl u (Ioo_subset_Icc_self hu)), abs_mul, abs_faceLevel,
      one_mul] at h1
    exact (abs_lt.2 hu).ne h1
  have hseg1 : (seg 1 : W) = slabFace K.slab (i, b) z :=
    congrArg (fun s => K.slab i (z, s)) ((projIcc_of_mem _ (hl 1 (by norm_num))).trans
      (Subtype.ext (mul_one _)))
  obtain ⟨g₀, hg₀, t₀, ht₀⟩ := hasArcs_seam (seg 1)
  let g₁ : ℝ → K.seam := fun t => g₀ (t + t₀)
  have hg₁ : IsOpenEmbedding g₁ := hg₀.comp (Homeomorph.addRight t₀).isOpenEmbedding
  have hg₁0 : g₁ 0 = seg 1 := by simp [g₁, ht₀]
  obtain ⟨a, ha, ha1, hsub⟩ : ∃ a, 0 ≤ a ∧ a < 1 ∧ Icc a 1 ⊆ seg ⁻¹' range g₁ := by
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (hg₁.isOpen_range.preimage hsegc) 1
      ⟨0, hg₁0⟩
    refine ⟨max 0 (1 - ε / 2), le_max_left _ _, max_lt one_pos (by linarith), fun u hu =>
      hεsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hu.2, (le_max_right 0 (1 - ε / 2)).trans hu.1]
  let e := hg₁.toOpenPartialHomeomorph g₁
  let f₁ : ℝ → ℝ := fun u => e.symm (seg u)
  have hgf₁ : ∀ u ∈ Icc a 1, g₁ (f₁ u) = seg u := fun u hu =>
    e.right_inv (by simpa [e] using hsub hu)
  have hf₁c : ContinuousOn f₁ (Icc a 1) := e.continuousOn_symm.comp hsegc.continuousOn
    fun u hu => by
    simpa [e] using hsub hu
  have hf₁1 : f₁ 1 = 0 := hg₁.injective (by rw [hgf₁ 1 (right_mem_Icc.2 ha1.le), hg₁0])
  have hIcc : Icc a 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  have hf₁i : InjOn f₁ (Icc a 1) := fun u hu u' hu' h =>
    hsegi (hIcc hu) (hIcc hu') (by rw [← hgf₁ u hu, ← hgf₁ u' hu', h])
  -- turn the line so that the slab is on its negative side
  obtain ⟨g, f, hg, hfc, hf1, hfm, hgf⟩ : ∃ (g : ℝ → K.seam) (f : ℝ → ℝ), IsOpenEmbedding g ∧
      ContinuousOn f (Icc a 1) ∧ f 1 = 0 ∧ StrictMonoOn f (Icc a 1) ∧
      ∀ u ∈ Icc a 1, g (f u) = seg u := by
    rcases hf₁c.strictMonoOn_of_injOn_Icc' ha1.le hf₁i with h | h
    · exact ⟨g₁, f₁, hg₁, hf₁c, hf₁1, h, hgf₁⟩
    · exact ⟨fun t => g₁ (-t), fun u => -f₁ u, hg₁.comp (Homeomorph.neg ℝ).isOpenEmbedding,
        hf₁c.neg, by simp [hf₁1], h.neg, fun u hu => by simpa using hgf₁ u hu⟩
  have hg0 : g 0 = seg 1 := hf1 ▸ hgf 1 (right_mem_Icc.2 ha1.le)
  -- the rest of the seam in the slabs stays away
  have : ∀ j, Finite (K.crossings j) := fun j => (hK.finite_crossings j).to_subtype
  set R : Set W := Subtype.val '' (seg '' Icc (-1) a) ∪
    ⋃ p : Σ j, K.crossings j, {x | (⟨p.1, p.2.1⟩ : (_ : Fin K.numSlabs) × closedBall (0 : E2) 1) ≠
      ⟨i, z⟩ ∧ x ∈ range fun t => K.slab p.1 (p.2.1, t)}
  have hR : IsClosed R := by
    refine ((isCompact_Icc.image hsegc).image continuous_subtype_val).isClosed.union
      (isClosed_iUnion_of_finite fun p => ?_)
    by_cases h : (⟨p.1, p.2.1⟩ : (_ : Fin K.numSlabs) × closedBall (0 : E2) 1) = ⟨i, z⟩
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, true_and]
      exact (isCompact_range ((K.slabsInBody.isEmbedding p.1).continuous.comp
        (continuous_const.prodMk continuous_id))).isClosed
  have hx : (g 0 : W) ∉ R := by
    rw [hg0]
    rintro (⟨_, ⟨u, hu, rfl⟩, he⟩ | hm)
    · linarith [hsegi (Icc_subset_Icc le_rfl ha1.le hu) (by norm_num) (Subtype.ext he), hu.2]
    · obtain ⟨⟨j, z', hz'⟩, hne, t, ht⟩ := mem_iUnion.1 hm
      obtain ⟨rfl, h⟩ := slab_apply_eq K.slabsInBody.isEmbedding K.slabsInBody.disjoint ht
      exact hne (congrArg (fun w => (⟨j, w⟩ : (_ : Fin K.numSlabs) × closedBall (0 : E2) 1))
        (congrArg Prod.fst h))
  have hfa : f a < 0 := hf1 ▸ hfm (left_mem_Icc.2 ha1.le) (right_mem_Icc.2 ha1.le) ha1
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1
    (hR.isOpen_compl.preimage (continuous_subtype_val.comp hg.continuous)) 0 hx
  refine ⟨g, hg, hg0 ▸ hseg1, min (ε / 2) (-f a), lt_min (half_pos hε) (neg_pos.2 hfa),
    fun t ht => ?_⟩
  have htR : (g t : W) ∉ R := hεsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left (ε / 2) (-f a)])
  have hpos : 0 < t → ∀ j w, K.slab j w ≠ (g t : W) := fun h0 j w hw => by
    have hwc : w.1 ∈ K.crossings j := hK.slab_mem_iff.1 (hw.symm ▸ (g t).2)
    by_cases he : (⟨j, w.1⟩ : (_ : Fin K.numSlabs) × closedBall (0 : E2) 1) = ⟨i, z⟩
    · obtain ⟨rfl, hwz⟩ := Sigma.mk.inj_iff.1 he
      obtain rfl := eq_of_heq hwz
      have hu : (faceLevel b : ℝ) * w.2 ∈ Icc (-1 : ℝ) 1 := hl _ w.2.2
      have hsegw : seg ((faceLevel b : ℝ) * w.2) = g t := by
        refine Subtype.ext ?_
        show K.slab j (w.1, projIcc (-1) 1 (by norm_num) _) = _
        rw [← mul_assoc, faceLevel_mul_self, one_mul, projIcc_val]
        exact hw
      rcases le_or_gt ((faceLevel b : ℝ) * w.2) a with h | h
      · exact htR (Or.inl ⟨_, ⟨_, ⟨hu.1, h⟩, rfl⟩, congrArg Subtype.val hsegw⟩)
      · have := hg.injective ((hgf _ ⟨h.le, hu.2⟩).trans hsegw)
        linarith [hfm.monotoneOn ⟨h.le, hu.2⟩ (right_mem_Icc.2 ha1.le) hu.2]
    · exact htR (Or.inr (mem_iUnion.2 ⟨⟨j, w.1, hwc⟩, he, w.2, hw⟩))
  refine ⟨⟨fun hb => ?_, fun h0 => ?_⟩, fun h0 p ⟨w, hw⟩ => hpos h0 p.1 _ hw⟩
  · by_contra! h0
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ha1.le hfc
      ⟨(by linarith [ht.1, min_le_right (ε / 2) (-f a)] : f a ≤ t), hf1.symm ▸ h0.le⟩
    have hu1 : u ≠ 1 := fun h => h0.ne (by rw [← hfu, h, hf1])
    exact hsegint u ⟨by linarith [hu.1], lt_of_le_of_ne hu.2 hu1⟩ (hgf u hu ▸ hfu ▸ hb)
  · rcases h0.eq_or_lt with rfl | h0
    · rw [hg0, hseg1]
      exact slabFace_mem_slabComplement K.slabsInBody.isEmbedding K.slabsInBody.range_subset
        K.slabsInBody.disjoint _ _
    · exact ⟨seam_subset_body (g t).2, fun hm => by
        obtain ⟨j, w, -, hw⟩ := mem_iUnion.1 hm
        exact hpos h0 j w hw⟩

/-- Off the slabs the seam is a line in the balls. -/
private theorem exists_line {x : W} (hx : x ∈ K.seam) (hoff : ∀ j, x ∉ range (K.slab j)) :
    ∃ g : ℝ → K.seam, IsOpenEmbedding g ∧ (g 0 : W) = x ∧
      ∃ δ > 0, ∀ t ∈ Icc (-δ) δ, (g t : W) ∈ K.balls ∧
        ∀ p, (g t : W) ∉ range (slabFace K.slab p) := by
  obtain ⟨g₀, hg₀, t₀, ht₀⟩ := hasArcs_seam ⟨x, hx⟩
  let g : ℝ → K.seam := fun t => g₀ (t + t₀)
  have hg : IsOpenEmbedding g := hg₀.comp (Homeomorph.addRight t₀).isOpenEmbedding
  have hg0 : (g 0 : W) = x := by simp [g, ht₀]
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 ((isClosed_iUnion_of_finite fun j =>
    (isCompact_range (K.slabsInBody.isEmbedding j).continuous).isClosed).isOpen_compl.preimage
      (continuous_subtype_val.comp hg.continuous)) 0
    (show (g 0 : W) ∈ (⋃ j, range (K.slab j))ᶜ by simpa [hg0] using hoff)
  refine ⟨g, hg, hg0, ε / 2, half_pos hε, fun t ht => ?_⟩
  have h : (g t : W) ∉ ⋃ j, range (K.slab j) := hεsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  exact ⟨⟨seam_subset_body (g t).2, fun hm => h (iUnion_mono (fun j => image_subset_range _ _) hm)⟩,
    fun p ⟨w, hw⟩ => h (mem_iUnion.2 ⟨p.1, _, hw⟩)⟩

omit [T2Space W] in
/-- A point of the balls on a slab is on a face. -/
theorem exists_slabFace_of_mem_balls {i : Fin K.numSlabs}
    {w : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1} (h : K.slab i w ∈ K.balls) :
    ∃ b, slabFace K.slab (i, b) w.1 = K.slab i w := by
  obtain ⟨b, hb⟩ := (slab_mem_slabComplement_iff K.slabsInBody.isEmbedding
    K.slabsInBody.range_subset K.slabsInBody.disjoint).1 h
  exact ⟨b, congrArg (fun s => K.slab i (w.1, s)) hb.symm⟩

/-- In a tight carving the part of the seam in the balls consists of finitely many arcs, each from
one face of a slab to another. -/
theorem IsTight.exists_seam_arcs [SecondCountableTopology W] [CompactSpace W] (hK : K.IsTight) :
    ∃ (E : Type) (_ : Finite E) (γ : E → C(I, W)) (face : E → Bool → Fin K.numSlabs × Bool),
      (∀ e, Injective (γ e)) ∧ Pairwise (Disjoint on fun e => range (γ e)) ∧
      K.seam ∩ K.balls = ⋃ e, range (γ e) ∧
      (∀ e b, γ e (cond b 1 0) ∈ range (slabFace K.slab (face e b))) ∧
      (∀ e t p, γ e t ∈ range (slabFace K.slab p) → t = 0 ∨ t = 1) ∧
      ∀ e, face e false ≠ face e true := by
  let : MetricSpace W := TopologicalSpace.metrizableSpaceMetric W
  let Z : Set W := K.seam ∩ K.balls
  let S : Set W := ⋃ p, range (slabFace K.slab p)
  have hS : IsClosed S := isClosed_iUnion_of_finite fun p =>
    (isCompact_range ((K.slabsInBody.isEmbedding p.1).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hSne : ∀ z : Z, S.Nonempty := fun z => by
    obtain ⟨_, -, hm⟩ := hK.seam_meets_slab z z.2.1
    obtain ⟨j, w, rfl⟩ := mem_iUnion.1 hm
    exact ⟨_, mem_iUnion.2 ⟨(j, true), w.1, rfl⟩⟩
  let φ : Z → ℝ := fun z => infDist (z : W) S
  have hφ0 : ∀ z, φ z = 0 ↔ (z : W) ∈ S := fun z => (hS.mem_iff_infDist_zero (hSne z)).symm
  have hφpos : ∀ z, 0 < φ z ↔ ∀ p, (z : W) ∉ range (slabFace K.slab p) := fun z => by
    rw [infDist_nonneg.lt_iff_ne, ne_comm, Ne, hφ0, mem_iUnion, not_exists]
  have himage : ∀ (g : ℝ → K.seam), IsOpenEmbedding g → ∀ (G : ℝ → Z) (A : Set ℝ) (c d : ℝ),
      (∀ t ∈ A, (G t : W) = g t) → A ⊆ Ioo c d →
      (∀ t ∈ Ioo c d, (g t : W) ∈ K.balls → t ∈ A) → IsOpen (G '' A) := by
    intro g hg G A c d hG hA hAball
    have heq : G '' A = (fun z : Z => (⟨z, z.2.1⟩ : K.seam)) ⁻¹' (g '' Ioo c d) := by
      ext z
      refine ⟨fun ⟨t, ht, he⟩ => ⟨t, hA ht, Subtype.ext (he ▸ (hG t ht).symm)⟩, ?_⟩
      rintro ⟨t, ht, he⟩
      have he' : (g t : W) = z := congrArg Subtype.val he
      have htA := hAball t ht (he'.symm ▸ z.2.2)
      exact ⟨t, htA, Subtype.ext ((hG t htA).trans he')⟩
    rw [heq]
    exact (hg.isOpenMap _ isOpen_Ioo).preimage (by fun_prop)
  have hZ : OneManifoldBoundary φ := by
    refine ⟨(continuous_infDist_pt S).comp continuous_subtype_val, fun z => infDist_nonneg,
      fun z hz => ?_, fun z hz => ?_⟩
    · have hoff : ∀ j, (z : W) ∉ range (K.slab j) := fun j ⟨w, hw⟩ => by
        obtain ⟨b, hb⟩ := exists_slabFace_of_mem_balls (hw.symm ▸ z.2.2)
        exact (hφpos z).1 hz (j, b) ⟨w.1, hb.trans hw⟩
      obtain ⟨g, hg, hg0, δ, hδ, hgt⟩ := exists_line z.2.1 hoff
      have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, δ * t ∈ Icc (-δ) δ := fun t ht => by
        constructor <;> nlinarith [ht.1, ht.2]
      let G : ℝ → Z := fun t => if h : δ * t ∈ Icc (-δ) δ then
        ⟨g (δ * t), (g (δ * t)).2, (hgt _ h).1⟩ else z
      have hG : ∀ t ∈ Icc (-1 : ℝ) 1, (G t : W) = g (δ * t) := fun t ht => by
        simp only [G, dif_pos (hmem t ht)]
      refine ⟨G, IsInducing.subtypeVal.continuousOn_iff.2 (((continuous_subtype_val.comp
        hg.continuous).comp (continuous_const.mul continuous_id)).continuousOn.congr hG),
        fun s hs t ht h => mul_left_cancel₀ hδ.ne' (hg.injective (Subtype.ext (by
          rw [← hG s hs, ← hG t ht, h]))), Subtype.ext (by simp [hG 0 (by norm_num), hg0]), ?_,
        fun t ht => ?_⟩
      · refine himage (fun t => g (δ * t)) (hg.comp (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding)
          G _ (-1) 1 (fun t ht => hG t (Ioo_subset_Icc_self ht)) subset_rfl fun t ht _ => ht
      · rw [hφpos, hG t (Ioo_subset_Icc_self ht)]
        exact (hgt _ (hmem t (Ioo_subset_Icc_self ht))).2
    · obtain ⟨⟨i, b⟩, w, hw⟩ := mem_iUnion.1 ((hφ0 z).1 hz)
      have hwc : w ∈ K.crossings i := hK.isTransverse.slab_mem_iff (w := (w, faceLevel b)).1
        (show slabFace K.slab (i, b) w ∈ K.seam from hw.symm ▸ z.2.1)
      obtain ⟨g, hg, hg0, δ, hδ, hgt⟩ := exists_halfLine hK.isTransverse hwc b
      have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, δ * t ∈ Icc (-δ) δ := fun t ht => by
        constructor <;> nlinarith [ht.1, ht.2]
      have hmem0 : ∀ t ∈ Icc (0 : ℝ) 1, δ * t ∈ Icc 0 δ := fun t ht => by
        constructor <;> nlinarith [ht.1, ht.2]
      let G : ℝ → Z := fun t => if h : δ * t ∈ Icc 0 δ then
        ⟨g (δ * t), (g (δ * t)).2, ((hgt _ ⟨by linarith [h.1], h.2⟩).1).2 h.1⟩ else z
      have hG : ∀ t ∈ Icc (0 : ℝ) 1, (G t : W) = g (δ * t) := fun t ht => by
        simp only [G, dif_pos (hmem0 t ht)]
      refine ⟨G, IsInducing.subtypeVal.continuousOn_iff.2 (((continuous_subtype_val.comp
        hg.continuous).comp (continuous_const.mul continuous_id)).continuousOn.congr hG),
        fun s hs t ht h => mul_left_cancel₀ hδ.ne' (hg.injective (Subtype.ext (by
          rw [← hG s hs, ← hG t ht, h]))),
        Subtype.ext (by simp [hG 0 (by norm_num), hg0, hw]), ?_, fun t ht => ?_⟩
      · exact himage (fun t => g (δ * t)) (hg.comp (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding)
          G _ (-1) 1 (fun t ht => hG t (Ico_subset_Icc_self ht))
          (fun t ht => ⟨by linarith [ht.1], ht.2⟩) fun t ht hb =>
            ⟨nonneg_of_mul_nonneg_right ((hgt _ (hmem t (Ioo_subset_Icc_self ht))).1.1 hb) hδ, ht.2⟩
      · rw [hφpos, hG t (Ioc_subset_Icc_self ht)]
        exact (hgt _ (hmem t ⟨by linarith [ht.1], ht.2⟩)).2 (mul_pos hδ ht.1)
  have : CompactSpace Z :=
    isCompact_iff_compactSpace.1 (isCompact_seam.inter_right isClosed_balls)
  let E : Type := range (connectedComponent : Z → Set Z)
  have : Finite E := hZ.finite_components.to_subtype
  choose pt hpt using fun e : E => e.2
  -- there are no circles
  have hcirc : ∀ x : Z, ¬ ∀ y ∈ connectedComponent x, 0 < φ y := by
    intro x hall
    set A := connectedComponent x
    have hAo : IsOpen A := by
      have : A = (⋃ B ∈ range (connectedComponent : Z → Set Z) \ {A}, B)ᶜ := by
        refine subset_antisymm (fun y hy hm => ?_) fun y hy => ?_
        · obtain ⟨_, ⟨⟨u, rfl⟩, hne⟩, hyu⟩ := mem_iUnion₂.1 hm
          exact hne (by rw [mem_singleton_iff, connectedComponent_eq hyu,
            show A = connectedComponent y from connectedComponent_eq hy])
        · by_contra hyA
          exact hy (mem_biUnion (show connectedComponent y ∈ _ from
            ⟨mem_range_self y, fun h => hyA (h ▸ mem_connectedComponent)⟩) mem_connectedComponent)
      rw [this]
      exact (hZ.finite_components.sdiff.isClosed_biUnion fun B hB => by
        obtain ⟨u, rfl⟩ := hB.1
        exact isClosed_connectedComponent).isOpen_compl
    obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.1 hAo
    have hoff : ∀ y ∈ A, ∀ j, (y : W) ∉ range (K.slab j) := fun y hy j ⟨w, hw⟩ => by
      obtain ⟨b, hb⟩ := exists_slabFace_of_mem_balls (hw.symm ▸ y.2.2)
      exact (hφpos y).1 (hall y hy) (j, b) ⟨w.1, hb.trans hw⟩
    set A' : Set K.seam := {y | ∃ h : (y : W) ∈ Z, (⟨y, h⟩ : Z) ∈ A}
    have hA' : IsClopen A' := by
      refine ⟨?_, ?_⟩
      · have : A' = (Subtype.val : K.seam → W) ⁻¹' (Subtype.val '' A) := by
          ext y
          exact ⟨fun ⟨h, hy⟩ => ⟨_, hy, rfl⟩, fun ⟨z, hz, he⟩ => ⟨he ▸ z.2, by
            exact (Subtype.ext he : z = ⟨y, he ▸ z.2⟩) ▸ hz⟩⟩
        rw [this]
        exact (isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed.preimage
          continuous_subtype_val
      · have : A' = (Subtype.val : K.seam → W) ⁻¹' (O ∩ (⋃ j, range (K.slab j))ᶜ) := by
          ext y
          constructor
          · rintro ⟨h, hy⟩
            exact ⟨(show (⟨y, h⟩ : Z) ∈ Subtype.val ⁻¹' O from hOA.ge hy),
              fun hm => (mem_iUnion.1 hm).elim fun j hj => hoff _ hy j hj⟩
          · rintro ⟨hyO, hys⟩
            have hy : (y : W) ∈ Z := ⟨y.2, seam_subset_body y.2,
              fun hm => hys (iUnion_mono (fun j => image_subset_range _ _) hm)⟩
            exact ⟨hy, hOA.le (show (⟨y, hy⟩ : Z) ∈ Subtype.val ⁻¹' O from hyO)⟩
        rw [this]
        exact (hO.inter (isClosed_iUnion_of_finite fun j => (isCompact_range
          (K.slabsInBody.isEmbedding j).continuous).isClosed).isOpen_compl).preimage
            continuous_subtype_val
    obtain ⟨y, hy, hm⟩ := hK.seam_meets_slab x x.2.1
    rw [connectedComponentIn_eq_image x.2.1] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    obtain ⟨h, hyA⟩ := hA'.connectedComponent_subset
      (show (⟨x, x.2.1⟩ : K.seam) ∈ A' from ⟨x.2, mem_connectedComponent⟩) hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact hoff _ hyA j hj
  choose ar har using fun e : E => ((hZ.arc_or_circle (pt e)).resolve_right fun h => hcirc _ h.2)
  let γ : E → C(I, W) := fun e => ⟨fun t => ((ar e t : Z) : W), by fun_prop⟩
  have hγi : ∀ e, Injective (γ e) := fun e s t h =>
    (ar e).injective (Subtype.ext (Subtype.ext h))
  have hends : ∀ e (b : Bool), ∃ p, γ e (cond b 1 0) ∈ range (slabFace K.slab p) := fun e b =>
    mem_iUnion.1 ((hφ0 _).1 ((har e _).2 (by cases b <;> simp)))
  choose face hface using hends
  refine ⟨E, ‹_›, γ, face, hγi, fun e e' hee => disjoint_left.2 ?_, subset_antisymm ?_ ?_, hface,
    fun e t p hp => ?_, fun e => ?_⟩
  · rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    refine hee (Subtype.ext ?_)
    rw [← hpt e, ← hpt e', connectedComponent_eq (ar e s).2, connectedComponent_eq (ar e' t).2,
      show ((ar e' t : Z)) = (ar e s : Z) from Subtype.ext ht]
  · intro x hx
    let e : E := ⟨connectedComponent (⟨x, hx⟩ : Z), mem_range_self _⟩
    obtain ⟨t, ht⟩ := (ar e).surjective ⟨⟨x, hx⟩, (hpt e).ge mem_connectedComponent⟩
    exact mem_iUnion.2 ⟨e, t, congrArg (fun u : connectedComponent (pt e) => ((u : Z) : W)) ht⟩
  · exact iUnion_subset fun e => range_subset_iff.2 fun t => (ar e t : Z).2
  · exact ((har e t).1 ((hφ0 _).2 (mem_iUnion.2 ⟨p, hp⟩))).imp Subtype.ext Subtype.ext
  · obtain ⟨w₀, hw₀⟩ := hface e false
    obtain ⟨w₁, hw₁⟩ := hface e true
    refine hK.seam_ends_ne _ _ w₀ w₁ ?_ (hw₀ ▸ (ar e 0 : Z).2.1) ?_
    · rw [hw₀, hw₁]
      exact (isPreconnected_range (γ e).continuous).subset_connectedComponentIn
        (mem_range_self _) (range_subset_iff.2 fun t => (ar e t : Z).2) (mem_range_self _)
    · rw [hw₀, hw₁]
      exact fun h => zero_ne_one (hγi e h).symm

end Canon.Carving
