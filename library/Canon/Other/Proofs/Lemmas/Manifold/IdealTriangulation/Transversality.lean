import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeHits
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeRegion
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FiniteCrossings

/-!
# Making one triangulation transverse to another

Once two triangulations meet in finitely many points, a point where an edge of the moved one
touches an edge of the other from one side is removed by a small bend of the latter to the other
side, which creates no new point. So some isotopy leaves crossings only.
-/

noncomputable section

open scoped Manifold Topology
open Set Filter Metric

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T T' : IdealTriangulation S)

/-- Near a time at which a path hits an open edge and off the other hits, the path runs on each
side in one sector along this edge. -/
lemma exists_sector_germs {γ : ℝ → S.carrier} (hγ : ContinuousOn γ (Icc 0 1))
    (hfin : (T.edgeHits γ).Finite) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {j : Fin T.numEdges} (hj : γ t ∈ (T.edge j).inner) :
    ∃ p q : Fin T.numFaces × Fin 3, T.side p.1 p.2 = j ∧ T.side q.1 q.2 = j ∧
      (∀ᶠ s in 𝓝[<] t, γ s ∈ T.face p.1 '' stdTriangleSector p.2) ∧
      ∀ᶠ s in 𝓝[>] t, γ s ∈ T.face q.1 '' stdTriangleSector q.2 := by
  classical
  have hev : ∀ᶠ s in 𝓝[≠] t, s ∈ Ioo (0 : ℝ) 1 ∧ γ s ∈ T.edgeStar j ∧ s ∉ T.edgeHits γ := by
    have h1 : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht
    have h2 : ∀ᶠ s in 𝓝 t, γ s ∈ T.edgeStar j :=
      ((hγ.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually
        ((T.isOpen_edgeStar j).mem_nhds (.inl hj)))
    have h3 : ∀ᶠ s in 𝓝[≠] t, s ∉ T.edgeHits γ := by
      have : (T.edgeHits γ \ {t})ᶜ ∈ 𝓝 t :=
        (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with s hs hne hh
      exact hs ⟨hh, hne⟩
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, h3] with s a b c using ⟨a, b, c⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set P := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = j}
  have one : ∀ J : Set ℝ, IsPreconnected J → J.Nonempty →
      (∀ s ∈ J, s ∈ Ioo (0 : ℝ) 1 ∧ γ s ∈ T.edgeStar j ∧ s ∉ T.edgeHits γ) →
      ∃ p ∈ P, ∀ s ∈ J, γ s ∈ T.face p.1 '' stdTriangleSector p.2 := by
    intro J hJ ⟨s₀, hs₀⟩ hall
    have hin : ∀ s ∈ J, ∃ p ∈ P, γ s ∈ T.face p.1 '' stdTriangleSector p.2 := fun s hs => by
      obtain ⟨h01, hst, hh⟩ := hall s hs
      rcases hst with h | h
      · exact absurd ⟨h01, j, h⟩ hh
      · obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 h
        exact ⟨p, hp, hx⟩
    obtain ⟨p, hp, hp₀⟩ := hin s₀ hs₀
    refine ⟨p, hp, fun s hs => ?_⟩
    set V := ⋃ (q) (_ : q ∈ P \ {p}), T.face q.1 '' stdTriangleSector q.2
    have hdis : Disjoint (T.face p.1 '' stdTriangleSector p.2) V := by
      refine disjoint_iUnion₂_right.2 fun q hq => disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨y, hy, e⟩
      obtain ⟨hf, rfl⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hy.1) hz.1 e
      exact hq.2
          (Prod.ext hf (stdTriangleSector_inj hy (stdTriangleSector_subset_closedSector _ hz)))
    have hsub' : γ '' J ⊆ T.face p.1 '' stdTriangleSector p.2 ∪ V := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨q, hq, hx⟩ := hin u hu
      by_cases hqp : q = p
      · exact .inl (hqp ▸ hx)
      · exact .inr (mem_iUnion₂.2 ⟨q, ⟨hq, hqp⟩, hx⟩)
    exact (hJ.image γ
        (hγ.mono fun u hu => Ioo_subset_Icc_self (hall u hu).1)).subset_left_of_subset_union
      (T.isOpen_face_image_sector _ _) (isOpen_iUnion fun q => isOpen_iUnion fun _ =>
        T.isOpen_face_image_sector _ _) hdis hsub'
      ⟨_, mem_image_of_mem _ hs₀, hp₀⟩ (mem_image_of_mem _ hs)
  obtain ⟨p, hp, hpl⟩ := one (Ioo (t - δ) t) isPreconnected_Ioo (nonempty_Ioo.2 (by linarith))
    fun s hs => hsub ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2],
      ne_of_lt hs.2⟩
  obtain ⟨q, hq, hqr⟩ := one (Ioo t (t + δ)) isPreconnected_Ioo (nonempty_Ioo.2 (by linarith))
    fun s hs => hsub ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2],
      ne_of_gt hs.1⟩
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT (show t - δ < t by linarith)] with s hs using hpl s hs
  · filter_upwards [Ioo_mem_nhdsGT (show t < t + δ by linarith)] with s hs using hqr s hs

/-- A point at which one of finitely crossing paths touches an edge from one side is removed by an
isotopy that creates no new hit. -/
theorem exists_remove_touch {ψ : S.carrier ≃ₜ S.carrier}
    {i : Fin T'.numEdges} (hi : (T'.edge i).IsInterior)
    (hfin : (T.edgeHits (ψ ∘ T'.edge i)).Finite) {t : ℝ}
    (ht : t ∈ T.edgeHits (ψ ∘ T'.edge i)) (hn : ¬T.CrossesAt (ψ ∘ T'.edge i) t) :
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      (∀ i', T.edgeHits ((ψ.trans φ) ∘ T'.edge i') ⊆ T.edgeHits (ψ ∘ T'.edge i')) ∧
      t ∉ T.edgeHits ((ψ.trans φ) ∘ T'.edge i) := by
  classical
  set γ := ψ ∘ T'.edge i with hγdef
  have hγc : ContinuousOn γ (Icc 0 1) := ψ.continuous.comp_continuousOn (T'.edge i).continuousOn
  obtain ⟨ht01, j, hj⟩ := id ht
  obtain ⟨p, q, hp, hq, hpl, hqr⟩ := T.exists_sector_germs hγc hfin ht01 hj
  obtain rfl : q = p := by_contra fun h => hn ⟨p, q, Ne.symm h, hp.trans hq.symm, hp.symm ▸ hj,
    hpl, hqr⟩
  obtain ⟨f, k⟩ := q
  simp only at hp hpl hqr
  subst hp
  have hint : (T.edge (T.side f k)).IsInterior := by
    refine (T.edge _).isInterior_or_isBoundary.resolve_right fun hb => ?_
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
      (isInteriorPoint_homeomorph ψ (hi (mem_image_of_mem _ ht01))) (hb hj)
  obtain ⟨G, hG, hGi, hGimg, hoff, hup⟩ := T.exists_edgeDiamond hint
  have hsub : openDiamond ⊆ diamond := interior_diamond ▸ interior_subset
  -- the open edge is the diameter
  have hreal : ∀ X : ℝ, |X| < 1 → (X : ℂ) ∈ openDiamond ∧
      G X = T.face f (sidePath k ((1 + X) / 2)) := fun X hX => by
    have hz : (X : ℂ) ∈ openDiamond := by simpa [openDiamond] using hX
    refine ⟨hz, ?_⟩
    rw [hup _ (hsub hz) (by simp), Complex.ofReal_re, Complex.ofReal_im, diamondPoint_zero k hX.le]
    rfl
  have hedge : ∀ {y}, y ∈ (T.edge (T.side f k)).inner → ∃ X : ℝ, |X| < 1 ∧ G X = y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (T.face_side f k).surjOn hy
    rw [← sidePath_image] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    have h1 : |2 * s - 1| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨2 * s - 1, h1, ?_⟩
    rw [(hreal _ h1).2]
    congr 2; ring
  obtain ⟨x₀, hx₀, hGx₀⟩ := hedge hj
  -- near the point only one side is met
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ s, |s - t| < δ → s ≠ t →
      γ s ∈ T.face f '' stdTriangleSector k := by
    obtain ⟨a, ha, hal⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hpl
    obtain ⟨b, hb, hbr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hqr
    refine ⟨min (t - a) (b - t), lt_min (sub_pos.2 ha) (sub_pos.2 hb), fun s hs hne => ?_⟩
    rw [abs_lt] at hs
    rcases hne.lt_or_gt with h | h
    · exact hal ⟨by linarith [hs.1, min_le_left (t - a) (b - t)], h⟩
    · exact hbr ⟨h, by linarith [hs.2, min_le_right (t - a) (b - t)]⟩
  set C : Set S.carrier := ψ '' ((⋃ (i') (_ : i' ≠ i), (T'.edge i').image) ∪
    T'.edge i '' (Icc 0 1 \ Ioo (t - δ) (t + δ)))
  have hC : IsClosed C := by
    refine (IsCompact.image (IsCompact.union ?_ ?_) ψ.continuous).isClosed
    · exact isCompact_iUnion fun i' => isCompact_iUnion fun _ =>
        isCompact_Icc.image_of_continuousOn (T'.edge i').continuousOn
    · exact (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
        ((T'.edge i).continuousOn.mono sdiff_subset)
  have hxC : G x₀ ∉ C := by
    rw [hGx₀]
    rintro ⟨y, hy, e⟩
    have hnm := (T'.edge i).notMem_marked t ht01
    have e' : y = T'.edge i t := ψ.injective e
    rcases hy with hy | ⟨s, ⟨hs, hs'⟩, rfl⟩
    · obtain ⟨i', hne, s, hs, rfl⟩ := mem_iUnion₂.1 hy
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
      · exact hnm (e' ▸ (T'.edge i').zero_mem)
      · exact hnm (e' ▸ (T'.edge i').one_mem)
      · exact disjoint_left.1 (T'.edge_disjoint hne) (mem_image_of_mem _ hs)
          (e' ▸ mem_image_of_mem _ ht01)
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
      · exact hnm (e' ▸ (T'.edge i).zero_mem)
      · exact hnm (e' ▸ (T'.edge i).one_mem)
      · exact hs' (by rw [(T'.edge i).injOn hs ht01 e']; constructor <;> linarith)
  obtain ⟨ε, hε, hε1, hball⟩ : ∃ ε > 0, |x₀| + 2 * ε < 1 ∧
      ∀ z ∈ openDiamond, dist z x₀ < 2 * ε → G z ∉ C := by
    have hev : ∀ᶠ z in 𝓝[openDiamond] (x₀ : ℂ), G z ∉ C :=
      ((hG _ (hsub (hreal x₀ hx₀).1)).mono hsub).eventually (hC.isOpen_compl.mem_nhds hxC)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨min (ρ / 2) ((1 - |x₀|) / 4), lt_min (half_pos hρ) (by linarith),
      by linarith [min_le_right (ρ / 2) ((1 - |x₀|) / 4)], fun z hz hd => hρs ⟨?_, hz⟩⟩
    rw [mem_ball]; linarith [min_le_left (ρ / 2) ((1 - |x₀|) / 4)]
  -- the bent diameter
  set τ : ℝ → ℂ := fun s => ⟨2 * s - 1, -max 0 (ε - |2 * s - 1 - x₀|)⟩ with hτ
  have hτint : ∀ s ∈ Ioo (0 : ℝ) 1, τ s ∈ openDiamond := fun s hs => by
    have h1 : |2 * s - 1| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    show |2 * s - 1| + |-max 0 (ε - |2 * s - 1 - x₀|)| < 1
    rw [abs_neg, abs_of_nonneg (le_max_left 0 _ : (0:ℝ) ≤ max 0 (ε - |2 * s - 1 - x₀|))]
    rcases max_cases 0 (ε - |2 * s - 1 - x₀|) with ⟨e, -⟩ | ⟨e, h⟩ <;> rw [e]
    · linarith
    · linarith [abs_sub_abs_le_abs_sub (2 * s - 1) x₀, abs_nonneg (2 * s - 1 - x₀)]
  have hτ0 : τ 0 = ((-1 : ℝ) : ℂ) ∧ τ 1 = ((1 : ℝ) : ℂ) := by
    have hb := abs_le.1 (le_refl |x₀|)
    have a0 : ε ≤ |(2 : ℝ) * 0 - 1 - x₀| := le_abs.2 (.inr (by linarith [hb.1, hb.2]))
    have a1 : ε ≤ |(2 : ℝ) * 1 - 1 - x₀| := le_abs.2 (.inl (by linarith [hb.1, hb.2]))
    constructor <;> apply Complex.ext <;> simp only [τ, Complex.ofReal_re, Complex.ofReal_im]
    · norm_num
    · rw [max_eq_left (by linarith), neg_zero]
    · norm_num
    · rw [max_eq_left (by linarith), neg_zero]
  have hfr : ∀ X : ℝ, |X| = 1 → (X : ℂ) ∈ frontier diamond := fun X hX => by
    rw [isCompact_diamond.isClosed.frontier_eq, interior_diamond]
    exact ⟨by simp [diamond, hX], by simp [openDiamond, hX]⟩
  have hτc : IsConvexCrossCut diamond τ := by
    refine ⟨Continuous.continuousOn ?_, fun s _ u _ h => ?_, hτ0.1 ▸ hfr _ (by simp),
      hτ0.2 ▸ hfr _ (by simp), fun s hs => interior_diamond ▸ hτint s hs⟩
    · rw [hτ]
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (by fun_prop : Continuous fun s : ℝ => ((2 * s - 1 : ℝ), -max 0 (ε - |2 * s - 1 - x₀|)))
    · have := congrArg Complex.re h
      simp only [τ] at this
      linarith
  have hseg : ∀ s : ℝ, segmentArc (τ 0) (τ 1) s = ((2 * s - 1 : ℝ) : ℂ) := fun s => by
    rw [hτ0.1, hτ0.2]; apply Complex.ext <;> simp [segmentArc]
    ring
  have hne : τ 0 ≠ τ 1 := fun h => zero_ne_one
    (hτc.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  obtain ⟨χ, hχ, hχτ⟩ := exists_homeomorph_crossCut convex_diamond isCompact_diamond
    interior_diamond_nonempty hτc (isConvexCrossCut_segmentArc hτc.zero_mem hτc.one_mem hne (by
      rw [← segmentArc_image_Ioo, interior_diamond]
      rintro _ ⟨s, hs, rfl⟩
      rw [hseg]
      exact (hreal _ (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).1))
    (by simp [segmentArc]) (by simp [segmentArc])
  obtain ⟨H, hH, hHb, h₀, h₁, hout⟩ :=
    exists_alexander_convex convex_diamond isCompact_diamond interior_diamond_nonempty χ hχ
  obtain ⟨φ, hφ, hφo, hφG⟩ := exists_isIsotopicToId_of_supported isCompact_diamond hsub hG hGi
    (hGimg ▸ T.isOpen_edgeStar _) (hGimg ▸ hoff) hH hHb h₀
    (fun u x hx => hout u x (by rwa [interior_diamond])) fun u z hz hm =>
      absurd hm (T.notMem_marked_of_mem_edgeStar (hGimg ▸ mem_image_of_mem G hz))
  rw [hGimg] at hφo
  -- what the isotopy sends to an edge was on it, away from the point
  have key : ∀ i', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ l, φ (ψ (T'.edge i' s)) ∈ (T.edge l).inner →
      ψ (T'.edge i' s) ∈ (T.edge l).inner ∧ ψ (T'.edge i' s) ≠ γ t := by
    intro i' s hs l hl
    set y := ψ (T'.edge i' s)
    by_cases hlk : l = T.side f k
    swap
    · have hnot : φ y ∉ T.edgeStar (T.side f k) :=
        fun h => disjoint_left.1 (T.edgeStar_disjoint hlk) (.inl hl) h
      have hy : φ y = y := φ.injective (hφo _ hnot)
      rw [hy] at hl hnot
      exact ⟨hl, fun e => hnot (e ▸ .inl hj)⟩
    subst hlk
    obtain ⟨X, hX, hGX⟩ := hedge hl
    set u : ℝ := (1 + X) / 2 with hu
    have huI : u ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [(abs_lt.1 hX).1], by linarith [(abs_lt.1 hX).2]⟩
    have hyτ : y = G (τ u) := by
      refine φ.injective ?_
      rw [hφG _ (hsub (hτint u huI)), h₁, hχτ u (Ioo_subset_Icc_self huI), hseg, ← hGX]
      congr 2; rw [hu]; ring
    rcases lt_or_ge |X - x₀| ε with hlt | hge
    · exfalso
      have him : (τ u).im < 0 := by
        show -max 0 (ε - |2 * u - 1 - x₀|) < 0
        rw [hu, show 2 * ((1 + X) / 2) - 1 = X by ring, max_eq_right (by linarith)]
        linarith
      have hd : dist (τ u) (x₀ : ℂ) < 2 * ε := by
        rw [dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        simp only
            [τ, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        rw [hu, show 2 * ((1 + X) / 2) - 1 = X by ring, max_eq_right (by linarith), abs_neg,
          abs_of_nonneg (by linarith : 0 ≤ ε - |X - x₀|)]
        linarith
      have hnotC := hball _ (hτint u huI) hd
      rw [← hyτ] at hnotC
      obtain rfl : i' = i := by_contra fun hne' => hnotC
        (mem_image_of_mem ψ (.inl (mem_iUnion₂.2 ⟨i', hne', s, Ioo_subset_Icc_self hs, rfl⟩)))
      have hst : |s - t| < δ := abs_lt.2 <| by
        by_contra h
        exact hnotC (mem_image_of_mem ψ (.inr ⟨s, ⟨Ioo_subset_Icc_self hs, fun h' => h
          ⟨by linarith [h'.1], by linarith [h'.2]⟩⟩, rfl⟩))
      have himg : ∀ z ∈ openDiamond, 0 ≤ z.im → G z ≠ y := fun z hz hzi e => by
        rw [hGi hz (hτint u huI) (e.trans hyτ)] at hzi
        linarith
      rcases eq_or_ne s t with rfl | hst'
      · exact himg _ (hreal x₀ hx₀).1 (by simp) (hGx₀.trans rfl)
      obtain ⟨w, hw, hwy⟩ := hδs s hst hst'
      obtain ⟨a, τ', hle, hτ', rfl⟩ := exists_diamondPoint_eq k (bijOn_id (Icc (0 : ℝ) 1))
        (stdTriangleSector_subset_closedSector k hw)
      have hτpos : 0 < τ' := by
        refine hτ'.lt_of_ne fun e => ?_
        have := mem_stdTriangleInterior_iff_coord.1 hw.1 (k + 2)
        rw [(stdTriangleCoord_diamondPoint k rfl).2.2, ← e] at this
        linarith
      have hlt' := (diamondPoint_mem_sector_iff k (bijOn_id _) (.inl ⟨rfl, rfl⟩) hle hτpos).1 hw
      have hz : (⟨a, τ'⟩ : ℂ) ∈ openDiamond := by simpa [openDiamond, abs_of_pos hτpos] using hlt'
      exact himg _ hz hτpos.le ((hup _ (hsub hz) hτpos.le).trans hwy)
    · have e : τ u = (X : ℂ) := by
        apply Complex.ext <;> simp only [τ, Complex.ofReal_re, Complex.ofReal_im]
        · rw [hu]; ring
        · rw [hu, show 2 * ((1 + X) / 2) - 1 = X by ring, max_eq_left (by linarith), neg_zero]
      rw [e, hGX] at hyτ
      refine ⟨hyτ ▸ hl, fun h' => ?_⟩
      have := hGi (hreal X hX).1 (hreal x₀ hx₀).1 (by rw [hGX, ← hyτ, h', hGx₀])
      rw [Complex.ofReal_inj.1 this, sub_self, abs_zero] at hge
      linarith
  refine ⟨φ, hφ, fun i' s hs => ?_, fun hs => ?_⟩
  · obtain ⟨hs01, l, hl⟩ := hs
    exact ⟨hs01, l, (key i' s hs01 l hl).1⟩
  · obtain ⟨hs01, l, hl⟩ := hs
    exact (key i t hs01 l hl).2 rfl

/-- **Transversality**: some isotopy makes every interior edge of one triangulation cross the
edges of the other finitely often and never touch them. -/
theorem exists_isIsotopicToId_forall_isTransverse :
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      ∀ i, (T'.edge i).IsInterior → T.IsTransverse (φ ∘ T'.edge i) := by
  classical
  let hits : (S.carrier ≃ₜ S.carrier) → Fin T'.numEdges → Set ℝ := fun ψ i =>
    T.edgeHits (ψ ∘ T'.edge i)
  let Good : (S.carrier ≃ₜ S.carrier) → Prop := fun ψ =>
    MarkedSurface.IsIsotopicToId ψ ∧ ∀ i, (T'.edge i).IsInterior → (hits ψ i).Finite
  let cnt : (S.carrier ≃ₜ S.carrier) → ℕ := fun ψ =>
    ∑ i ∈ Finset.univ.filter (fun i => (T'.edge i).IsInterior), (hits ψ i).ncard
  suffices h : ∀ n ψ, Good ψ → cnt ψ = n → ∃ φ : S.carrier ≃ₜ S.carrier,
      MarkedSurface.IsIsotopicToId φ ∧
        ∀ i, (T'.edge i).IsInterior → T.IsTransverse (φ ∘ T'.edge i) by
    obtain ⟨ψ, hψ, hfin⟩ := exists_isIsotopicToId_finite_inter T T'
    refine h _ ψ ⟨hψ, fun i hi => ?_⟩ rfl
    have hsub : hits ψ i ⊆ ⋃ (j) (_ : (T.edge j).IsInterior), Ioo (0 : ℝ) 1 ∩
        (ψ ∘ T'.edge i) ⁻¹' (ψ '' (T'.edge i).inner ∩ (T.edge j).inner) := by
      rintro s ⟨hs, j, hj⟩
      refine mem_iUnion₂.2 ⟨j, (T.edge j).isInterior_or_isBoundary.resolve_right fun hb => ?_,
        hs, mem_image_of_mem ψ (mem_image_of_mem _ hs), hj⟩
      exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (isInteriorPoint_homeomorph ψ (hi (mem_image_of_mem _ hs))) (hb hj)
    refine (finite_iUnion fun j => finite_iUnion fun hj => ?_).subset hsub
    refine Finite.of_finite_image ((hfin i j hi hj).subset (image_subset_iff.2 fun s hs => hs.2))
      ((ψ.injective.comp_injOn (T'.edge i).injOn).mono inter_subset_left)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ψ ⟨hψ, hfin⟩ hn
    by_cases hall : ∀ i, (T'.edge i).IsInterior → ∀ t ∈ hits ψ i, T.CrossesAt (ψ ∘ T'.edge i) t
    · exact ⟨ψ, hψ, fun i hi => ⟨hfin i hi, hall i hi⟩⟩
    push Not at hall
    obtain ⟨i, hi, t, ht, htn⟩ := hall
    obtain ⟨φ, hφ, hmono, hgone⟩ := T.exists_remove_touch T' hi (hfin i hi) ht htn
    refine ih (cnt (ψ.trans φ)) (hn ▸ ?_) (ψ.trans φ)
      ⟨hψ.trans hφ, fun i' hi' => (hfin i' hi').subset (hmono i')⟩ rfl
    refine Finset.sum_lt_sum (fun i' hi' => ncard_le_ncard (hmono i')
      (hfin i' (Finset.mem_filter.1 hi').2)) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, ?_⟩
    exact ncard_lt_ncard ((hmono i).ssubset_of_ne fun e => hgone (e.symm ▸ ht)) (hfin i hi)

end Canon.IdealTriangulation

end
