import Canon.Lemmas.Topology.BranchedCover.SimplicialIndex
import Canon.Published3.SimplicialComplex.OpenStar

/-!
# Simplicial branched coverings

A simplicial map that is injective on the faces and a covering off a subcomplex is a branched
covering exactly when the open stars of the faces of the subcomplex are connected off it, and the
open stars of the faces over them are connected off the preimage. This is a theorem of R. H. Fox.
-/

open Set Topology unitInterval

namespace AbstractSimplicialComplex

noncomputable section

variable {κ : Type*} [Fintype κ] {K : AbstractSimplicialComplex κ} {a : K.stdRealization}

/-- Each point of a shrunk star is a point of the open star, moved towards `a`. -/
theorem exists_linePath_eq {t : I} (ht : 0 < (t : ℝ)) {z : K.stdRealization} (hz : z ∈ starAt a t) :
    ∃ y ∈ starAt a 1, ∃ h, K.linePath a y h t = z := by
  obtain ⟨s, hs, has, hzs⟩ := exists_closedFace (pos_of_mem_starAt t.2.2 hz)
  have hmem : (t : ℝ)⁻¹ • ((z : κ → ℝ) - (1 - (t : ℝ)) • (a : κ → ℝ)) ∈ closedFace s := by
    refine ⟨⟨fun k => mul_nonneg (inv_nonneg.2 ht.le) ?_, ?_⟩, fun k hk => ?_⟩
    · rcases (coord_nonneg a k).eq_or_lt with h | h
      · simp [← h, coord_nonneg z k]
      · exact (sub_pos.2 (hz k h)).le
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hzs.1.2, has.1.2]
      field_simp
      ring
    · simp [hzs.2 k hk, has.2 k hk]
  refine ⟨⟨_, K.closedFace_subset_realization hs hmem⟩, fun k hk => ?_, fun r => ?_, ?_⟩
  · rw [sub_self, zero_mul]
    exact mul_pos (inv_pos.2 ht) (sub_pos.2 (hz k hk))
  · exact K.closedFace_subset_realization hs
      (convex_closedFace s has hmem (sub_nonneg.2 r.2.2) r.2.1
      (sub_add_cancel _ _))
  · refine Subtype.ext ?_
    rw [linePath_apply, smul_inv_smul₀ ht.ne', add_sub_cancel]

/-- Each point of the complex lies in the interior of a face. -/
theorem exists_mem_faces_pos_iff (x : K.stdRealization) :
    ∃ s ∈ K.faces, ∀ k, k ∈ s ↔ 0 < (x : κ → ℝ) k := by
  obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 x.2
  classical
  refine ⟨Finset.univ.filter fun k => 0 < (x : κ → ℝ) k, (K.isRelLowerSet_faces ht).2
    (fun k hk => mem_of_mem_closedFace_of_ne_zero hx (Finset.mem_filter.1 hk).2.ne') ?_, by simp⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
  exact zero_ne_one ((Finset.sum_eq_zero fun k hk =>
    ((coord_nonneg x k).eq_or_lt.resolve_right (hne hk)).symm).symm.trans hx.1.2)

/-- The interior of a face is not empty. -/
theorem exists_pos_iff_of_mem_faces {s : Finset κ} (hs : s ∈ K.faces) :
    ∃ x : K.stdRealization, ∀ k, k ∈ s ↔ 0 < (x : κ → ℝ) k := by
  classical
  have h0 : 0 < (s.card : ℝ) := by exact_mod_cast (K.isRelLowerSet_faces hs).1.card_pos
  refine ⟨⟨fun k => if k ∈ s then (s.card : ℝ)⁻¹ else 0, K.closedFace_subset_realization hs
    ⟨⟨fun k => ?_, ?_⟩, fun k hk => if_neg hk⟩⟩, fun k => ?_⟩
  · dsimp only
    split_ifs <;> positivity
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ h0.ne']
  · by_cases hk : k ∈ s <;> simp [hk, h0]

/-- The open star of the face with `x` in its interior. -/
theorem openStar_eq_starAt {x : K.stdRealization} {s : Finset κ}
    (h : ∀ k, k ∈ s ↔ 0 < (x : κ → ℝ) k) : Published3.openStar K s = starAt x 1 := by
  ext y
  constructor
  · rintro ⟨t, -, hst, hy⟩ k hk
    simpa using (hy k).1 (hst ((h k).2 hk))
  · intro hy
    obtain ⟨t, ht, hyt⟩ := exists_mem_faces_pos_iff y
    exact ⟨t, ht, fun k hk => (hyt k).2 (pos_of_mem_starAt le_rfl hy k ((h k).1 hk)), fun k =>
      ⟨(hyt k).1, fun hk => ((coord_nonneg y k).eq_or_lt.resolve_right (mt (hyt k).2 hk)).symm⟩⟩

variable {F : Set (Finset κ)} {B : Set K.stdRealization}
  (hB : ∀ y, y ∈ B ↔ ∃ s ∈ F, (y : κ → ℝ) ∈ closedFace s)

include hB

/-- Moving a point of `B` in the open star of `a` towards `a` keeps it in `B`. -/
theorem linePath_mem_of_mem {y : K.stdRealization} (hy : y ∈ starAt a 1) (hyB : y ∈ B) (h) (r : I) :
    K.linePath a y h r ∈ B := by
  obtain ⟨s, hs, hys⟩ := (hB _).1 hyB
  have has : (a : κ → ℝ) ∈ closedFace s := ⟨K.realization_subset_stdSimplex a.2, fun k hk =>
    ((coord_nonneg a k).eq_or_lt.resolve_right fun h0 =>
      (pos_of_mem_starAt le_rfl hy k h0).ne' (hys.2 k hk)).symm⟩
  exact (hB _).2
    ⟨s, hs, convex_closedFace s has hys (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _)⟩

/-- If the open star of `a` is connected off `B`, so are the shrunk stars. -/
theorem isConnected_starAt_diff (h : IsConnected (starAt a 1 \ B)) {t : I} (ht : 0 < (t : ℝ)) :
    IsConnected (starAt a t \ B) := by
  have := isConnected_iff_connectedSpace.1 h
  have hs : ∀ y : ↥(starAt a 1 \ B), ∀ r : I,
      (1 - (r : ℝ)) • (a : κ → ℝ) + (r : ℝ) • ((y : K.stdRealization) : κ → ℝ) ∈ K.stdRealization :=
    fun y => segment_mem (pos_of_mem_starAt le_rfl y.2.1)
  have hf : Continuous fun y : ↥(starAt a 1 \ B) => K.linePath a y (hs y) t :=
    Continuous.subtype_mk (by fun_prop) _
  convert isConnected_range hf
  refine Subset.antisymm (fun z hz => ?_) ?_
  · obtain ⟨y, hy, h, rfl⟩ := exists_linePath_eq ht hz.1
    exact ⟨⟨y, hy, fun hyB => hz.2 (linePath_mem_of_mem hB hy hyB h t)⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact linePath_mem_starAt_diff hB y.2.1 y.2.2 ht _

/-- If `a` has a neighbourhood in its open star that is connected off `B`, then the open star is
connected off `B`. -/
theorem isConnected_starAt_one_diff {V : Set K.stdRealization} (hVs : V ⊆ starAt a 1)
    (hV : IsOpen V)
    (ha : a ∈ V) (h : IsConnected (V \ B)) : IsConnected (starAt a 1 \ B) := by
  obtain ⟨t, h0, h1, ht⟩ := exists_starAt_subset (hV.mem_nhds ha)
  obtain ⟨v, hv, hvB⟩ := h.nonempty
  refine ⟨⟨v, hVs hv, hvB⟩, isPreconnected_of_forall v fun y hy => ?_⟩
  have hs := segment_mem (pos_of_mem_starAt le_rfl hy.1)
  -- the part of the segment from `y` to `a` that ends in `V`
  set S := K.linePath a y hs '' Ici ⟨t, h0.le, h1⟩
  have hS : ∀ r : I, t ≤ r → K.linePath a y hs r ∈ starAt a r \ B := fun r hr =>
    linePath_mem_starAt_diff hB hy.1 hy.2 (h0.trans_le hr) _
  refine ⟨V \ B ∪ S, union_subset (sdiff_subset_sdiff_left hVs) ?_, Or.inl ⟨hv, hvB⟩,
    Or.inr ⟨1, h1, (K.linePath a y hs).target⟩, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨starAt_mono r.2.2 (hS r hr).1, (hS r hr).2⟩
  · refine h.isPreconnected.union (K.linePath a y hs ⟨t, h0.le, h1⟩)
      ⟨ht (hS ⟨t, h0.le, h1⟩ le_rfl).1, (hS ⟨t, h0.le, h1⟩ le_rfl).2⟩ ⟨_, self_mem_Ici, rfl⟩
      (isPreconnected_Ici.image _ (K.linePath a y hs).continuous.continuousOn)

/-- The complement of a subcomplex `B` is dense and locally connected in the complex exactly when
the open stars of its points are connected off `B`. -/
theorem forall_exists_isConnected_diff_iff :
    (∀ y, ∀ N ∈ 𝓝 y, ∃ V ⊆ N, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ B)) ↔
      ∀ a ∈ B, IsConnected (starAt a 1 \ B) := by
  refine ⟨fun h a _ => ?_, fun h a N hN => ?_⟩
  · obtain ⟨V, hVs, hV, ha, hVB⟩ := h a _ (isOpen_starAt.mem_nhds (self_mem_starAt one_pos))
    exact isConnected_starAt_one_diff hB hVs hV ha hVB
  · obtain ⟨t, h0, h1, ht⟩ := exists_starAt_subset hN
    refine ⟨_, ht, isOpen_starAt, self_mem_starAt h0, ?_⟩
    refine isConnected_starAt_diff hB ?_ (t := ⟨t, h0.le, h1⟩) h0
    by_cases ha : a ∈ B
    · exact h a ha
    · have h2 : starAt a 1 \ B = starAt a 1 := sdiff_eq_left.2 <|
        disjoint_left.2 fun y hy hyB => ha <| by
        simpa using linePath_mem_of_mem hB hy hyB (segment_mem (pos_of_mem_starAt le_rfl hy)) 0
      rw [h2]
      exact isConnected_of_segment (self_mem_starAt one_pos) fun w hw =>
        ⟨segment_mem (pos_of_mem_starAt le_rfl hw), linePath_mem_starAt one_pos hw _⟩

variable {ι : Type*} [Fintype ι] {J : AbstractSimplicialComplex ι} [DecidableEq κ] {φ : ι → κ}
  {hφ : ∀ s ∈ J.faces, s.image φ ∈ K.faces}

/-- The preimage of a subcomplex is a subcomplex. -/
theorem mem_preimage_simplicialMap_iff (x : J.stdRealization) : x ∈ simplicialMap hφ ⁻¹' B ↔
    ∃ s ∈ {s : Finset ι | ∃ s' ∈ F, ∀ i, i ∈ s ↔ φ i ∈ s'}, (x : ι → ℝ) ∈ closedFace s := by
  have h0 : ∀ k, (simplicialMap hφ x : κ → ℝ) k = 0 ↔
      ∀ i, φ i = k → (x : ι → ℝ) i = 0 := fun k => by
    rw [← not_iff_not, ← ne_eq, ← (coord_nonneg (simplicialMap hφ x) k).lt_iff_ne',
      simplicialMap_pos_iff]
    simp [(coord_nonneg x _).lt_iff_ne']
  rw [mem_preimage, hB]
  constructor
  · rintro ⟨s', hs', hx⟩
    exact ⟨Finset.univ.filter (φ · ∈ s'), ⟨s', hs', by simp⟩,
      J.realization_subset_stdSimplex x.2, fun i hi =>
      (h0 (φ i)).1 (hx.2 _ (by simpa using hi)) i rfl⟩
  · rintro ⟨s, ⟨s', hs', h⟩, hx⟩
    exact ⟨s', hs', K.realization_subset_stdSimplex (simplicialMap hφ x).2, fun k hk =>
      (h0 k).2 fun i hi => hx.2 i fun his => hk (hi ▸ (h i).1 his)⟩

/-- **Fox's criterion**: a simplicial map onto a complex that is injective on the faces and a
covering off a subcomplex `B` is a branched covering over `B` exactly when the open stars of the
points of `B` are connected off `B`, and the open stars of the points over `B` are connected off its
preimage. -/
theorem isBranchedCovering_simplicialMap_iff (hinj : ∀ s ∈ J.faces, InjOn φ s)
    (hs : Function.Surjective (simplicialMap hφ)) (hcov : IsCoveringMapOn (simplicialMap hφ) Bᶜ) :
    IsBranchedCovering (simplicialMap hφ) B ↔ (∀ a ∈ B, IsConnected (starAt a 1 \ B)) ∧
      ∀ x, simplicialMap hφ x ∈ B → IsConnected (starAt x 1 \ simplicialMap hφ ⁻¹' B) := by
  refine Iff.trans ⟨fun h => ⟨fun y _ => h.exists_isConnected_diff y,
    fun x _ => h.exists_isConnected_diff_preimage x⟩, fun h => ?_⟩
    (and_congr (forall_exists_isConnected_diff_iff hB)
      (forall_exists_isConnected_diff_iff (mem_preimage_simplicialMap_iff hB)))
  refine .of_isProperMap (continuous_simplicialMap hφ).isProperMap hs (fun y => ?_) hcov h.1 h.2
  refine (finite_iUnion fun s : J.faces => Subsingleton.finite fun x hx x' hx' => ?_).subset
    (s := ⋃ s : J.faces, {x : J.stdRealization |
      (x : ι → ℝ) ∈ closedFace (s : Finset ι) ∧ simplicialMap hφ x = y})
    fun x hx => ?_
  · refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ (s : Finset ι)
    · rw [← simplicialMap_apply (hφ := hφ) hinj s.2 hx.1 hi,
        ← simplicialMap_apply (hφ := hφ) hinj s.2 hx'.1 hi, hx.2, hx'.2]
    · rw [hx.1.2 i hi, hx'.1.2 i hi]
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp x.2
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs, hx⟩

/-- **Fox's criterion** in terms of faces: let the family `F` of faces be a subcomplex. A simplicial
map onto a complex that is injective on the faces and a covering off `F` is a branched covering over
`F` exactly when the open stars of the faces in `F` are connected off `F`, and the open stars of the
faces over `F` are connected off the preimage of `F`. -/
theorem isBranchedCovering_simplicialMap_iff_openStar
    (hF : ∀ s ∈ F, s ∈ K.faces ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) (hinj : ∀ s ∈ J.faces, InjOn φ s)
    (hs : Function.Surjective (simplicialMap hφ)) (hcov : IsCoveringMapOn (simplicialMap hφ) Bᶜ) :
    IsBranchedCovering (simplicialMap hφ) B ↔
      (∀ s ∈ F, IsConnected (Published3.openStar K s \ B)) ∧ ∀ t ∈ J.faces, t.image φ ∈ F →
        IsConnected (Published3.openStar J t \ simplicialMap hφ ⁻¹' B) := by
  have hmem : ∀ {a : K.stdRealization} {s : Finset κ}, s ∈ F → (∀ k, 0 < (a : κ → ℝ) k → k ∈ s) →
      a ∈ B := fun {a s} hs h =>
    (hB a).2 ⟨s, hs, K.realization_subset_stdSimplex a.2, fun k hk =>
      ((coord_nonneg a k).eq_or_lt.resolve_right (mt (h k) hk)).symm⟩
  rw [isBranchedCovering_simplicialMap_iff hB hinj hs hcov]
  refine and_congr ⟨fun h s hs => ?_, fun h a haB => ?_⟩
    ⟨fun h t ht htF => ?_, fun h x hxB => ?_⟩
  · obtain ⟨a, ha⟩ := exists_pos_iff_of_mem_faces (hF s hs).1
    rw [openStar_eq_starAt ha]
    exact h a (hmem hs fun k => (ha k).2)
  · obtain ⟨s, hs, ha⟩ := (hB a).1 haB
    obtain ⟨t, ht, hat⟩ := exists_mem_faces_pos_iff a
    rw [← openStar_eq_starAt hat]
    exact h t ((hF s hs).2 t (fun k hk => mem_of_mem_closedFace_of_ne_zero ha ((hat k).1 hk).ne')
      (K.isRelLowerSet_faces ht).1)
  · obtain ⟨x, hx⟩ := exists_pos_iff_of_mem_faces ht
    rw [openStar_eq_starAt hx]
    refine h x (hmem htF fun k hk => ?_)
    obtain ⟨i, rfl, hi⟩ := (simplicialMap_pos_iff hφ x k).1 hk
    exact Finset.mem_image_of_mem φ ((hx i).2 hi)
  · obtain ⟨s, hs, hx⟩ := (hB _).1 hxB
    obtain ⟨t, ht, hxt⟩ := exists_mem_faces_pos_iff x
    rw [← openStar_eq_starAt hxt]
    refine h t ht ((hF s hs).2 _ (fun k hk => ?_) ((J.isRelLowerSet_faces ht).1.image φ))
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact mem_of_mem_closedFace_of_ne_zero hx
      ((simplicialMap_pos_iff hφ x _).2 ⟨i, rfl, (hxt i).1 hi⟩).ne'

end

end AbstractSimplicialComplex
