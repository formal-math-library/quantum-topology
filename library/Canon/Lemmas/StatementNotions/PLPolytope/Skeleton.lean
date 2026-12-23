import Canon.Lemmas.StatementNotions.PLPolytope.Boundary
import Canon.Lemmas.StatementNotions.PLPolytope.Semilinear

/-!
# Skeletons of hyperplane arrangements

Finitely many affine functions divide a space into cells.  Those of small dimension form a
skeleton.

## Main definitions

* `PLBlob.skeleton L d`: the union of the cells of dimension less than `d`.

## Main results

* `PLBlob.exists_image_snd_subset_skeleton`: semilinear correspondences that are injective in one
  direction do not raise dimensions.
* `PLBlob.exists_plHomeo_closedCell`: a closed cell is a cube whose boundary lies in the skeleton.
-/

open Filter Set Module PiecewiseLinear Topology

namespace PLBlob

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L L' : Finset (V →ᵃ[ℝ] ℝ)}
  {x y z : V} {d : ℕ} {S : Set V}

theorem closedCell_anti (h : L ⊆ L') : closedCell L' x ⊆ closedCell L x :=
  fun _ hz l hl => hz l (h hl)

variable [FiniteDimensional ℝ V]

/-- The closure of a union of cells. -/
theorem closure_eq_biUnion_closedCell
    (hS : ∀ x y, (∀ l ∈ L, SignType.sign (l x) = SignType.sign (l y)) → x ∈ S → y ∈ S) :
    closure S = ⋃ x ∈ S, closedCell L x := by
  refine (closure_minimal (fun x hx => mem_biUnion hx (self_mem_closedCell L x)) ?_).antisymm
    (iUnion₂_subset fun y hy z hz => ?_)
  · rw [← sUnion_image, sUnion_eq_biUnion]
    refine ((finite_range_closedCell L).subset (image_subset_range _ _)).isClosed_biUnion ?_
    rintro _ ⟨y, -, rfl⟩
    exact (isPolyhedron_closedCell L y).isClosed
  · exact closure_mono (fun x hx => hS y x (closedCell_eq_iff.1
      (closedCell_eq_of_mem_openSegment hz hx).symm) hy)
      (segment_subset_closure_openSegment (left_mem_segment ℝ z y))

/-- The **skeleton** of the affine functions in `L`: the union of their cells of dimension less
than `d`. -/
def skeleton (L : Finset (V →ᵃ[ℝ] ℝ)) (d : ℕ) : Set V :=
  {x | finrank ℝ (vectorSpan ℝ (closedCell L x)) < d}

theorem skeleton_mono (h : L ⊆ L') : skeleton L d ⊆ skeleton L' d := fun _ hx =>
  (Submodule.finrank_mono (vectorSpan_mono ℝ (closedCell_anti h))).trans_lt hx

omit [FiniteDimensional ℝ V] in
theorem mem_skeleton_of_sign (h : ∀ l ∈ L, SignType.sign (l x) = SignType.sign (l y))
    (hx : x ∈ skeleton L d) : y ∈ skeleton L d := by
  rwa [skeleton, mem_ofPred_eq, ← closedCell_eq_iff.2 h]

omit [FiniteDimensional ℝ V] in
theorem isSemilinear_skeleton (L : Finset (V →ᵃ[ℝ] ℝ)) (d : ℕ) : IsSemilinear (skeleton L d) :=
  ⟨L, fun _ _ => mem_skeleton_of_sign⟩

theorem closedCell_subset_skeleton (hx : x ∈ skeleton L d) : closedCell L x ⊆ skeleton L d :=
  fun _ hy => (Submodule.finrank_mono (vectorSpan_mono ℝ (closedCell_subset hy))).trans_lt hx

theorem isClosed_skeleton (L : Finset (V →ᵃ[ℝ] ℝ)) (d : ℕ) : IsClosed (skeleton L d) := by
  rw [← closure_subset_iff_isClosed,
    closure_eq_biUnion_closedCell fun _ _ => mem_skeleton_of_sign]
  exact iUnion₂_subset fun _ => closedCell_subset_skeleton

/-- A cell contains no other cell of its dimension. -/
theorem closedCell_eq_of_notMem_skeleton (hx : x ∈ closedCell L y) (hy : y ∈ skeleton L (d + 1))
    (hx' : x ∉ skeleton L d) : closedCell L x = closedCell L y :=
  closedCell_eq_of_finrank_eq hx <| (Submodule.finrank_mono
    (vectorSpan_mono ℝ (closedCell_subset hx))).antisymm
      ((Nat.le_of_lt_succ hy).trans (not_lt.1 hx'))

/-- The closure of a union of cells of dimension at most `d` contains no other cells of
dimension `d`. -/
theorem mem_of_notMem_skeleton
    (hS : ∀ x y, (∀ l ∈ L, SignType.sign (l x) = SignType.sign (l y)) → x ∈ S → y ∈ S)
    (hd : S ⊆ skeleton L (d + 1)) (hx : x ∈ closure S) (hx' : x ∉ skeleton L d) : x ∈ S := by
  rw [closure_eq_biUnion_closedCell hS] at hx
  obtain ⟨y, hy, hx⟩ := mem_iUnion₂.1 hx
  exact hS y x (closedCell_eq_iff.1 (closedCell_eq_of_notMem_skeleton hx (hd hy) hx').symm) hy

/-- The closure of a semilinear set is semilinear. -/
theorem isSemilinear_closure (hS : IsSemilinear S) : IsSemilinear (closure S) := by
  obtain ⟨L, hL⟩ := hS
  refine ⟨L, fun x y h hx => ?_⟩
  rw [closure_eq_biUnion_closedCell hL] at hx ⊢
  obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 hx
  exact mem_biUnion hz (closedCell_subset hx (closedCell_eq_iff.2 h ▸ self_mem_closedCell L y))

/-- Affine subspaces are semilinear. -/
theorem isSemilinear_affineSubspace (A : AffineSubspace ℝ V) : IsSemilinear (A : Set V) := by
  rcases (A : Set V).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h]
    exact isSemilinear_const False
  refine Eq.subst (Set.ext fun x => ?_) (isSemilinear_eq A.direction.mkQ.toAffineMap
    (.const ℝ V (A.direction.mkQ p)))
  change A.direction.mkQ x = A.direction.mkQ p ↔ x ∈ A
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact AffineSubspace.vsub_right_mem_direction_iff_mem hp x

/-- A set that is covered by finitely many sets of small dimension lies in a skeleton. -/
theorem exists_subset_skeleton {ι : Type*} [Finite ι] {C : ι → Set V} (hS : S ⊆ ⋃ i, C i)
    (hC : ∀ i, (C i).Nonempty → finrank ℝ (vectorSpan ℝ (C i)) < d) :
    ∃ L : Finset (V →ᵃ[ℝ] ℝ), S ⊆ skeleton L d := by
  classical
  cases nonempty_fintype ι
  choose L hL using fun i => isSemilinear_affineSubspace (affineSpan ℝ (C i))
  refine ⟨Finset.univ.biUnion L, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hS hx)
  refine skeleton_mono (Finset.subset_biUnion_of_mem L (Finset.mem_univ i)) ?_
  refine lt_of_le_of_lt (Submodule.finrank_mono ?_) (hC i ⟨x, hi⟩)
  have h : closedCell (L i) x ⊆ affineSpan ℝ (C i) := by
    have := closure_eq_biUnion_closedCell (hL i)
    rw [(AffineSubspace.closed_of_finiteDimensional _).closure_eq] at this
    rw [this]
    exact subset_biUnion_of_mem (u := closedCell (L i)) (subset_affineSpan ℝ _ hi)
  rw [← direction_affineSpan, ← direction_affineSpan ℝ (C i)]
  exact AffineSubspace.direction_le (affineSpan_le.2 h)

/-- A semilinear correspondence that is injective in one direction does not raise dimensions. -/
theorem exists_image_snd_subset_skeleton {Γ : Set (V × V)} (hΓ : IsSemilinear Γ)
    (hinj : InjOn Prod.fst Γ) (h : ∀ z ∈ Γ, z.1 ∈ skeleton L d) :
    ∃ L' : Finset (V →ᵃ[ℝ] ℝ), Prod.snd '' Γ ⊆ skeleton L' d := by
  classical
  obtain ⟨M, hM⟩ := hΓ
  let M' := M ∪ L.image fun l => l.comp (AffineMap.fst : V × V →ᵃ[ℝ] V)
  refine exists_subset_skeleton (C := fun σ => Prod.snd '' (signCell M' σ ∩ Γ)) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_iUnion.2 ⟨_, z, ⟨mem_signCell_self M' z, hz⟩, rfl⟩
  rintro σ ⟨_, z, ⟨hzσ, hz⟩, rfl⟩
  have hsign (w) (hw : w ∈ signCell M' σ) (l) (hl : l ∈ M') :
      SignType.sign (l z) = SignType.sign (l w) := (hzσ ⟨l, hl⟩).trans (hw ⟨l, hl⟩).symm
  have hsub : signCell M' σ ⊆ Γ := fun w hw =>
    hM z w (fun l hl => hsign w hw l (Finset.mem_union_left _ hl)) hz
  obtain ⟨b, hb⟩ := exists_affine_leftInverse (convex_signCell M' σ) AffineMap.fst
    (hinj.mono hsub)
  have himage : Prod.snd '' (signCell M' σ ∩ Γ) =
      (AffineMap.snd.comp b : V →ᵃ[ℝ] V) '' (Prod.fst '' signCell M' σ) := by
    rw [inter_eq_left.2 hsub, image_image]
    exact image_congr fun w hw => congrArg Prod.snd (hb w hw).symm
  rw [himage, ← AffineMap.map_vectorSpan]
  refine (Submodule.finrank_map_le _ _).trans_lt (lt_of_le_of_lt
    (Submodule.finrank_mono (vectorSpan_mono ℝ ?_)) (h z hz))
  rintro _ ⟨w, hw, rfl⟩
  have he : closedCell L z.1 = closedCell L w.1 := closedCell_eq_iff.2 fun l hl =>
    hsign w hw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl))
  exact he ▸ self_mem_closedCell L w.1

/-- The boundary of a cell consists of the smaller cells in it. -/
theorem mem_boundarySet_closedCell_iff (hc : IsCompact (closedCell L y)) {k : ℕ}
    (h : finrank ℝ (vectorSpan ℝ (closedCell L y)) = k + 1) (hz : z ∈ closedCell L y) :
    z ∈ boundarySet (k + 1) (closedCell L y) ↔ z ∈ skeleton L (k + 1) := by
  rw [mem_boundarySet_iff_of_convex (isPolyhedron_closedCell L y).convex hc h hz]
  constructor
  · rintro ⟨l, hlz, hl, p, hp, hlp⟩
    refine lt_of_le_of_ne (h ▸ Submodule.finrank_mono (vectorSpan_mono ℝ (closedCell_subset hz)))
      fun he => ?_
    have heq := closedCell_eq_of_finrank_eq hz (he.trans h.symm)
    have hp' := heq.symm ▸ hp
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • (z - p) ∈ closedCell L z := by
      refine (Finset.eventually_all L).2 fun m hm => ?_
      have hcont : Tendsto (fun t : ℝ => m (z + t • (z - p))) (𝓝[>] 0) (𝓝 (m z)) :=
        ((m.continuous_of_finiteDimensional.comp (by fun_prop)).tendsto' 0 (m z)
          (by simp)).mono_left nhdsWithin_le_nhds
      rcases lt_trichotomy (m z) 0 with h0 | h0 | h0
      · filter_upwards [hcont.eventually_lt_const h0] with t ht
        exact ⟨fun h => absurd h h0.not_ge, fun _ => ht.le⟩
      · refine Eventually.of_forall fun t => ?_
        have := le_antisymm ((hp' m hm).2 h0.le) ((hp' m hm).1 h0.ge)
        rw [affineMap_add_smul, ← vsub_eq_sub, AffineMap.linearMap_vsub, h0, this]
        simp
      · filter_upwards [hcont.eventually_const_lt h0] with t ht
        exact ⟨fun _ => ht.le, fun h => absurd h h0.not_ge⟩
    obtain ⟨t, ht, ht0 : 0 < t⟩ := (hev.and self_mem_nhdsWithin).exists
    have := hl _ (heq ▸ ht)
    rw [affineMap_add_smul, ← vsub_eq_sub, AffineMap.linearMap_vsub, hlz, vsub_eq_sub] at this
    nlinarith
  · intro hz'
    have hne : closedCell L z ≠ closedCell L y := fun he => by
      rw [skeleton, mem_ofPred_eq, he, h] at hz'
      exact lt_irrefl _ hz'
    rw [Ne, closedCell_eq_iff] at hne
    push Not at hne
    obtain ⟨l, hl, hls⟩ := hne
    rcases lt_trichotomy (l y) 0 with h0 | h0 | h0
    · refine ⟨-l, ?_, fun p hp => ?_, y, self_mem_closedCell L y, by simpa using h0⟩
      · rw [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero]
        refine ((hz l hl).2 h0.le).eq_of_not_lt fun h => hls ?_
        rw [sign_neg h, sign_neg h0]
      · simpa using (hp l hl).2 h0.le
    · exact absurd (by rw [h0, le_antisymm ((hz l hl).2 h0.le) ((hz l hl).1 h0.ge)]) hls
    · refine ⟨l, ?_, fun p hp => (hp l hl).1 h0.le, y, self_mem_closedCell L y, h0⟩
      refine (((hz l hl).1 h0.le).eq_of_not_lt fun h => hls ?_).symm
      rw [sign_pos h, sign_pos h0]

/-- A closed cell of dimension `d` is a cube whose boundary lies in the skeleton. -/
theorem exists_plHomeo_closedCell (hc : IsCompact (closedCell L y))
    (h : finrank ℝ (vectorSpan ℝ (closedCell L y)) = d) :
    ∃ e : PLHomeo (cube d) (closedCell L y),
      ∀ x, (e x).1 ∈ skeleton L d ↔ ∃ i, x.1 i = 0 ∨ x.1 i = 1 := by
  obtain ⟨e⟩ := ((isPolyhedron_closedCell L y).isPolytope hc).nonempty_plHomeo_cube
    ⟨y, self_mem_closedCell L y⟩ h
  refine ⟨e.symm, fun x => ?_⟩
  cases d with
  | zero => simp [skeleton]
  | succ k =>
    rw [← mem_boundarySet_closedCell_iff hc h (e.symm x).2]
    exact (mem_boundarySet_iff_of_germ subset_rfl subset_rfl e.symm.toHomeomorph x
      self_mem_nhdsWithin self_mem_nhdsWithin).symm.trans
      (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) x.2)

end PLBlob
