/-
What a copy of the manifold leaves of the interior of the colour cover.
-/
import Canon.Lemmas.Manifold3.ColourCover.Copy
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.Double

/-!
# The complement of a copy

When there are discs, the interior of the colour cover outside one of the four copies is connected:
two of the other copies are glued to the third along the discs of the two colours.

## Main results

* `Manifold3.ColourPattern.exists_mem_colourSet_only`: a point on the discs of one colour only.
* `Manifold3.ColourPattern.isPreconnected_compl_range_copy`
-/

noncomputable section

open Set Filter Topology TopManifold

namespace Manifold3.ColourPattern

variable {N : Type} [TopologicalSpace N] (P : ColourPattern N)

/-- Each colour has a disc when there is a shaded one. -/
theorem exists_face_of_colour {f : P.Face} (hf : P.colour f = true) (b : Bool) :
    ∃ g, P.colour g = b := by
  cases b
  · obtain ⟨g, hg, -⟩ := nonempty_of_ncard_ne_zero
      (show _ ≠ 0 by rw [P.ncard_shaded f hf]; norm_num)
    exact ⟨g, hg⟩
  · exact ⟨f, hf⟩

/-- A point on discs of one colour only, off the rest of the boundary. -/
theorem exists_mem_colourSet_only (hN : IsTopologicalManifold 3 N) {f : P.Face}
    (hf : P.colour f = true) (b : Bool) :
    ∃ y ∈ P.colourSet b, y ∉ P.colourSet (!b) ∧ y ∉ P.rest := by
  obtain ⟨g, hg⟩ := P.exists_face_of_colour hf b
  obtain ⟨e, he, heg⟩ := P.exists_disc g
  have hxb : e ⟨0, by simp⟩ ∈ P.colourSet b := P.mem_colourSet.2 ⟨g, hg, heg ▸ mem_range_self _⟩
  obtain ⟨φ, hφ, hx⟩ := P.exists_isColourChart (e ⟨0, by simp⟩)
  set Q := φ (e ⟨0, by simp⟩)
  let γ : ℝ → EuclideanQuadrant 3 := fun t => ⟨WithLp.toLp 2 fun i =>
    if i = sideCoord b then 0 else Q.1 i + |t|, fun i => by
      show 0 ≤ if i = sideCoord b then (0 : ℝ) else Q.1 i + |t|
      split_ifs
      · rfl
      · exact add_nonneg (Q.2 i) (abs_nonneg t)⟩
  have hγc : Continuous γ := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    split_ifs <;> fun_prop
  have hγ0 : γ 0 = Q := by
    apply EuclideanQuadrant.ext
    ext i
    show (if i = sideCoord b then (0 : ℝ) else Q.1 i + |(0 : ℝ)|) = Q.1 i
    split_ifs with h
    · exact h ▸ ((hφ _ hx b).1 hxb).symm
    · simp
  obtain ⟨t, ht, ht0⟩ := (((hγc.tendsto 0).eventually_mem (φ.open_target.mem_nhds
    (hγ0 ▸ φ.map_source hx))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)))).exists
  have hpos : ∀ i, i ≠ sideCoord b → (γ t).1 i ≠ 0 := fun i hi => by
    show (if i = sideCoord b then (0 : ℝ) else Q.1 i + |t|) ≠ 0
    rw [if_neg hi]
    exact (add_pos_of_nonneg_of_pos (Q.2 i) (abs_pos.2 ht0)).ne'
  have hy := φ.map_target ht
  refine ⟨φ.symm (γ t), (hφ _ hy b).2 ?_, fun h => ?_, fun h => ?_⟩
  · rw [φ.right_inv ht]
    simp [γ]
  · rw [hφ _ hy, φ.right_inv ht] at h
    exact hpos _ (by cases b <;> simp [sideCoord]) h
  · rw [mem_rest_iff hφ hN hy, φ.right_inv ht] at h
    exact hpos 2 (by cases b <;> simp [sideCoord]) h

variable [CompactSpace N] [ConnectedSpace N]

/-- **Outside a copy the interior is connected.** -/
theorem isPreconnected_compl_range_copy (hN : IsTopologicalManifold 3 N) {f : P.Face}
    (hf : P.colour f = true) (c : Bool → Bool) :
    IsPreconnected ((range (P.copy c))ᶜ ∩ (boundary 3 P.Cover)ᶜ) := by
  have hchart : ∀ x : N, ∃ Φ : OpenPartialHomeomorph N (EuclideanHalfSpace 3), x ∈ Φ.source :=
    hN.exists_halfSpace_chart
  have hdense : Dense (boundary 3 N)ᶜ := dense_compl_boundary_of_forall_exists_chart hchart
  let A : (Bool → Bool) → Set P.Cover := fun d => P.copy d '' (boundary 3 N)ᶜ
  have hA : ∀ d, IsPreconnected (A d) := fun d =>
    (isPreconnected_compl_boundary hN).image _ (P.copy d).continuous.continuousOn
  have hcl : ∀ d, range (P.copy d) ⊆ closure (A d) := fun d => by
    rw [← image_univ, ← hdense.closure_eq]
    exact image_closure_subset_closure_image (P.copy d).continuous
  have hrest : P.rest ⊆ boundary 3 N :=
    closure_minimal sdiff_subset (isClosed_boundary_of_forall_exists_chart hchart)
  set C := (range (P.copy c))ᶜ ∩ (boundary 3 P.Cover)ᶜ
  have hAC : ∀ d, d ≠ c → A d ⊆ C := by
    rintro d hd _ ⟨x, hx, rfl⟩
    refine ⟨fun ⟨y, hy⟩ => hd ?_, fun h => hx (hrest ?_)⟩
    · obtain ⟨rfl, hy'⟩ := P.mk_eq_mk_iff.1 hy
      exact funext fun b => (hy' b fun h => hx (P.colourSet_subset b h)).symm
    · rwa [P.boundary_cover hN, mem_preimage, copy_apply, base_mk] at h
  have hne : ∀ d, (A d).Nonempty := fun d =>
    (have := (inferInstance : Nonempty N); hdense.nonempty).image _
  let other : Bool → Bool → Bool := fun b b' => if b' = b then c b' else !c b'
  let both : Bool → Bool := fun b => !c b
  have hother : ∀ b, other b ≠ c := fun b h => by
    have := congrFun h (!b)
    cases b <;> simp [other] at this
  have hboth : both ≠ c := fun h => by simpa [both] using congrFun h true
  -- the two gluings
  have hglue : ∀ b, ∃ p ∈ C, p ∈ closure (A (other b)) ∧ p ∈ closure (A both) := fun b => by
    obtain ⟨y, hy, hy', hyr⟩ := P.exists_mem_colourSet_only hN hf b
    have heq : P.copy (other b) y = P.copy both y := P.mk_eq_mk_iff.2 ⟨rfl, fun b' hb' => by
      have : b' ≠ b := fun h => hb' (h ▸ hy)
      simp [other, both, this]⟩
    refine ⟨_, ⟨fun ⟨z, hz⟩ => ?_, fun h => ?_⟩, hcl _ (mem_range_self y),
      heq ▸ hcl _ (mem_range_self y)⟩
    · rw [P.boundary_cover hN, mem_preimage, copy_apply, base_mk] at h
      exact hyr h
    · obtain ⟨rfl, hz'⟩ := P.mk_eq_mk_iff.1 hz
      have := hz' (!b) hy'
      cases b <;> simp [other] at this
  choose p hpC hp hp' using hglue
  let U : Bool → Set P.Cover := fun b => insert (p b) (A (other b)) ∪ insert (p b) (A both)
  have hU : ∀ b, IsPreconnected (U b) := fun b =>
    IsPreconnected.union (p b) (mem_insert _ _) (mem_insert _ _)
      ((hA _).subset_closure (subset_insert _ _) (insert_subset (hp b) subset_closure))
      ((hA _).subset_closure (subset_insert _ _) (insert_subset (hp' b) subset_closure))
  obtain ⟨q, hq⟩ := hne both
  have hUU : IsPreconnected (U true ∪ U false) :=
    (hU true).union q (.inr (.inr hq)) (.inr (.inr hq)) (hU false)
  refine hUU.subset_closure (union_subset ?_ ?_) ?_
  · exact union_subset (insert_subset (hpC _) (hAC _ (hother _)))
      (insert_subset (hpC _) (hAC _ hboth))
  · exact union_subset (insert_subset (hpC _) (hAC _ (hother _)))
      (insert_subset (hpC _) (hAC _ hboth))
  rintro z ⟨hz, -⟩
  obtain ⟨x, d, rfl⟩ := P.exists_mk z
  have hd : d ≠ c := fun h => hz ⟨x, h ▸ rfl⟩
  have hsub : A d ⊆ U true ∪ U false := by
    have hd' : d = other true ∨ d = other false ∨ d = both := by
      rcases Bool.eq_or_eq_not (d true) (c true) with ht | ht <;>
        rcases Bool.eq_or_eq_not (d false) (c false) with hf' | hf'
      · exact absurd (funext fun b => by cases b <;> assumption) hd
      · exact .inl (funext fun b => by cases b <;> simp [other, ht, hf'])
      · exact .inr (.inl (funext fun b => by cases b <;> simp [other, ht, hf']))
      · exact .inr (.inr (funext fun b => by cases b <;> simp [both, ht, hf']))
    rcases hd' with rfl | rfl | rfl
    · exact fun w hw => .inl (.inl (.inr hw))
    · exact fun w hw => .inr (.inl (.inr hw))
    · exact fun w hw => .inl (.inr (.inr hw))
  exact closure_mono hsub (hcl d ⟨x, rfl⟩)

end Manifold3.ColourPattern

end
