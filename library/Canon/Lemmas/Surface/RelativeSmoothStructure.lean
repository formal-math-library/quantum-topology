/-
Smooth structures of surfaces that are given near a closed set.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceSmoothing
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# Smooth structures of surfaces, relative to a closed set

Let charts of a surface that change smoothly into each other cover a closed set.  Restricted to a
neighbourhood of this set, they are part of a family of such charts that covers a given compact set
as well.

Route: two families of charts become compatible near a compact set when the charts of the second
one are composed with a homeomorphism with compact support, so they can be joined there.  The
homeomorphism is `BorderedFloer.exists_compact_motion_localDiffeomorphAt`.

## Main results

* `Surface.exists_smoothCharts_extend`
-/

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Surface

universe u

variable {X : Type u} [TopologicalSpace X] {A A' : Set (OpenPartialHomeomorph X ℂ)}

/-- The charts of `A` change smoothly into those of `A'` at the points of a set. -/
private def ChangeOn (A A' : Set (OpenPartialHomeomorph X ℂ)) (S : Set X) : Prop :=
  ∀ e ∈ A, ∀ e' ∈ A', ∀ x ∈ S, x ∈ e.source → x ∈ e'.source →
    ContDiffAt ℝ ∞ (e' ∘ e.symm) (e x)

/-- The points in the charts of a family. -/
private def domain (A : Set (OpenPartialHomeomorph X ℂ)) : Set X := ⋃ e ∈ A, e.source

private theorem mem_domain {x : X} : x ∈ domain A ↔ ∃ e ∈ A, x ∈ e.source := by
  simp [domain]

private theorem isOpen_domain : IsOpen (domain A) := isOpen_biUnion fun e _ => e.open_source

/-- An open set covered by compatible charts is a smooth surface. -/
private theorem exists_smoothPart (hA : ChangeOn A A univ) (U : Opens X) (hU : ↑U ⊆ domain A) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace ℂ N) (j : N → X),
      IsOpenEmbedding j ∧ range j = U ∧ ∀ e ∈ A, ∀ z, j z ∈ e.source →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (e ∘ j) z := by
  choose c hc hxc using fun x : U => mem_domain.1 (hU x.2)
  let cs : ChartedSpace ℂ U :=
    { atlas := {d | ∃ e ∈ A, ∃ h : Nonempty U, d = e.subtypeRestr h}
      chartAt := fun x => (c x).subtypeRestr ⟨x⟩
      mem_chart_source := fun x => by simpa using hxc x
      chart_mem_atlas := fun x => ⟨c x, hc x, ⟨x⟩, rfl⟩ }
  have hm : IsManifold 𝓘(ℝ, ℂ) ∞ U := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨e, he, h, rfl⟩ ⟨e', he', h', rfl⟩ y hy
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id_eq, id_eq, id_comp, comp_id] at hy ⊢
    have h1 := e.subtypeRestr_symm_trans_subtypeRestr h e'
    have h2 : y ∈ (e.symm.trans e').source := (h1.source_eq ▸ hy).1
    have h3 := hA e he e' he' (e.symm y) (mem_univ _) (e.map_target h2.1) h2.2
    rw [e.right_inv h2.1] at h3
    exact h3.contDiffWithinAt.congr (fun z hz => h1.eqOn hz) (h1.eqOn hy)
  refine ⟨U, _, cs, Subtype.val, U.isOpen.isOpenEmbedding_subtypeVal, Subtype.range_val,
    fun e he z hz => ?_⟩
  have hmem : e.subtypeRestr ⟨z⟩ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ U :=
    IsManifold.subset_maximalAtlas ⟨e, he, ⟨z⟩, rfl⟩
  exact Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn _ (contMDiffOn_of_mem_maximalAtlas hmem)
    (contMDiffOn_symm_of_mem_maximalAtlas hmem) (by simpa using hz)

variable [T2Space X] [LocallyCompactSpace X]

/-- **Two families of charts become compatible near a compact set** when one of them is composed
with a homeomorphism that moves only common points. -/
private theorem exists_homeomorph_changeOn (hA : ChangeOn A A univ) (hA' : ChangeOn A' A' univ)
    {K : Set X} (hK : IsCompact K) (hKA : K ⊆ domain A ∩ domain A') :
    ∃ H : X ≃ₜ X, (∀ x ∉ domain A ∩ domain A', H x = x) ∧
      ChangeOn A ((fun e => H.toOpenPartialHomeomorph.trans e) '' A') K ∧
      ChangeOn ((fun e => H.toOpenPartialHomeomorph.trans e) '' A') A K := by
  let U : Opens X := ⟨domain A ∩ domain A', isOpen_domain.inter isOpen_domain⟩
  obtain ⟨N, _, _, j, hj, hjU, hjA⟩ := exists_smoothPart hA U inter_subset_left
  obtain ⟨N', _, _, j', hj', hjU', hjA'⟩ := exists_smoothPart hA' U inter_subset_right
  have : T2Space N := hj.toIsEmbedding.t2Space
  have : LocallyCompactSpace N := hj.locallyCompactSpace
  let b : N ≃ₜ N' := (hj.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (hjU.trans hjU'.symm))).trans hj'.toIsEmbedding.toHomeomorph.symm
  have hb : ∀ z, j' (b z) = j z := fun z =>
    congrArg Subtype.val (hj'.toIsEmbedding.toHomeomorph.apply_symm_apply _)
  obtain ⟨T, Q, hQ, hT, hTb, -, hTQ, hTd⟩ :=
    BorderedFloer.exists_compact_motion_localDiffeomorphAt (J := 𝓘(ℝ, ℂ)) b isClosed_empty
      (by simp) (C := j ⁻¹' K) ((hj.isInducing.isCompact_preimage_iff (hjU ▸ hKA)).2 hK)
      (fun z hz => by
        obtain ⟨e, he, hze⟩ := mem_domain.1 (hKA hz).1
        obtain ⟨Φ, hΦ, -⟩ := hjA e he z hze
        obtain ⟨D, hD, hDz⟩ := exists_compact_mem_nhds z
        let φ := Φ.toOpenPartialHomeomorph.restrOpen (interior D) isOpen_interior
        exact ⟨{ toPartialEquiv := φ.toPartialEquiv
                 open_source := φ.open_source
                 open_target := φ.open_target
                 contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
                 contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left },
          ⟨hΦ, mem_interior_iff_mem_nhds.2 hDz⟩, hD.of_isClosed_subset isClosed_closure
            (closure_minimal (fun y hy => interior_subset hy.2) hD.isClosed)⟩)
      fun z hz => by
        obtain ⟨e, he, hze⟩ := mem_domain.1 (hKA hz).2
        obtain ⟨Φ, hΦ, -⟩ := hjA' e he (b z) (by rwa [hb])
        exact ⟨Φ, hΦ⟩
  obtain ⟨H, -, hHj, hHQ⟩ := BorderedFloer.exists_motion_extend hj hT hTb hQ hTQ
  have key : ∀ e ∈ A', ∀ z, j z ∈ K → H 1 (j z) ∈ e.source →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (e ∘ H 1 ∘ j) z := by
    intro e he z hz hze
    have h1 := (hTd z (.inr hz)).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) (g := e ∘ j')
      (hjA' e he _ (by rwa [comp_apply, hb, ← hHj]))
    have h2 : (e ∘ j') ∘ b ∘ T 1 = e ∘ H 1 ∘ j := by
      ext y
      simp only [comp_apply, hb, hHj]
    rwa [h2] at h1
  have hchange : ∀ {c d : OpenPartialHomeomorph X ℂ} {z : N}, j z ∈ c.source →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c ∘ j) z →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (d ∘ j) z →
      ContDiffAt ℝ ∞ (d ∘ c.symm) (c (j z)) := by
    intro c d z hz hc hd
    refine contMDiffAt_iff_contDiffAt.1 (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hc hd
      ?_).contMDiffAt
    filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hz)]
      with y hy
    exact congrArg d (c.left_inv hy)
  refine ⟨H 1, fun x hx => hHQ 1 x fun h => hx ?_, ?_, ?_⟩
  · exact hjU.subset (image_subset_range j Q h)
  · rintro e he _ ⟨e', he', rfl⟩ x hx hxe hxe'
    obtain ⟨z, rfl⟩ := hjU.superset (hKA hx)
    exact hchange hxe (hjA e he z hxe) (key e' he' z hx hxe'.2)
  · rintro _ ⟨e', he', rfl⟩ e he x hx hxe' hxe
    obtain ⟨z, rfl⟩ := hjU.superset (hKA hx)
    exact hchange hxe' (key e' he' z hx hxe'.2) (hjA e he z hxe)

/-- Two families of charts are joined, and the first one is kept near a closed set. -/
private theorem exists_join (hA : ChangeOn A A univ) (hA' : ChangeOn A' A' univ) {C D : Set X}
    (hC : IsClosed C) (hCA : C ⊆ domain A) (hD : IsCompact D) (hDA' : D ⊆ domain A') :
    ∃ (B : Set (OpenPartialHomeomorph X ℂ)) (W : Set X) (hW : IsOpen W), ChangeOn B B univ ∧
      C ⊆ W ∧ (∀ e ∈ A, e.restrOpen W hW ∈ B) ∧ D ⊆ domain B := by
  obtain ⟨D', hD', hDD', hDA'⟩ := exists_compact_between hD isOpen_domain hDA'
  obtain ⟨K, hK, hCK, hKA⟩ := exists_compact_between (hD'.inter_left hC)
    (isOpen_domain.inter isOpen_domain) fun x hx => ⟨hCA hx.1, hDA' hx.2⟩
  obtain ⟨H, hH, h1, h2⟩ := exists_homeomorph_changeOn hA hA' hK hKA
  have hW : IsOpen (D'ᶜ ∪ interior K) := hD'.isClosed.isOpen_compl.union isOpen_interior
  have hWK : ∀ x ∈ D'ᶜ ∪ interior K, x ∈ interior D' → x ∈ K := fun x hx hx' =>
    interior_subset (hx.resolve_left fun h => h (interior_subset hx'))
  refine ⟨(fun e => e.restrOpen _ hW) '' A ∪ (fun e => (H.toOpenPartialHomeomorph.trans
    e).restrOpen (interior D') isOpen_interior) '' A', _, hW, ?_, fun x hx => ?_,
    fun e he => .inl ⟨e, he, rfl⟩, fun x hx => ?_⟩
  · rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) _ (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩) x - hx hx'
    · exact hA e he e' he' x (mem_univ x) hx.1 hx'.1
    · exact h1 e he _ ⟨e', he', rfl⟩ x (hWK x hx.2 hx'.2) hx.1 hx'.1
    · exact h2 _ ⟨e, he, rfl⟩ e' he' x (hWK x hx'.2 hx.2) hx.1 hx'.1
    · refine (hA' e he e' he' (H x) (mem_univ _) hx.1.2 hx'.1.2).congr_of_eventuallyEq
        (.of_forall fun z => ?_)
      exact congrArg e' (H.apply_symm_apply _)
  · exact or_iff_not_imp_left.2 fun h => hCK ⟨hx, not_not.1 h⟩
  · have h3 : H x ∈ domain A' := by
      by_contra h
      rw [H.injective (hH (H x) fun h' => h h'.2)] at h
      exact h (hDA' (interior_subset (hDD' hx)))
    obtain ⟨e, he, hxe⟩ := mem_domain.1 h3
    exact mem_domain.2 ⟨_, .inr ⟨e, he, rfl⟩, ⟨trivial, hxe⟩, hDD' hx⟩

/-- **A smooth structure near a closed set extends over a compact set.**  Let charts of a surface
that change smoothly into each other cover a closed set.  Their restrictions to a neighbourhood of
the set belong to such a family that covers a given compact set as well. -/
theorem exists_smoothCharts_extend (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source)
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source, x ∈ e'.source → ContDiffAt ℝ ∞ (e' ∘ e.symm) (e x))
    {C K : Set X} (hC : IsClosed C) (hCA : ∀ x ∈ C, ∃ e ∈ A, x ∈ e.source) (hK : IsCompact K) :
    ∃ (B : Set (OpenPartialHomeomorph X ℂ)) (W : Set X) (hW : IsOpen W),
      (∀ e ∈ B, ∀ e' ∈ B, ∀ x ∈ e.source, x ∈ e'.source →
        ContDiffAt ℝ ∞ (e' ∘ e.symm) (e x)) ∧
      C ⊆ W ∧ (∀ e ∈ A, e.restrOpen W hW ∈ B) ∧ ∀ x ∈ K, ∃ e ∈ B, x ∈ e.source := by
  have hcov : ∃ (A' : Set (OpenPartialHomeomorph X ℂ)) (K' : Set X), ChangeOn A' A' univ ∧
      IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ domain A' := by
    refine hK.induction_on (p := fun s => ∃ (A' : Set (OpenPartialHomeomorph X ℂ)) (K' : Set X),
      ChangeOn A' A' univ ∧ IsCompact K' ∧ s ⊆ K' ∧ K' ⊆ domain A') ?_ ?_ ?_ ?_
    · exact ⟨∅, ∅, fun e he => absurd he (notMem_empty e), isCompact_empty, subset_rfl,
        empty_subset _⟩
    · rintro s t hst ⟨A', K', h1, h2, h3, h4⟩
      exact ⟨A', K', h1, h2, hst.trans h3, h4⟩
    · rintro s t ⟨A₁, K₁, h1, h2, h3, h4⟩ ⟨A₂, K₂, h1', h2', h3', h4'⟩
      obtain ⟨B, W, hW, hB, hKW, hAB, hDB⟩ := exists_join h1 h1' h2.isClosed h4 h2' h4'
      refine ⟨B, K₁ ∪ K₂, hB, h2.union h2', union_subset_union h3 h3', union_subset (fun x hx => ?_)
        hDB⟩
      obtain ⟨e, he, hxe⟩ := mem_domain.1 (h4 hx)
      exact mem_domain.2 ⟨_, hAB e he, hxe, hKW hx⟩
    · intro x _
      obtain ⟨e, hxe⟩ := hX x
      obtain ⟨K', hK', hK'e, hK'c⟩ := local_compact_nhds (e.open_source.mem_nhds hxe)
      refine ⟨K', mem_nhdsWithin_of_mem_nhds hK', {e}, K', ?_, hK'c, subset_rfl, fun y hy =>
        mem_domain.2 ⟨e, rfl, hK'e hy⟩⟩
      intro d hd d' hd' y _ hy _
      rw [show d' = d from hd'.trans hd.symm]
      exact contDiffAt_id.congr_of_eventuallyEq (d.eventually_right_inverse (d.map_source hy))
  obtain ⟨A', K', hA', hK', hKK', hKA'⟩ := hcov
  obtain ⟨B, W, hW, hB, hCW, hAB, hKB⟩ := exists_join (fun e he e' he' x _ => hA e he e' he' x) hA'
    hC (fun x hx => mem_domain.2 (hCA x hx)) hK' hKA'
  exact ⟨B, W, hW, fun e he e' he' x => hB e he e' he' x (mem_univ x), hCW, hAB,
    fun x hx => mem_domain.1 (hKB (hKK' hx))⟩

end Surface
