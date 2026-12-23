/-
Traces on blocks glued along a pair.
-/
import Canon.Lemmas.Jordan.ArcPaths
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.SkeinStructure.Guts.Arcs.TraceRefine

/-!
# Traces on glued blocks

When two blocks are glued along a pair, the arcs of a track that end on the pair join to longer
arcs.  None closes up, as each component of the set has a marked line, so the track stays one of
proper arcs and loses the crossings of the pair.

## Main results

* `SkeinStructure.Guts.Blocks.HasTraces.merge`: the track on the coarser blocks.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ} {K : Set X}
  {side : Bool → Fin (b + 1)} {f l : Bool → ℝ} {C : Blocks P W b k}
  {F : Blocks P W (b + 1) (k + 1)} {e : Fin (k + 1)} {M : ChordModel side f l}

/-- A point of a finer track on the side of the chord is inside it, and its image is inside the
coarser disc. -/
theorem HasTraces.chord_inner (hK : F.HasTraces K) (h : Refines C F e M) {x : Fin (b + 1)}
    {z : closedBall (0 : ℂ) 1} (hz : z ∈ F.track K x) {o : Bool} {u : I} (ho : side o = x)
    (hu : rimArc (f o) (l o) u = z) : (u ≠ 0 ∧ u ≠ 1) ∧ ‖(M.map x z : ℂ)‖ ≠ 1 := by
  have hc : ((e, o), u) ∈ F.crossings K := by
    show F.block (F.owner (e, o)) (F.arc (e, o) u, 0) ∈ K
    rw [h.owner_chord, h.arc_chord, ho, hu]
    exact hz
  have hi := hK.crossing_inner hc
  exact ⟨hi, fun hn => (((M.norm_map x z).1 hn).2 o u ho.symm hu).elim hi.1 hi.2⟩

/-- **The track on glued blocks.** -/
theorem HasTraces.merge [T2Space X] (hK : F.HasTraces K) (h : Refines C F e M) :
    C.HasTraces K := by
  classical
  choose n γ hγ hdis hend htr using hK.exists_arcs
  have hsat := h.saturated_coarse hK.mem_iff
  refine ⟨hK.subset, fun r => ?_, fun y hy => h.markedLines_eq.symm ▸ hK.meets y hy⟩
  let ι := Σ x : {x : Fin (b + 1) // M.index x = r}, Fin (n x.1)
  let A : ι → Set (closedBall (0 : ℂ) 1) := fun i => M.map i.1.1 '' range (γ i.1.1 i.2)
  let a : ι → closedBall (0 : ℂ) 1 := fun i => M.map i.1.1 (γ i.1.1 i.2 0)
  let c : ι → closedBall (0 : ℂ) 1 := fun i => M.map i.1.1 (γ i.1.1 i.2 1)
  let E : Set (closedBall (0 : ℂ) 1) := {w | ‖(w : ℂ)‖ = 1}
  have hmem : ∀ (x : Fin (b + 1)) (i : Fin (n x)) t, γ x i t ∈ F.track K x := fun x i t =>
    htr x ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩
  have hnorm : ∀ x i t, ‖(γ x i t : ℂ)‖ = 1 → t = 0 ∨ t = 1 := fun x i t =>
    ((hγ x i).norm_eq_one_iff t).1
  -- an end on the chord goes inside, the other ends to the rim
  have hEiff : ∀ (x : Fin (b + 1)) (i : Fin (n x)) t, (t = 0 ∨ t = 1) →
      ((M.map x (γ x i t) ∈ E ↔ ¬ ∃ o u, side o = x ∧ rimArc (f o) (l o) u = γ x i t)) := by
    intro x i t ht
    constructor
    · rintro hn ⟨o, u, ho, hu⟩
      exact (hK.chord_inner h (hmem x i t) ho hu).2 hn
    · intro hno
      exact (M.norm_map x _).2 ⟨((hγ x i).norm_eq_one_iff t).2 ht,
        fun o u ho hu => absurd ⟨o, u, ho.symm, hu⟩ hno⟩
  have harc : ∀ i ∈ (Finset.univ : Finset ι), Jordan.IsArc (A i) (a i) (c i) := by
    rintro ⟨⟨x, hx⟩, i⟩ -
    let δ : Path (M.map x (γ x i 0)) (M.map x (γ x i 1)) :=
      { toContinuousMap := (M.map x).comp (γ x i), source' := rfl, target' := rfl }
    have := Jordan.IsArc.of_path δ fun t t' he =>
      (hγ x i).isEmbedding.injective (M.map_injective x he)
    show Jordan.IsArc (M.map x '' range (γ x i)) _ _
    rwa [← range_comp]
  have hmeet : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι), i ≠ j →
      ∀ w ∈ A i ∩ A j, w = a i ∨ w = c i := by
    rintro ⟨⟨x, hx⟩, i⟩ - ⟨⟨x', hx'⟩, j⟩ - hne _ ⟨⟨_, ⟨t, rfl⟩, rfl⟩, ⟨_, ⟨t', rfl⟩, he⟩⟩
    rcases M.eq_of_map_eq _ _ _ _ (hx.trans hx'.symm) he.symm with ⟨rfl, hz⟩ | ⟨o, u, -, hz, -⟩
    · have : i ≠ j := fun hij => hne (by subst hij; rfl)
      exact absurd ⟨t', hz.symm⟩ (disjoint_left.1 (hdis x this) (mem_range_self t))
    · have := hnorm x i t (by rw [hz]; exact norm_anglePoint _)
      rcases this with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
  have hfree : ∀ i ∈ (Finset.univ : Finset ι), ∀ w ∈ A i ∩ E, w = a i ∨ w = c i := by
    rintro ⟨⟨x, hx⟩, i⟩ - _ ⟨⟨_, ⟨t, rfl⟩, rfl⟩, hn⟩
    rcases hnorm x i t ((M.norm_map x _).1 hn).1 with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  have hends : ∀ i ∈ (Finset.univ : Finset ι), ∀ w, (w = a i ∨ w = c i) →
      (w ∈ E ∧ ∀ j ∈ (Finset.univ : Finset ι), w ∈ A j → j = i) ∨
      (w ∉ E ∧ ∃! j, j ∈ (Finset.univ : Finset ι) ∧ j ≠ i ∧ (w = a j ∨ w = c j)) := by
    rintro ⟨⟨x, hx⟩, i⟩ - w hw
    obtain ⟨t, ht, rfl⟩ : ∃ t, (t = 0 ∨ t = 1) ∧ M.map x (γ x i t) = w := by
      rcases hw with rfl | rfl
      exacts [⟨0, Or.inl rfl, rfl⟩, ⟨1, Or.inr rfl, rfl⟩]
    by_cases hch : ∃ o u, side o = x ∧ rimArc (f o) (l o) u = γ x i t
    · obtain ⟨o, u, ho, hu⟩ := hch
      refine Or.inr ⟨fun hn => (hEiff x i t ht).1 hn ⟨o, u, ho, hu⟩, ?_⟩
      have hpart : rimArc (f !o) (l !o) u ∈ F.track K (side !o) := by
        have hc : ((e, o), u) ∈ F.crossings K := by
          show F.block (F.owner (e, o)) (F.arc (e, o) u, 0) ∈ K
          rw [h.owner_chord, h.arc_chord, ho, hu]
          exact hmem x i t
        have := (hK.crossing_otherArc).2 hc
        change F.block (F.owner (e, !o)) (F.arc (e, !o) u, 0) ∈ K at this
        rwa [h.owner_chord, h.arc_chord] at this
      rw [htr, mem_iUnion] at hpart
      obtain ⟨i', t', ht'⟩ := hpart
      have hx' : M.index (side !o) = r := by rw [← M.index_side_eq o, ho, hx]
      have hmap : M.map (side !o) (γ (side !o) i' t') = M.map x (γ x i t) := by
        subst ho
        rw [ht', ← hu, M.map_chord_eq o u]
      refine ⟨⟨⟨side !o, hx'⟩, i'⟩, ⟨Finset.mem_univ _, fun he => ?_, ?_⟩, ?_⟩
      · have : side (!o) = x := congrArg (fun q : ι => q.1.1) he
        rw [← ho] at this
        cases o
        exacts [M.ne this.symm, M.ne this]
      · rcases hnorm _ i' t' (by rw [ht']; exact norm_anglePoint _) with rfl | rfl
        exacts [Or.inl hmap.symm, Or.inr hmap.symm]
      · rintro ⟨⟨x'', hx''⟩, i''⟩ ⟨-, hne, hw''⟩
        obtain ⟨s, hs⟩ : ∃ s, M.map x'' (γ x'' i'' s) = M.map x (γ x i t) := by
          rcases hw'' with hw'' | hw''
          exacts [⟨0, hw''.symm⟩, ⟨1, hw''.symm⟩]
        rcases M.eq_of_map_eq _ _ _ _ (hx''.trans hx.symm) hs with ⟨rfl, hz⟩ |
          ⟨o', u', rfl, hz, h2, hz'⟩
        · have : i'' ≠ i := fun hij => hne (by subst hij; rfl)
          exact absurd ⟨t, hz.symm⟩ (disjoint_left.1 (hdis _ this) (mem_range_self s))
        · obtain rfl : o' = !o := by
            have := ho.trans h2
            cases o <;> cases o' <;>
              first | rfl | exact absurd this M.ne | exact absurd this.symm M.ne
          subst ho
          obtain rfl : u' = u := by
            simp only [Bool.not_not] at hz'
            have heq := hz'.symm.trans hu.symm
            have := F.arc_injective (e, o)
            exact this (by rw [h.arc_chord, h.arc_chord]; exact heq)
          obtain rfl : i'' = i' := by
            by_contra hne'
            exact disjoint_left.1 (hdis _ hne') (mem_range_self s) ⟨t', ht'.trans hz.symm⟩
          rfl
    · refine Or.inl ⟨(hEiff x i t ht).2 hch, ?_⟩
      rintro ⟨⟨x', hx'⟩, i'⟩ - ⟨_, ⟨t', rfl⟩, he⟩
      rcases M.eq_of_map_eq _ _ _ _ (hx'.trans hx.symm) he with ⟨rfl, hz⟩ | ⟨o, u, -, -, h2, hz'⟩
      · obtain rfl : i' = i := by
          by_contra hne
          exact disjoint_left.1 (hdis _ hne) (mem_range_self t') ⟨t, hz.symm⟩
        rfl
      · exact absurd ⟨!o, u, h2.symm, hz'.symm⟩ hch
  obtain ⟨J, -, B, p, q, 𝒞, h𝒞, hcurve, hB, hinj, hpd, hun, -⟩ :=
    Jordan.exists_paths_of_arcs (δ := fun _ _ => (0 : ℝ)) (w := fun _ : ι => (0 : ℝ)) harc hmeet
      hfree hends (fun _ _ => rfl) (fun _ _ _ => (add_zero (0 : ℝ)).ge) (fun _ _ => le_rfl)
      fun _ _ => le_rfl
  have htrace : C.track K r = ⋃ i ∈ (Finset.univ : Finset ι), A i := by
    ext w
    simp only [mem_iUnion, Finset.mem_univ, exists_const]
    constructor
    · intro hw
      obtain ⟨x, z, hx, rfl⟩ := M.surjective r w
      subst hx
      have := (h.mem_coarse_iff hK.mem_iff x z 0).1 hw
      rw [htr, mem_iUnion] at this
      obtain ⟨i, hi⟩ := this
      exact ⟨⟨⟨x, rfl⟩, i⟩, z, hi, rfl⟩
    · rintro ⟨⟨⟨x, rfl⟩, i⟩, _, ⟨t, rfl⟩, rfl⟩
      exact (h.mem_coarse_iff hK.mem_iff x _ 0).2 (hmem x i t)
  -- no arcs close up
  have hempty : ∀ S ∈ 𝒞, False := by
    intro S hS
    obtain ⟨hJ, hSE⟩ := hcurve S hS
    obtain ⟨φ, hφc, -, rfl⟩ := hJ
    let T := ⋃₀ ((B '' J ∪ 𝒞) \ {range φ})
    have hTc : IsClosed T := by
      rw [show T = ⋃ S' ∈ (B '' J ∪ 𝒞) \ {range φ}, S' from sUnion_eq_biUnion]
      refine ((J.finite_toSet.image B).union h𝒞).sdiff.isClosed_biUnion fun S' hS' => ?_
      rcases hS'.1 with ⟨j, hj, rfl⟩ | hS'c
      · exact (hB j hj).1.isCompact.isClosed
      · obtain ⟨φ', hφ', -, rfl⟩ := (hcurve S' hS'c).1
        exact (isCompact_range hφ').isClosed
    have hcov : C.track K r ⊆ range φ ∪ T := by
      rw [htrace, ← hun]
      rintro w ⟨S', hS', hw⟩
      by_cases he : S' = range φ
      · exact Or.inl (he ▸ hw)
      · exact Or.inr ⟨S', ⟨hS', he⟩, hw⟩
    have hTd : Disjoint (range φ) T := disjoint_sUnion_right.2 fun S' hS' =>
      hpd (Or.inr hS) hS'.1 (Ne.symm hS'.2)
    have hK' : IsClosed K := by
      rw [show K = ⋃ x, F.block x '' (F.block x ⁻¹' K) from ?_]
      · refine isClosed_iUnion_of_finite fun x => ?_
        obtain ⟨m, δ, -, -, -, hpre⟩ := hK.arcs x
        rw [hpre]
        exact (((isCompact_iUnion fun i => isCompact_range (δ i).continuous).prod
          isCompact_univ).image (F.block x).continuous).isClosed
      · ext y
        simp only [mem_iUnion, mem_image, mem_preimage]
        refine ⟨fun hy => ?_, fun ⟨x, p, hp, he⟩ => he ▸ hp⟩
        obtain ⟨x, p, rfl⟩ := mem_iUnion.1 (F.iUnion_range.symm.subset (hK.subset hy))
        exact ⟨x, p, hy, rfl⟩
    let S₁ := C.block r '' (range φ ×ˢ univ)
    let S₂ := C.block r '' (T ×ˢ univ) ∪ (K ∩ ⋃ r' ∈ {r' : Fin b | r' ≠ r}, range (C.block r'))
    have h1c : IsClosed S₁ := (((isCompact_range hφc).prod isCompact_univ).image
      (C.block r).continuous).isClosed
    have h2c : IsClosed S₂ := ((hTc.isCompact.prod isCompact_univ).image
      (C.block r).continuous).isClosed.union (hK'.inter
        ((toFinite _).isClosed_biUnion fun r' _ => (isCompact_range (C.block r').continuous).isClosed))
    have hinside : ∀ w ∈ range φ, ∀ j, C.owner j = r → ∀ u, C.arc j u ≠ w := fun w hw j _ u hu =>
      disjoint_left.1 hSE hw (show ‖(w : ℂ)‖ = 1 from hu ▸ C.norm_arc j u)
    have h12 : K ⊆ S₁ ∪ S₂ := by
      intro y hy
      obtain ⟨r', ⟨w, s⟩, rfl⟩ := mem_iUnion.1 (C.iUnion_range.symm.subset (hK.subset hy))
      by_cases hr : r' = r
      · subst hr
        rcases hcov ((hsat r' w s).1 hy) with hw | hw
        exacts [Or.inl ⟨_, ⟨hw, trivial⟩, rfl⟩, Or.inr (Or.inl ⟨_, ⟨hw, trivial⟩, rfl⟩)]
      · exact Or.inr (Or.inr ⟨hy, mem_iUnion₂.2 ⟨r', hr, mem_range_self _⟩⟩)
    have hdisj : ∀ y ∈ S₁, y ∉ S₂ := by
      rintro _ ⟨⟨w, s⟩, ⟨hw, -⟩, rfl⟩ (⟨⟨w', s'⟩, ⟨hw', -⟩, he⟩ | ⟨-, hy⟩)
      · exact disjoint_left.1 hTd hw
          ((congrArg Prod.fst (C.eq_of_notMem_arc he.symm (hinside w hw)).2 :) ▸ hw')
      · obtain ⟨r', hr', q', he⟩ := mem_iUnion₂.1 hy
        exact hr' (C.eq_of_notMem_arc he.symm (hinside w hw)).1.symm
    have hw₀ : φ 1 ∈ range φ := mem_range_self 1
    have hy₀ : C.block r (φ 1, 0) ∈ K := by
      show φ 1 ∈ C.track K r
      rw [htrace, ← hun]
      exact ⟨_, Or.inr hS, hw₀⟩
    obtain ⟨y, hyc, hym⟩ := hK.meets _ hy₀
    have hy₁ : y ∈ S₁ := by
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
        _ _ h1c h2c ((connectedComponentIn_subset _ _).trans h12) ?_).resolve_right
          (fun hsub => ?_) hyc
      · exact eq_empty_iff_forall_notMem.2 fun y hy => hdisj y hy.2.1 hy.2.2
      · exact hdisj _ ⟨_, ⟨hw₀, trivial⟩, rfl⟩ (hsub (mem_connectedComponentIn hy₀))
    rw [← h.markedLines_eq] at hym
    obtain ⟨⟨w, s⟩, ⟨hw, -⟩, rfl⟩ := hy₁
    obtain ⟨r', ⟨w', s'⟩, ⟨hw', -⟩, he⟩ := mem_iUnion.1 hym
    obtain ⟨-, hp⟩ := C.eq_of_notMem_arc he.symm (hinside w hw)
    obtain rfl := congrArg Prod.fst hp
    exact disjoint_left.1 hSE hw (C.marked_subset r' hw').1
  -- the arcs
  have hBr : ∀ j : {j // j ∈ J}, ∃ δ : C(I, closedBall (0 : ℂ) 1), IsProperArc δ ∧
      range δ = B j.1 ∧ ∀ t, t = 0 ∨ t = 1 →
        C.IsFreeMark r (δ t) ∨ C.IsArcInner r (δ t) := by
    rintro ⟨j, hj⟩
    obtain ⟨⟨g, hgc, hgi, hgB, hg0, hg1⟩, hBE⟩ := hB j hj
    let δ : C(I, closedBall (0 : ℂ) 1) := ⟨fun t => g t, hgc.comp_continuous continuous_subtype_val
      fun t => t.2⟩
    have hδi : Function.Injective δ := fun t t' he => Subtype.ext (hgi t.2 t'.2 he)
    have hδr : range δ = B j := by
      rw [← hgB]
      ext w
      exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, ht⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩
    have hδn : ∀ t, ‖(δ t : ℂ)‖ = 1 ↔ t = 0 ∨ t = 1 := by
      intro t
      have hiff : δ t ∈ B j ∩ E ↔ δ t = δ 0 ∨ δ t = δ 1 := by
        rw [hBE]
        simp [δ, hg0, hg1]
      rw [hδi.eq_iff, hδi.eq_iff] at hiff
      rw [← hiff]
      exact (and_iff_right (hδr ▸ mem_range_self t)).symm
    refine ⟨δ, ⟨(δ.continuous.isClosedEmbedding hδi).isEmbedding, hδn⟩, hδr, fun t ht => ?_⟩
    have hwA : δ t ∈ ⋃ i ∈ (Finset.univ : Finset ι), A i :=
      hun.subset ⟨B j, Or.inl ⟨j, hj, rfl⟩, hδr ▸ mem_range_self t⟩
    obtain ⟨⟨⟨x, rfl⟩, i⟩, -, _, ⟨t', rfl⟩, hw⟩ := mem_iUnion₂.1 hwA
    have hn : ‖(M.map x (γ x i t') : ℂ)‖ = 1 := by rw [hw]; exact (hδn t).2 ht
    have hno : ¬ ∃ o u, side o = x ∧ rimArc (f o) (l o) u = γ x i t' :=
      (hEiff x i t' (hnorm x i t' ((M.norm_map x _).1 hn).1)).1 hn
    rw [← hw]
    rcases hend x i t' (hnorm x i t' ((M.norm_map x _).1 hn).1) with
      ⟨hm, hoff⟩ | ⟨⟨i₀, o⟩, u, hi, h0, h1, hu⟩
    · exact Or.inl ⟨(h.marked_iff x _).1 hm, h.notMem_arc_coarse hoff⟩
    · rcases Fin.eq_self_or_eq_succAbove e i₀ with rfl | ⟨i₀, rfl⟩
      · exact absurd ⟨o, u, (h.owner_chord o).symm.trans hi, (h.arc_chord o u).symm.trans hu⟩ hno
      · exact Or.inr ⟨(i₀, o), u, by rw [h.owner_succAbove, hi], h0, h1,
          by rw [h.arc_succAbove, hi, hu]⟩
  choose δ hδ hδr hδe using hBr
  refine ⟨_, fun i => δ ((Fintype.equivFin {j // j ∈ J}).symm i), fun i => hδ _,
    fun i i' hne => ?_, fun i => hδe _, ?_⟩
  · show Disjoint (range (δ _)) (range (δ _))
    rw [hδr, hδr]
    refine hpd (Or.inl ⟨_, Subtype.prop _, rfl⟩) (Or.inl ⟨_, Subtype.prop _, rfl⟩) fun he => hne ?_
    exact (Fintype.equivFin _).symm.injective
      (Subtype.ext (hinj (Subtype.prop _) (Subtype.prop _) he))
  · refine preimage_eq_of_trace (hsat r) ?_
    rw [htrace, ← hun]
    ext w
    simp only [mem_iUnion, hδr]
    constructor
    · rintro ⟨S, hS | hS, hw⟩
      · obtain ⟨j, hj, rfl⟩ := hS
        exact ⟨Fintype.equivFin _ ⟨j, hj⟩, by rwa [Equiv.symm_apply_apply]⟩
      · exact (hempty S hS).elim
    · rintro ⟨i, hi⟩
      exact ⟨_, Or.inl ⟨_, Subtype.prop _, rfl⟩, hi⟩

end Blocks

end SkeinStructure.Guts

end
