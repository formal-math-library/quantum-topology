/-
An innermost segment region.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Overlap
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Crossing

/-!
# An innermost segment

If segments of a surface between points of `S`, with paths between these points homotopic into
`S`, cut off regions, then one of these regions holds no other point of the surface in its open
part.

## Main results

* `NormalSurfaces.TorusPosition.finite_pieces`
* `NormalSurfaces.TorusPosition.exists_minimal_segment`
-/

noncomputable section

open Set Function Topology Filter Canon
open scoped unitInterval

namespace NormalSurfaces.TorusPosition

variable {M : Type*} [TopologicalSpace M]

/-- The pieces of `T` off `S` are open in `T` off `S`. -/
theorem exists_isOpen_subset_piece {S T : Set M} [LocallyPathConnectedSpace T]
    (hS : IsClosed S) {x : M} (hx : x ∈ T \ S) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ (T \ S) ⊆ pathComponentIn (T \ S) x := by
  have hlpc : LocallyPathConnectedSpace ↥(Subtype.val ⁻¹' Sᶜ : Set T) :=
    (hS.isOpen_compl.preimage continuous_subtype_val).locallyPathConnectedSpace
  let x' : ↥(Subtype.val ⁻¹' Sᶜ : Set T) := ⟨⟨x, hx.1⟩, hx.2⟩
  obtain ⟨V₁, hV₁, hV₁'⟩ := isOpen_induced_iff.1 (IsOpen.pathComponent x')
  obtain ⟨V₀, hV₀, rfl⟩ := isOpen_induced_iff.1 hV₁
  refine ⟨V₀, hV₀, hV₁'.ge (mem_pathComponent_self x'), fun u ⟨hu, huT, huS⟩ => ?_⟩
  obtain ⟨γ⟩ : Joined x' ⟨⟨u, huT⟩, huS⟩ := hV₁'.le hu
  exact ⟨γ.map (continuous_subtype_val.comp continuous_subtype_val),
    fun t => ⟨(γ t).1.2, (γ t).2⟩⟩

/-- The closure of a piece adds points of `S` only. -/
theorem closure_piece_sdiff {S T : Set M} [LocallyPathConnectedSpace T] (hS : IsClosed S)
    (hT : IsClosed T) (y : M) :
    closure (pathComponentIn (T \ S) y) \ S = pathComponentIn (T \ S) y := by
  refine Subset.antisymm (fun x hx => ?_)
    fun x hx => ⟨subset_closure hx, (pathComponentIn_subset hx).2⟩
  have hxT : x ∈ T := hT.closure_subset_iff.2 (fun u hu => (pathComponentIn_subset hu).1) hx.1
  obtain ⟨V, hV, hxV, hsub⟩ := exists_isOpen_subset_piece hS (T := T) ⟨hxT, hx.2⟩
  obtain ⟨u, huV, hu⟩ := mem_closure_iff.1 hx.1 V hV hxV
  exact JoinedIn.trans hu (hsub ⟨huV, pathComponentIn_subset hu⟩).symm

/-- A compact surface crossing `S` has finitely many pieces off it. -/
theorem finite_pieces [LocallyPathConnectedSpace M] {S T : Set M} (C : Crossing S T univ)
    [LocallyPathConnectedSpace T] (hS : IsClosed S) (hT : IsCompact T) :
    ((pathComponentIn (T \ S)) '' (T \ S)).Finite := by
  have : LocallyPathConnectedSpace ((S ∩ T ∩ univ : Set M) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1) :=
    C.isOpenEmbedding_tube.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥(S ∩ T ∩ univ) :=
    IsQuotientMap.locallyPathConnectedSpace (f := fun q : (S ∩ T ∩ univ : Set M) ×
      Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 => q.1) (IsQuotientMap.of_inverse
        (f := fun p => (p, ⟨0, by simp⟩, ⟨0, by simp⟩)) (continuous_id.prodMk continuous_const)
        continuous_fst fun p => rfl)
  suffices h : ∀ x ∈ T, ∃ V ∈ 𝓝 x,
      ((pathComponentIn (T \ S)) '' ((T \ S) ∩ V)).Finite by
    choose V hV hfin using h
    obtain ⟨t, ht⟩ := hT.elim_nhds_subcover' V hV
    refine (t.finite_toSet.biUnion fun x _ => hfin x.1 x.2).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht hy.1)
    exact mem_biUnion hxt ⟨y, ⟨hy, hx⟩, rfl⟩
  intro x hxT
  by_cases hxS : x ∈ S
  swap
  · obtain ⟨V, hV, hxV, hsub⟩ := exists_isOpen_subset_piece hS (T := T) ⟨hxT, hxS⟩
    refine ⟨V, hV.mem_nhds hxV, (finite_singleton (pathComponentIn (T \ S) x)).subset ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact pathComponentIn_congr (hsub ⟨hy.2, hy.1⟩)
  let p : ↥(S ∩ T ∩ univ) := ⟨x, ⟨hxS, hxT⟩, trivial⟩
  obtain ⟨G, hG⟩ : ∃ G : Set ↥(S ∩ T ∩ univ), IsOpen G ∧ p ∈ G ∧ IsPathConnected G :=
    ⟨pathComponent p, IsOpen.pathComponent p, mem_pathComponent_self p,
      isPathConnected_pathComponent⟩
  refine ⟨C.tube '' (G ×ˢ univ), (show C.tube (p, _, _) = x from C.tube_zero p) ▸
    C.isOpenEmbedding_tube.image_mem_nhds.2 ((hG.1.prod isOpen_univ).mem_nhds ⟨hG.2.1, trivial⟩),
    ?_⟩
  -- two points on the same side of the line of `S` are joined along it
  have hjoin : ∀ q q' : (S ∩ T ∩ univ : Set M) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1, q.1 ∈ G →
      q'.1 ∈ G → (q.2.2 : ℝ) = 0 → (q'.2.2 : ℝ) = 0 → 0 < (q.2.1 : ℝ) * q'.2.1 →
      pathComponentIn (T \ S) (C.tube q) = pathComponentIn (T \ S) (C.tube q') := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ha ha' (hc : (c : ℝ) = 0) (hc' : (c' : ℝ) = 0) hpos
    obtain rfl : c = c' := Subtype.ext (hc.trans hc'.symm)
    obtain ⟨γ, hγ⟩ := hG.2.2.joinedIn a ha a' ha'
    refine (pathComponentIn_congr (show JoinedIn (T \ S) _ _ from ⟨(Path.prod γ (Path.prod
      { toFun := fun t => ⟨(1 - (t : ℝ)) * b + t * b',
          convex_Ioo (-1 : ℝ) 1 b.2 b'.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) : Path b b' } (Path.refl c))).map
        C.isOpenEmbedding_tube.continuous,
        fun t => ⟨(C.tube_mem_right _ _ _).2 hc, fun hS => ?_⟩⟩)).symm
    have h0 : (1 - (t : ℝ)) * b + t * b' = 0 := (C.tube_mem_left _ _ _).1 hS
    have hb : (b : ℝ) ≠ 0 := fun h => by simp [h] at hpos
    have h1 : (1 - (t : ℝ)) * (b * b) + t * (b * b') = 0 := by linear_combination (b : ℝ) * h0
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h] at h1
      nlinarith [mul_self_pos.2 hb]
    · nlinarith [mul_pos h hpos, mul_nonneg (sub_nonneg.2 t.2.2) (mul_self_nonneg (b : ℝ))]
  let side : Bool → Set (Set M) := fun σ' => {A | ∃ q, q.1 ∈ G ∧ (q.2.2 : ℝ) = 0 ∧
    0 < (if σ' then (1 : ℝ) else -1) * q.2.1 ∧ pathComponentIn (T \ S) (C.tube q) = A}
  have hside : ∀ b, (side b).Subsingleton := by
    rintro b _ ⟨q, hq, hq2, hq1, rfl⟩ _ ⟨q', hq', hq2', hq1', rfl⟩
    refine hjoin q q' hq hq' hq2 hq2' ?_
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hq1 hq1' <;> nlinarith
  refine ((hside true).finite.union (hside false).finite).subset ?_
  rintro _ ⟨_, ⟨⟨hyT, hyS⟩, q, ⟨hqG, -⟩, rfl⟩, rfl⟩
  rcases lt_or_gt_of_ne (fun h => hyS ((C.tube_mem_left q.1 q.2.1 q.2.2).2 h)) with h | h
  · exact .inr ⟨q, hqG, (C.tube_mem_right _ _ _).1 hyT, by simpa using h, rfl⟩
  · exact .inl ⟨q, hqG, (C.tube_mem_right _ _ _).1 hyT, by simpa using h, rfl⟩

/-- A piece through a point of an open part of a closed set off `S` and another piece stays in
it. -/
theorem piece_subset_open_part {S T W : Set M} [LocallyPathConnectedSpace T] (hS : IsClosed S)
    (hT : IsClosed T) (hW : IsClosed W) {y y₂ : M}
    (hU : IsOpen (W \ (S ∪ closure (pathComponentIn (T \ S) y))))
    (hy₂ : y₂ ∈ W \ (S ∪ closure (pathComponentIn (T \ S) y))) :
    pathComponentIn (T \ S) y₂ ⊆ W \ (S ∪ closure (pathComponentIn (T \ S) y)) := by
  set U := W \ (S ∪ closure (pathComponentIn (T \ S) y))
  rintro u ⟨γ, hγ⟩
  by_contra hu
  have hPU : ∀ t, γ t ∈ W → γ t ∈ U := fun t ht => ⟨ht, fun h0 => h0.elim (hγ t).2 fun hk =>
    hy₂.2 (.inr (subset_closure (JoinedIn.trans
      ((closure_piece_sdiff hS hT y).le ⟨hk, (hγ t).2⟩)
      (JoinedIn.symm ⟨(γ.subpath 0 t).cast γ.source.symm rfl, fun v => by
        obtain ⟨r, -, hr⟩ := (γ.range_subpath 0 t).le (mem_range_self v)
        exact hr ▸ hγ r⟩))))⟩
  have hclopen : IsClopen {t | γ t ∈ U} :=
    ⟨(ext fun t => ⟨fun ht => ht.1, hPU t⟩ : {t | γ t ∈ U} = γ ⁻¹' W) ▸
      hW.preimage γ.continuous, hU.preimage γ.continuous⟩
  have h1 : γ 1 ∈ U := ((isClopen_iff.1 hclopen).resolve_left
    (nonempty_iff_ne_empty.1 ⟨0, show γ 0 ∈ U from γ.source.symm ▸ hy₂⟩)).ge (mem_univ 1)
  exact hu (by rwa [γ.target] at h1)

/-- If segments with paths between their ends homotopic into `S` cut off regions with the
property `Q`, one of these regions holds in its open part no point of `T`, if from each way out
of `S` there is another way back and no piece of `T` missing `S` is carried into a segment. -/
theorem exists_minimal_segment [T2Space M] [LocallyPathConnectedSpace M] (D : TwoSidedCut M)
    {T : Set M} [LocallyPathConnectedSpace T] (hT : IsClosed T)
    (hfin : ((pathComponentIn (T \ D.surface)) '' (T \ D.surface)).Finite)
    (hdense : ∀ s ∈ D.surface, s ∈ closure (D.surface \ T))
    (hback : ∀ s ∈ D.surface, ∀ (y : M) (θ : Path s y), (∀ t : I, t ≠ 0 → θ t ∉ D.surface) →
      ∃ s' ∈ D.surface, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ D.surface) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ D.surface) ∧ (θ.trans θ'.symm).Homotopic η)
    (Q : Set M → Set M → Prop)
    (hfill : ∀ y ∈ T \ D.surface,
      (closure (pathComponentIn (T \ D.surface) y) ∩ D.surface).Nonempty →
      (∀ z ∈ closure (pathComponentIn (T \ D.surface) y) ∩ D.surface,
        ∀ z' ∈ closure (pathComponentIn (T \ D.surface) y) ∩ D.surface, ∀ θ : Path z z',
          (∀ t, θ t ∈ closure (pathComponentIn (T \ D.surface) y)) →
          ∃ η : Path z z', (∀ t, η t ∈ D.surface) ∧ θ.Homotopic η) →
      ∃ W, IsSegmentRegion D.surface (closure (pathComponentIn (T \ D.surface) y)) W ∧
        Q (closure (pathComponentIn (T \ D.surface) y)) W)
    (hwhole : ∀ y₀ ∈ T \ D.surface,
      ∀ z ∈ closure (pathComponentIn (T \ D.surface) y₀) ∩ D.surface,
      ∀ y ∈ T \ D.surface, Disjoint (closure (pathComponentIn (T \ D.surface) y)) D.surface →
      ∀ W, IsSegmentRegion D.surface (closure (pathComponentIn (T \ D.surface) y₀)) W →
        Q (closure (pathComponentIn (T \ D.surface) y₀)) W →
      ¬ ∃ δ : Path z y, ∀ l : Path y y,
        (∀ t, l t ∈ closure (pathComponentIn (T \ D.surface) y)) →
        ∃ θ : Path z z, (∀ t, θ t ∈ closure (pathComponentIn (T \ D.surface) y₀)) ∧
          ((δ.trans l).trans δ.symm).Homotopic θ)
    {y₀ : M} (hy₀ : y₀ ∈ T \ D.surface)
    (hne : (closure (pathComponentIn (T \ D.surface) y₀) ∩ D.surface).Nonempty)
    (hpaths : ∀ z ∈ closure (pathComponentIn (T \ D.surface) y₀) ∩ D.surface,
      ∀ z' ∈ closure (pathComponentIn (T \ D.surface) y₀) ∩ D.surface, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (T \ D.surface) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ D.surface) ∧ θ.Homotopic η) :
    ∃ y ∈ T \ D.surface, ∃ W,
      IsSegmentRegion D.surface (closure (pathComponentIn (T \ D.surface) y)) W ∧
        Q (closure (pathComponentIn (T \ D.surface) y)) W ∧
        T ∩ (W \ (D.surface ∪ closure (pathComponentIn (T \ D.surface) y))) = ∅ := by
  let S := D.surface
  let piece := pathComponentIn (T \ S)
  have hSc : IsClosed S := D.isCompact.isClosed
  have hpieceT : ∀ y, closure (piece y) ⊆ T := fun y =>
    hT.closure_subset_iff.2 fun u hu => (pathComponentIn_subset hu).1
  suffices key : ∀ n, ∀ y ∈ T \ S, ∀ W, IsSegmentRegion S (closure (piece y)) W →
      Q (closure (piece y)) W →
      (piece '' (T ∩ (W \ (S ∪ closure (piece y))))).ncard = n →
      ∃ y ∈ T \ S, ∃ W, IsSegmentRegion S (closure (piece y)) W ∧ Q (closure (piece y)) W ∧
        T ∩ (W \ (S ∪ closure (piece y))) = ∅ by
    obtain ⟨W, hW, hQ⟩ := hfill y₀ hy₀ hne hpaths
    exact key _ y₀ hy₀ W hW hQ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy W h hQ hn
  let U := W \ (S ∪ closure (piece y))
  rcases eq_empty_or_nonempty (T ∩ U) with h0 | ⟨y₂, hy₂T, hy₂U⟩
  · exact ⟨y, hy, W, h, hQ, h0⟩
  have hy₂ : y₂ ∈ T \ S := ⟨hy₂T, fun hs => hy₂U.2 (.inl hs)⟩
  have hWc : IsClosed W := h.isCompact.isClosed
  -- the other piece stays in the open part
  have hin : piece y₂ ⊆ U := piece_subset_open_part hSc hT hWc h.isOpen_open hy₂U
  have hK₂W : closure (piece y₂) ⊆ W := hWc.closure_subset_iff.2 fun u hu => (hin hu).1
  have hne₂ : (closure (piece y₂) ∩ S).Nonempty := by
    by_contra h0
    obtain ⟨z₀, hz₀⟩ := h.nonempty_inter
    obtain ⟨z, hz, hj⟩ := h.exists_joinedIn y₂ hy₂U
    obtain ⟨δ, hδ⟩ := hj.symm
    refine hwhole y hy z hz y₂ hy₂
      (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h0))
      W h hQ ⟨δ, fun l hl => h.paths z hz.1 z hz.1 _ fun t => ?_⟩
    simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply]
    split_ifs
    exacts [hδ _, hK₂W (hl _), hδ _]
  obtain ⟨W₂, h₂, hQ₂⟩ := hfill y₂ hy₂ hne₂ fun z hz z' hz' θ hθ => by
    obtain ⟨η, hη, hh⟩ := h.exists_path_homotopic_into_inter ⟨hK₂W hz.1, hz.2⟩
      ⟨hK₂W hz'.1, hz'.2⟩ θ fun t => hK₂W (hθ t)
    exact ⟨η, fun t => (hη t).2, hh⟩
  let U₂ := W₂ \ (S ∪ closure (piece y₂))
  have hPK₂ : ∀ u ∈ piece y, u ∉ closure (piece y₂) := fun u hu hu₂ => hy₂U.2 (.inr (subset_closure
    (JoinedIn.trans hu ((closure_piece_sdiff hSc hT y₂).le
      ⟨hu₂, (pathComponentIn_subset hu).2⟩).symm)))
  by_cases hmeet : ∃ u ∈ piece y, u ∈ U₂
  · obtain ⟨u, hu, hu₂⟩ := hmeet
    have hPU₂ : piece y ⊆ U₂ := (isPathConnected_pathComponentIn hy).isConnected.isPreconnected
      |>.subset_left_of_subset_union h₂.isOpen_open h₂.isCompact.isClosed.isOpen_compl
        (disjoint_left.2 fun x hx hx' => hx' hx.1)
        (fun x hx => (em (x ∈ W₂)).imp (fun hx' => ⟨hx', fun h0 =>
          h0.elim (pathComponentIn_subset hx).2 (hPK₂ x hx)⟩) id) ⟨u, hu, hu₂⟩
    refine (h.not_overlap D h₂ ((closure_piece_sdiff hSc hT y).le.trans hPU₂)
      ((closure_piece_sdiff hSc hT y₂).le.trans hin) (fun s hs => closure_mono
        (sdiff_subset_sdiff_right (union_subset (hpieceT y) (hpieceT y₂))) (hdense s hs))
      hback).elim
  -- else the other open part is smaller
  have hoff : U₂ ⊆ U ∪ Wᶜ := fun x hx => (em (x ∈ W)).imp (fun hx' => ⟨hx', fun h0 => h0.elim
    (fun hs => hx.2 (.inl hs)) fun hk => hmeet ⟨x, (closure_piece_sdiff hSc hT y).le
      ⟨hk, fun hs => hx.2 (.inl hs)⟩, hx⟩⟩) id
  have hU₂ : U₂ ⊆ U := by
    obtain ⟨x, hxU, hx⟩ := mem_closure_iff.1
      (h₂.closure_open.ge (h₂.subset (subset_closure (mem_pathComponentIn_self hy₂))))
      U h.isOpen_open hy₂U
    exact h₂.isConnected_open.isPreconnected.subset_left_of_subset_union h.isOpen_open
      hWc.isOpen_compl (disjoint_left.2 fun x hx hx' => hx' hx.1) hoff ⟨x, hx, hxU⟩
  refine ih _ (hn ▸ ncard_lt_ncard ?_ (hfin.subset ?_)) y₂ hy₂ W₂ h₂ hQ₂ rfl
  · refine ⟨image_mono (inter_subset_inter_right _ hU₂), fun hsub => ?_⟩
    obtain ⟨u, ⟨huT, huU⟩, he⟩ := hsub ⟨y₂, ⟨hy₂T, hy₂U⟩, rfl⟩
    have : u ∈ piece y₂ :=
      he ▸ mem_pathComponentIn_self ⟨huT, fun hs => huU.2 (.inl hs)⟩
    exact huU.2 (.inr (subset_closure this))
  · exact image_mono fun u hu => ⟨hu.1, fun hs => hu.2.2 (.inl hs)⟩

end NormalSurfaces.TorusPosition

end
