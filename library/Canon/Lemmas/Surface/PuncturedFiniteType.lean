/-
A compact surface minus finitely many points has finitely many ends.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Finite type of a compact surface minus finitely many points

Let `K` be a compact Hausdorff surface, charted over the closed half-plane, and `P` a finite
subset of `K`.  Outside a suitable compact set the complement of `P` consists of punctured
neighbourhoods of the points of `P`, one for each point, and each of them is connected.  So every
compact subset of `K ∖ P` lies in a compact subset whose complement is the union of as many
preconnected sets as `P` has points.  A surface with infinitely many punctures has no such
bound: circles around `N + 1` of the punctures cut off `N + 1` pieces.

## Main results

* `Surface.isPathConnected_convex_diff_singleton`: a convex set minus a point is path connected,
  if it contains two points not on a line with the removed point.
* `Surface.isPreconnected_ball_diff_center`: in the closed half-plane, a ball without its centre
  is preconnected.
* `Surface.exists_isOpen_diff_singleton_isPreconnected`: every point of a surface has small open
  neighbourhoods that stay preconnected when the point is removed.
* `Surface.exists_isCompact_compl_eq_iUnion_isPreconnected`: the bound for `K ∖ P`.
* `Surface.not_forall_isCompact_compl_eq_iUnion_isPreconnected`: no bound for a space with
  infinitely many disjoint open sets with compact frontiers, none inside a compact set.
* `Surface.not_forall_isCompact_compl_eq_iUnion_isPreconnected_halfPlane`: no bound for the
  closed half-plane minus a set with infinitely many uniformly isolated points.
-/

open Set Metric Topology

namespace Surface

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- A convex set with a point `c` removed is path connected, if it contains two points `u`, `w`
that do not lie on a line with `c`: a point is joined to `u` by a segment, unless `c` lies
between them, and then it is joined to `w`, which is joined to `u`. -/
theorem isPathConnected_convex_diff_singleton {s : Set E} (hs : Convex ℝ s) {c u w : E}
    (hu : u ∈ s) (hw : w ∈ s) (hli : LinearIndependent ℝ ![u - c, w - c]) :
    IsPathConnected (s \ {c}) := by
  rw [LinearIndependent.pair_iff] at hli
  have key : ∀ {a b : E}, a ∈ s → b ∈ s → c ∉ segment ℝ a b → JoinedIn (s \ {c}) a b := by
    intro a b ha hb hc
    exact JoinedIn.of_segment_subset fun x hx =>
      ⟨hs.segment_subset ha hb hx, fun h => hc (h ▸ hx)⟩
  have huc : u ≠ c := by
    rintro rfl
    have := hli 1 0 (by simp)
    simp at this
  have hwc : w ≠ c := by
    rintro rfl
    have := hli 0 1 (by simp)
    simp at this
  have huw : c ∉ segment ℝ u w := by
    rintro ⟨a, b, ha, hb, hab, h⟩
    have h0 : a • (u - c) + b • (w - c) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, h, ← add_smul, hab, one_smul, sub_self]
    obtain ⟨rfl, rfl⟩ := hli a b h0
    simp at hab
  have hline : ∀ {v y : E}, v ≠ c → c ∈ segment ℝ v y → ∃ t : ℝ, y - c = t • (v - c) := by
    rintro v y hv ⟨a, b, ha, hb, hab, h⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      have ha1 : a = 1 := by simpa using hab
      rw [ha1] at h
      exact hv (by simpa using h)
    refine ⟨-(a / b), ?_⟩
    have hbc : b • (y - c) = -(a • (v - c)) := by
      have ha1 : a = 1 - b := by linarith
      subst ha1
      rw [← h]
      module
    rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← hbc, smul_smul, inv_mul_cancel₀ hb0,
      one_smul]
  refine ⟨u, ⟨hu, huc⟩, ?_⟩
  rintro y ⟨hy, hyc⟩
  by_cases h1 : c ∈ segment ℝ u y
  · have h2 : c ∉ segment ℝ w y := by
      intro h2
      obtain ⟨t, ht⟩ := hline huc h1
      obtain ⟨t', ht'⟩ := hline hwc h2
      have h0 : t • (u - c) + (-t') • (w - c) = 0 := by
        rw [← ht, neg_smul, ← ht', add_neg_cancel]
      obtain ⟨rfl, -⟩ := hli _ _ h0
      rw [zero_smul, sub_eq_zero] at ht
      exact hyc ht
    exact (key hu hw huw).trans (key hw hy h2)
  · exact key hu hy h1

end Convex

/-- In the closed half-plane, a ball without its centre is preconnected. -/
theorem isPreconnected_ball_diff_center (y : EuclideanHalfSpace 2) (r : ℝ) :
    IsPreconnected ((Subtype.val ⁻¹' ball y.1 r : Set (EuclideanHalfSpace 2)) \ {y}) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, preimage_empty, empty_sdiff]
    exact isPreconnected_empty
  have hind : IsInducing (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
    IsInducing.subtypeVal
  rw [← hind.isPreconnected_image]
  have himg : Subtype.val '' ((Subtype.val ⁻¹' ball y.1 r : Set (EuclideanHalfSpace 2)) \ {y}) =
      ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩ ball y.1 r) \ {y.1} := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hzy⟩, rfl⟩
      exact ⟨⟨z.2, hz⟩, fun h => hzy (Subtype.ext h)⟩
    · rintro ⟨⟨hx0, hx⟩, hxy⟩
      exact ⟨⟨x, hx0⟩, ⟨hx, fun h => hxy (congrArg Subtype.val h)⟩, rfl⟩
  rw [himg]
  have hconv : Convex ℝ ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩ ball y.1 r) := by
    refine Convex.inter ?_ (convex_ball _ _)
    exact convex_halfSpace_ge (f := fun x : EuclideanSpace ℝ (Fin 2) => x 0)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have hy0 : 0 ≤ y.1 0 := y.2
  refine (isPathConnected_convex_diff_singleton hconv
    (u := y.1 + EuclideanSpace.single 0 (r / 2)) (w := y.1 + EuclideanSpace.single 1 (r / 2))
    ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_).isConnected.isPreconnected
  · simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.single_apply, if_true]
    linarith
  · rw [mem_ball, dist_self_add_left, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  · simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.single_apply]
    simpa using hy0
  · rw [mem_ball, dist_self_add_left, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    simp only [add_sub_cancel_left] at hab
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v : Fin 2 → ℝ)) hab) 0
    have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v : Fin 2 → ℝ)) hab) 1
    simp at h0 h1
    exact ⟨h0.resolve_right hr.ne', h1.resolve_right hr.ne'⟩

section Chart

variable {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]

/-- Every point `p` of a surface has, inside any given neighbourhood, an open neighbourhood `D`
such that `D \ {p}` is preconnected: the preimage of a small ball under a chart. -/
theorem exists_isOpen_diff_singleton_isPreconnected (p : K) {W : Set K} (hW : W ∈ 𝓝 p) :
    ∃ D : Set K, IsOpen D ∧ p ∈ D ∧ D ⊆ W ∧ IsPreconnected (D \ {p}) := by
  set Φ := chartAt (EuclideanHalfSpace 2) p
  have hp : p ∈ Φ.source := mem_chart_source _ p
  have hΦp : Φ p ∈ Φ.target := Φ.map_source hp
  have hN : Φ.target ∩ Φ.symm ⁻¹' interior W ∈ 𝓝 (Φ p) := by
    refine Filter.inter_mem (Φ.open_target.mem_nhds hΦp) ?_
    apply (Φ.continuousAt_symm hΦp).preimage_mem_nhds
    rw [Φ.left_inv hp]
    exact interior_mem_nhds.2 hW
  obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ _ _).1 hN
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  set B : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' ball (Φ p).1 r with hB
  have hBsub : B ⊆ Φ.target ∩ Φ.symm ⁻¹' interior W := fun z hz => hts (hrt hz)
  have hBo : IsOpen B := isOpen_ball.preimage continuous_subtype_val
  have hpB : Φ p ∈ B := mem_ball_self hr
  refine ⟨Φ.symm '' B, Φ.isOpen_image_symm_of_subset_target hBo fun z hz => (hBsub hz).1,
    ⟨Φ p, hpB, Φ.left_inv hp⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact interior_subset (hBsub hz).2
  · have hD : Φ.symm '' B \ {p} = Φ.symm '' (B \ {Φ p}) := by
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hx⟩
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        rintro rfl
        exact hx (Φ.left_inv hp)
      · rintro ⟨z, ⟨hz, hzp⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, fun h => hzp ?_⟩
        have h' : Φ.symm z = p := h
        rw [← h', Φ.right_inv (hBsub hz).1]
        exact mem_singleton z
    rw [hD]
    exact (isPreconnected_ball_diff_center (Φ p) r).image _
      (Φ.continuousOn_symm.mono fun z hz => (hBsub hz.1).1)

/-- **Finite type.**  Let `K` be a compact Hausdorff surface, `P` a finite subset of `K` and
`j` an open embedding of a space `S` onto the complement of `P`.  Then every compact subset `C`
of `S` lies in a compact subset `C'` of `S` whose complement is the union of as many
preconnected sets as `P` has points: the punctured neighbourhoods of the points of `P`. -/
theorem exists_isCompact_compl_eq_iUnion_isPreconnected [CompactSpace K] [T2Space K]
    {S : Type*} [TopologicalSpace S] {P : Set K} (hP : P.Finite) {j : S → K}
    (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) {C : Set S} (hC : IsCompact C) :
    ∃ C' : Set S, IsCompact C' ∧ C ⊆ C' ∧
      ∃ F : Fin (Nat.card P) → Set S, (∀ i, IsPreconnected (F i)) ∧ C'ᶜ = ⋃ i, F i := by
  have hjC : IsClosed (j '' C) := (hC.image hj.continuous).isClosed
  have hjP : ∀ x : S, j x ∉ P := fun x hx => by
    have h : j x ∈ Pᶜ := hr ▸ mem_range_self x
    exact h hx
  have hnb : ∀ p : P, ∃ D : Set K, IsOpen D ∧ (p : K) ∈ D ∧
      D ⊆ (j '' C)ᶜ ∩ (P \ {(p : K)})ᶜ ∧ IsPreconnected (D \ {(p : K)}) := by
    intro p
    refine exists_isOpen_diff_singleton_isPreconnected (p : K) ?_
    refine (hjC.isOpen_compl.inter (hP.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds
      ⟨?_, fun h => h.2 rfl⟩
    rintro ⟨x, -, hx⟩
    exact hjP x (hx ▸ p.2)
  choose D hDo hpD hDsub hDpre using hnb
  have hFpre : ∀ p : P, IsPreconnected (j ⁻¹' (D p \ {(p : K)})) := by
    intro p
    rw [← hj.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    · exact hDpre p
    · rw [hr]
      rintro x ⟨hx, hxp⟩ hxP
      exact (hDsub p hx).2 ⟨hxP, hxp⟩
  have hcompl : (j ⁻¹' (⋃ p, D p)ᶜ)ᶜ = ⋃ p : P, j ⁻¹' (D p \ {(p : K)}) := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, not_not, mem_sdiff, mem_singleton_iff]
    exact exists_congr fun p => ⟨fun h => ⟨h, fun h' => hjP x (h' ▸ p.2)⟩, fun h => h.1⟩
  have : Finite P := hP.to_subtype
  refine ⟨j ⁻¹' (⋃ p, D p)ᶜ, ?_, ?_, fun i => j ⁻¹' (D ((Finite.equivFin P).symm i) \
    {(((Finite.equivFin P).symm i : P) : K)}), fun i => hFpre _, ?_⟩
  · refine (hj.isInducing.isCompact_preimage_iff ?_).2 (isOpen_iUnion hDo).isClosed_compl.isCompact
    rw [hr]
    intro x hx hxP
    exact hx (mem_iUnion.2 ⟨⟨x, hxP⟩, hpD ⟨x, hxP⟩⟩)
  · intro x hx
    simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
    exact fun p hp => (hDsub p hp).1 ⟨x, hx, rfl⟩
  · rw [hcompl]
    exact ((Finite.equivFin P).symm.surjective.iUnion_comp
      fun p : P => j ⁻¹' (D p \ {(p : K)})).symm

end Chart

/-- **Infinitely many ends.**  Let `B k` be pairwise disjoint open subsets of a space `S` with
compact frontiers, none of which lies in a compact set.  Then, for any `N`, some compact subset
of `S` lies in no compact subset whose complement is the union of `N` preconnected sets: the
frontiers of `N + 1` of the sets `B k` cut off `N + 1` pieces. -/
theorem not_forall_isCompact_compl_eq_iUnion_isPreconnected {S : Type*} [TopologicalSpace S]
    {B : ℕ → Set S} (hB : ∀ k, IsOpen (B k)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hfr : ∀ k, IsCompact (frontier (B k)))
    (hnc : ∀ k, ∀ C : Set S, IsCompact C → ¬ B k ⊆ C) (N : ℕ) :
    ¬ ∀ C : Set S, IsCompact C → ∃ C' : Set S, IsCompact C' ∧ C ⊆ C' ∧
      ∃ F : Fin N → Set S, (∀ i, IsPreconnected (F i)) ∧ C'ᶜ = ⋃ i, F i := by
  intro h
  obtain ⟨C', hC', hCC', F, hF, hFu⟩ := h (⋃ k : Fin (N + 1), frontier (B k))
    (isCompact_iUnion fun k => hfr k)
  have hx : ∀ k : Fin (N + 1), ∃ x, x ∈ B k ∧ x ∉ C' := fun k => not_subset.1 (hnc k C' hC')
  choose x hxB hxC using hx
  have hi : ∀ k : Fin (N + 1), ∃ i, x k ∈ F i := by
    intro k
    have hk : x k ∈ C'ᶜ := hxC k
    rw [hFu] at hk
    exact mem_iUnion.1 hk
  choose i hi using hi
  obtain ⟨k, k', hkk', hik⟩ : ∃ k k', k ≠ k' ∧ i k = i k' := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective i := fun a b hab => by_contra fun hne => hcon a b hne hab
    have := Fintype.card_le_of_injective i hinj
    simp at this
  have hsub : F (i k) ⊆ B k := by
    refine IsPreconnected.subset_left_of_subset_union (hB k) isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_ ⟨x k, hi k, hxB k⟩ (hF (i k))
    intro z hz
    have hzC : z ∈ C'ᶜ := by
      rw [hFu]
      exact mem_iUnion.2 ⟨_, hz⟩
    by_cases hzc : z ∈ closure (B k)
    · refine Or.inl (by_contra fun hzB => hzC (hCC' (mem_iUnion.2 ⟨k, hzc, ?_⟩)))
      rwa [(hB k).interior_eq]
    · exact Or.inr hzc
  have hk' : x k' ∈ B k := hsub (hik ▸ hi k')
  exact (hdisj fun h => hkk' (Fin.ext h)).le_bot ⟨hk', hxB k'⟩

/-- **An infinitely punctured half-plane has infinitely many ends.**  Let `Z` be a subset of the
closed half-plane containing the distinct points `z k`, each of which is the only point of `Z`
at distance less than `1` from itself, and let `U` be the complement of `Z`.  Then for any `N`
some compact subset of `U` lies in no compact subset whose complement is the union of `N`
preconnected sets. -/
theorem not_forall_isCompact_compl_eq_iUnion_isPreconnected_halfPlane
    {Z : Set (EuclideanHalfSpace 2)} {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)}
    (hU : (U : Set (EuclideanHalfSpace 2)) = Zᶜ) {z : ℕ → EuclideanHalfSpace 2}
    (hz : Function.Injective z) (hzZ : ∀ k, z k ∈ Z)
    (hiso : ∀ k, ∀ x ∈ Z, dist x.1 (z k).1 < 1 → x = z k) (N : ℕ) :
    ¬ ∀ C : Set U, IsCompact C → ∃ C' : Set U, IsCompact C' ∧ C ⊆ C' ∧
      ∃ F : Fin N → Set U, (∀ i, IsPreconnected (F i)) ∧ C'ᶜ = ⋃ i, F i := by
  set ι : U → EuclideanSpace ℝ (Fin 2) := fun s => s.1.1 with hι
  have hιc : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  have hιi : IsInducing ι :=
    (IsInducing.subtypeVal (t := {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0})).comp
      IsInducing.subtypeVal
  have hmemU : ∀ s : U, s.1 ∉ Z := fun s hs => by
    have h : s.1 ∈ (U : Set (EuclideanHalfSpace 2)) := s.2
    rw [hU] at h
    exact h hs
  have hrange : ∀ (x : EuclideanSpace ℝ (Fin 2)) (h0 : 0 ≤ x 0),
      (⟨x, h0⟩ : EuclideanHalfSpace 2) ∉ Z → x ∈ range ι := by
    intro x h0 hx
    have h : (⟨x, h0⟩ : EuclideanHalfSpace 2) ∈ (U : Set (EuclideanHalfSpace 2)) := by
      rw [hU]
      exact hx
    exact ⟨⟨⟨x, h0⟩, h⟩, rfl⟩
  refine not_forall_isCompact_compl_eq_iUnion_isPreconnected
    (B := fun k => ι ⁻¹' ball (z k).1 (1 / 4)) (fun k => isOpen_ball.preimage hιc) ?_ ?_ ?_ N
  · intro k l hkl
    rw [Function.onFun, Set.disjoint_left]
    intro s hsk hsl
    have hsk' : dist (ι s) (z k).1 < 1 / 4 := hsk
    have hsl' : dist (ι s) (z l).1 < 1 / 4 := hsl
    have h1 : dist (z l).1 (z k).1 < 1 := by
      have := dist_triangle_left (z l).1 (z k).1 (ι s)
      linarith
    exact hkl (hz (hiso k (z l) (hzZ l) h1)).symm
  · intro k
    have hsub : frontier (ι ⁻¹' ball (z k).1 (1 / 4)) ⊆
        ι ⁻¹' (sphere (z k).1 (1 / 4) ∩ {x | 0 ≤ x 0}) := by
      intro s hs
      have hs' : s ∈ frontier {s : U | dist (ι s) (z k).1 < 1 / 4} := hs
      exact ⟨frontier_lt_subset_eq (hιc.dist continuous_const) continuous_const hs', s.1.2⟩
    refine IsCompact.of_isClosed_subset ?_ isClosed_frontier hsub
    refine (hιi.isCompact_preimage_iff ?_).2 ((isCompact_sphere _ _).inter_right
      (isClosed_le continuous_const (by fun_prop)))
    rintro x ⟨hx, hx0⟩
    refine hrange x hx0 fun hxZ => ?_
    have hx' : dist x (z k).1 = 1 / 4 := hx
    have h := hiso k _ hxZ (by rw [hx']; norm_num)
    have h' : x = (z k).1 := congrArg Subtype.val h
    rw [h', dist_self] at hx'
    norm_num at hx'
  · intro k C hC hBC
    have hcl : IsClosed (ι '' C) := (hC.image hιc).isClosed
    set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => (z k).1 + t • EuclideanSpace.single 0 1
      with hγdef
    have hγ : Continuous γ := by fun_prop
    have hγd : ∀ t, 0 ≤ t → dist (γ t) (z k).1 = t := by
      intro t ht
      simp [γ, dist_eq_norm, norm_smul, abs_of_nonneg ht]
    have hγsub : γ '' Ioo 0 (1 / 4) ⊆ ι '' C := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h0 : 0 ≤ (γ t) 0 := by
        have := (z k).2
        simp only [γ, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
          mul_one]
        linarith
      have hd := hγd t ht0.le
      have hZ : (⟨γ t, h0⟩ : EuclideanHalfSpace 2) ∉ Z := by
        intro hmem
        have h := hiso k _ hmem (by rw [hd]; linarith)
        have h' : γ t = (z k).1 := congrArg Subtype.val h
        rw [h', dist_self] at hd
        exact ht0.ne hd
      obtain ⟨s, hs⟩ := hrange _ h0 hZ
      refine ⟨s, hBC ?_, hs⟩
      show dist (ι s) (z k).1 < 1 / 4
      rw [hs, hd]
      exact ht1
    have hmem : (z k).1 ∈ ι '' C := by
      have h1 : γ 0 ∈ γ '' closure (Ioo 0 (1 / 4)) := by
        refine ⟨0, ?_, rfl⟩
        rw [closure_Ioo (by norm_num)]
        exact ⟨le_rfl, by norm_num⟩
      have h3 : γ 0 ∈ ι '' C :=
        hcl.closure_subset_iff.2 hγsub (image_closure_subset_closure_image hγ h1)
      simpa [γ] using h3
    obtain ⟨s, -, hs⟩ := hmem
    exact hmemU s ((Subtype.ext hs : s.1 = z k) ▸ hzZ k)

end Surface
