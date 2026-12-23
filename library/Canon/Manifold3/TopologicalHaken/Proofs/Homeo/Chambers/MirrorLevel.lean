/-
A level surface of an action on a tree with labels on the boundary in given convex sets.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InitialLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular

/-!
# Mirror labels of a level surface

Let the fundamental group of a compact 3-manifold act on a tree without inversions and let convex
sets of vertices be given over the boundary.  Small balls are labelled by vertices that lie in
the sets over the boundary points of the balls.  The potentials of a partition of unity then have
a regular level whose complement is labelled by their sinks and which is labelled by their band
edges.  A sink and the ends of a band edge lie between labels that count at the point, so on the
boundary they lie in the sets.

## Main definitions

* `LowDimensionalTopology.Chambers.MirrorLabels`: the labels of a mirror surface, on any set.

## Main results

* `LowDimensionalTopology.Chambers.exists_mirrorLevel`: a smooth two-sided surface with such labels.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open Canon (Labelling manifoldBoundary IsSmoothTwoSidedSurface IsPi1Injective BandData)
open Canon.TreePotential
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-! ### Trees -/

section Tree

variable {V : Type*} {T : SimpleGraph V} {ι : Type*} [Fintype ι] {w : ι → ℝ} {z : ι → V}

/-- The ends of an edge with potential strictly between zero and one lie between two vertices
that count, one on either side. -/
theorem exists_between_ends (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) {u v : V}
    (h : T.Adj u v) (hg : potential T w z u v ∈ Ioo 0 1) :
    ∃ i j, w i ≠ 0 ∧ w j ≠ 0 ∧ Splitting.Between T (z i) (z j) u ∧
      Splitting.Between T (z i) (z j) v := by
  obtain ⟨i, hi, hiu⟩ : ∃ i, w i ≠ 0 ∧ OnSide T u v (z i) := by
    by_contra hall
    push Not at hall
    linarith [hg.2, one_le_potential_of_onSide (T := T) (z := z) (u := u) (v := v) h0 h1
      fun i hi => (onSide_or hT h (z i)).resolve_left (hall i hi)]
  obtain ⟨j, hj, hjv⟩ : ∃ j, w j ≠ 0 ∧ OnSide T v u (z j) := by
    by_contra hall
    push Not at hall
    linarith [hg.1, potential_nonpos_of_onSide (T := T) (z := z) (u := u) (v := v) h0
      fun i hi => (onSide_or hT h (z i)).resolve_right (hall i hi)]
  refine ⟨i, j, hi, hj, (dist_eq_add hT h hiu hjv).symm, ?_⟩
  exact Splitting.Between.symm (dist_eq_add hT h.symm hjv hiu).symm

/-- A vertex favoured by all edges lies between two vertices that count. -/
theorem exists_between_sink (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {thr : V → V → ℝ} (hthr : ∀ u v, T.Adj u v → 0 < thr u v ∧ thr v u = 1 - thr u v) {c : V}
    (hc : IsSink T w z thr c) :
    ∃ i j, w i ≠ 0 ∧ w j ≠ 0 ∧ Splitting.Between T (z i) (z j) c := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at h1
  rcases eq_or_ne (z i) c with he | hne
  · exact ⟨i, i, hi, hi, by simp [Splitting.Between, he]⟩
  obtain ⟨x, hx, hxd⟩ := Splitting.exists_between hT c (z i) (i := 1)
    (hT.connected.pos_dist_of_ne hne.symm)
  have hcx : T.Adj c x := SimpleGraph.dist_eq_one_iff_adj.1 hxd
  have hside : OnSide T x c (z i) := by
    unfold Splitting.Between at hx
    unfold OnSide
    rw [SimpleGraph.dist_comm (u := z i), SimpleGraph.dist_comm (u := z i) (v := x)]
    omega
  obtain ⟨j, hj, hjc⟩ : ∃ j, w j ≠ 0 ∧ OnSide T c x (z j) := by
    by_contra hall
    push Not at hall
    linarith [hc x hcx, (hthr x c hcx.symm).1, potential_nonpos_of_onSide (T := T) (z := z)
      (u := x) (v := c) h0 fun j hj => (onSide_or hT hcx (z j)).resolve_left (hall j hj)]
  exact ⟨j, i, hj, hi, (dist_eq_add hT hcx hjc hside).symm⟩

/-- An end of an edge with potential strictly between zero and one and above its threshold is
favoured by all edges. -/
theorem isSink_of_lt_potential (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {thr : V → V → ℝ} (hthr : ∀ u v, T.Adj u v → 0 < thr u v ∧ thr v u = 1 - thr u v) {u v : V}
    (h : T.Adj u v) (hg : potential T w z u v < 1) (hlt : thr u v < potential T w z u v) :
    IsSink T w z thr v := fun x hx => by
  rcases eq_or_ne x u with rfl | hne
  · exact hlt
  have hne' : s(v, x) ≠ s(u, v) := fun he => by
    rcases Sym2.eq_iff.1 he with ⟨e, -⟩ | ⟨-, e⟩
    exacts [h.ne e.symm, hne e]
  have hne₁ : s(v, x) ≠ s(v, u) := fun he => hne' (he.trans Sym2.eq_swap)
  have ha : Away T u v v x := ⟨onSide_self h.symm,
    onSide_of_adj hT h.symm hx hne₁ (onSide_self h.symm),
    onSide_of_adj hT hx h.symm hne₁.symm (onSide_self hx)⟩
  have h2 := potential_away_lt (z := z) hT h0 h1 h hx ha
  rw [potential_symm hT h1 hx]
  linarith [(hthr v x hx).1, (hthr v x hx).2]

end Tree

/-! ### Labels -/

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V : Type*}
  [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V} {B : BoundarySets x₀ V}

/-- Labels of a set and of its complement as those of a mirror surface. -/
structure MirrorLabels (T : SimpleGraph V) (B : BoundarySets x₀ V) (S : Set M) where
  /-- The labels of the complement. -/
  label : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ
  /-- The labels of the set. -/
  edge : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) S
  /-- The labels of the set are edges. -/
  edge_adj : ∀ x hx p, T.Adj (edge.toFun x hx p).1 (edge.toFun x hx p).2
  /-- Next to a point of the set the labels are ends of its edge. -/
  near : ∀ y (hy : y ∈ S) p, ∃ O : Set M, IsOpen O ∧ y ∈ O ∧
    ∀ x (hx : x ∈ Sᶜ) (η : Path y x), (∀ t, η t ∈ O) →
      label.toFun x hx (p.trans (qmk η)) = (edge.toFun y hy p).1 ∨
        label.toFun x hx (p.trans (qmk η)) = (edge.toFun y hy p).2
  /-- On the boundary the labels of the complement lie in the sets. -/
  label_mem : ∀ x (hx : x ∈ Sᶜ) (hb : x ∈ manifoldBoundary 3 M) p,
    label.toFun x hx p ∈ B.toFun x hb p
  /-- On the boundary the edges lie in the sets. -/
  edge_mem : ∀ x (hx : x ∈ S) (hb : x ∈ manifoldBoundary 3 M) p,
    (edge.toFun x hx p).1 ∈ B.toFun x hb p ∧ (edge.toFun x hx p).2 ∈ B.toFun x hb p

/-- A set in which paths with common ends are homotopic, meeting the boundary in a path connected
set, has a labelling that lies in given nonempty sets over its boundary points. -/
theorem exists_labelling_mem (hne : ∀ x hx p, (B.toFun x hx p).Nonempty) (root : V) {W : Set M}
    (hW : IsPathConnected W)
    (hhom : ∀ (a b : M) (η η' : Path a b),
      (∀ t, η t ∈ W) → (∀ t, η' t ∈ W) → η.Homotopic η')
    (hbd : ∀ a ∈ W ∩ manifoldBoundary 3 M, ∀ b ∈ W ∩ manifoldBoundary 3 M,
      JoinedIn (W ∩ manifoldBoundary 3 M) a b) :
    ∃ L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) W,
      ∀ y (hy : y ∈ W) (hb : y ∈ manifoldBoundary 3 M) p,
        L.toFun y hy p ∈ B.toFun y hb p := by
  by_cases hc : ∃ c, (c ∈ W ∧ c ∈ manifoldBoundary 3 M) ∧
      Nonempty (Path.Homotopic.Quotient x₀ c)
  swap
  · let L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (∅ : Set M) :=
      { toFun := fun _ hx _ => absurd hx id
        map_loop := fun _ hx _ _ => absurd hx id
        map_path := fun _ _ hx _ _ _ _ => absurd hx id }
    obtain ⟨L, -⟩ := Canon.exists_labelling_of_simple L₀ root hW hhom
      fun a ha => absurd ha.2 id
    exact ⟨L, fun y hy hb p => absurd ⟨y, ⟨hy, hb⟩, ⟨p⟩⟩ hc⟩
  obtain ⟨c, hcW, ⟨p₀⟩⟩ := hc
  obtain ⟨v, hv⟩ := hne c hcW.2 p₀
  -- the point alone
  let L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) ({c} : Set M) :=
    { toFun := fun x hx p =>
        (FundamentalGroup.fromPath
          ((p.cast rfl (mem_singleton_iff.1 hx).symm).trans p₀.symm))⁻¹ • v
      map_loop := fun x hx g p => by
        obtain rfl := mem_singleton_iff.1 hx
        show _ = g⁻¹ • _
        rw [← mul_smul, ← mul_inv_rev, Path.Homotopic.Quotient.cast_rfl_rfl,
          Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.trans_assoc]
        rfl
      map_path := fun x y hx hy p η hη => by
        obtain rfl := mem_singleton_iff.1 hx
        obtain rfl := mem_singleton_iff.1 hy
        rw [show η = Path.refl y from
            Path.ext (funext fun t => mem_singleton_iff.1 (hη t)),
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] }
  have hcmem : ∀ p, L₀.toFun c rfl p ∈ B.toFun c hcW.2 p := fun p => by
    obtain ⟨g, rfl⟩ := Canon.exists_loop_trans_eq p₀ p
    rw [B.map_loop c hcW.2, L₀.map_loop c (mem_singleton c)]
    refine mem_image_of_mem (fun w : V => g⁻¹ • w) ?_
    show (FundamentalGroup.fromPath _)⁻¹ • v ∈ _
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.trans_symm]
    have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl x₀) = 1 := rfl
    rwa [h1, inv_one, one_smul]
  obtain ⟨L, hL⟩ := Canon.exists_labelling_of_simple L₀ root hW hhom fun a ha b hb => by
    obtain rfl : b = a := (mem_singleton_iff.1 hb.2).trans (mem_singleton_iff.1 ha.2).symm
    exact JoinedIn.refl ha
  refine ⟨L, fun y hy hb p => ?_⟩
  obtain ⟨η, hη⟩ := hbd c hcW y ⟨hy, hb⟩
  have e : p = (p.trans (qmk η.symm)).trans (qmk η) := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  rw [e, L.map_path c y hcW.1 hy _ η fun t => (hη t).1,
    B.map_path c y hcW.2 hb _ η fun t => (hη t).2, hL c hcW.1 rfl]
  exact hcmem _

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A π₁-injective surface without spheres with such labels is a mirror surface. -/
def MirrorLabels.toMirrorSurface {S : Set M} (L : MirrorLabels T B S)
    (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hns : ∀ x ∈ S,
      IsEmpty (connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    MirrorSurface T B :=
  { L with surface := S, isSurface := hS, isPi1Injective := hinj, noSphere := hns }

/-- An action on a tree and convex sets over the boundary give a smooth two-sided surface with
mirror labels. -/
theorem exists_mirrorLevel [CompactSpace M] [T2Space M] (hT : T.IsTree)
    (hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : Canon.TreeSplitting.NoInversion (FundamentalGroup M x₀) T) (hB : B.IsConvex T) :
    ∃ S : Set M, IsSmoothTwoSidedSurface S ∧ Nonempty (MirrorLabels T B S) := by
  classical
  obtain ⟨root⟩ := hT.1.nonempty
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have hbd : manifoldBoundary 3 M = (𝓡∂ 3).boundary M :=
    Canon.manifoldBoundary_eq_boundary (n := 3) (M := M)
  choose W hWo hxW hWpc hWhom hWbd using fun x : M => Canon.exists_goodBall x
  choose L hL using fun x : M =>
    exists_labelling_mem hB.nonempty root (hWpc x) (hWhom x) (by rw [hbd]; exact hWbd x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    fun x _ => mem_iUnion.2 ⟨x, hxW x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) isClosed_univ
    (fun i : t => W i) (fun i => hWo i) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨pos, hpos, hposiff⟩ := Canon.exists_orientation hinv
  let D : BandData T x₀ t :=
    { dom := fun i => W i
      isOpen_dom := fun i => hWo i
      label := fun i => L i
      weight := fun i => f i
      continuous_weight := fun i => (f i).contMDiff.continuous
      weight_nonneg := fun i x => f.nonneg i x
      sum_weight := fun x => by
        rw [← finsum_eq_sum_of_fintype]
        exact f.sum_eq_one (mem_univ x)
      tsupport_subset := hf
      root := root
      isTree := hT
      preservesAdj := hadj
      pos := pos
      pos_smul := hpos
      pos_iff := hposiff }
  have hsmooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ D.height D.band := fun x hx => by
    obtain ⟨p, e, he⟩ := id hx
    refine ContMDiffAt.contMDiffWithinAt
      (ContMDiffAt.congr_of_eventuallyEq ?_ (D.eventuallyEq_height he))
    exact (contMDiff_finsetSum fun i _ => (f i).contMDiff.mul contMDiff_const).contMDiffAt
  have hK : IsCompact (D.band ∩ D.height ⁻¹' Icc (1 / 3) (2 / 3)) :=
    (D.isClosed_band_preimage isClosed_Icc (Icc_subset_Ioo (by norm_num) (by norm_num))).isCompact
  obtain ⟨c, hc, hS⟩ := Canon.exists_isSmoothTwoSidedSurface_level D.isOpen_band hsmooth
    (show (1 / 3 : ℝ) < 2 / 3 by norm_num) hK
  have hc01 : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨Le, hLe⟩ := D.exists_edgeLabelling
  obtain ⟨Lc, hLc⟩ := D.exists_vertexLabelling hc01
  -- the labels that count at a boundary point lie in its set
  have hmem : ∀ x (hb : x ∈ manifoldBoundary 3 M) p i, D.weight i x ≠ 0 →
      D.labels x p i ∈ B.toFun x hb p := fun x hb p i hi => by
    simp only [BandData.labels, dif_pos (D.mem_dom_of_weight_ne hi)]
    exact hL i x _ hb p
  refine ⟨_, hS, ⟨{
    label := Lc
    edge := Le.restrict fun x hx => hx.1
    edge_adj := fun x hx p => (hLe x hx.1 p).1
    near := fun y hy p => ?_
    label_mem := fun x hx hb p => ?_
    edge_mem := fun x hx hb p => ?_ }⟩⟩
  · obtain ⟨O, hO⟩ := D.exists_isSmallNhd y
    have he := hLe y hy.1 p
    refine ⟨O ∩ (fun z => D.pot y p z (Le.toFun y hy.1 p)) ⁻¹' Ioo 0 1,
      hO.isOpen.inter (isOpen_Ioo.preimage (D.continuous_pot y p _)), ⟨hO.mem, he.2.2⟩,
      fun x hx η hη => ?_⟩
    have hxO : x ∈ O ∩ (fun z => D.pot y p z (Le.toFun y hy.1 p)) ⁻¹' Ioo 0 1 := η.target ▸ hη 1
    have he' : D.IsBand x (p.trans (qmk η)) (Le.toFun y hy.1 p) :=
      ⟨he.1, he.2.1, (D.pot_trans hO p η (fun t => (hη t).1) hxO.1 _).symm ▸ hxO.2⟩
    show Lc.toFun x hx _ = (Le.toFun y hy.1 p).1 ∨ Lc.toFun x hx _ = (Le.toFun y hy.1 p).2
    generalize Le.toFun y hy.1 p = e at he' ⊢
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hp, hg⟩ := he'
    have hxb : x ∈ D.band := ⟨p.trans (qmk η), (u, v), hu, hp, hg⟩
    have hh := D.height_eq (x := x) ⟨hu, hp, hg⟩
    rcases lt_or_gt_of_ne (fun h => hx ⟨hxb, hh.trans h⟩ :
        D.pot x (p.trans (qmk η)) x (u, v) ≠ c) with hlt | hgt
    · refine Or.inl (isSink_unique hT (fun i => D.weight_nonneg i x) (D.sum_weight x)
        (D.thr_spec hc01) (hLc x hx _) ?_)
      have hsym := D.pot_symm x (p.trans (qmk η)) x hu
      refine isSink_of_lt_potential hT (fun i => D.weight_nonneg i x) (D.sum_weight x)
        (D.thr_spec hc01) hu.symm (show D.pot x _ x (v, u) < 1 by linarith [hg.1]) ?_
      show D.thr c v u < D.pot x _ x (v, u)
      rw [BandData.thr, if_neg ((D.pos_iff u v hu).1 hp), hsym]
      linarith
    · refine Or.inr (isSink_unique hT (fun i => D.weight_nonneg i x) (D.sum_weight x)
        (D.thr_spec hc01) (hLc x hx _) ?_)
      refine isSink_of_lt_potential hT (fun i => D.weight_nonneg i x) (D.sum_weight x)
        (D.thr_spec hc01) hu hg.2 ?_
      show D.thr c u v < D.pot x _ x (u, v)
      rw [BandData.thr, if_pos hp]
      exact hgt
  · obtain ⟨i, j, hi, hj, hij⟩ := exists_between_sink hT (fun i => D.weight_nonneg i x)
      (D.sum_weight x) (D.thr_spec hc01) (hLc x hx p)
    exact hB.between x hb p _ (hmem x hb p i hi) _ (hmem x hb p j hj) _ hij
  · obtain ⟨i, j, hi, hj, hu, hv⟩ := exists_between_ends hT (fun i => D.weight_nonneg i x)
      (D.sum_weight x) (hLe x hx.1 p).1 (hLe x hx.1 p).2.2
    exact ⟨hB.between x hb p _ (hmem x hb p i hi) _ (hmem x hb p j hj) _ hu,
      hB.between x hb p _ (hmem x hb p i hi) _ (hmem x hb p j hj) _ hv⟩

end LowDimensionalTopology.Chambers
