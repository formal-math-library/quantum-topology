/-
Every nodal surface has a smoothing.
-/
import Canon.Lemmas.SkeinCount.Smoothing.Domain
import Canon.Lemmas.SkeinCount.Smoothing.PointCharts
import Canon.Lemmas.SkeinCount.Smoothing.Polar
import Canon.Lemmas.Topology.GluedSpaceOpen

/-!
# Every nodal surface has a smoothing

The normalised domain without the points over the nodes is glued to one neck for each node, in polar
coordinates about the two points over it.

## Main result

* `SkeinsOnBranes.NodalMap.exists_isSmoothing`
-/

open Set Topology Function
open scoped Manifold

noncomputable section

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] (u : NodalMap E X)

/-- The sides of the cores: two for a node with two points over it, and one for an elliptic one. -/
def Side : Type :=
  {i : u.nodes × ℤˣ // i.1.1.IsDiag → i.2 = 1}

variable {u}

/-- The point over the node on this side. -/
def Side.point (i : u.Side) : u.carrier :=
  if i.1.2 = 1 then i.1.1.1.out.1 else i.1.1.1.out.2

/-- The point of a side lies over its node. -/
theorem Side.point_mem (i : u.Side) : i.point ∈ i.1.1.1 := by
  rw [point]
  split_ifs
  exacts [Sym2.out_fst_mem _, Sym2.out_snd_mem _]

/-- Different sides surround different points. -/
theorem Side.point_injective : Injective (Side.point (u := u)) := by
  rintro ⟨⟨⟨n, hn⟩, ε⟩, hε⟩ ⟨⟨⟨m, hm⟩, δ⟩, hδ⟩ h
  obtain rfl : n = m := u.eq_of_mem_nodes hn hm (h ▸ point_mem ⟨(⟨n, hn⟩, ε), hε⟩)
    (point_mem ⟨(⟨m, hm⟩, δ), hδ⟩)
  have hd : n.out.1 = n.out.2 → n.IsDiag := fun h' => by
    rw [← n.out_eq]
    exact h'
  have key : ε = δ := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
    · rfl
    · exact (hδ (hd (by simpa [point] using h))).symm
    · exact hε (hd (by simpa [point] using h.symm))
    · rfl
  exact Subtype.ext (Prod.ext rfl key)

/-- The punctured model about the point over the node, as one side of the core of the neck. -/
def Side.toNeck (i : u.Side) (z : {z : Surface.modelAt i.point // z ≠ 0}) : u.neck i.1.1.1 :=
  ⟨polarSymm i.1.2 ⟨z.1.1, fun h => z.2 (Subtype.ext h)⟩,
    fun ⟨_, hq, h⟩ => re_polarSymm_nonneg
      (z.1.2 (u.mem_boundary_of_mem_nodes i.1.1.2 hq i.point_mem h)),
    fun h => by simp [polarSymm, i.2 h]⟩

/-- The side of a core consists of the points where the second coordinate has its sign. -/
theorem Side.range_toNeck (i : u.Side) :
    range i.toNeck = {x | 0 < ((i.1.2 : ℤ) : ℝ) * x.1.2} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have h : 0 < ‖(z.1 : ℂ)‖ := norm_pos_iff.2 fun h => z.2 (Subtype.ext h)
    rwa [← unit_mul_unit_mul (ε := i.1.2) ‖(z.1 : ℂ)‖] at h
  · intro h
    refine ⟨⟨⟨polar i.1.2 x, fun hb => re_polar_nonneg (x.2.1 ⟨_, i.point_mem, hb⟩)⟩, fun h' => ?_⟩,
      Subtype.ext (polarSymm_polar h)⟩
    exact (not_le.2 h) (polar_eq_zero_iff.1 (congrArg Subtype.val h'))

/-- The side of a core is open. -/
theorem Side.isOpenEmbedding_toNeck (i : u.Side) : IsOpenEmbedding i.toNeck := by
  have hc : Continuous i.toNeck := Continuous.subtype_mk ((continuous_polarSymm _).comp
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)) _
  have hg : Continuous fun x : u.neck i.1.1.1 => polar i.1.2 x :=
    (continuous_polar _).comp continuous_subtype_val
  refine ⟨IsEmbedding.of_comp hc hg ?_, ?_⟩
  · have h : (fun x : u.neck i.1.1.1 => polar i.1.2 x) ∘ i.toNeck = Subtype.val ∘ Subtype.val :=
      funext fun z => polar_polarSymm _
    rw [h]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  · rw [i.range_toNeck]
    exact isOpen_lt continuous_const (by fun_prop)

/-- The punctured models about the points over the nodes, as the sides of the cores of the necks. -/
def toNecks (w : (i : u.Side) × {z : Surface.modelAt i.point // z ≠ 0}) :
    (n : u.nodes) × u.neck n.1 :=
  ⟨w.1.1.1, w.1.toNeck w.2⟩

/-- The sides of the cores are disjoint open subsets of the necks. -/
theorem isOpenEmbedding_toNecks : IsOpenEmbedding (toNecks (u := u)) := by
  have h (i : u.Side) := (IsOpenEmbedding.sigmaMk (σ := fun n : u.nodes => u.neck n.1)
    (i := i.1.1)).comp i.isOpenEmbedding_toNeck
  refine .of_continuous_injective_isOpenMap (continuous_sigma fun i => (h i).continuous) ?_
    (isOpenMap_sigma.2 fun i => (h i).isOpenMap)
  rintro ⟨⟨⟨n, ε⟩, hε⟩, z⟩ ⟨⟨⟨m, δ⟩, hδ⟩, w⟩ h
  obtain rfl : n = m := congrArg Sigma.fst h
  have h1 : Side.toNeck ⟨(n, ε), hε⟩ z = Side.toNeck ⟨(n, δ), hδ⟩ w :=
    sigma_mk_injective (β := fun n : u.nodes => u.neck n.1) h
  obtain rfl : ε = δ := by
    have h2 := (Side.range_toNeck ⟨(n, ε), hε⟩).le ⟨z, rfl⟩
    have h3 := (Side.range_toNeck ⟨(n, δ), hδ⟩).le ⟨w, h1.symm⟩
    rw [mem_ofPred_eq] at h2 h3
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      first | rfl | (exfalso; simp at h2 h3; linarith)
  rw [(Side.isOpenEmbedding_toNeck ⟨(n, ε), hε⟩).injective h1]

variable (u) in
/-- **Every nodal surface has a smoothing.** -/
theorem exists_isSmoothing :
    ∃ (T : Type) (_ : TopologicalSpace T) (c : T → u.Domain), u.IsSmoothing c := by
  obtain ⟨U, hU, hUd⟩ := u.finite_overNodes.t2_separation
  choose φ hφ hφ0 hφU using fun p => Surface.exists_isOpenEmbedding_modelAt p
    ((hU p).2.mem_nhds (hU p).1)
  have hmem : ∀ i : u.Side, i.point ∈ u.overNodes := fun i => ⟨_, i.1.1.2, i.point_mem⟩
  have hoff : ∀ (i : u.Side) (z), z ≠ 0 → φ i.point z ∉ u.overNodes := fun i z hz h => by
    have h1 : i.point = φ i.point z := by
      by_contra hne
      exact (hUd (hmem i) h hne).le_bot ⟨hφU _ (mem_range_self z), (hU _).1⟩
    exact hz ((hφ i.point).injective (h1.symm.trans (hφ0 _).symm))
  let a : ((i : u.Side) × {z : Surface.modelAt i.point // z ≠ 0}) → ↥u.overNodesᶜ := fun w =>
    ⟨φ w.1.point w.2, hoff _ _ w.2.2⟩
  have ha : IsOpenEmbedding a := by
    have h (i : u.Side) : IsOpenEmbedding fun z => a ⟨i, z⟩ := by
      have h1 : IsOpenEmbedding fun z : {z : Surface.modelAt i.point // z ≠ 0} => φ i.point z :=
        (hφ i.point).comp (isOpen_compl_singleton (x := 0)).isOpenEmbedding_subtypeVal
      have h2 (z : {z : Surface.modelAt i.point // z ≠ 0}) : φ i.point z ∈ u.overNodesᶜ :=
        hoff _ _ z.2
      exact .of_isEmbedding_isOpenMap (h1.isEmbedding.codRestrict _ h2)
        (h1.isOpenMap.codRestrict h2)
    refine .of_continuous_injective_isOpenMap (continuous_sigma fun i => (h i).continuous) ?_
      (isOpenMap_sigma.2 fun i => (h i).isOpenMap)
    rintro ⟨i, z⟩ ⟨j, w⟩ h'
    have h1 : φ i.point z = φ j.point w := congrArg Subtype.val h'
    obtain rfl : i = j := Side.point_injective (by
      by_contra hne
      exact (hUd (hmem i) (hmem j) hne).le_bot
        ⟨hφU _ (mem_range_self z.1), h1 ▸ hφU _ (mem_range_self w.1)⟩)
    rw [(h i).injective h']
  let F (p : u.carrier) (ε : ℤˣ) (n : Sym2 u.carrier) (hp : p ∈ n) (x : u.neck n) : u.Domain :=
    u.toDomain (φ p ⟨polar ε x, fun hb => re_polar_nonneg (x.2.1 ⟨p, hp, hb⟩)⟩)
  have hF (p ε n hp) : Continuous (F p ε n hp) :=
    u.isQuotientMap_toDomain.continuous.comp ((hφ p).continuous.comp
      (Continuous.subtype_mk ((continuous_polar ε).comp continuous_subtype_val) _))
  have hF0 {p n} (hp : p ∈ n) {ε : ℤˣ} {x : u.neck n} (hx : ((ε : ℤ) : ℝ) * x.1.2 ≤ 0) :
      F p ε n hp x = u.toDomain p := by
    refine congrArg u.toDomain (Eq.trans (congrArg (φ p) (Subtype.ext ?_)) (hφ0 p))
    exact polar_eq_zero_iff.2 hx
  let g (n : u.nodes) (x : u.neck n.1) : u.Domain :=
    if 0 ≤ x.1.2 then F n.1.out.1 1 n (Sym2.out_fst_mem _) x
    else F n.1.out.2 (-1) n (Sym2.out_snd_mem _) x
  have hg0 {n : u.nodes} {x : u.neck n.1} (hx : x.1.2 = 0) : g n x = u.toDomain n.1.out.1 := by
    rw [← hF0 (Sym2.out_fst_mem _) (ε := 1) (x := x) (by rw [hx, mul_zero])]
    exact if_pos hx.ge
  have hg (n) : Continuous (g n) := by
    refine Continuous.if_le (hF _ _ _ (Sym2.out_fst_mem _)) (hF _ _ _ (Sym2.out_snd_mem _))
      continuous_const (by fun_prop) fun x hx => ?_
    have h : s(n.1.out.1, n.1.out.2) ∈ u.nodes := by
      rw [show s(n.1.out.1, n.1.out.2) = n.1 from n.1.out_eq]
      exact n.2
    exact (hF0 (Sym2.out_fst_mem _) (by rw [← hx, mul_zero])).trans
      ((Quot.sound h).trans (hF0 (Sym2.out_snd_mem _) (by rw [← hx, mul_zero])).symm)
  have hab : ∀ w, u.toDomain (a w) = g (toNecks w).1 (toNecks w).2 := by
    have hφc {p q : u.carrier} (h : p = q) (z : Surface.modelAt p) (w : Surface.modelAt q)
        (hzw : (z : ℂ) = w) : φ p z = φ q w := by
      subst h
      rw [Subtype.ext hzw]
    rintro ⟨⟨⟨n, ε⟩, hε⟩, z⟩
    have hz : (z.1 : ℂ) ≠ 0 := fun h => z.2 (Subtype.ext h)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine (congrArg u.toDomain (hφc (if_pos rfl) _ _
        (polar_polarSymm ⟨z.1, hz⟩).symm)).trans (if_pos ?_).symm
      simp [toNecks, Side.toNeck, polarSymm]
    · refine (congrArg u.toDomain (hφc (if_neg (show (-1 : ℤˣ) ≠ 1 by decide)) _ _
        (polar_polarSymm ⟨z.1, hz⟩).symm)).trans (if_neg ?_).symm
      simpa [toNecks, Side.toNeck, polarSymm] using hz
  have hoffD (x : ↥u.overNodesᶜ) : u.toDomain x ∉ u.toDomain '' u.overNodes := fun h =>
    x.2 (u.preimage_image_overNodes.le h)
  have hl := GluedSpace.isOpenEmbedding_inl_of_isOpen ha isOpenEmbedding_toNecks
  have hr := GluedSpace.isOpenEmbedding_inr_of_isOpen ha isOpenEmbedding_toNecks
  let c : GluedSpace a toNecks → u.Domain :=
    GluedSpace.desc (fun x => u.toDomain x) (fun y => g y.1 y.2) hab
  have hcore (n : u.nodes) (x : u.neck n.1) (hx : x ∉ u.core n.1) :
      ∃ y, GluedSpace.inl a toNecks y = GluedSpace.inr a toNecks ⟨n, x⟩ := by
    obtain ⟨w, hw⟩ : ∃ w, toNecks w = ⟨n, x⟩ := by
      rcases lt_or_gt_of_ne hx with h | h
      · obtain ⟨z, hz⟩ := (Side.range_toNeck (u := u)
          ⟨(n, -1), fun hd => absurd (x.2.2 hd) (not_le.2 h)⟩).ge (by simpa using h)
        exact ⟨⟨_, z⟩, congrArg (Sigma.mk n) hz⟩
      · obtain ⟨z, hz⟩ := (Side.range_toNeck (u := u) ⟨(n, 1), fun _ => rfl⟩).ge (by simpa using h)
        exact ⟨⟨_, z⟩, congrArg (Sigma.mk n) hz⟩
    exact ⟨a w, hw ▸ GluedSpace.inl_seam w⟩
  have hnode (n : u.nodes) (x : u.neck n.1)
      (hx : c (GluedSpace.inr a toNecks ⟨n, x⟩) ∈ u.toDomain '' u.overNodes) : x ∈ u.core n.1 := by
    by_contra h
    obtain ⟨y, hy⟩ := hcore n x h
    rw [← hy] at hx
    exact hoffD y hx
  refine ⟨_, inferInstance, c, ?_, ?_, fun n hn => ⟨fun x => GluedSpace.inr a toNecks ⟨⟨n, hn⟩, x⟩,
    hr.comp (IsOpenEmbedding.sigmaMk (σ := fun n : u.nodes => u.neck n.1)), ?_, hnode ⟨n, hn⟩⟩⟩
  · exact GluedSpace.continuous_desc hab
      (u.isQuotientMap_toDomain.continuous.comp continuous_subtype_val) (continuous_sigma hg)
  · have hV : range (GluedSpace.inl a toNecks) = c ⁻¹' (u.toDomain '' u.overNodes)ᶜ := by
      refine Subset.antisymm (range_subset_iff.2 hoffD) fun y hy => ?_
      rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨⟨n, x⟩, rfl⟩
      · exact mem_range_self x
      · refine hcore n x fun hx => hy ?_
        exact ⟨_, ⟨n, n.2, Sym2.out_fst_mem _⟩, (hg0 hx).symm⟩
    let e := hl.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hV)
    refine isHomeomorph_iff_exists_homeomorph.2 ⟨e.symm.trans
      ((Homeomorph.setCongr (congrArg compl u.preimage_image_overNodes).symm).trans
        (u.isHomeomorph_toDomain.homeomorph _)), funext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Homeomorph.trans_apply, e.symm_apply_apply]
    rfl
  · ext y
    constructor
    · rintro ⟨p, hp, hpy⟩
      rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨⟨m, x⟩, rfl⟩
      · exact absurd ⟨p, ⟨n, hn, hp⟩, hpy⟩ (hoffD x)
      · have hx := hnode m x ⟨p, ⟨n, hn, hp⟩, hpy⟩
        obtain rfl : m = ⟨n, hn⟩ := Subtype.ext (u.eq_of_toDomain_eq hn m.2 hp (Sym2.out_fst_mem _)
          (hpy.trans (hg0 hx))).symm
        exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, Sym2.out_fst_mem _, (hg0 (n := ⟨n, hn⟩) hx).symm⟩

end SkeinsOnBranes.NodalMap
