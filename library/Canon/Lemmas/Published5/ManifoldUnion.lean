import Canon.Lemmas.Published5.BasicNhd
import Canon.Published5.ManifoldGamma
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.MetricSpace.PartitionOfUnity

/-!
# Unions of disjoint closed manifolds

## Main results

* `Published5.ManifoldSpace.exists_graph_eq`: finitely many disjoint structured manifolds have a
  union.
* `Published5.continuous_iUnion`, `Published5.ManifoldSpace.continuous_of_graph_eq`: the union
  depends continuously on the manifolds.
-/

open Bundle Filter Function HigherBord Metric Set Topology TopologicalSpace

namespace Published5

/-- Near a point of one of finitely many disjoint closed sets, the union of them is this set. -/
theorem exists_isOpen_inter_eq {Y A : Type*} [TopologicalSpace Y] [Finite A] {S : A → Set Y}
    (hc : ∀ a, IsClosed (S a)) (hd : Pairwise (Disjoint on S)) {a : A} {x : Y} (hx : x ∈ S a) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ S a ∩ U = (⋃ b, S b) ∩ U := by
  refine ⟨(⋃ b ∈ ({a}ᶜ : Set A), S b)ᶜ,
    ((toFinite _).isClosed_biUnion fun b _ => hc b).isOpen_compl, ?_, ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun b hb hxb => Set.disjoint_left.1 (hd hb) hxb hx
  · ext y
    refine and_congr_left fun hy => ⟨fun h => mem_iUnion_of_mem a h, fun h => ?_⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 h
    by_cases hba : b = a
    · exact hba ▸ hb
    · exact (hy (mem_biUnion hba hb)).elim

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- The tangent vectors of a finite union of disjoint closed sets are those of the sets. -/
theorem tangentSpace_iUnion {A : Type*} [Finite A] {S : A → Set V} (hc : ∀ a, IsClosed (S a))
    (hd : Pairwise (Disjoint on S)) {a : A} {x : V} (hx : x ∈ S a) :
    tangentSpace (⋃ b, S b) x = tangentSpace (S a) x := by
  obtain ⟨U, hU, hxU, h⟩ := exists_isOpen_inter_eq hc hd hx
  rw [← tangentSpace_inter_of_isOpen hU hxU, ← h, tangentSpace_inter_of_isOpen hU hxU]

/-- A closed submanifold of a vector space is a closed set. -/
theorem isClosed_closedSubmanifold (M : ClosedSubmanifold (univ : Set V) d) : IsClosed M.1 :=
  closure_subset_iff_isClosed.1 (by simpa using M.2.2.1)

/-- Submanifolds near the members of a finite family of disjoint closed submanifolds have a union
near theirs. -/
theorem exists_forall_iUnion_mem_basicNhd {A : Type*} [Finite A]
    {M : A → ClosedSubmanifold (univ : Set V) d} (hd : Pairwise (Disjoint on fun a => (M a).1))
    {P : ClosedSubmanifold (univ : Set V) d} (hP : P.1 = ⋃ a, (M a).1) (K : Set V) (k : ℕ)
    {ε : P.1 → ℝ} (hε : Continuous ε) (hpos : ∀ x, 0 < ε x) :
    ∃ δ : ∀ a, (M a).1 → ℝ, (∀ a, Continuous (δ a)) ∧ (∀ a x, 0 < δ a x) ∧
      ∀ M' : A → ClosedSubmanifold (univ : Set V) d, (∀ a, M' a ∈ (M a).basicNhd K k (δ a)) →
        ∀ P' : ClosedSubmanifold univ d, P'.1 = ⋃ a, (M' a).1 → P' ∈ P.basicNhd K k ε := by
  have hMP (a) : (M a).1 ⊆ P.1 := (subset_iUnion (fun a => (M a).1) a).trans hP.ge
  have hc (a : A) := isClosed_closedSubmanifold (M a)
  obtain ⟨r, hr, hrM⟩ := exists_continuous_real_forall_closedBall_subset hc
    (U := fun a => (⋃ b ∈ ({a}ᶜ : Set A), (M b).1)ᶜ)
    (fun a => ((toFinite _).isClosed_biUnion fun b _ => hc b).isOpen_compl)
    (fun a x hx => by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun b hb hxb => Set.disjoint_left.1 (hd hb) hxb hx) (locallyFinite_of_finite _)
  refine ⟨fun a x => min (ε ⟨x, hMP a x.2⟩) (r x / 2), fun a => ?_, fun a x =>
    lt_min (hpos _) (half_pos (hr x)), ?_⟩
  · exact (hε.comp (continuous_subtype_val.subtype_mk _)).min
      ((r.continuous.comp continuous_subtype_val).div_const 2)
  intro M' hM' P' hP'
  choose j hj hjn hjK using hM'
  -- the embedding of the union
  choose i hi using fun x : P.1 => mem_iUnion.1 (hP.le x.2)
  let J (x : P.1) : V := j (i x) ⟨x, hi x⟩
  have hJ (a) (x : (M a).1) : J ⟨x, hMP a x.2⟩ = j a x := by
    have key : ∀ b (hb : x.1 ∈ (M b).1), b = a → j b ⟨x, hb⟩ = j a x := by
      rintro _ hb rfl
      rfl
    exact key _ _ (by_contra fun h => Set.disjoint_left.1 (hd h) (hi ⟨x, hMP a x.2⟩) x.2)
  -- the members go to disjoint open sets
  let B (a : A) : Opens V :=
    ⟨⋃ x ∈ (M a).1, ball x (r x / 2), isOpen_biUnion fun _ _ => isOpen_ball⟩
  have hB {a b : A} {z : V} (ha : z ∈ B a) (hb : z ∈ B b) : a = b := by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 ha
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hb
    by_contra hab
    have hxy : dist x y < r x / 2 + r y / 2 :=
      (dist_triangle_left x y z).trans_lt (add_lt_add hzx hzy)
    rcases le_total (r x) (r y) with h | h
    · exact hrM b y hy (mem_closedBall.2 (by linarith)) (mem_biUnion (t := fun c => (M c).1) hab hx)
    · rw [dist_comm] at hxy
      exact hrM a x hx (mem_closedBall.2 (by linarith))
        (mem_biUnion (t := fun c => (M c).1) (Ne.symm hab) hy)
  have hjB (a) (x : (M a).1) : j a x ∈ B a := by
    obtain ⟨g, -, hgj, hg⟩ := hjn a x
    have h0 := hg 0 (Nat.zero_le k)
    rw [norm_iteratedFDeriv_zero, hgj.self_of_nhds] at h0
    exact mem_iUnion₂.2 ⟨x, x.2, mem_ball_iff_norm.2 (h0.trans_le (min_le_right _ _))⟩
  have htr {a} (x : (M a).1) {f : V → V → Prop} (h : ∀ᶠ y : (M a).1 in 𝓝 x, f y (j a y)) :
      ∀ᶠ y : P.1 in 𝓝 ⟨x, hMP a x.2⟩, f y (J y) := by
    obtain ⟨U, hU, hxU, hMU⟩ := exists_isOpen_inter_eq hc hd x.2
    rw [nhds_subtype_eq_comap, eventually_comap] at h ⊢
    filter_upwards [h, hU.mem_nhds hxU] with z hz hzU
    rintro y rfl
    have hy : y.1 ∈ (M a).1 := (hMU.ge ⟨hP.le y.2, hzU⟩).1
    exact (congrArg (f y) (hJ a ⟨y, hy⟩)).mpr (hz ⟨y, hy⟩ rfl)
  have hJe : IsEmbedding J := by
    refine isEmbedding_of_iSup_eq_top_of_preimage_subset_range J ?_ B ?_ (fun a => (M a).1)
      (fun a x => ⟨x, hMP a x.2⟩) (fun a => continuous_subtype_val.subtype_mk _) ?_ fun a => ?_
    · exact continuous_iff_continuousAt.2 fun x O hO => htr ⟨x, hi x⟩ (f := fun _ z => z ∈ O)
        ((hj (i x)).1.continuous.continuousAt.eventually hO)
    · rintro _ ⟨x, rfl⟩
      exact Opens.mem_iSup.2 ⟨i x, hjB _ _⟩
    · intro a x hx
      exact ⟨⟨x, hB (hjB _ _) hx ▸ hi x⟩, rfl⟩
    · exact (funext (hJ a) ▸ (hj a).1 : )
  refine ⟨J, ⟨hJe, subset_univ _, fun x => ?_⟩, fun x => ?_, ?_⟩
  · obtain ⟨g, hg, hgj, hv⟩ := (hj (i x)).2.2 ⟨x, hi x⟩
    have ht : tangentSpace P.1 (x : V) = tangentSpace (M (i x)).1 x :=
      (congrArg (tangentSpace · (x : V)) hP).trans (tangentSpace_iUnion hc hd (hi x))
    exact ⟨g, hg, htr ⟨x, hi x⟩ (f := fun y z => g y = z) hgj, fun v hvP => hv v (ht.le hvP)⟩
  · obtain ⟨g, hg, hgj, hb⟩ := hjn (i x) ⟨x, hi x⟩
    exact ⟨g, hg, htr ⟨x, hi x⟩ (f := fun y z => g y = z - y) hgj, fun l hl =>
      (hb l hl).trans_le (min_le_left _ _)⟩
  · ext y
    refine and_congr_left fun hyK => ?_
    rw [hP', mem_iUnion]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := ((hjK a).le ⟨ha, hyK⟩).1
      exact ⟨_, hJ a x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨i x, ((hjK (i x)).ge ⟨mem_range_self _, hyK⟩).1⟩

variable [FiniteDimensional ℝ V] {A T : Type*} [Finite A] [TopologicalSpace T]

/-- The union of finitely many disjoint closed submanifolds depends continuously on them. -/
theorem continuous_iUnion {f : A → T → SubmanifoldSpace (univ : Set V) d}
    {g : T → SubmanifoldSpace (univ : Set V) d} (hf : ∀ a, Continuous (f a))
    (hd : ∀ t, Pairwise (Disjoint on fun a => (f a t).1)) (hg : ∀ t, (g t).1 = ⋃ a, (f a t).1) :
    Continuous g := by
  refine continuous_iff_continuousAt.2 fun t s hs => mem_map.2 ?_
  obtain ⟨O, hOs, hO, htO⟩ := mem_nhds_iff.1 hs
  obtain ⟨K, k, ε, hK, -, hε, hpos, hsub⟩ := hO (g t) htO
  obtain ⟨δ, hδ, hδ0, h⟩ := exists_forall_iUnion_mem_basicNhd (hd t) (hg t) K k hε hpos
  filter_upwards [eventually_all.2 fun a => (hf a).continuousAt
    (basicNhd_mem_nhds (f a t) hK k (hδ a) (hδ0 a))] with u hu
  exact hOs (hsub (h _ hu _ (hg u)))

namespace ManifoldSpace

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

omit [FiniteDimensional ℝ V] in
/-- The graph of a structured manifold consists of its tangent vectors with their values. -/
theorem mem_graph_iff {M : ManifoldSpace F E d V} {q : V × V} {e : TotalSpace F E} :
    (q, e) ∈ M.graph ↔ ∃ h, M.toFun ⟨q, h⟩ = e :=
  ⟨fun ⟨⟨_, h⟩, h'⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    exact ⟨h, rfl⟩, fun ⟨h, h'⟩ => ⟨⟨q, h⟩, Prod.ext rfl h'⟩⟩

omit [FiniteDimensional ℝ V] in
/-- The points of a structured manifold are those of its graph. -/
theorem image_graph (M : ManifoldSpace F E d V) : (fun z => z.1.1) '' M.graph = M.manifold.1 := by
  rw [graph, ← range_comp]
  exact Subset.antisymm (range_subset_iff.2 fun q => q.2.1)
    fun x hx => ⟨⟨(x, 0), hx, zero_mem _⟩, rfl⟩

omit [FiniteDimensional ℝ V] [Finite A] in
/-- The points of a union are those of its members. -/
theorem manifold_eq_iUnion {f : A → ManifoldSpace F E d V} {M : ManifoldSpace F E d V}
    (h : M.graph = ⋃ a, (f a).graph) : M.manifold.1 = ⋃ a, (f a).manifold.1 := by
  simp only [← image_graph, h, image_iUnion]

omit [FiniteDimensional ℝ V] in
/-- Finitely many disjoint structured manifolds have a union. -/
theorem exists_graph_eq (f : A → ManifoldSpace F E d V)
    (hf : Pairwise (Disjoint on fun a => (f a).manifold.1)) :
    ∃ M : ManifoldSpace F E d V, M.graph = ⋃ a, (f a).graph := by
  have hc (a : A) := isClosed_closedSubmanifold (f a).manifold
  have ht {a : A} {x : V} (hx : x ∈ (f a).manifold.1) := tangentSpace_iUnion hc hf hx
  choose i hi using fun q : tangentVectors (⋃ b, (f b).manifold.1) => mem_iUnion.1 q.2.1
  have hT (q : tangentVectors (⋃ b, (f b).manifold.1)) :
      q.1 ∈ tangentVectors (f (i q)).manifold.1 := ⟨hi q, (ht (hi q)).le q.2.2⟩
  have key (q : tangentVectors (⋃ b, (f b).manifold.1)) (a : A)
      (ha : q.1 ∈ tangentVectors (f a).manifold.1) :
      (f (i q)).toFun ⟨q.1, hT q⟩ = (f a).toFun ⟨q.1, ha⟩ := by
    obtain rfl : i q = a := by_contra fun h => Set.disjoint_left.1 (hf h) (hi q) ha.1
    rfl
  refine ⟨{
    manifold := ⟨⋃ a, (f a).manifold.1, subset_univ _, ?_, fun x hx => ?_⟩
    toFun := fun q => (f (i q)).toFun ⟨q.1, hT q⟩
    continuous_toFun := ?_
    exists_linearEquiv := fun x => ?_ }, ?_⟩
  · rw [inter_univ, (isClosed_iUnion_of_finite hc).closure_eq]
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    obtain ⟨U, hU, hxU, h⟩ := exists_isOpen_inter_eq hc hf ha
    obtain ⟨c, G, hcd, hG⟩ := (f a).manifold.2.2.2 x ha
    exact ⟨c, G, hcd, hG.congr_inter hU hxU h⟩
  · refine (locallyFinite_of_finite fun a : A => {q : tangentVectors (⋃ b, (f b).manifold.1) |
      q.1.1 ∈ (f a).manifold.1}).continuous (iUnion_eq_univ_iff.2 fun q => ⟨i q, hi q⟩)
      (fun a => (hc a).preimage (continuous_fst.comp continuous_subtype_val)) fun a => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have h (q : {q : tangentVectors (⋃ b, (f b).manifold.1) | q.1.1 ∈ (f a).manifold.1}) :
        q.1.1 ∈ tangentVectors (f a).manifold.1 := ⟨q.2, (ht q.2).le q.1.2.2⟩
    exact ((f a).continuous_toFun.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk h)).congr
        fun q => (key q.1 a (h q)).symm
  · obtain ⟨a, ha⟩ := mem_iUnion.1 x.2
    obtain ⟨b, L, hL⟩ := (f a).exists_linearEquiv ⟨x, ha⟩
    exact ⟨b, (LinearEquiv.ofEq _ _ (ht ha)).trans L, fun v =>
      (key ⟨(x, v), x.2, v.2⟩ a ⟨ha, (ht ha).le v.2⟩).trans (hL ⟨v, (ht ha).le v.2⟩)⟩
  · refine Subset.antisymm ?_ (iUnion_subset fun a => ?_)
    · rintro _ ⟨q, rfl⟩
      exact mem_iUnion_of_mem (i q) ⟨⟨q.1, hT q⟩, rfl⟩
    · rintro _ ⟨⟨q, hq⟩, rfl⟩
      exact ⟨⟨q, mem_iUnion_of_mem a hq.1, (ht hq.1).ge hq.2⟩, Prod.ext rfl
        (key ⟨q, mem_iUnion_of_mem a hq.1, (ht hq.1).ge hq.2⟩ a hq)⟩

/-- The union of finitely many disjoint structured manifolds depends continuously on them. -/
theorem continuous_of_graph_eq {f : A → T → ManifoldSpace F E d V} {g : T → ManifoldSpace F E d V}
    (hf : ∀ a, Continuous (f a)) (hd : ∀ t, Pairwise (Disjoint on fun a => (f a t).manifold.1))
    (hg : ∀ t, (g t).graph = ⋃ a, (f a t).graph) : Continuous g := by
  have key (t : T) (a : A) {q : V × V} (h : q ∈ tangentVectors (f a t).manifold.1) :
      ∃ h', (g t).toFun ⟨q, h'⟩ = (f a t).toFun ⟨q, h⟩ :=
    mem_graph_iff.1 ((hg t).ge (mem_iUnion_of_mem a (mem_graph_iff.2 ⟨h, rfl⟩)))
  have key' (t : T) {q : V × V} (h : q ∈ tangentVectors (g t).manifold.1) :
      ∃ a, q ∈ tangentVectors (f a t).manifold.1 := by
    obtain ⟨a, ha⟩ := mem_iUnion.1 ((hg t).le (mem_graph_iff.2 ⟨h, rfl⟩))
    exact ⟨a, (mem_graph_iff.1 ha).1⟩
  refine continuous_iff.2 ⟨continuous_iUnion (f := fun a t => (f a t).forget)
    (fun a => continuous_forget.comp (hf a)) hd fun t => manifold_eq_iUnion (hg t), ?_⟩
  refine (locallyFinite_of_finite fun a : A => {q : {q : T × (V × V) //
    q.2 ∈ tangentVectors (g q.1).manifold.1} | q.1.2 ∈ tangentVectors
      (f a q.1.1).manifold.1}).continuous (iUnion_eq_univ_iff.2 fun q => key' q.1.1 q.2)
    (fun a => (isClosed_setOf_mem_tangentVectors (continuous_forget.comp (hf a))).preimage
      continuous_subtype_val) fun a => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((continuous_iff.1 (hf a)).2.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun q => q.2)).congr
      fun q => (key _ a q.2).choose_spec.symm

end ManifoldSpace

end Published5
