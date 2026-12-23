/-
Paths pushed off thin sets.
-/
import Canon.Lemmas.Manifold.ChartHomotopy
import Canon.Lemmas.Skein.TwoCores.Generic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Paths pushed off thin sets

In a manifold of dimension `n` let the complement of a set `D` be covered by countably many smooth
images of open subsets of a space of dimension less than `n - 1`.  In a coordinate ball two points
of `D` are joined inside `D` by two segments through a generic point.  So every path with both
ends in `D` is homotopic, with fixed ends, to a path in `D`.

## Main results

* `Manifold.exists_path_chartBall_avoid`: two points of `D` in a coordinate ball;
* `Manifold.exists_homotopic_path_avoid`: a path with ends in `D`;
* `Manifold.exists_homotopic_path_avoid_of_isOpen`: the same inside an open set.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology unitInterval

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

variable (n) in
/-- The points with coordinates in a ball about those of `a`. -/
def chartBall (a : M) (r : ℝ) : Set M :=
  (extChartAt (𝓡 n) a).source ∩ extChartAt (𝓡 n) a ⁻¹' ball (extChartAt (𝓡 n) a a) r

/-- A coordinate ball is open. -/
theorem isOpen_chartBall (a : M) (r : ℝ) : IsOpen (chartBall n a r) :=
  (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) isOpen_ball

/-- The centre lies in its coordinate balls. -/
theorem mem_chartBall_self (a : M) {r : ℝ} (hr : 0 < r) : a ∈ chartBall n a r :=
  ⟨mem_extChartAt_source a, mem_ball_self hr⟩

/-- A point has coordinate balls in every neighbourhood, within the chart. -/
theorem exists_chartBall_subset {a : M} {O : Set M} (hO : O ∈ 𝓝 a) :
    ∃ r > 0, ball (extChartAt (𝓡 n) a a) r ⊆ (extChartAt (𝓡 n) a).target ∧
      chartBall n a r ⊆ O := by
  have h1 : (extChartAt (𝓡 n) a).symm ⁻¹' O ∈ 𝓝 (extChartAt (𝓡 n) a a) :=
    (continuousAt_extChartAt_symm a).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a)) h1)
  refine ⟨r, hr, fun y hy => (hsub hy).1, fun x hx => ?_⟩
  have := (hsub hx.2).2
  rwa [mem_preimage, (extChartAt (𝓡 n) a).left_inv hx.1] at this

/-- Paths in a coordinate ball with the same ends are homotopic. -/
theorem homotopic_of_mem_chartBall {a x y : M} {r : ℝ}
    (hr : ball (extChartAt (𝓡 n) a a) r ⊆ (extChartAt (𝓡 n) a).target) (p q : Path x y)
    (hp : ∀ t, p t ∈ chartBall n a r) (hq : ∀ t, q t ∈ chartBall n a r) : p.Homotopic q :=
  Path.homotopic_of_extChartAt_mem_convex a (convex_ball _ _) hr p q hp hq

/-- Two points of a coordinate ball are joined by the segment there. -/
theorem exists_path_segment {a x y : M} {r : ℝ}
    (hr : ball (extChartAt (𝓡 n) a a) r ⊆ (extChartAt (𝓡 n) a).target)
    (hx : x ∈ chartBall n a r) (hy : y ∈ chartBall n a r) :
    ∃ p : Path x y, ∀ t, p t ∈ chartBall n a r ∧
      ∃ s ∈ Icc (0 : ℝ) 1, extChartAt (𝓡 n) a (p t) =
        AffineMap.lineMap (extChartAt (𝓡 n) a x) (extChartAt (𝓡 n) a y) s := by
  set e := extChartAt (𝓡 n) a
  have hseg : ∀ t : I, Path.segment (e x) (e y) t ∈ ball (e a) r := fun t =>
    (convex_ball _ _).segment_subset hx.2 hy.2 (by
      rw [← Path.range_segment]; exact mem_range_self t)
  have hc : ContinuousOn e.symm (range (Path.segment (e x) (e y))) :=
    (continuousOn_extChartAt_symm a).mono fun z ⟨t, ht⟩ => hr (ht ▸ hseg t)
  refine ⟨((Path.segment (e x) (e y)).map' hc).cast (e.left_inv hx.1).symm (e.left_inv hy.1).symm,
    fun t => ⟨⟨e.map_target (hr (hseg t)), ?_⟩, t, t.2, ?_⟩⟩
  · show e (e.symm _) ∈ ball (e a) r
    rw [e.right_inv (hr (hseg t))]
    exact hseg t
  · show e (e.symm _) = _
    rw [e.right_inv (hr (hseg t))]
    rfl

variable [IsManifold (𝓡 n) ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {ι : Type*} [Countable ι] {g : ι → P → M} {W : ι → Set P} {D : Set M}

/-- Two points of `D` in a coordinate ball are joined there inside `D`: the points through which
the two segments meet the complement form a set without interior. -/
theorem exists_path_chartBall_avoid (hdim : Module.finrank ℝ P + 1 < n) (hW : ∀ i, IsOpen (W i))
    (hg : ∀ i, ContMDiffOn 𝓘(ℝ, P) (𝓡 n) ∞ (g i) (W i)) (hD : Dᶜ ⊆ ⋃ i, g i '' W i) {a x y : M}
    {r : ℝ} (hr : ball (extChartAt (𝓡 n) a a) r ⊆ (extChartAt (𝓡 n) a).target)
    (hx : x ∈ chartBall n a r) (hy : y ∈ chartBall n a r) (hxD : x ∈ D) (hyD : y ∈ D) :
    ∃ p : Path x y, ∀ t, p t ∈ chartBall n a r ∩ D := by
  set e := extChartAt (𝓡 n) a with he
  set W' : ι → Set P := fun i => W i ∩ g i ⁻¹' e.source
  have hW' : ∀ i, IsOpen (W' i) := fun i =>
    (hg i).continuousOn.isOpen_inter_preimage (hW i) (isOpen_extChartAt_source a)
  have hge : ∀ i, ContDiffOn ℝ 1 (e ∘ g i) (W' i) := fun i => by
    refine (contMDiffOn_iff_contDiffOn.1 (?_ : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      ∞ (e ∘ g i) (W' i))).of_le (by simp)
    exact (contMDiffOn_extChartAt (x := a)).comp ((hg i).mono inter_subset_left)
      fun q hq => (by simpa [he, extChartAt_source] using hq.2)
  -- the middle points through which a segment from one of the two ends meets the complement
  set f : ι × Bool → ℝ × P → EuclideanSpace ℝ (Fin n) := fun k q =>
    (cond k.2 (e x) (e y)) + q.1 • (e (g k.1 q.2) - cond k.2 (e x) (e y))
  have hdense := Skein.dense_compl_iUnion_image_of_contDiffOn (f := f)
    (D := fun k => univ ×ˢ W' k.1) (fun k => isOpen_univ.prod (hW' k.1))
    (fun k => contDiffOn_const.add (contDiff_fst.contDiffOn.smul
      (((hge k.1).comp contDiff_snd.contDiffOn fun q hq => hq.2).sub contDiffOn_const)))
    (by simpa [Module.finrank_prod, add_comm] using hdim)
  obtain ⟨m, hm, hmball⟩ := hdense.exists_mem_open isOpen_ball
    ⟨e a, mem_ball_self (lt_of_le_of_lt dist_nonneg hx.2)⟩
  set z := e.symm m
  have hzs : z ∈ chartBall n a r := ⟨e.map_target (hr hmball), by
    show e (e.symm m) ∈ ball (e a) r
    rw [e.right_inv (hr hmball)]; exact hmball⟩
  have hez : e z = m := e.right_inv (hr hmball)
  have hmiss : ∀ (b : Bool), cond b x y ∈ D →
      ∀ w ∈ chartBall n a r, ∀ s ∈ Icc (0 : ℝ) 1,
        e w = AffineMap.lineMap (e (cond b x y)) (e z) s → w ∈ D := by
    intro b hbD w hw s hs hws
    by_contra hwD
    obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 (hD hwD)
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [AffineMap.lineMap_apply_zero] at hws
      have hbs : cond b x y ∈ e.source := by cases b <;> [exact hy.1; exact hx.1]
      exact hwD (e.injOn hw.1 hbs hws ▸ hbD)
    refine hm (mem_iUnion.2 ⟨(i, b), (s⁻¹, v), ⟨mem_univ _, hv, hw.1⟩, ?_⟩)
    have e1 : cond b (e x) (e y) = e (cond b x y) := by cases b <;> rfl
    simp only [f, e1, hws, hez, AffineMap.lineMap_apply_module']
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, add_sub_cancel]
  obtain ⟨p, hp⟩ := exists_path_segment hr hx hzs
  obtain ⟨q, hq⟩ := exists_path_segment hr hy hzs
  refine ⟨p.trans q.symm, fun t => ?_⟩
  have hmem : p.trans q.symm t ∈ range p ∪ range q.symm :=
    Path.trans_range p q.symm ▸ mem_range_self t
  rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
  · obtain ⟨hc, s, hs, hse⟩ := hp u
    exact hu ▸ ⟨hc, hmiss true hxD _ hc s hs hse⟩
  · obtain ⟨hc, s, hs, hse⟩ := hq (σ u)
    exact hu ▸ ⟨hc, hmiss false hyD _ hc s hs hse⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- Every neighbourhood of a point holds a point of a dense set and a path to it in the chart. -/
theorem exists_joined_mem (hdense : Dense D) {q : M} {O : Set M} (hO : O ∈ 𝓝 q) :
    ∃ d ∈ D, d ∈ O ∧ ∃ τ : Path q d, ∀ t, τ t ∈ (extChartAt (𝓡 n) q).source ∩ O := by
  obtain ⟨r, hr, htgt, hsub⟩ := exists_chartBall_subset (n := n) hO
  obtain ⟨d, hd, hdb⟩ := hdense.exists_mem_open (isOpen_chartBall (n := n) q r)
    ⟨q, mem_chartBall_self q hr⟩
  obtain ⟨τ, hτ⟩ := exists_path_segment htgt (mem_chartBall_self q hr) hdb
  exact ⟨d, hd, hsub hdb, τ, fun t => ⟨(hτ t).1.1, hsub (hτ t).1⟩⟩

/-- A set whose complement is thin is dense. -/
theorem dense_of_thin (hdim : Module.finrank ℝ P + 1 < n) (hW : ∀ i, IsOpen (W i))
    (hg : ∀ i, ContMDiffOn 𝓘(ℝ, P) (𝓡 n) ∞ (g i) (W i)) (hD : Dᶜ ⊆ ⋃ i, g i '' W i) :
    Dense D := by
  refine dense_iff_inter_open.2 fun O hO ⟨q, hq⟩ => ?_
  set e := extChartAt (𝓡 n) q
  obtain ⟨r, hr, htgt, hsub⟩ := exists_chartBall_subset (n := n) (hO.mem_nhds hq)
  have hdense := Skein.dense_compl_iUnion_image_of_contDiffOn (f := fun i => e ∘ g i)
    (D := fun i => W i ∩ g i ⁻¹' e.source)
    (fun i => (hg i).continuousOn.isOpen_inter_preimage (hW i) (isOpen_extChartAt_source q))
    (fun i => (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := q)).comp
      ((hg i).mono inter_subset_left) fun v hv => by
        simpa [e, extChartAt_source] using hv.2)).of_le (by simp))
    (by rw [finrank_euclideanSpace_fin]; exact Nat.lt_of_succ_le hdim.le)
  obtain ⟨m, hm, hmb⟩ := hdense.exists_mem_open isOpen_ball ⟨e q, mem_ball_self hr⟩
  have hsrc : e.symm m ∈ e.source := e.map_target (htgt hmb)
  refine ⟨e.symm m, hsub ⟨hsrc, by
    show e (e.symm m) ∈ ball (e q) r
    rw [e.right_inv (htgt hmb)]; exact hmb⟩, by_contra fun h => ?_⟩
  obtain ⟨i, v, hv, hgv⟩ := mem_iUnion.1 (hD h)
  exact hm (mem_iUnion.2 ⟨i, v, ⟨hv, show g i v ∈ e.source from hgv ▸ hsrc⟩, by
    rw [comp_apply, hgv, e.right_inv (htgt hmb)]⟩)

/-- The composite of two paths in a set lies in it. -/
theorem trans_mem {x y z : M} {p : Path x y} {q : Path y z} {S : Set M} (hp : ∀ t, p t ∈ S)
    (hq : ∀ t, q t ∈ S) (t : I) : p.trans q t ∈ S := by
  have hmem : p.trans q t ∈ range p ∪ range q := Path.trans_range p q ▸ mem_range_self t
  rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
  exacts [hu ▸ hp u, hu ▸ hq u]

/-- **Pushing a path off a thin set.**  A path with both ends in `D` is homotopic with fixed ends
to a path in `D`, if the complement of `D` is covered by countably many smooth images of open
subsets of a space of codimension at least two. -/
theorem exists_homotopic_path_avoid (hdim : Module.finrank ℝ P + 1 < n) (hW : ∀ i, IsOpen (W i))
    (hg : ∀ i, ContMDiffOn 𝓘(ℝ, P) (𝓡 n) ∞ (g i) (W i)) (hD : Dᶜ ⊆ ⋃ i, g i '' W i) {x y : M}
    (γ : Path x y) (hx : x ∈ D) (hy : y ∈ D) :
    ∃ γ' : Path x y, (∀ t, γ' t ∈ D) ∧ γ.Homotopic γ' := by
  have hdense := dense_of_thin hdim hW hg hD
  -- a class is good if, followed by a short path to a point of `D`, it is a class of `D`
  let Good : ∀ q : M, Path.Homotopic.Quotient x q → Prop := fun q c => ∀ (a : M) (r : ℝ),
    ball (extChartAt (𝓡 n) a a) r ⊆ (extChartAt (𝓡 n) a).target → q ∈ chartBall n a r →
    ∀ d ∈ D, ∀ β : Path q d, (∀ t, β t ∈ chartBall n a r) →
      ∃ p : Path x d, (∀ t, p t ∈ D) ∧ c.trans (Path.Homotopic.Quotient.mk β) = Path.Homotopic.Quotient.mk p
  have hstep : ∀ {q q' : M} (c : Path.Homotopic.Quotient x q) (δ : Path q q'),
      (∃ a r, ball (extChartAt (𝓡 n) a a) r ⊆ (extChartAt (𝓡 n) a).target ∧
        ∀ t, δ t ∈ chartBall n a r) → Good q c → Good q' (c.trans (Path.Homotopic.Quotient.mk δ)) := by
    intro q q' c δ ⟨a₀, r₀, h₀, hδ⟩ hc a r h hq' d hd β hβ
    have hq₀ : q' ∈ chartBall n a₀ r₀ := δ.target ▸ hδ 1
    obtain ⟨d', hd', hd'O, τ, hτ⟩ := exists_joined_mem (n := n) hdense
      (((isOpen_chartBall a₀ r₀).inter (isOpen_chartBall a r)).mem_nhds ⟨hq₀, hq'⟩)
    obtain ⟨p, hp, hpe⟩ := hc a₀ r₀ h₀ (δ.source ▸ hδ 0) d' hd' (δ.trans τ)
      fun t => trans_mem hδ (fun t => (hτ t).2.1) t
    obtain ⟨ν, hν⟩ := exists_path_chartBall_avoid hdim hW hg hD h hd'O.2 (β.target ▸ hβ 1) hd' hd
    refine ⟨p.trans ν, fun t => trans_mem hp (fun t => (hν t).2) t, ?_⟩
    have hβν : Path.Homotopic.Quotient.mk (τ.symm.trans β) = Path.Homotopic.Quotient.mk ν :=
      Path.Homotopic.Quotient.eq.2 (homotopic_of_mem_chartBall h _ _
        (fun t => trans_mem (fun t => (hτ (σ t)).2.2) hβ t) fun t => (hν t).1)
    rw [Path.Homotopic.Quotient.mk_trans, ← hpe, ← hβν]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk τ), Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  -- a subdivision into pieces in coordinate balls
  choose r hr hrt using fun a : M => exists_chartBall_subset (n := n) (a := a) univ_mem
  obtain ⟨t, ht0, hmono, ⟨N, hN⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun a : M => γ ⁻¹' chartBall n a (r a))
    (fun a => (isOpen_chartBall a _).preimage γ.continuous)
    fun s _ => mem_iUnion.2 ⟨γ s, mem_chartBall_self _ (hr _)⟩
  have hgood : ∀ k, Good (γ (t k))
      (((Path.Homotopic.Quotient.mk (γ.subpath (t 0) (t k))).cast (by rw [ht0, γ.source]) rfl)) := by
    intro k
    induction k with
    | zero =>
      intro a r' h hq d hd β hβ
      have e : γ (t 0) = x := by rw [ht0, γ.source]
      obtain ⟨p, hp⟩ := exists_path_chartBall_avoid hdim hW hg hD h (e ▸ hq) (β.target ▸ hβ 1)
        hx hd
      refine ⟨p, fun s => (hp s).2, ?_⟩
      rw [Path.subpath_self, ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.eq.2 (homotopic_of_mem_chartBall h _ _
        (fun s => trans_mem (fun _ => by simpa using hq) hβ s) fun s => (hp s).1)
    | succ k ih =>
      obtain ⟨a, ha⟩ := hsub k
      have := hstep _ (γ.subpath (t k) (t (k + 1))) ⟨a, r a, (hrt a).1, fun s => by
        refine ha (?_ : Set.Icc.convexComb (t k) (t (k + 1)) s ∈ Icc (t k) (t (k + 1)))
        rw [← uIcc_of_le (hmono (Nat.le_succ k)), ← Path.range_subpathAux]
        exact mem_range_self s⟩ ih
      refine fun a' r' h hq d hd β hβ => ?_
      obtain ⟨p, hp, hpe⟩ := this a' r' h hq d hd β hβ
      refine ⟨p, hp, ?_⟩
      rw [← hpe]
      congr 1
      rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.eq.2
        (Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t k) (t (k + 1))⟩)
  have ht1 : γ (t N) = y := by rw [hN N le_rfl, γ.target]
  have hmem : γ (t N) ∈ chartBall n y (r y) := by
    rw [ht1]
    exact mem_chartBall_self _ (hr y)
  obtain ⟨p, hp, hpe⟩ := hgood N y (r y) (hrt y).1 hmem y hy
    ((Path.refl y).cast ht1 rfl) fun _ => mem_chartBall_self _ (hr y)
  refine ⟨p, hp, Path.Homotopic.Quotient.exact ?_⟩
  rw [← hpe, ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans]
  exact Path.Homotopic.Quotient.eq.2
    ⟨(Path.Homotopy.transRefl γ).symm.cast rfl (Path.ext (funext fun s => by
      simp [Path.trans_apply, Path.subpath, ht0, hN N le_rfl]))⟩

/-- **Pushing a path off a thin set inside an open set.**  A path in an open set with both ends
in `D` is homotopic with fixed ends to a path in the open set and in `D`, if inside the open set
the complement of `D` is covered by countably many smooth images of open subsets of a space of
codimension at least two. -/
theorem exists_homotopic_path_avoid_of_isOpen {O : Set M} (hO : IsOpen O)
    (hdim : Module.finrank ℝ P + 1 < n) (hW : ∀ i, IsOpen (W i))
    (hg : ∀ i, ContMDiffOn 𝓘(ℝ, P) (𝓡 n) ∞ (g i) (W i)) (hD : O \ D ⊆ ⋃ i, g i '' W i) {x y : M}
    (γ : Path x y) (hγ : ∀ t, γ t ∈ O) (hx : x ∈ D) (hy : y ∈ D) :
    ∃ γ' : Path x y, (∀ t, γ' t ∈ O ∩ D) ∧ γ.Homotopic γ' := by
  classical
  have hxO : x ∈ O := γ.source ▸ hγ 0
  have hyO : y ∈ O := γ.target ▸ hγ 1
  let Uo : TopologicalSpace.Opens M := ⟨O, hO⟩
  let g' : ι → P → Uo := fun i v => if h : g i v ∈ O then ⟨g i v, h⟩ else ⟨x, hxO⟩
  have hW' : ∀ i, IsOpen (W i ∩ g i ⁻¹' O) := fun i =>
    (hg i).continuousOn.isOpen_inter_preimage (hW i) hO
  have hg' : ∀ i, ContMDiffOn 𝓘(ℝ, P) (𝓡 n) ∞ (g' i) (W i ∩ g i ⁻¹' O) := fun i v hv => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff Uo (g' i) _ v).1 ?_
    refine ((hg i v hv.1).mono inter_subset_left).congr (fun w hw => ?_) ?_ <;>
      simp only [g', comp_apply] <;> rw [dif_pos (by first | exact hw.2 | exact hv.2)]
  have hcov : (Subtype.val ⁻¹' D : Set Uo)ᶜ ⊆ ⋃ i, g' i '' (W i ∩ g i ⁻¹' O) := fun z hz => by
    obtain ⟨i, v, hv, e⟩ := mem_iUnion.1 (hD ⟨z.2, hz⟩)
    have hvO : g i v ∈ O := e ▸ z.2
    exact mem_iUnion.2 ⟨i, v, ⟨hv, hvO⟩, Subtype.ext (by simp only [g', dif_pos hvO]; exact e)⟩
  let γ₀ : Path (⟨x, hxO⟩ : Uo) ⟨y, hyO⟩ :=
    ⟨⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source,
      Subtype.ext γ.target⟩
  obtain ⟨γ', hγ', hh⟩ := exists_homotopic_path_avoid hdim hW' hg' hcov γ₀ hx hy
  exact ⟨γ'.map continuous_subtype_val, fun t => ⟨(γ' t).2, hγ' t⟩,
    hh.map ⟨Subtype.val, continuous_subtype_val⟩⟩

end Manifold

end
