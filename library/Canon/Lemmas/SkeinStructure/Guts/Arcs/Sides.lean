/-
The sides of a rectangle between two blocks.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Collar
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Parallel
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Rim
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.UrysohnsLemma

/-!
# Rectangles with two sides

A pair glued inside one block gives a loop on which a map of the union to the circle has degree
one.  So a rectangle between two blocks, each with such a pair, or joined by another rectangle,
is an essential product disc when loops of the union that contract in the manifold contract.

## Main results

* `SkeinStructure.Guts.not_homotopic_const_of_lift`: loops with degree are essential.
* `SkeinStructure.Guts.Blocks.exists_loop`: the loop of a self-glued pair.
* `SkeinStructure.Guts.Blocks.isEssential_rectangle`: the rectangle between two blocks.
-/

open Set Topology Metric TopManifold Manifold3
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- Numbers of one class in `ℝ / ℤ` differ by an integer. -/
theorem addCircle_coe_eq_coe_iff {a b : ℝ} :
    (a : AddCircle (1 : ℝ)) = b ↔ ∃ n : ℤ, a - b = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

/-- A loop along which a map to `ℝ / ℤ` has a lift with different ends is not contractible. -/
theorem not_homotopic_const_of_lift {Y : Type*} [TopologicalSpace Y] {γ : C(Circle, Y)}
    (f : C(Y, AddCircle (1 : ℝ))) (g : C(I, ℝ))
    (hg : ∀ t : I, (g t : AddCircle (1 : ℝ)) = f (γ (Circle.exp (2 * π * t))))
    (hne : g 1 ≠ g 0) (y : Y) : ¬ γ.Homotopic (ContinuousMap.const Circle y) := by
  rintro ⟨H⟩
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  let K : C(I × I, AddCircle (1 : ℝ)) :=
    ⟨fun p => f (H (p.1, Circle.exp (2 * π * p.2))), f.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (Circle.exp.continuous.comp (by fun_prop))))⟩
  have h0 : ∀ t, K (0, t) = ((g t : ℝ) : AddCircle (1 : ℝ)) := fun t => by
    simp only [K, ContinuousMap.coe_mk, H.apply_zero, hg]
  let L := cov.liftHomotopy K g h0
  have hL : ∀ s t, ((L (s, t) : ℝ) : AddCircle (1 : ℝ)) = K (s, t) := fun s t =>
    congrFun (cov.liftHomotopy_lifts K g h0) (s, t)
  -- the rise along the loop is an integer, so constant
  have hper : ∀ s, K (s, 1) = K (s, 0) := fun s => by simp [K]
  have hint : ∀ s, ∃ n : ℤ, L (s, 1) - L (s, 0) = n := fun s => by
    obtain ⟨n, hn⟩ := addCircle_coe_eq_coe_iff.1
      ((hL s 1).trans ((hper s).trans (hL s 0).symm))
    exact ⟨n, hn⟩
  have hrise : L (1, 1) - L (1, 0) = L (0, 1) - L (0, 0) := by
    refine IsPreconnected.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ)) isPreconnected_univ ?_
      (f := fun s => L (s, 1) - L (s, 0)) (Continuous.continuousOn (by fun_prop)) ?_
      (mem_univ 1) (mem_univ 0)
    · exact ⟨(Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm).isEmbedding
        |>.discreteTopology⟩
    · exact fun s _ => let ⟨n, hn⟩ := hint s; ⟨n, hn.symm⟩
  have hend : L (1, 1) = L (1, 0) := by
    refine IsPreconnected.constant_of_mapsTo
      (T := ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {f y}) isPreconnected_univ ?_
      (f := fun t => L (1, t)) (Continuous.continuousOn (by fun_prop)) ?_
      (mem_univ 1) (mem_univ 0)
    · exact ⟨(cov (f y)).1⟩
    · exact fun t _ => by simp [hL, K, H.apply_one]
  have h0' : ∀ t, L (0, t) = g t := cov.liftHomotopy_zero K g h0
  rw [hend, sub_self, h0', h0', eq_comm, sub_eq_zero] at hrise
  exact hne hrise

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ} (B : Blocks P W b k)

/-- The middle point of an arc. -/
def middle (j : Fin k × Bool) : closedBall (0 : ℂ) 1 :=
  B.arc j ⟨1 / 2, by norm_num, by norm_num⟩

/-- The part of a block off the arcs of one pair. -/
def offPair (c : Fin k) (r : Fin b) : Set X :=
  B.block r '' ({z | ∀ o, B.owner (c, o) = r → z ∉ range (B.arc (c, o))} ×ˢ univ)

/-- The part of a block off a pair is preconnected. -/
theorem isPreconnected_offPair (c : Fin k) (r : Fin b) : IsPreconnected (B.offPair c r) := by
  refine IsPreconnected.image ?_ _ (B.block r).continuous.continuousOn
  refine IsPreconnected.prod ?_ isPreconnected_univ
  have : {z | ∀ o, B.owner (c, o) = r → z ∉ range (B.arc (c, o))} =
      ({z | ∃ o, B.owner (c, o) = r ∧ z ∈ range (B.arc (c, o))})ᶜ := by
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and]
  rw [this]
  exact isPreconnected_compl_of_subset_rim fun z ⟨o, _, t, ht⟩ => ht ▸ B.norm_arc _ t

/-- The part of a block off a pair misses its rectangle. -/
theorem offPair_subset_compl (c : Fin k) (r : Fin b) : B.offPair c r ⊆ (B.rectangle c)ᶜ := by
  rintro _ ⟨⟨z, s⟩, ⟨hz, -⟩, rfl⟩ hx
  obtain ⟨t, u, he⟩ := (B.mem_rectangle_iff false).1 hx
  rcases B.eq_or_eq_of_block_eq he with ⟨ho, hp⟩ | ⟨ho, hp⟩
  · exact hz false ho.symm ⟨t, (congrArg Prod.fst hp).symm⟩
  · exact hz true ho.symm ⟨t, (congrArg Prod.fst hp).symm⟩

/-- The middle of another arc is off a pair. -/
theorem block_middle_mem_offPair {c i : Fin k} (h : i ≠ c) (o : Bool) (s : I) :
    B.block (B.owner (i, o)) (B.middle (i, o), s) ∈ B.offPair c (B.owner (i, o)) :=
  ⟨_, ⟨fun _ ho ⟨_, ht⟩ => h (congrArg Prod.fst (B.arc_eq_arc ho ht).1).symm, trivial⟩, rfl⟩

/-- **The loop of a pair glued inside one block.**  It runs in the block off every other pair and
does not contract in the manifold. -/
theorem exists_loop [T2Space X]
    (hinj : ∀ γ : C(Circle, ↥W),
      (∃ x, ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X)).comp γ).Homotopic
        (ContinuousMap.const Circle x)) → ∃ w, γ.Homotopic (ContinuousMap.const Circle w))
    {c i : Fin k} (hic : i ≠ c) (hi : B.owner (i, false) = B.owner (i, true)) :
    ∃ γ : C(Circle, X), range γ ⊆ B.offPair c (B.owner (i, false)) ∧
      ∀ x, ¬ γ.Homotopic (ContinuousMap.const Circle x) := by
  classical
  let r := B.owner (i, false)
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  -- the segment between the two middles
  let seg : C(I, closedBall (0 : ℂ) 1) :=
    ⟨fun t => ⟨(1 - (t : ℝ)) • (B.middle (i, false) : ℂ) + (t : ℝ) • (B.middle (i, true) : ℂ),
      (convex_closedBall (0 : ℂ) 1) (B.middle (i, false)).2 (B.middle (i, true)).2
        (by linarith [t.2.2]) t.2.1 (by ring)⟩, by fun_prop⟩
  have hseg0 : seg 0 = B.middle (i, false) := Subtype.ext (by simp [seg])
  have hseg1 : seg 1 = B.middle (i, true) := Subtype.ext (by simp [seg])
  have hne : B.middle (i, false) ≠ B.middle (i, true) := fun he =>
    absurd (congrArg Prod.snd (B.arc_eq_arc hi he).1) Bool.false_ne_true
  have hin : ∀ t : I, t ≠ 0 → t ≠ 1 → ‖(seg t : ℂ)‖ < 1 := by
    intro t h0 h1
    rw [← mem_ball_zero_iff, ← interior_closedBall (0 : ℂ) one_ne_zero]
    refine (strictConvex_closedBall ℝ (0 : ℂ) 1) (B.middle (i, false)).2 (B.middle (i, true)).2
      (fun he => hne (Subtype.ext he)) ?_ (unitInterval.pos_iff_ne_zero.2 h0) (by ring)
    exact sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 h1)
  -- a function with different values on the two arcs and zero on the others
  let other : Set (closedBall (0 : ℂ) 1) :=
    ⋃ j ∈ {j | B.owner j = r ∧ j.1 ≠ i}, range (B.arc j)
  have hoc : IsClosed other := (toFinite _).isClosed_biUnion fun j _ => B.isClosed_range_arc j
  have hf : B.owner (i, false) = r := rfl
  have ht : B.owner (i, true) = r := hi.symm
  have hd : ∀ o, Disjoint (range (B.arc (i, !o)) ∪ other) (range (B.arc (i, o))) := by
    intro o
    have ho : ∀ o, B.owner (i, o) = r := fun o => by cases o <;> assumption
    rw [disjoint_union_left]
    refine ⟨B.disjoint_arcs (by simp [Prod.ext_iff]) ((ho _).trans (ho _).symm), ?_⟩
    rw [disjoint_left]
    intro z hz hz'
    simp only [other, mem_iUnion, mem_ofPred_eq] at hz
    obtain ⟨j, ⟨hj, hji⟩, t, rfl⟩ := hz
    obtain ⟨t', ht'⟩ := hz'
    exact hji (congrArg Prod.fst (B.arc_eq_arc ((ho o).trans hj.symm) ht').1).symm
  choose G hG0 hG1 _ using fun o => exists_continuous_zero_one_of_isClosed
    ((B.isClosed_range_arc (i, !o)).union hoc) (B.isClosed_range_arc (i, o)) (hd o)
  let g : closedBall (0 : ℂ) 1 → ℝ := fun z => (G false z - G true z) / 2
  have hgc : Continuous g := by fun_prop
  have hgf : ∀ t, g (B.arc (i, false) t) = 1 / 2 := fun t => by
    have h1 : G false (B.arc (i, false) t) = 1 := hG1 false ⟨t, rfl⟩
    have h0 : G true (B.arc (i, false) t) = 0 := hG0 true (Or.inl ⟨t, rfl⟩)
    simp only [g, h1, h0]
    norm_num
  have hgt : ∀ t, g (B.arc (i, true) t) = -(1 / 2) := fun t => by
    have h1 : G true (B.arc (i, true) t) = 1 := hG1 true ⟨t, rfl⟩
    have h0 : G false (B.arc (i, true) t) = 0 := hG0 false (Or.inl ⟨t, rfl⟩)
    simp only [g, h1, h0]
    norm_num
  have hgo : ∀ j, B.owner j = r → j.1 ≠ i → ∀ t, g (B.arc j t) = 0 := fun j hj hji t => by
    have hm : B.arc j t ∈ other := mem_iUnion₂.2 ⟨j, ⟨hj, hji⟩, t, rfl⟩
    simp only [g, hG0 false (Or.inr hm), hG0 true (Or.inr hm), Pi.zero_apply]
    norm_num
  -- the map of the union to the circle
  let v : Fin b → closedBall (0 : ℂ) 1 × I → AddCircle (1 : ℝ) := fun r' p =>
    if r' = r then (g p.1 : AddCircle (1 : ℝ)) else 0
  have hval : ∀ j t (s : I), v (B.owner j) (B.arc j t, s) =
      if j.1 = i then (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) else 0 := by
    intro j t s
    obtain ⟨i', o⟩ := j
    by_cases hii : i' = i
    · subst hii
      cases o
      · simp [v, hf, hgf]
      · simp only [v, ht, if_true, hgt]
        rw [addCircle_coe_eq_coe_iff]
        exact ⟨-1, by norm_num⟩
    · by_cases ho : B.owner (i', o) = r
      · simp [v, hii, ho, hgo _ ho hii]
      · simp [v, hii, ho]
  let π' : (Σ _ : Fin b, closedBall (0 : ℂ) 1 × I) → ↥W :=
    fun q => ⟨B.block q.1 q.2, B.block_mem _ _⟩
  have hπ : Continuous π' :=
    continuous_sigma fun r' => (B.block r').continuous.subtype_mk _
  have hπs : Function.Surjective π' := fun ⟨x, hx⟩ => by
    obtain ⟨r', p, rfl⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset hx)
    exact ⟨⟨r', p⟩, rfl⟩
  choose ρ hρ using hπs
  let F : ↥W → AddCircle (1 : ℝ) := fun w => v (ρ w).1 (ρ w).2
  have hF : ∀ r' p, F ⟨B.block r' p, B.block_mem r' p⟩ = v r' p := by
    intro r' p
    have he : B.block (ρ ⟨_, B.block_mem r' p⟩).1 (ρ ⟨_, B.block_mem r' p⟩).2 = B.block r' p :=
      congrArg Subtype.val (hρ ⟨_, B.block_mem r' p⟩)
    show v (ρ _).1 (ρ _).2 = v r' p
    revert he
    generalize (ρ ⟨_, B.block_mem r' p⟩) = q
    obtain ⟨r'', z, s⟩ := q
    intro he
    rcases B.eq_of_block_eq _ _ _ _ he with ⟨rfl, rfl⟩ | ⟨j, t, rfl, h1, rfl, h2, -⟩
    · rfl
    · obtain ⟨z', s'⟩ := p
      simp only at h1 h2
      subst h1 h2
      exact (hval j t s).trans (hval (otherArc j) t s').symm
  have hFc : Continuous F := by
    rw [(hπ.isClosedMap.isQuotientMap hπ fun w => ⟨ρ w, hρ w⟩).continuous_iff]
    refine continuous_sigma fun r' => ?_
    refine Continuous.congr ?_ fun p => (hF r' p).symm
    by_cases hr : r' = r
    · simp only [v, hr, if_true]
      exact (AddCircle.continuous_mk' 1).comp (hgc.comp continuous_fst)
    · simp only [v, hr, if_false]
      exact continuous_const
  -- the loop
  let path : ℝ → ↥W := fun a =>
    ⟨B.block r (seg (projIcc 0 1 zero_le_one a), h), B.block_mem _ _⟩
  have hpc : Continuous path := Continuous.subtype_mk
    ((B.block r).continuous.comp ((seg.continuous.comp continuous_projIcc).prodMk
      continuous_const)) _
  have hclose : path 0 = path 1 := by
    apply Subtype.ext
    show B.block r (seg _, h) = B.block r (seg _, h)
    rw [projIcc_left, projIcc_right]
    show B.block r (seg 0, h) = B.block r (seg 1, h)
    rw [hseg0, hseg1]
    conv_lhs => rw [show r = B.owner (i, false) from rfl, middle, B.block_arc]
    rw [show turnHeight (B.flip (i, false).1) h = h by
      cases B.flip i
      · rfl
      · exact Subtype.ext (by simp [turnHeight, h]; norm_num)]
    simp only [otherArc, Bool.not_false, middle, ← hi]
    rfl
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let γ' : C(Circle, ↥W) := ⟨fun z => AddCircle.liftIco 1 0 path (e.symm z),
    (AddCircle.liftIco_zero_continuous hclose hpc.continuousOn).comp e.symm.continuous⟩
  have hγ : ∀ t : I, γ' (Circle.exp (2 * π * t)) = path t := by
    intro t
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have he : e.symm (Circle.exp (2 * π * t)) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
        div_one]
    show AddCircle.liftIco 1 0 path (e.symm _) = _
    rw [he]
    rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · rw [h1, show ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) by simp,
        AddCircle.liftIco_coe_apply (by simp), hclose]
    · rw [AddCircle.liftIco_coe_apply (by exact ⟨t.2.1, by simpa using h1⟩)]
  refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X)).comp γ', ?_, fun x hx => ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨a, -, ha⟩ : ∃ a ∈ Ico (0 : ℝ) 1, γ' z = path a := by
      have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
      refine ⟨(AddCircle.equivIco 1 0 (e.symm z) : ℝ), by
        simpa using (AddCircle.equivIco 1 0 (e.symm z)).2, ?_⟩
      rfl
    show (γ' z : X) ∈ _
    rw [ha]
    refine ⟨_, ⟨fun o ho ⟨t, htc⟩ => ?_, trivial⟩, rfl⟩
    generalize hu : projIcc (0 : ℝ) 1 zero_le_one a = u at htc
    simp only at htc
    by_cases h0 : u = 0
    · rw [h0, hseg0] at htc
      exact hic (congrArg Prod.fst (B.arc_eq_arc ho htc).1).symm
    · by_cases h1 : u = 1
      · rw [h1, hseg1] at htc
        exact hic (congrArg Prod.fst (B.arc_eq_arc (ho.trans hi) htc).1).symm
      · exact (hin u h0 h1).ne (htc ▸ B.norm_arc _ t)
  · obtain ⟨w, hw⟩ := hinj γ' ⟨x, hx⟩
    refine not_homotopic_const_of_lift ⟨F, hFc⟩ ⟨fun t => g (seg t), hgc.comp seg.continuous⟩
      (fun t => ?_) ?_ w hw
    · show (g (seg t) : AddCircle (1 : ℝ)) = F (γ' (Circle.exp (2 * π * t)))
      rw [hγ]
      show _ = F ⟨_, B.block_mem _ _⟩
      rw [hF]
      simp only [v, if_true, projIcc_val]
    · show g (seg 1) ≠ g (seg 0)
      rw [hseg1, hseg0, middle, middle, hgt, hgf]
      norm_num

/-- **A rectangle between two blocks is essential** when another rectangle joins them or each of
them has a pair glued in itself. -/
theorem isEssential_rectangle [T2Space X] (hX : IsTopologicalManifold 3 X)
    (hP : P ⊆ boundary 3 X)
    (hinj : ∀ γ : C(Circle, ↥W),
      (∃ x, ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X)).comp γ).Homotopic
        (ContinuousMap.const Circle x)) → ∃ w, γ.Homotopic (ContinuousMap.const Circle w))
    {c : Fin k}
    (hend : ∀ o, ∀ t : I, (t = 0 ∨ t = 1) → B.arc (c, o) t ∈ B.marked (B.owner (c, o)))
    (hside : (∃ i, i ≠ c ∧ ∀ o, ∃ o', B.owner (i, o') = B.owner (c, o)) ∨
      ∀ o, ∃ i, i ≠ c ∧ B.owner (i, false) = B.owner (c, o) ∧
        B.owner (i, true) = B.owner (c, o)) :
    IsEssentialProductDisc P (B.rectangle c) := by
  obtain ⟨C, hC, -, h0, hCP, hCs⟩ := B.exists_collar_rectangle c hend
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hQ : range (fun p => C (p, 0)) = B.rectangle c := by
    simp only [h0]
    rfl
  have hmem : ∀ o, C ((h, h), if o then -1 else 1) ∈ B.offPair c (B.owner (c, o)) := fun o => by
    obtain ⟨q, ⟨hq, -⟩, he⟩ :=
      hCs o (h, h) (if o then -1 else 1) (by cases o <;> simp)
    exact he ▸ ⟨q, ⟨fun o' ho ⟨t, ht⟩ => hq _ ho t ht, trivial⟩, rfl⟩
  refine isEssentialProductDisc_of_sides hX hP hC hQ (fun p => hCP p 0) (p₀ := (h, h))
    fun τ hτ => ?_
  obtain ⟨o, rfl⟩ : ∃ o : Bool, τ = if o then -1 else 1 := by
    rcases hτ with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  rcases hside with ⟨i, hic, hi⟩ | hi
  · refine ⟨B.offPair c (B.owner (c, o)) ∪ B.offPair c (B.owner (c, !o)), ?_,
      union_subset (B.offPair_subset_compl c _) (B.offPair_subset_compl c _),
      Or.inl (hmem o), Or.inl (Or.inr ?_)⟩
    · obtain ⟨o', ho'⟩ := hi o
      obtain ⟨o'', ho''⟩ := hi (!o)
      refine (B.isPreconnected_offPair c _).union
        (B.block (B.owner (i, o')) (B.middle (i, o'), 0))
        (ho' ▸ B.block_middle_mem_offPair hic o' 0) ?_ (B.isPreconnected_offPair c _)
      rw [← ho'']
      by_cases ho : o' = o''
      · exact ho ▸ B.block_middle_mem_offPair hic o' 0
      · obtain rfl : o'' = !o' := by cases o' <;> cases o'' <;> simp at ho ⊢
        rw [middle, B.block_arc]
        exact B.block_middle_mem_offPair hic _ _
    · have : -(if o then (-1 : ℝ) else 1) = if (!o) then -1 else 1 := by cases o <;> simp
      rw [this]
      exact hmem (!o)
  · obtain ⟨i, hic, hi0, hi1⟩ := hi o
    obtain ⟨γ, hγ, hγn⟩ := B.exists_loop hinj hic (hi0.trans hi1.symm)
    exact ⟨B.offPair c (B.owner (c, o)), B.isPreconnected_offPair c _,
      B.offPair_subset_compl c _, hmem o, Or.inr ⟨γ, hi0 ▸ hγ, hγn⟩⟩

end Blocks

end SkeinStructure.Guts

end
