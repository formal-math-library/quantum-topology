/-
Components of the superlevel sets and slabs of a function on a compact space.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Components of superlevel sets and slabs

Let `f` be a continuous real function on a compact Hausdorff locally connected space.  This file
follows a connected component of a superlevel set `{s < f}`, or of a slab `{a < f < b}`, as the
level moves, without any flow: the only local input is that the points that are not critical
have *level boxes* (neighbourhoods whose parts above each level are connected), and that the
maxima are *punctured maxima*.

## Main definitions

* `HasLevelBox f x`: the point `x` has arbitrarily small open neighbourhoods whose part above
  every level is preconnected and whose closure, at or above the level of `x`, is approximated
  from strictly above that level.
* `IsPuncturedMax f x`: the point `x` has arbitrarily small open neighbourhoods `V` with
  `V \ {x}` preconnected and `f < f x` on it.

## Main statements

* `Topology.IsEmbedding.image_connectedComponentIn_eq`: an embedding carries components to
  components.
* `connectedComponentIn_iUnion_of_directed`: the component of a point in a directed union of open
  sets is the union of its components.
* `isPreconnected_iInter_of_directed`: a directed intersection of closed preconnected subsets of
  a compact Hausdorff space is preconnected.
* `exists_forall_connectedComponentIn_subset`: continuation of a component of `Ω ∩ {s < f}`
  across the level `s`.
* `isPreconnected_connectedComponentIn_inter_setOf_lt`: a slab component all of whose points have
  level boxes is connected above every level.
* `isPreconnected_closure_connectedComponentIn_inter`: the closure of such a slab component meets
  the top level in a preconnected set.
* `exists_mem_closure_connectedComponentIn_slab`: the slab component of a point grows with the
  upper level until a point without level boxes enters its closure, on its own level.
* `connectedComponentIn_eq_insert_of_isPuncturedMax`: a punctured maximum in the closure of a
  slab component of points with level boxes closes it up to a component of a superlevel set.
* `connectedComponentIn_inter_nonempty_of_hasLevelBox`: every component of a superlevel set
  contains a point without level boxes.
* `connectedComponentIn_slab_eq_sdiff_singleton`: the component of a punctured maximum in a
  superlevel set, without the maximum, is a slab component.
* `isPreconnected_closure_connectedComponentIn_inter_of_isPuncturedMax`: the closure of the
  component of a punctured maximum in `{a < f}`, all of whose other points have level boxes for
  `f` and `-f`, meets the level `a` in a preconnected set.
-/

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ}

/-- The point `x` *has level boxes* for the function `f`: inside every neighbourhood of `x` there
is an open neighbourhood `V` of `x` whose part above every level is preconnected, such that
every point of the closure of `V` at or above the level of `x` is a limit of points of `V`
strictly above that level. -/
def HasLevelBox (f : X → ℝ) (x : X) : Prop :=
  ∀ N ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧
    (∀ t, IsPreconnected (V ∩ {y | t < f y})) ∧
    closure V ∩ {y | f x ≤ f y} ⊆ closure (V ∩ {y | f x < f y})

/-- The point `x` is a *punctured maximum* of the function `f`: inside every neighbourhood of
`x` there is an open neighbourhood `V` of `x` such that `V \ {x}` is preconnected and `f` is
smaller than `f x` on it. -/
def IsPuncturedMax (f : X → ℝ) (x : X) : Prop :=
  ∀ N ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ IsPreconnected (V \ {x}) ∧
    ∀ y ∈ V, y ≠ x → f y < f x

/-- The closure of a component of a set meets the set only in the component. -/
theorem closure_connectedComponentIn_inter_subset {F : Set X} {m : X} :
    closure (connectedComponentIn F m) ∩ F ⊆ connectedComponentIn F m := by
  rintro z ⟨hz, hzF⟩
  by_cases hm : m ∈ F
  · have h1 : IsPreconnected (closure (connectedComponentIn F m) ∩ F) :=
      isPreconnected_connectedComponentIn.subset_closure
        (subset_inter subset_closure (connectedComponentIn_subset F m)) inter_subset_left
    exact h1.subset_connectedComponentIn
      ⟨subset_closure (mem_connectedComponentIn hm), hm⟩ inter_subset_right ⟨hz, hzF⟩
  · rw [connectedComponentIn_eq_empty hm, closure_empty] at hz
    exact absurd hz (notMem_empty z)

/-- An embedding carries the components of a set onto the components of its image. -/
theorem Topology.IsEmbedding.image_connectedComponentIn_eq {Y : Type*} [TopologicalSpace Y]
    {e : X → Y} (he : Topology.IsEmbedding e) (A : Set X) (x : X) :
    e '' connectedComponentIn A x = connectedComponentIn (e '' A) (e x) := by
  by_cases hx : x ∈ A
  · apply Subset.antisymm
    · exact (isPreconnected_connectedComponentIn.image e
        he.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem e (mem_connectedComponentIn hx))
        (image_mono (connectedComponentIn_subset A x))
    · intro y hy
      have hsub : connectedComponentIn (e '' A) (e x) ⊆ range e :=
        (connectedComponentIn_subset _ _).trans (image_subset_range e A)
      have hpre : IsPreconnected (e ⁻¹' connectedComponentIn (e '' A) (e x)) := by
        rw [← he.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
        exact isPreconnected_connectedComponentIn
      obtain ⟨z, rfl⟩ := hsub hy
      refine mem_image_of_mem e (hpre.subset_connectedComponentIn
        (mem_connectedComponentIn (mem_image_of_mem e hx) : e x ∈ _) ?_ hy)
      intro z' hz'
      obtain ⟨z'', hz''A, hz''⟩ := connectedComponentIn_subset _ _ hz'
      rwa [← he.injective hz'']
  · rw [connectedComponentIn_eq_empty hx, image_empty, connectedComponentIn_eq_empty]
    rintro ⟨z, hzA, hz⟩
    exact hx (he.injective hz ▸ hzA)

/-- In a locally connected space the component of a point in a directed union of open sets is the
union of its components in these sets. -/
theorem connectedComponentIn_iUnion_of_directed [LocallyConnectedSpace X] {ι : Sort*}
    {F : ι → Set X} (hF : ∀ i, IsOpen (F i)) (hdir : Directed (· ⊆ ·) F) (x : X) :
    connectedComponentIn (⋃ i, F i) x = ⋃ i, connectedComponentIn (F i) x := by
  apply Subset.antisymm
  · by_cases hx : x ∈ ⋃ i, F i
    · obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hx
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        (isOpen_iUnion fun i => (hF i).connectedComponentIn)
        ⟨x, mem_connectedComponentIn hx, mem_iUnion.2 ⟨i₀, mem_connectedComponentIn hi₀⟩⟩ ?_
      rintro z ⟨hzcl, hzC⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hzC)
      have hN : connectedComponentIn (F j) z ∈ 𝓝 z :=
        ((hF j).connectedComponentIn).mem_nhds (mem_connectedComponentIn hj)
      obtain ⟨z', hz'N, hz'U⟩ := mem_closure_iff_nhds.1 hzcl _ hN
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz'U
      obtain ⟨k, hik, hjk⟩ := hdir i j
      have h1 : z' ∈ connectedComponentIn (F k) x := connectedComponentIn_mono x hik hi
      have h2 : connectedComponentIn (F j) z ⊆ connectedComponentIn (F k) z' :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn hz'N
          ((connectedComponentIn_subset _ _).trans hjk)
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [connectedComponentIn_eq h1]
      exact h2 (mem_connectedComponentIn hj)
    · rw [connectedComponentIn_eq_empty hx]
      exact empty_subset _
  · exact iUnion_subset fun i => connectedComponentIn_mono x (subset_iUnion F i)

/-- In a compact Hausdorff space the intersection of a directed family of closed preconnected
sets is preconnected. -/
theorem isPreconnected_iInter_of_directed [CompactSpace X] [T2Space X] {ι : Type*} [Nonempty ι]
    {K : ι → Set X} (hdir : Directed (· ⊇ ·) K) (hcl : ∀ i, IsClosed (K i))
    (hpre : ∀ i, IsPreconnected (K i)) : IsPreconnected (⋂ i, K i) := by
  intro u v hu hv huv hKu hKv
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set L : Set X := ⋂ i, K i with hL
  have hLcl : IsClosed L := isClosed_iInter hcl
  have h1 : IsCompact (L \ v) := (hLcl.sdiff hv).isCompact
  have h2 : IsCompact (L \ u) := (hLcl.sdiff hu).isCompact
  have hdisj : Disjoint (L \ v) (L \ u) := by
    rw [Set.disjoint_left]
    rintro z ⟨hzL, hzv⟩ ⟨-, hzu⟩
    rcases huv hzL with h | h
    · exact hzu h
    · exact hzv h
  obtain ⟨u', v', hu', hv', hsu, hsv, hd⟩ := SeparatedNhds.of_isCompact_isCompact h1 h2 hdisj
  have hLsub : L ⊆ u' ∪ v' := by
    intro z hz
    by_cases hzv : z ∈ v
    · refine Or.inr (hsv ⟨hz, fun hzu => ?_⟩)
      have : z ∈ L ∩ (u ∩ v) := ⟨hz, hzu, hzv⟩
      rw [hne] at this
      exact this
    · exact Or.inl (hsu ⟨hz, hzv⟩)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcomp : IsCompact (K i₀ \ (u' ∪ v')) := ((hcl i₀).sdiff (hu'.union hv')).isCompact
  obtain ⟨i, hi⟩ := hcomp.elim_directed_family_closed K hcl (by
    rw [← hL]
    ext z
    simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
    exact fun hz hzL => hz.2 (hLsub hzL)) hdir
  obtain ⟨j, hji₀, hji⟩ := hdir i₀ i
  have hKj : K j ⊆ u' ∪ v' := by
    intro z hz
    by_contra hzn
    have : z ∈ K i₀ \ (u' ∪ v') ∩ K i := ⟨⟨hji₀ hz, hzn⟩, hji hz⟩
    rw [hi] at this
    exact this
  have hLj : L ⊆ K j := iInter_subset K j
  obtain ⟨a, haL, hau⟩ := hKu
  obtain ⟨b, hbL, hbv⟩ := hKv
  have hau' : a ∈ u' := by
    refine hsu ⟨haL, fun hav => ?_⟩
    have : a ∈ L ∩ (u ∩ v) := ⟨haL, hau, hav⟩
    rw [hne] at this
    exact this
  have hbv' : b ∈ v' := by
    refine hsv ⟨hbL, fun hbu => ?_⟩
    have : b ∈ L ∩ (u ∩ v) := ⟨hbL, hbu, hbv⟩
    rw [hne] at this
    exact this
  have hsubu : K j ⊆ u' :=
    (hpre j).subset_left_of_subset_union hu' hv' hd hKj ⟨a, hLj haL, hau'⟩
  exact Set.disjoint_left.1 hd (hsubu (hLj hbL)) hbv'

/-- **Continuation of a component across a level.**  Let `f` be a continuous function on a
compact Hausdorff locally connected space, `Ω` an open set and `C` the component of a point `m`
in `Ω ∩ {s < f}`.  If the points of the closure of `C` on the level `s` lie in `Ω` and in an open
set `G` and have level boxes, then for every level `t` slightly below `s` the component of `m`
in `Ω ∩ {t < f}` is `C` together with points of `G` at or below the level `s`: no other
component of `Ω ∩ {s < f}` is joined to `C` just below the level `s`. -/
theorem exists_forall_connectedComponentIn_subset [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] (hf : Continuous f) {Ω G : Set X} (hΩ : IsOpen Ω) (hG : IsOpen G)
    {s : ℝ} {m : X} (hm : m ∈ Ω) (hsm : s < f m)
    (hfr : closure (connectedComponentIn (Ω ∩ {y | s < f y}) m) ∩ {y | f y = s} ⊆ Ω ∩ G)
    (hbox : ∀ x ∈ closure (connectedComponentIn (Ω ∩ {y | s < f y}) m), f x = s →
      HasLevelBox f x) :
    ∃ δ > 0, ∀ t, s - δ < t → t ≤ s →
      connectedComponentIn (Ω ∩ {y | t < f y}) m ⊆
        connectedComponentIn (Ω ∩ {y | s < f y}) m ∪ G ∩ {y | f y ≤ s} := by
  classical
  set C : Set X := connectedComponentIn (Ω ∩ {y | s < f y}) m with hC
  have hFo : ∀ t : ℝ, IsOpen (Ω ∩ {y | t < f y}) := fun t =>
    hΩ.inter (isOpen_lt continuous_const hf)
  have hCo : IsOpen C := (hFo s).connectedComponentIn
  have hCF : C ⊆ Ω ∩ {y | s < f y} := connectedComponentIn_subset _ _
  have hmC : m ∈ C := mem_connectedComponentIn ⟨hm, hsm⟩
  have hcls : closure C ⊆ {y | s ≤ f y} :=
    closure_minimal (fun y hy => (le_of_lt (hCF hy).2 : s ≤ f y))
      (isClosed_le continuous_const hf)
  -- the points of the closure of `C` in `Ω` off `C` lie on the level `s`
  have hfrs : ∀ z ∈ closure C, z ∈ Ω → z ∉ C → f z = s := by
    intro z hz hzΩ hzC
    refine le_antisymm ?_ (hcls hz)
    by_contra hlt
    exact hzC (closure_connectedComponentIn_inter_subset ⟨hz, hzΩ, not_le.1 hlt⟩)
  set L : Set X := closure C ∩ {y | f y = s} with hL
  have hLc : IsCompact L := (isClosed_closure.inter (isClosed_eq hf continuous_const)).isCompact
  have hbox' : ∀ x ∈ L, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ Ω ∩ G ∧
      (∀ t, IsPreconnected (V ∩ {y | t < f y})) ∧
      closure V ∩ {y | s ≤ f y} ⊆ closure (V ∩ {y | s < f y}) := by
    intro x hx
    obtain ⟨N, hN, hNcl, hNsub⟩ :=
      exists_mem_nhds_isClosed_subset ((hΩ.inter hG).mem_nhds (hfr hx))
    obtain ⟨V, hVo, hxV, hVN, hpre, hcl⟩ := hbox x hx.1 hx.2 N hN
    have hxs : f x = s := hx.2
    rw [hxs] at hcl
    exact ⟨V, hVo, hxV, (closure_minimal hVN hNcl).trans hNsub, hpre, hcl⟩
  choose! V hVo hxV hVcl hpre hcl using hbox'
  obtain ⟨u, huL, hcover⟩ := hLc.elim_nhds_subcover V fun x hx => (hVo x hx).mem_nhds (hxV x hx)
  set O : Set X := ⋃ x ∈ u, V x with hO
  have hOo : IsOpen O := isOpen_biUnion fun x hx => hVo x (huL x hx)
  have hclO : closure O = ⋃ x ∈ u, closure (V x) := u.finite_toSet.closure_biUnion V
  have hOΩG : closure O ⊆ Ω ∩ G := by
    rw [hclO]
    exact iUnion₂_subset fun x hx => hVcl x (huL x hx)
  -- the part of the boxes above the level `s` lies in `C`
  have hOC : O ∩ {y | s < f y} ⊆ C := by
    rintro z ⟨hzO, hzs⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzO
    have hxL := huL x hx
    obtain ⟨y, hyV, hyC⟩ := mem_closure_iff.1 hxL.1 (V x) (hVo x hxL) (hxV x hxL)
    have h1 : V x ∩ {y | s < f y} ⊆ connectedComponentIn (Ω ∩ {y | s < f y}) y :=
      (hpre x hxL s).subset_connectedComponentIn ⟨hyV, (hCF hyC).2⟩
        fun z hz => ⟨(hVcl x hxL (subset_closure hz.1)).1, hz.2⟩
    rw [hC, connectedComponentIn_eq hyC]
    exact h1 ⟨hzx, hzs⟩
  -- the frontier of the union of the boxes, off `C`, lies strictly below the level `s`
  set B : Set X := frontier O \ C with hB
  have hBc : IsCompact B := (isClosed_frontier.sdiff hCo).isCompact
  have hBlt : ∀ z ∈ B, f z < s := by
    rintro z ⟨hzO, hzC⟩
    by_contra hle
    have hzclO : z ∈ closure O := frontier_subset_closure hzO
    have hzcl : z ∈ ⋃ x ∈ u, closure (V x) := hclO ▸ hzclO
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzcl
    have hxL := huL x hx
    have h1 : z ∈ closure (V x ∩ {y | s < f y}) := hcl x hxL ⟨hzx, not_lt.1 hle⟩
    have h2 : z ∈ closure C :=
      closure_mono (fun y hy => hOC ⟨mem_biUnion hx hy.1, hy.2⟩) h1
    have h3 : f z = s := hfrs z h2 (hOΩG hzclO).1 hzC
    have h4 : z ∈ O := hcover ⟨h2, h3⟩
    rw [hOo.frontier_eq] at hzO
    exact hzO.2 h4
  obtain ⟨c, hcs, hBc'⟩ : ∃ c < s, ∀ z ∈ B, f z ≤ c := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · exact ⟨s - 1, by linarith, fun z hz => by rw [hBe] at hz; exact absurd hz (notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hBc.exists_isMaxOn hBne hf.continuousOn
      exact ⟨f z₀, hBlt z₀ hz₀, fun z hz => hmax hz⟩
  refine ⟨s - c, by linarith, fun t ht hts => ?_⟩
  have htc : c < t := by linarith
  have hCt : C ⊆ connectedComponentIn (Ω ∩ {y | t < f y}) m :=
    connectedComponentIn_mono m fun z hz => ⟨hz.1, lt_of_le_of_lt hts hz.2⟩
  have hW : connectedComponentIn (Ω ∩ {y | t < f y}) m ⊆ C ∪ O := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (hCo.union hOo) ⟨m, hCt hmC, Or.inl hmC⟩ ?_
    rintro z ⟨hzcl, hzt⟩
    have hzF : z ∈ Ω ∩ {y | t < f y} := connectedComponentIn_subset _ m hzt
    rw [closure_union] at hzcl
    rcases hzcl with hzcl | hzcl
    · by_cases hzC : z ∈ C
      · exact Or.inl hzC
      · exact Or.inr (hcover ⟨hzcl, hfrs z hzcl hzF.1 hzC⟩)
    · by_cases hzO : z ∈ O
      · exact Or.inr hzO
      · by_cases hzC : z ∈ C
        · exact Or.inl hzC
        · have h3 : z ∈ B := by
            refine ⟨?_, hzC⟩
            rw [hOo.frontier_eq]
            exact ⟨hzcl, hzO⟩
          exact absurd hzF.2 (not_lt.2 ((hBc' z h3).trans htc.le))
  intro z hz
  rcases hW hz with hzC | hzO
  · exact Or.inl hzC
  · by_cases hzs : s < f z
    · exact Or.inl (hOC ⟨hzO, hzs⟩)
    · exact Or.inr ⟨(hOΩG (subset_closure hzO)).2, not_lt.1 hzs⟩

/-- **A slab component of regular points is connected above every level.**  Let `W` be a
component of the slab `{a < f < b}` of a continuous function on a compact Hausdorff locally
connected space.  If every point of `W` has level boxes, the part of `W` above any level is
preconnected. -/
theorem isPreconnected_connectedComponentIn_inter_setOf_lt [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] (hf : Continuous f) {a b : ℝ} {w : X}
    (hbox : ∀ x ∈ connectedComponentIn {y | a < f y ∧ f y < b} w, HasLevelBox f x) (t : ℝ) :
    IsPreconnected (connectedComponentIn {y | a < f y ∧ f y < b} w ∩ {y | t < f y}) := by
  set W : Set X := connectedComponentIn {y | a < f y ∧ f y < b} w with hW
  have hWsub : W ⊆ {y | a < f y ∧ f y < b} := connectedComponentIn_subset _ _
  rcases lt_or_ge t a with hta | hat
  · have h1 : W ∩ {y | t < f y} = W :=
      inter_eq_left.2 fun y hy => hta.trans (hWsub hy).1
    rw [h1]
    exact isPreconnected_connectedComponentIn
  -- it suffices that the part above `t` lies in the slab component of each of its points
  suffices key : ∀ u ∈ W, t < f u →
      W ∩ {y | t < f y} ⊆ connectedComponentIn {y | t < f y ∧ f y < b} u by
    rcases (W ∩ {y | t < f y}).eq_empty_or_nonempty with he | ⟨u, huW, hut⟩
    · rw [he]
      exact isPreconnected_empty
    · have h1 : W ∩ {y | t < f y} = connectedComponentIn {y | t < f y ∧ f y < b} u := by
        refine Subset.antisymm (key u huW hut) fun y hy => ?_
        have h2 : y ∈ connectedComponentIn {y | a < f y ∧ f y < b} u :=
          connectedComponentIn_mono u
            (fun z (hz : t < f z ∧ f z < b) =>
              (⟨lt_of_le_of_lt hat hz.1, hz.2⟩ : a < f z ∧ f z < b)) hy
        rw [← connectedComponentIn_eq huW] at h2
        exact ⟨h2, (connectedComponentIn_subset _ _ hy).1⟩
      rw [h1]
      exact isPreconnected_connectedComponentIn
  intro u huW hut
  have hslab : ∀ s : ℝ, IsOpen {y | s < f y ∧ f y < b} := fun s =>
    (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  have hub : f u < b := (hWsub huW).2
  set Cs : ℝ → Set X := fun s => connectedComponentIn {y | s < f y ∧ f y < b} u with hCs
  have hmono : ∀ s s', s ≤ s' → Cs s' ⊆ Cs s := fun s s' h =>
    connectedComponentIn_mono u fun y hy => ⟨lt_of_le_of_lt h hy.1, hy.2⟩
  have hCa : Cs a = W := by
    rw [hW, connectedComponentIn_eq huW]
  set I : Set ℝ := {s | a ≤ s ∧ s ≤ t ∧ Cs s ∩ {y | t < f y} ⊆ Cs t} with hI
  have htI : t ∈ I := ⟨hat, le_rfl, inter_subset_left⟩
  have hIbdd : BddBelow I := ⟨a, fun s hs => hs.1⟩
  have hup : ∀ s ∈ I, ∀ s', s ≤ s' → s' ≤ t → s' ∈ I := fun s hs s' h h' =>
    ⟨hs.1.trans h, h', (inter_subset_inter_left _ (hmono s s' h)).trans hs.2.2⟩
  set s₀ : ℝ := sInf I with hs₀
  have has₀ : a ≤ s₀ := le_csInf ⟨t, htI⟩ fun s hs => hs.1
  have hs₀t : s₀ ≤ t := csInf_le hIbdd htI
  -- the infimum belongs to `I`
  have hs₀I : s₀ ∈ I := by
    refine ⟨has₀, hs₀t, ?_⟩
    rintro z ⟨hz, hzt⟩
    have hdir : Directed (· ⊆ ·) fun s : {s : ℝ // s₀ < s} => {y | s.1 < f y ∧ f y < b} := by
      intro s₁ s₂
      exact ⟨⟨min s₁.1 s₂.1, lt_min s₁.2 s₂.2⟩,
        fun y hy => ⟨lt_of_le_of_lt (min_le_left _ _) hy.1, hy.2⟩,
        fun y hy => ⟨lt_of_le_of_lt (min_le_right _ _) hy.1, hy.2⟩⟩
    have hunion : {y | s₀ < f y ∧ f y < b} =
        ⋃ s : {s : ℝ // s₀ < s}, {y | s.1 < f y ∧ f y < b} := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨s, hs1, hs2⟩ := exists_between h1
        exact ⟨s, hs1, hs2, h2⟩
      · rintro ⟨s, hs1, hs2, h2⟩
        exact ⟨hs1.trans hs2, h2⟩
    have hz' : z ∈ ⋃ s : {s : ℝ // s₀ < s}, connectedComponentIn {y | s.1 < f y ∧ f y < b} u := by
      rw [← connectedComponentIn_iUnion_of_directed
        (F := fun s : {s : ℝ // s₀ < s} => {y | s.1 < f y ∧ f y < b})
        (fun s => hslab s.1) hdir, ← hunion]
      exact hz
    obtain ⟨⟨s, hs⟩, hzs⟩ := mem_iUnion.1 hz'
    rcases le_or_gt t s with hts | hst
    · exact hmono t s hts hzs
    · obtain ⟨s', hs'I, hs's⟩ := exists_lt_of_csInf_lt ⟨t, htI⟩ hs
      exact (hup s' hs'I s hs's.le hst.le).2.2 ⟨hzs, hzt⟩
  -- the infimum is `a`
  have hs₀a : s₀ = a := by
    by_contra hne
    have has₀' : a < s₀ := lt_of_le_of_ne has₀ (Ne.symm hne)
    have hset : ∀ s : ℝ, {y | f y < b} ∩ {y | s < f y} = {y | s < f y ∧ f y < b} := fun s => by
      ext y
      exact and_comm
    have hCs₀W : Cs s₀ ⊆ W := hCa ▸ hmono a s₀ has₀
    obtain ⟨δ, hδ, hcont⟩ := exists_forall_connectedComponentIn_subset (G := univ) hf
      (isOpen_lt hf continuous_const) isOpen_univ (show u ∈ {y | f y < b} from hub)
      (lt_of_le_of_lt hs₀t hut)
      (by
        rintro z ⟨-, hz⟩
        have hz' : f z = s₀ := hz
        exact ⟨show f z < b by rw [hz']; exact lt_of_le_of_lt hs₀t (hut.trans hub), mem_univ z⟩)
      (by
        intro z hz hzs
        rw [hset] at hz
        refine hbox z (closure_connectedComponentIn_inter_subset
          ⟨closure_mono hCs₀W hz, ?_, ?_⟩)
        · rw [hzs]; exact has₀'
        · rw [hzs]; exact lt_of_le_of_lt hs₀t (hut.trans hub))
    have hlt : max a (s₀ - δ / 2) < s₀ := max_lt has₀' (by linarith)
    have hmem : max a (s₀ - δ / 2) ∈ I := by
      refine ⟨le_max_left _ _, hlt.le.trans hs₀t, ?_⟩
      rintro z ⟨hz, hzt⟩
      have h1 := hcont (max a (s₀ - δ / 2)) (by linarith [le_max_right a (s₀ - δ / 2)]) hlt.le
      rw [hset, hset] at h1
      rcases h1 hz with h2 | h2
      · exact hs₀I.2.2 ⟨h2, hzt⟩
      · exact absurd (lt_of_le_of_lt hs₀t hzt) (not_lt.2 h2.2)
    exact absurd (csInf_le hIbdd hmem) (not_le.2 hlt)
  have haI := hs₀I
  rw [hs₀a] at haI
  rw [← hCa]
  exact haI.2.2

/-- **The top of a slab component of regular points is connected.**  Let `W` be a component of
the slab `{a < f < b}` of a continuous function on a compact Hausdorff locally connected space.
If every point of `W` has level boxes, the closure of `W` meets the level `b` in a preconnected
set. -/
theorem isPreconnected_closure_connectedComponentIn_inter [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] (hf : Continuous f) {a b : ℝ} {w : X}
    (hbox : ∀ x ∈ connectedComponentIn {y | a < f y ∧ f y < b} w, HasLevelBox f x) :
    IsPreconnected (closure (connectedComponentIn {y | a < f y ∧ f y < b} w) ∩ {y | f y = b}) := by
  set W : Set X := connectedComponentIn {y | a < f y ∧ f y < b} w with hW
  have hWsub : W ⊆ {y | a < f y ∧ f y < b} := connectedComponentIn_subset _ _
  have hclW : closure W ⊆ {y | f y ≤ b} :=
    closure_minimal (fun y hy => ((hWsub hy).2.le : f y ≤ b)) (isClosed_le hf continuous_const)
  have heq : closure W ∩ {y | f y = b} =
      ⋂ t : {t : ℝ // t < b}, closure (W ∩ {y | t.1 < f y}) := by
    apply Subset.antisymm
    · rintro z ⟨hz, hzb⟩
      refine mem_iInter.2 fun t => mem_closure_iff.2 fun o ho hzo => ?_
      have hzb' : f z = b := hzb
      obtain ⟨y, hyo, hyW⟩ := mem_closure_iff.1 hz (o ∩ {y | t.1 < f y})
        (ho.inter (isOpen_lt continuous_const hf)) ⟨hzo, show t.1 < f z by rw [hzb']; exact t.2⟩
      exact ⟨y, hyo.1, hyW, hyo.2⟩
    · intro z hz
      rw [mem_iInter] at hz
      have hzW : z ∈ closure W := closure_mono inter_subset_left (hz ⟨b - 1, by linarith⟩)
      refine ⟨hzW, le_antisymm (hclW hzW) (le_of_forall_lt fun t ht => ?_)⟩
      have h1 : closure (W ∩ {y | (t + b) / 2 < f y}) ⊆ {y | (t + b) / 2 ≤ f y} :=
        closure_minimal (fun y hy => (le_of_lt hy.2 : (t + b) / 2 ≤ f y))
          (isClosed_le continuous_const hf)
      have h2 : (t + b) / 2 ≤ f z := h1 (hz ⟨(t + b) / 2, by linarith⟩)
      linarith
  rw [heq]
  have : Nonempty {t : ℝ // t < b} := ⟨⟨b - 1, by linarith⟩⟩
  refine isPreconnected_iInter_of_directed ?_ (fun t => isClosed_closure)
    fun t => (isPreconnected_connectedComponentIn_inter_setOf_lt hf hbox t.1).closure
  intro t₁ t₂
  refine ⟨⟨max t₁.1 t₂.1, max_lt t₁.2 t₂.2⟩, ?_, ?_⟩
  · exact closure_mono (inter_subset_inter_right _
      fun y (hy : max t₁.1 t₂.1 < f y) => lt_of_le_of_lt (le_max_left _ _) hy)
  · exact closure_mono (inter_subset_inter_right _
      fun y (hy : max t₁.1 t₂.1 < f y) => lt_of_le_of_lt (le_max_right _ _) hy)

/-- **The first critical level.**  Let `f` be a continuous function on a compact Hausdorff
locally connected space and `P` a finite set off which every point has level boxes for `-f`.
Let `w` lie above the level `a` and below all points of `P` above that level.  If the component
of `w` in `{a < f}` meets `P`, then some `p ∈ P` lies in the closure of the component of `w` in
the slab `{a < f < f p}`, and that slab component misses `P`. -/
theorem exists_mem_closure_connectedComponentIn_slab [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] (hf : Continuous f) {P : Set X} (hP : P.Finite)
    (hbox : ∀ x, x ∉ P → HasLevelBox (fun y => -f y) x) {a : ℝ} {w : X} (haw : a < f w)
    (hw : ∀ p ∈ P, a < f p → f w < f p)
    (hB : (connectedComponentIn {y | a < f y} w ∩ P).Nonempty) :
    ∃ p ∈ P, f w < f p ∧ p ∈ closure (connectedComponentIn {y | a < f y ∧ f y < f p} w) ∧
      Disjoint (connectedComponentIn {y | a < f y ∧ f y < f p} w) P := by
  classical
  set Wt : ℝ → Set X := fun t => connectedComponentIn {y | a < f y ∧ f y < t} w with hWt
  have hslab : ∀ t : ℝ, IsOpen {y | a < f y ∧ f y < t} := fun t =>
    (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  have hmono : ∀ t t', t ≤ t' → Wt t ⊆ Wt t' := fun t t' h =>
    connectedComponentIn_mono w fun y (hy : a < f y ∧ f y < t) =>
      (⟨hy.1, lt_of_lt_of_le hy.2 h⟩ : a < f y ∧ f y < t')
  set A : Set ℝ := {t | Disjoint (Wt t) P} with hA
  have hdown : ∀ t ∈ A, ∀ t', t' ≤ t → t' ∈ A := fun t ht t' h =>
    Disjoint.mono_left (hmono t' t h) ht
  obtain ⟨q, hqB, hqP⟩ := hB
  have hqa : a < f q := connectedComponentIn_subset {y | a < f y} w hqB
  -- the levels in `A` are bounded by the maximum of `f`
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, f y < M := by
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨w, mem_univ w⟩ hf.continuousOn
    exact ⟨f x₀ + 1, fun y => lt_of_le_of_lt (hx₀ (mem_univ y)) (lt_add_one _)⟩
  have hAbdd : BddAbove A := by
    refine ⟨M, fun t ht => ?_⟩
    by_contra hlt
    have hset : {y | a < f y ∧ f y < t} = {y | a < f y} := by
      ext y
      exact ⟨fun h => h.1, fun h => ⟨h, (hM y).trans (not_le.1 hlt)⟩⟩
    have hq : q ∈ Wt t := by
      simp only [hWt, hset]
      exact hqB
    exact Set.disjoint_left.1 ht hq hqP
  -- the lowest level of `P` above `a` belongs to `A`
  obtain ⟨p₁, hp₁, hmin⟩ := Set.exists_min_image (P ∩ {y | a < f y}) f
    (hP.subset inter_subset_left) ⟨q, hqP, hqa⟩
  have hp₁A : f p₁ ∈ A := by
    rw [hA, mem_ofPred_eq, Set.disjoint_left]
    intro z hz hzP
    have hz' : a < f z ∧ f z < f p₁ :=
      connectedComponentIn_subset {y | a < f y ∧ f y < f p₁} w hz
    exact absurd hz'.2 (not_lt.2 (hmin z ⟨hzP, hz'.1⟩))
  set T : ℝ := sSup A with hT
  have hfwT : f w < T := lt_of_lt_of_le (hw p₁ hp₁.1 hp₁.2) (le_csSup hAbdd hp₁A)
  -- the supremum belongs to `A`
  have hTA : T ∈ A := by
    have hdir : Directed (· ⊆ ·) fun t : {t : ℝ // t < T} => {y | a < f y ∧ f y < t.1} := by
      intro t₁ t₂
      exact ⟨⟨max t₁.1 t₂.1, max_lt t₁.2 t₂.2⟩,
        fun y (hy : a < f y ∧ f y < t₁.1) =>
          (⟨hy.1, lt_of_lt_of_le hy.2 (le_max_left _ _)⟩ : a < f y ∧ f y < max t₁.1 t₂.1),
        fun y (hy : a < f y ∧ f y < t₂.1) =>
          (⟨hy.1, lt_of_lt_of_le hy.2 (le_max_right _ _)⟩ : a < f y ∧ f y < max t₁.1 t₂.1)⟩
    have hunion : {y | a < f y ∧ f y < T} =
        ⋃ t : {t : ℝ // t < T}, {y | a < f y ∧ f y < t.1} := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨t, ht1, ht2⟩ := exists_between h2
        exact ⟨t, ht2, h1, ht1⟩
      · rintro ⟨t, ht, h1, h2⟩
        exact ⟨h1, h2.trans ht⟩
    have hWT : Wt T = ⋃ t : {t : ℝ // t < T}, Wt t.1 := by
      simp only [hWt]
      rw [hunion]
      exact connectedComponentIn_iUnion_of_directed
        (F := fun t : {t : ℝ // t < T} => {y | a < f y ∧ f y < t.1}) (fun t => hslab t.1) hdir w
    rw [hA, mem_ofPred_eq, hWT, Set.disjoint_iUnion_left]
    rintro ⟨t, ht⟩
    obtain ⟨t', ht'A, htt'⟩ := exists_lt_of_lt_csSup ⟨f p₁, hp₁A⟩ ht
    exact hdown t' ht'A t htt'.le
  -- a point of `P` lies in the closure of the slab component on its top level
  have hkey : ∃ p ∈ P, p ∈ closure (Wt T) ∧ f p = T := by
    by_contra hno
    push Not at hno
    have hset : ∀ t : ℝ, {y | a < f y} ∩ {y | -t < -f y} = {y | a < f y ∧ f y < t} := fun t => by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, neg_lt_neg_iff]
    have hnotP : ∀ z ∈ closure (Wt T), f z = T → z ∉ P := fun z hz hzT hzP => hno z hzP hz hzT
    obtain ⟨δ, hδ, hcont⟩ := exists_forall_connectedComponentIn_subset (f := fun y => -f y)
      (Ω := {y | a < f y}) (G := Pᶜ) (s := -T) (m := w) hf.neg
      (isOpen_lt continuous_const hf) hP.isClosed.isOpen_compl haw (neg_lt_neg hfwT)
      (by
        rintro z ⟨hz, hzT⟩
        rw [hset] at hz
        have hzT' : f z = T := neg_injective hzT
        exact ⟨show a < f z by rw [hzT']; exact haw.trans hfwT, hnotP z hz hzT'⟩)
      (by
        intro z hz hzT
        rw [hset] at hz
        exact hbox z (hnotP z hz (neg_injective hzT)))
    have h1 := hcont (-(T + δ / 2)) (by linarith) (by linarith)
    rw [hset, hset] at h1
    have h2 : T + δ / 2 ∈ A := by
      rw [hA, mem_ofPred_eq, Set.disjoint_left]
      intro z hz hzP
      rcases h1 hz with h3 | h3
      · exact Set.disjoint_left.1 hTA h3 hzP
      · exact h3.1 hzP
    linarith [le_csSup hAbdd h2]
  obtain ⟨p, hpP, hpcl, hpT⟩ := hkey
  refine ⟨p, hpP, ?_, ?_, ?_⟩
  · rw [hpT]
    exact hfwT
  · rw [hpT]
    exact hpcl
  · rw [hpT]
    exact hTA

/-- **The cap of a punctured maximum.**  Let `f` be a continuous function on a compact Hausdorff
locally connected space, `p` a punctured maximum of `f` above the level `a`, and `W` a component
of the slab `{a < f < f p}` all of whose points have level boxes.  If `p` lies in the closure of
`W`, then `W` together with `p` is the component of `p` in `{a < f}`. -/
theorem connectedComponentIn_eq_insert_of_isPuncturedMax [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] (hf : Continuous f) {a : ℝ} {w p : X} (hp : IsPuncturedMax f p)
    (hap : a < f p)
    (hbox : ∀ x ∈ connectedComponentIn {y | a < f y ∧ f y < f p} w, HasLevelBox f x)
    (hcl : p ∈ closure (connectedComponentIn {y | a < f y ∧ f y < f p} w)) :
    connectedComponentIn {y | a < f y} p =
      insert p (connectedComponentIn {y | a < f y ∧ f y < f p} w) := by
  have hpre := isPreconnected_closure_connectedComponentIn_inter hf hbox
  set W : Set X := connectedComponentIn {y | a < f y ∧ f y < f p} w with hW
  have hWo : IsOpen W :=
    ((isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)).connectedComponentIn
  have hWsub : W ⊆ {y | a < f y ∧ f y < f p} := connectedComponentIn_subset _ _
  have hpW : p ∉ W := fun h => lt_irrefl _ (hWsub h).2
  have hclW : closure W ⊆ {y | f y ≤ f p} :=
    closure_minimal (fun y hy => ((hWsub hy).2.le : f y ≤ f p)) (isClosed_le hf continuous_const)
  obtain ⟨V, hVo, hpV, hVN, hVpre, hVlt⟩ :=
    hp {y | a < f y} ((isOpen_lt continuous_const hf).mem_nhds hap)
  -- the punctured neighbourhood lies in `W`
  obtain ⟨y, hyV, hyW⟩ := mem_closure_iff.1 hcl V hVo hpV
  have hyp : y ≠ p := fun h => hpW (h ▸ hyW)
  have hVW : V \ {p} ⊆ W := by
    rw [hW, connectedComponentIn_eq hyW]
    exact hVpre.subset_connectedComponentIn ⟨hyV, hyp⟩
      fun z hz => (⟨hVN hz.1, hVlt z hz.1 hz.2⟩ : a < f z ∧ f z < f p)
  -- the closure of `W` meets the level of `p` only at `p`
  have htop : ∀ z ∈ closure W, f z = f p → z = p := by
    intro z hz hfz
    by_contra hne
    obtain ⟨z', hz', hz'V, hz'p⟩ := hpre V {p}ᶜ hVo isOpen_compl_singleton
      (fun x _ => by
        by_cases hx : x = p
        · exact Or.inl (hx ▸ hpV)
        · exact Or.inr hx)
      ⟨p, ⟨hcl, rfl⟩, hpV⟩ ⟨z, ⟨hz, hfz⟩, hne⟩
    exact absurd hz'.2 (ne_of_lt (hVlt z' hz'V hz'p))
  have hins : insert p W = W ∪ V := by
    ext z
    constructor
    · rintro (rfl | hz)
      · exact Or.inr hpV
      · exact Or.inl hz
    · rintro (hz | hz)
      · exact Or.inr hz
      · by_cases hzp : z = p
        · exact Or.inl hzp
        · exact Or.inr (hVW ⟨hz, hzp⟩)
  apply Subset.antisymm
  · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (hins ▸ hWo.union hVo) ⟨p, mem_connectedComponentIn hap, mem_insert p W⟩ ?_
    rintro z ⟨hzcl, hzC⟩
    have hza : a < f z := connectedComponentIn_subset {y | a < f y} p hzC
    rw [insert_eq, closure_union, closure_singleton] at hzcl
    rcases hzcl with rfl | hzcl
    · exact mem_insert _ W
    · have hle : f z ≤ f p := hclW hzcl
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inr (closure_connectedComponentIn_inter_subset ⟨hzcl, hza, hlt⟩)
      · exact Or.inl (htop z hzcl heq)
  · refine IsPreconnected.subset_connectedComponentIn ?_ (mem_insert p W) ?_
    · exact isPreconnected_connectedComponentIn.subset_closure (subset_insert p W)
        (insert_subset hcl subset_closure)
    · rintro z (rfl | hz)
      · exact hap
      · exact (hWsub hz).1

/-- A point with level boxes is not a local maximum. -/
theorem HasLevelBox.not_isLocalMax {x : X} (h : HasLevelBox f x) : ¬ IsLocalMax f x := by
  intro hmax
  obtain ⟨V, -, hxV, hVN, -, hcl⟩ := h {y | f y ≤ f x} hmax
  have h1 : V ∩ {y | f x < f y} = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hy => hVN hy
  have h2 := hcl ⟨subset_closure hxV, le_refl (f x)⟩
  rw [h1, closure_empty] at h2
  exact h2

/-- **A component of a superlevel set contains a critical point.**  If every point off the set
`P` has level boxes for the continuous function `f` on a compact space, every nonempty component
of a superlevel set of `f` meets `P`. -/
theorem connectedComponentIn_inter_nonempty_of_hasLevelBox [CompactSpace X]
    [LocallyConnectedSpace X] (hf : Continuous f) {P : Set X}
    (hbox : ∀ x, x ∉ P → HasLevelBox f x) {a : ℝ} {w : X} (haw : a < f w) :
    (connectedComponentIn {y | a < f y} w ∩ P).Nonempty := by
  set B : Set X := connectedComponentIn {y | a < f y} w with hB
  have hBo : IsOpen B := (isOpen_lt continuous_const hf).connectedComponentIn
  have hwB : w ∈ B := mem_connectedComponentIn haw
  obtain ⟨z, hz, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn
    ⟨w, subset_closure hwB⟩ hf.continuousOn
  have hfz : a < f z := lt_of_lt_of_le haw (hmax (subset_closure hwB))
  have hzB : z ∈ B := closure_connectedComponentIn_inter_subset ⟨hz, hfz⟩
  refine ⟨z, hzB, ?_⟩
  by_contra hzP
  refine (hbox z hzP).not_isLocalMax ?_
  filter_upwards [hBo.mem_nhds hzB] with y hy using hmax (subset_closure hy)

/-- **The punctured cap is a slab component.**  Let `p` be a punctured maximum of `f` and `B`
the component of `p` in a superlevel set.  If `f` is smaller than `f p` on the rest of `B`, then
`B` without `p` is a component of the slab below the level of `p`. -/
theorem connectedComponentIn_slab_eq_sdiff_singleton [T1Space X] {a : ℝ} {w p : X}
    (hp : IsPuncturedMax f p) (hfo : IsOpen {y | a < f y})
    (hmax : ∀ y ∈ connectedComponentIn {y | a < f y} p, y ≠ p → f y < f p)
    (hw : w ∈ connectedComponentIn {y | a < f y} p) (hwp : w ≠ p) :
    connectedComponentIn {y | a < f y ∧ f y < f p} w =
      connectedComponentIn {y | a < f y} p \ {p} := by
  set B : Set X := connectedComponentIn {y | a < f y} p with hB
  have hBsub : B ⊆ {y | a < f y} := connectedComponentIn_subset _ _
  have hBpre : IsPreconnected B := isPreconnected_connectedComponentIn
  have hap : a < f p := by
    by_contra h
    rw [hB, connectedComponentIn_eq_empty (show p ∉ {y | a < f y} from h)] at hw
    exact hw
  have hpB : p ∈ B := mem_connectedComponentIn hap
  obtain ⟨V, hVo, hpV, hVN, hVpre, -⟩ := hp {y | a < f y} (hfo.mem_nhds hap)
  -- the punctured neighbourhood lies in `B`
  have hVB : V \ {p} ⊆ B := by
    intro z hz
    by_contra hzB
    -- the neighbourhood `V` itself is preconnected
    have hpre : IsPreconnected (insert p (V \ {p})) := by
      by_cases hne : (V \ {p}).Nonempty
      · refine hVpre.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
        -- `p` is in the closure of the punctured neighbourhood, or `{p}` is open
        by_contra hpcl
        obtain ⟨z₀, hz₀⟩ := hne
        have hopen : IsOpen ({p} : Set X) := by
          have h1 : ({p} : Set X) = V ∩ (closure (V \ {p}))ᶜ := by
            ext y
            constructor
            · rintro rfl
              exact ⟨hpV, hpcl⟩
            · rintro ⟨hyV, hycl⟩
              by_contra hyp
              exact hycl (subset_closure ⟨hyV, hyp⟩)
          rw [h1]
          exact hVo.inter isClosed_closure.isOpen_compl
        have h2 := hBpre {p} {p}ᶜ hopen isOpen_compl_singleton
          (fun y _ => by
            by_cases hy : y = p
            · exact Or.inl hy
            · exact Or.inr hy)
          ⟨p, hpB, rfl⟩ ⟨w, hw, hwp⟩
        obtain ⟨y, -, hy1, hy2⟩ := h2
        exact hy2 hy1
      · rw [not_nonempty_iff_eq_empty.1 hne]
        simpa using isPreconnected_singleton
    have h3 : insert p (V \ {p}) ⊆ B :=
      hpre.subset_connectedComponentIn (mem_insert _ _) (by
        rintro y (rfl | hy)
        · exact hap
        · exact hVN hy.1)
    exact hzB (h3 (Or.inr hz))
  -- the punctured component is preconnected
  have hEpre : IsPreconnected (B \ {p}) := by
    intro u v hu hv huv hEu hEv
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : ∀ u v : Set X, IsOpen u → IsOpen v → B \ {p} ⊆ u ∪ v → (B \ {p} ∩ v).Nonempty →
        B \ {p} ∩ (u ∩ v) = ∅ → V \ {p} ⊆ u → False := by
      intro u v hu hv huv hEv hne hQu
      obtain ⟨z, hzB, hzu, hzv⟩ := hBpre (u ∪ V) (v ∩ {p}ᶜ) (hu.union hVo)
        (hv.inter isOpen_compl_singleton)
        (fun y hy => by
          by_cases hyp : y = p
          · exact Or.inl (Or.inr (hyp ▸ hpV))
          · rcases huv ⟨hy, hyp⟩ with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨h, hyp⟩)
        ⟨p, hpB, Or.inr hpV⟩
        (by
          obtain ⟨y, hy, hyv⟩ := hEv
          exact ⟨y, hy.1, hyv, hy.2⟩)
      have hzE : z ∈ B \ {p} := ⟨hzB, hzv.2⟩
      have hzu' : z ∈ u := by
        rcases hzu with h | h
        · exact h
        · exact hQu ⟨h, hzv.2⟩
      have : z ∈ B \ {p} ∩ (u ∩ v) := ⟨hzE, hzu', hzv.1⟩
      rw [hne] at this
      exact this
    by_cases hQ : (V \ {p} ∩ u).Nonempty
    · by_cases hQ' : (V \ {p} ∩ v).Nonempty
      · obtain ⟨z, hz, hzuv⟩ := hVpre u v hu hv (fun y hy => huv ⟨hVB hy, hy.2⟩) hQ hQ'
        have : z ∈ B \ {p} ∩ (u ∩ v) := ⟨⟨hVB hz, hz.2⟩, hzuv⟩
        rw [hne] at this
        exact this
      · refine hsub u v hu hv huv hEv hne fun z hz => ?_
        rcases huv ⟨hVB hz, hz.2⟩ with h | h
        · exact h
        · exact absurd ⟨z, hz, h⟩ hQ'
    · refine hsub v u hv hu (by rwa [union_comm]) hEu (by rwa [inter_comm v u]) fun z hz => ?_
      rcases huv ⟨hVB hz, hz.2⟩ with h | h
      · exact absurd ⟨z, hz, h⟩ hQ
      · exact h
  apply Subset.antisymm
  · intro z hz
    have hz' : a < f z ∧ f z < f p :=
      connectedComponentIn_subset {y | a < f y ∧ f y < f p} w hz
    refine ⟨?_, fun hzp => ?_⟩
    · have h1 : z ∈ connectedComponentIn {y | a < f y} w :=
        connectedComponentIn_mono w (fun y (hy : a < f y ∧ f y < f p) => hy.1) hz
      rwa [← connectedComponentIn_eq hw] at h1
    · rw [mem_singleton_iff.1 hzp] at hz'
      exact lt_irrefl _ hz'.2
  · exact hEpre.subset_connectedComponentIn ⟨hw, hwp⟩
      fun y hy => (⟨hBsub hy.1, hmax y hy.1 hy.2⟩ : a < f y ∧ f y < f p)

/-- **The frontier of a cap is connected.**  Let `p` be a punctured maximum of a continuous
function `f` on a compact Hausdorff locally connected space and `B` the component of `p` in the
superlevel set `{a < f}`.  If every other point of `B` has level boxes for `f` and for `-f`,
the closure of `B` meets the level `a` in a preconnected set. -/
theorem isPreconnected_closure_connectedComponentIn_inter_of_isPuncturedMax [CompactSpace X]
    [T2Space X] [LocallyConnectedSpace X] (hf : Continuous f) {a : ℝ} {p : X}
    (hp : IsPuncturedMax f p)
    (hbox : ∀ x ∈ connectedComponentIn {y | a < f y} p, x ≠ p →
      HasLevelBox f x ∧ HasLevelBox (fun y => -f y) x) :
    IsPreconnected (closure (connectedComponentIn {y | a < f y} p) ∩ {y | f y = a}) := by
  set B : Set X := connectedComponentIn {y | a < f y} p with hB
  have hfo : IsOpen {y | a < f y} := isOpen_lt continuous_const hf
  have hBo : IsOpen B := hfo.connectedComponentIn
  by_cases hap : a < f p
  swap
  · rw [hB, connectedComponentIn_eq_empty (show p ∉ {y | a < f y} from hap), closure_empty,
      empty_inter]
    exact isPreconnected_empty
  have hpB : p ∈ B := mem_connectedComponentIn hap
  -- `p` is the strict maximum of `f` on `B`
  obtain ⟨z, hz, hzmax⟩ := isClosed_closure.isCompact.exists_isMaxOn
    ⟨p, subset_closure hpB⟩ hf.continuousOn
  have hlocal : ∀ y ∈ B, f z ≤ f y → y = p := by
    intro y hy hzy
    by_contra hyp
    refine (hbox y hy hyp).1.not_isLocalMax ?_
    filter_upwards [hBo.mem_nhds hy] with x hx using (hzmax (subset_closure hx)).trans hzy
  have hzB : z ∈ B := closure_connectedComponentIn_inter_subset
    ⟨hz, lt_of_lt_of_le hap (hzmax (subset_closure hpB))⟩
  have hzp : z = p := hlocal z hzB le_rfl
  have hmax : ∀ y ∈ B, y ≠ p → f y < f p := by
    intro y hy hyp
    by_contra hle
    exact hyp (hlocal y hy (hzp ▸ not_lt.1 hle))
  by_cases hBp : B ⊆ {p}
  · have h1 : closure B ∩ {y | f y = a} = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hy hya
      have h2 : y ∈ ({p} : Set X) := closure_minimal hBp isClosed_singleton hy
      rw [mem_singleton_iff.1 h2] at hya
      exact lt_irrefl _ (hya ▸ hap)
    rw [h1]
    exact isPreconnected_empty
  obtain ⟨w, hwB, hwp⟩ := not_subset.1 hBp
  have hwp' : w ≠ p := hwp
  have hE := connectedComponentIn_slab_eq_sdiff_singleton hp hfo hmax hwB hwp'
  -- the slab of `-f`
  have hset : {y | -f p < -f y ∧ -f y < -a} = {y | a < f y ∧ f y < f p} := by
    ext y
    simp only [mem_ofPred_eq, neg_lt_neg_iff]
    exact and_comm
  have h1 := isPreconnected_closure_connectedComponentIn_inter (f := fun y => -f y) hf.neg
    (a := -f p) (b := -a) (w := w) (by
      intro x hx
      rw [hset, hE] at hx
      exact (hbox x hx.1 hx.2).2)
  rw [hset, hE] at h1
  have h2 : closure B ∩ {y | f y = a} = closure (B \ {p}) ∩ {y | -f y = -a} := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, neg_inj]
    refine ⟨fun ⟨hy, hya⟩ => ⟨?_, hya⟩, fun ⟨hy, hya⟩ => ⟨closure_mono sdiff_subset hy, hya⟩⟩
    have hyp : y ≠ p := by
      rintro rfl
      exact lt_irrefl _ (hya ▸ hap)
    refine mem_closure_iff.2 fun o ho hyo => ?_
    obtain ⟨x, hxo, hxB⟩ := mem_closure_iff.1 hy (o ∩ {p}ᶜ) (ho.inter isOpen_compl_singleton)
      ⟨hyo, hyp⟩
    exact ⟨x, hxo.1, hxB, hxo.2⟩
  rw [h2]
  exact h1
