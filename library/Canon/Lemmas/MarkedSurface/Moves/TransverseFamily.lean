/-
Transverse arcs for a finite family of closed subsets of the plane.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost
import Canon.Lemmas.MarkedSurface.GeneralPosition.TransverseArc
import Canon.Lemmas.MarkedSurface.Numbering.Sweep
import Canon.Lemmas.Jordan.ArcChain

/-!
# Transverse arcs for a finite family of closed sets

Let `A i` be finitely many closed subsets of the plane, each of which is a line or a cross in a
planar chart at its points in a connected open set `Ω`.  Two points of `Ω` off all the members
are joined in `Ω` by an arc which meets each member in finitely many points, at each of which the
arc and the member cross.  Nothing is assumed on the position of the members with respect to each
other.

The arc is found off the *wild* points of the family.  The family is *tame* at a point
(`MarkedSurface.IsTameAt`) if each member through the point is a line there and any two members
through the point agree near it.  The tame points form an open set, on which the union of the
members is locally a line, so that the transverse arc for one closed set
(`MarkedSurface.exists_isArc_transverse`) applies in a connected component of that open set.
That the two given points lie in one component is shown by induction on the number of members:
an arc for all members but one, off their wild points, meets the wild points of the whole family
in finitely many points, around each of which there is a way through tame points.

## Main results

* `MarkedSurface.IsTameAt.eventually`: the tame points of a finite family of closed sets form an
  open set.
* `IsPreconnected.mem_connectedComponentIn_of_forall_exists_nhds`: rerouting a connected set at
  the points where it leaves a set `W`.
* `MarkedSurface.exists_isArc_forall_isTameAt`: the transverse arc through tame points.
* `MarkedSurface.exists_isArc_transverse_family`: the transverse arc, off a finite set.
-/

open Set Filter Topology Metric

/-- A compact set each point of which has a neighbourhood without another point of the set is
finite. -/
theorem IsCompact.finite_of_forall_eventually_eq {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, y ∈ s → y = x) : s.Finite := by
  obtain ⟨t, ht⟩ := hs.elim_nhds_subcover' (fun x _ => {y | y ∈ s → y = x}) h
  refine (t.finite_toSet.image Subtype.val).subset fun q hq => ?_
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (ht hq)
  exact ⟨x, hx, (hqx hq).symm⟩

/-- Each point of a preconnected set with at least two points, in a `T₁` space, is a limit of
points of the set outside a given finite set. -/
theorem IsPreconnected.subset_closure_diff_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    {s E : Set X} (hs : IsPreconnected s) (hnt : s.Nontrivial) (hE : E.Finite) :
    s ⊆ closure (s \ E) := by
  intro p hp
  rw [_root_.mem_closure_iff]
  intro o ho hpo
  obtain ⟨q, hq, hqp⟩ := hnt.exists_ne p
  have ho' : IsOpen (o ∩ (E \ {p})ᶜ) := ho.inter (hE.subset sdiff_subset).isClosed.isOpen_compl
  obtain ⟨x, hxs, hxo, hxp⟩ := hs (o ∩ (E \ {p})ᶜ) {p}ᶜ ho' isOpen_compl_singleton
    (fun x _ => (em (x = p)).elim (fun h => Or.inl (h.symm ▸ ⟨hpo, fun h' => h'.2 rfl⟩)) Or.inr)
    ⟨p, hp, hpo, fun h' => h'.2 rfl⟩ ⟨q, hq, hqp⟩
  exact ⟨x, hxo.1, hxs, fun hxE => hxo.2 ⟨hxE, hxp⟩⟩

/-- Rerouting.  Let `Γ` be a preconnected set, each point of which is a limit of points of
`Γ ∩ W` and has a neighbourhood in which the points of `Γ ∩ W` lie in one preconnected subset of
`W`.  Then any two points of `Γ ∩ W` lie in one connected component of `W`. -/
theorem IsPreconnected.mem_connectedComponentIn_of_forall_exists_nhds {X : Type*}
    [TopologicalSpace X] {Γ W : Set X} (hΓ : IsPreconnected Γ) (hdense : Γ ⊆ closure (Γ ∩ W))
    (hloc : ∀ p ∈ Γ, ∃ N ∈ 𝓝 p, ∃ Q ⊆ W, IsPreconnected Q ∧ N ∩ (Γ ∩ W) ⊆ Q) {a b : X}
    (ha : a ∈ Γ ∩ W) (hb : b ∈ Γ ∩ W) : b ∈ _root_.connectedComponentIn W a := by
  set C := _root_.connectedComponentIn W a with hC
  -- a preconnected subset of `W` that meets the component lies in it
  have hQ : ∀ Q ⊆ W, IsPreconnected Q → (Q ∩ C).Nonempty → Q ⊆ C := by
    rintro Q hQW hQ ⟨y, hyQ, hyC⟩
    rw [hC, connectedComponentIn_eq hyC]
    exact hQ.subset_connectedComponentIn hyQ hQW
  by_contra hbC
  have hu : IsOpen {x | ∀ᶠ y in 𝓝 x, y ∈ Γ ∩ W → y ∈ C} := isOpen_setOfPred_eventually_nhds
  have hv : IsOpen {x | ∀ᶠ y in 𝓝 x, y ∈ Γ ∩ W → y ∉ C} := isOpen_setOfPred_eventually_nhds
  have hcover : Γ ⊆ {x | ∀ᶠ y in 𝓝 x, y ∈ Γ ∩ W → y ∈ C} ∪
      {x | ∀ᶠ y in 𝓝 x, y ∈ Γ ∩ W → y ∉ C} := by
    intro p hp
    obtain ⟨N, hN, Q, hQW, hQc, hNQ⟩ := hloc p hp
    by_cases hne : (Q ∩ C).Nonempty
    · left
      filter_upwards [hN] with y hy hyΓ using hQ Q hQW hQc hne (hNQ ⟨hy, hyΓ⟩)
    · right
      filter_upwards [hN] with y hy hyΓ hyC using hne ⟨y, hNQ ⟨hy, hyΓ⟩, hyC⟩
  have hau : a ∈ {x | ∀ᶠ y in 𝓝 x, y ∈ Γ ∩ W → y ∈ C} := by
    rcases hcover ha.1 with h | h
    · exact h
    · exact absurd (mem_connectedComponentIn ha.2) (h.self_of_nhds ha)
  have hbv : b ∈ {x | ∀ᶠ y in 𝓝 x, y ∈ Γ ∩ W → y ∉ C} := by
    rcases hcover hb.1 with h | h
    · exact absurd (h.self_of_nhds hb) hbC
    · exact h
  obtain ⟨x, hxΓ, hxu, hxv⟩ := hΓ _ _ hu hv hcover ⟨a, ha.1, hau⟩ ⟨b, hb.1, hbv⟩
  have hfreq : ∃ᶠ y in 𝓝 x, y ∈ Γ ∩ W := mem_closure_iff_frequently.1 (hdense hxΓ)
  exact hfreq ((hxu.and hxv).mono fun y hy hyΓ => hy.2 hyΓ (hy.1 hyΓ))

namespace MarkedSurface

/-- An open connected subset of the plane stays connected when finitely many points are
removed. -/
theorem isPreconnected_diff_of_finite {Ω F : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hF : F.Finite) : IsPreconnected (Ω \ F) := by
  refine isPreconnected_of_forall_pair fun x hx y hy =>
    ⟨connectedComponentIn (Ω \ F) x, connectedComponentIn_subset _ _,
      mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
  refine hc.mem_connectedComponentIn_of_forall_exists_nhds ?_ ?_ ⟨hx.1, hx⟩ ⟨hy.1, hy⟩
  · rw [inter_eq_self_of_subset_right sdiff_subset]
    exact (hF.countable.dense_compl ℝ).open_subset_closure_inter hΩ
  · intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ p hp
    refine ⟨ball p r, ball_mem_nhds p hr, ball p r \ F, sdiff_subset_sdiff_left hball, ?_,
      fun z hz => ⟨hz.1, hz.2.2.2⟩⟩
    refine isPreconnected_diff_finite (convex_ball p r) (fun u hu v hv _ => ?_) hF
    rw [isOpen_ball.interior_eq]
    exact (convex_ball p r).midpoint_mem hu hv

section Charts

variable {X : Type*} [TopologicalSpace X]

/-- The points at which a set is a line in a planar chart form a relatively open subset of the
set. -/
theorem PlanarAt.eventually_line {K : Set X} {p : X} (h : PlanarAt K p {w | w.im = 0}) :
    ∀ᶠ q in 𝓝 p, q ∈ K → PlanarAt K q {w | w.im = 0} := by
  obtain ⟨e, he, -, heK⟩ := h
  rw [image_inter_source_eq_iff] at heK
  filter_upwards [e.open_source.mem_nhds he] with q hq hqK
  have him : (e q).im = 0 := (heK q hq).1 hqK
  obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hq isOpen_univ (mem_univ _)
    (Homeomorph.addRight (-(e q))) (K := K) (A := {w : ℂ | w.im = 0}) fun y hy _ => by
      rw [heK y hy]
      change (e y).im = 0 ↔ (e y + -(e q)).im = 0
      simp [him]
  exact ⟨e', h1, h2.trans (add_neg_cancel (e q)), h3⟩

/-- Near a point at which a set is a cross in a planar chart, the set is a line in a planar chart
at its other points. -/
theorem PlanarAt.eventually_line_of_cross {K : Set X} {p : X} (h : PlanarAt K p cross) :
    ∀ᶠ q in 𝓝 p, q ∈ K → q ≠ p → PlanarAt K q {w | w.im = 0} := by
  obtain ⟨e, he, he0, heK⟩ := h
  filter_upwards [e.open_source.mem_nhds he] with q hq hqK hqp
  exact planarAt_line_of_cross e heK hq hqK fun h0 => hqp (e.injOn hq he (h0.trans he0.symm))

/-- A planar chart for `K` at `p` is one for every set that agrees with `K` near `p`. -/
theorem PlanarAt.congr_of_eventually {K K' : Set X} {p : X} {A : Set ℂ} (h : PlanarAt K p A)
    (hK : ∀ᶠ x in 𝓝 p, (x ∈ K ↔ x ∈ K')) : PlanarAt K' p A := by
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hK
  refine h.of_inter_eq hUo hpU ?_
  ext x
  exact ⟨fun hx => ⟨(hU x hx.2).1 hx.1, hx.2⟩, fun hx => ⟨(hU x hx.2).2 hx.1, hx.2⟩⟩

/-- If `K` and `A` cross at `x`, then `K` crosses at `x` every set that agrees with `A` near
`x`. -/
theorem CrossesAt.congr_of_eventually {K A A' : Set X} {x : X} (h : CrossesAt K A x)
    (hA : ∀ᶠ y in 𝓝 x, (y ∈ A ↔ y ∈ A')) : CrossesAt K A' x := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hA
  refine h.of_inter_eq hUo hxU rfl ?_
  ext y
  exact ⟨fun hy => ⟨(hU y hy.2).1 hy.1, hy.2⟩, fun hy => ⟨(hU y hy.2).2 hy.1, hy.2⟩⟩

/-- Two sets that cross at a point have no other common point near it. -/
theorem CrossesAt.eventually_eq {K A : Set X} {x : X} (h : CrossesAt K A x) :
    ∀ᶠ y in 𝓝 x, y ∈ K → y ∈ A → y = x := by
  obtain ⟨e, hx, hx0, hK, hA⟩ := h
  rw [image_inter_source_eq_iff] at hK hA
  filter_upwards [e.open_source.mem_nhds hx] with y hy hyK hyA
  refine e.injOn hy hx ?_
  rw [hx0]
  exact Complex.ext ((hA y hy).1 hyA) ((hK y hy).1 hyK)

/-- A closed set which is a line or a cross in a planar chart at each of its points in `Ω` is a
line at all but finitely many of its points in a compact subset of `Ω`. -/
theorem finite_inter_setOf_not_planarAt_line {B Ω Γ : Set X} (hB : IsClosed B)
    (hloc : ∀ z ∈ B, z ∈ Ω → PlanarAt B z {w | w.im = 0} ∨ PlanarAt B z cross)
    (hΓ : IsCompact Γ) (hΓΩ : Γ ⊆ Ω) :
    (Γ ∩ {z | z ∈ B ∧ ¬ PlanarAt B z {w | w.im = 0}}).Finite := by
  have hcl : IsClosed {z | z ∈ B ∧ ¬ PlanarAt B z {w | w.im = 0}} := by
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro z hz
    by_cases hzB : z ∈ B
    · have hline : PlanarAt B z {w | w.im = 0} := by_contra fun h => hz ⟨hzB, h⟩
      exact hline.eventually_line.mono fun q hq hqN => hqN.2 (hq hqN.1)
    · filter_upwards [hB.isOpen_compl.mem_nhds hzB] with q hq hqN using hq hqN.1
  refine (hΓ.inter_right hcl).finite_of_forall_eventually_eq fun z hz => ?_
  have hcross : PlanarAt B z cross := (hloc z hz.2.1 (hΓΩ hz.1)).resolve_left hz.2.2
  exact hcross.eventually_line_of_cross.mono fun q hq hqS =>
    by_contra fun hne => hqS.2.2 (hq hqS.2.1 hne)

end Charts

/-! ### Tame points of a family of sets -/

section Tame

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*}

/-- The family `A` of sets is *tame* at the point `z`: each member through `z` is a line in a
planar chart at `z`, and any two members through `z` agree on a neighbourhood of `z`. -/
def IsTameAt (A : ι → Set X) (z : X) : Prop :=
  ∀ i, z ∈ A i → PlanarAt (A i) z {w | w.im = 0} ∧
    ∀ j, z ∈ A j → ∀ᶠ x in 𝓝 z, (x ∈ A i ↔ x ∈ A j)

/-- Tameness does not depend on the indexing of the family. -/
theorem isTameAt_comp_equiv (e : κ ≃ ι) {A : ι → Set X} {z : X} :
    IsTameAt (fun k => A (e k)) z ↔ IsTameAt A z := by
  refine ⟨fun h i hi => ?_, fun h k hk => ⟨(h (e k) hk).1, fun l hl => (h (e k) hk).2 (e l) hl⟩⟩
  obtain ⟨k, rfl⟩ := e.surjective i
  refine ⟨(h k hi).1, fun j hj => ?_⟩
  obtain ⟨l, rfl⟩ := e.surjective j
  exact (h k hi).2 l hj

/-- A family with one more member is tame at a point if and only if the old members are, the new
member through the point is a line there and agrees near the point with the old members through
it. -/
theorem isTameAt_option_iff {A : Option ι → Set X} {z : X} :
    IsTameAt A z ↔ IsTameAt (fun i => A (some i)) z ∧ (z ∈ A none →
      PlanarAt (A none) z {w | w.im = 0} ∧
        ∀ j, z ∈ A (some j) → ∀ᶠ x in 𝓝 z, (x ∈ A none ↔ x ∈ A (some j))) := by
  constructor
  · intro h
    exact ⟨fun i hi => ⟨(h (some i) hi).1, fun j hj => (h (some i) hi).2 (some j) hj⟩,
      fun hn => ⟨(h none hn).1, fun j hj => (h none hn).2 (some j) hj⟩⟩
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | none =>
      refine ⟨(h2 hi).1, fun j hj => ?_⟩
      cases j with
      | none => exact Eventually.of_forall fun x => Iff.rfl
      | some j => exact (h2 hi).2 j hj
    | some i =>
      refine ⟨(h1 i hi).1, fun j hj => ?_⟩
      cases j with
      | none => exact ((h2 hj).2 i hi).mono fun x hx => hx.symm
      | some j => exact (h1 i hi).2 j hj

variable [Finite ι] {A : ι → Set X}

/-- The tame points of a finite family of closed sets form an open set. -/
theorem IsTameAt.eventually (hA : ∀ i, IsClosed (A i)) {z : X} (h : IsTameAt A z) :
    ∀ᶠ y in 𝓝 z, IsTameAt A y := by
  have key : ∀ᶠ y in 𝓝 z, ∀ i, (z ∉ A i → y ∉ A i) ∧
      (z ∈ A i → (y ∈ A i → PlanarAt (A i) y {w | w.im = 0}) ∧
        ∀ j, z ∈ A j → ∀ᶠ x in 𝓝 y, (x ∈ A i ↔ x ∈ A j)) := by
    rw [eventually_all]
    intro i
    by_cases hi : z ∈ A i
    · have h2 : ∀ᶠ y in 𝓝 z, ∀ j, z ∈ A j → ∀ᶠ x in 𝓝 y, (x ∈ A i ↔ x ∈ A j) := by
        rw [eventually_all]
        intro j
        by_cases hj : z ∈ A j
        · filter_upwards [eventually_eventually_nhds.2 ((h i hi).2 j hj)] with y hy _ using hy
        · exact Eventually.of_forall fun y hj' => absurd hj' hj
      filter_upwards [(h i hi).1.eventually_line, h2] with y hy1 hy2
      exact ⟨fun hi' => absurd hi hi', fun _ => ⟨hy1, hy2⟩⟩
    · filter_upwards [(hA i).isOpen_compl.mem_nhds hi] with y hy
      exact ⟨fun _ => hy, fun hi' => absurd hi' hi⟩
  filter_upwards [key] with y hy i hi
  have hzi : z ∈ A i := by_contra fun hzi => (hy i).1 hzi hi
  refine ⟨((hy i).2 hzi).1 hi, fun j hj => ?_⟩
  have hzj : z ∈ A j := by_contra fun hzj => (hy j).1 hzj hj
  exact ((hy i).2 hzi).2 j hzj

/-- Near a tame point of a finite family of closed sets, the union of the family agrees with
each member through the point. -/
theorem IsTameAt.eventually_mem_iff_mem_iUnion (hA : ∀ i, IsClosed (A i)) {z : X}
    (h : IsTameAt A z) {i : ι} (hi : z ∈ A i) : ∀ᶠ x in 𝓝 z, (x ∈ A i ↔ x ∈ ⋃ j, A j) := by
  have key : ∀ᶠ x in 𝓝 z, ∀ j, x ∈ A j → x ∈ A i := by
    rw [eventually_all]
    intro j
    by_cases hj : z ∈ A j
    · filter_upwards [(h i hi).2 j hj] with x hx using hx.2
    · filter_upwards [(hA j).isOpen_compl.mem_nhds hj] with x hx hx' using absurd hx' hx
  filter_upwards [key] with x hx
  refine ⟨fun hxi => mem_iUnion.2 ⟨i, hxi⟩, fun hxu => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hxu
  exact hx j hj

end Tame

/-! ### The transverse arc -/

section Plane

/-- The tame points of a finite family of closed sets in an open set form an open set. -/
theorem isOpen_inter_setOf_isTameAt {ι : Type*} [Finite ι] {A : ι → Set ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hA : ∀ i, IsClosed (A i)) : IsOpen (Ω ∩ {z | IsTameAt A z}) := by
  rw [isOpen_iff_eventually]
  intro z hz
  filter_upwards [hΩ.mem_nhds hz.1, hz.2.eventually hA] with y hy1 hy2 using ⟨hy1, hy2⟩

/-- The way around a wild point.  Let `Γ ⊆ Ω` consist of tame points of the family of the old
members `A (some j)` and cross each old member at its points on it, and let the new member
`A none` be a line or a cross at its points in `Ω`.  Then each point `p` of `Γ` has a
neighbourhood in which the tame points of the whole family on `Γ` lie in one preconnected set of
tame points in `Ω`: a disc of tame points if `p` is tame; a punctured disc if `p` is on no old
member; and otherwise, in the chart in which `Γ` and the old member through `p` are the two
axes, the two open half discs on the sides of the old member and a small disc around a tame
point of the old member. -/
theorem exists_isPreconnected_bypass {α : Type*} [Finite α] {A : Option α → Set ℂ} {Ω Γ : Set ℂ}
    (hΩ : IsOpen Ω) (hA : ∀ i, IsClosed (A i))
    (hloc : ∀ z ∈ A none, z ∈ Ω → PlanarAt (A none) z {w | w.im = 0} ∨ PlanarAt (A none) z cross)
    (hΓΩ : Γ ⊆ Ω) (htame : ∀ z ∈ Γ, IsTameAt (fun j => A (some j)) z)
    (hcross : ∀ j, ∀ z ∈ Γ ∩ A (some j), CrossesAt Γ (A (some j)) z) {p : ℂ} (hp : p ∈ Γ) :
    ∃ N ∈ 𝓝 p, ∃ Q ⊆ Ω ∩ {z | IsTameAt A z}, IsPreconnected Q ∧
      N ∩ (Γ ∩ (Ω ∩ {z | IsTameAt A z})) ⊆ Q := by
  have hWo : IsOpen (Ω ∩ {z | IsTameAt A z}) := isOpen_inter_setOf_isTameAt hΩ hA
  by_cases hpW : p ∈ Ω ∩ {z | IsTameAt A z}
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hWo p hpW
    exact ⟨ball p r, ball_mem_nhds p hr, ball p r, hball, (convex_ball p r).isPreconnected,
      fun z hz => hz.1⟩
  -- `p` is wild, so it lies on the new member
  have hpB : p ∈ A none := by
    by_contra hpB
    exact hpW ⟨hΓΩ hp, isTameAt_option_iff.2 ⟨htame p hp, fun h => absurd h hpB⟩⟩
  -- near `p` the old members are tame and the new one is a line off `p`
  have hE : ∀ᶠ x in 𝓝 p, x ∈ Ω ∧ IsTameAt (fun j => A (some j)) x ∧
      (x ∈ A none → x ≠ p → PlanarAt (A none) x {w | w.im = 0}) ∧
      ∀ j, p ∉ A (some j) → x ∉ A (some j) := by
    have h3 : ∀ᶠ x in 𝓝 p, x ∈ A none → x ≠ p → PlanarAt (A none) x {w | w.im = 0} := by
      rcases hloc p hpB (hΓΩ hp) with h | h
      · exact h.eventually_line.mono fun x hx hxB _ => hx hxB
      · exact h.eventually_line_of_cross
    have h4 : ∀ᶠ x in 𝓝 p, ∀ j, p ∉ A (some j) → x ∉ A (some j) := by
      rw [eventually_all]
      intro j
      by_cases hj : p ∈ A (some j)
      · exact Eventually.of_forall fun x hj' => absurd hj hj'
      · filter_upwards [(hA (some j)).isOpen_compl.mem_nhds hj] with x hx _ using hx
    filter_upwards [hΩ.mem_nhds (hΓΩ hp), (htame p hp).eventually fun j => hA (some j), h3, h4]
      with x h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  by_cases hi : ∃ i, p ∈ A (some i)
  swap
  · -- `p` is on no old member: a punctured disc
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hE
    refine ⟨ball p r, ball_mem_nhds p hr, ball p r \ {p}, ?_, ?_,
      fun z hz => ⟨hz.1, fun hzp => hpW (hzp ▸ hz.2.2)⟩⟩
    · rintro x ⟨hx, hxp⟩
      obtain ⟨h1, h2, h3, h4⟩ := hball x hx
      exact ⟨h1, isTameAt_option_iff.2 ⟨h2, fun hxB =>
        ⟨h3 hxB hxp, fun j hj => absurd hj (h4 j fun hpj => hi ⟨j, hpj⟩)⟩⟩⟩
    · refine isPreconnected_diff_finite (convex_ball p r) (fun u hu v hv _ => ?_)
        (finite_singleton p)
      rw [isOpen_ball.interior_eq]
      exact (convex_ball p r).midpoint_mem hu hv
  -- `p` is on an old member, which `Γ` crosses there
  obtain ⟨i, hi⟩ := hi
  obtain ⟨e, hpe, he0, heΓ, heA⟩ := hcross i p ⟨hp, hi⟩
  rw [image_inter_source_eq_iff] at heΓ heA
  have h5 : ∀ᶠ x in 𝓝 p, ∀ j, p ∈ A (some j) → (x ∈ A (some j) ↔ x ∈ A (some i)) := by
    rw [eventually_all]
    intro j
    by_cases hj : p ∈ A (some j)
    · filter_upwards [((htame p hp) j hj).2 i hi] with x hx _ using hx
    · exact Eventually.of_forall fun x hj' => absurd hj' hj
  obtain ⟨G, hG, hGo, hpG⟩ :=
    _root_.eventually_nhds_iff.1 ((hE.and h5).and (e.open_source.mem_nhds hpe))
  have hGs : G ⊆ e.source := fun x hx => (hG x hx).2
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 (e.isOpen_image_of_subset_source hGo hGs) 0 ⟨p, hpG, he0⟩
  have hsymm : ∀ w ∈ ball (0 : ℂ) r, w ∈ e.target ∧ e.symm w ∈ G ∧ e (e.symm w) = w := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hball hw
    exact ⟨e.map_source (hGs hx), by rwa [e.left_inv (hGs hx)], by rw [e.left_inv (hGs hx)]⟩
  -- the points of `G` off the old member through `p`, other than `p`, are tame
  have htame' : ∀ x ∈ G, x ∉ A (some i) → x ≠ p → x ∈ Ω ∩ {z | IsTameAt A z} := by
    intro x hx hxi hxp
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, -⟩ := hG x hx
    refine ⟨h1, isTameAt_option_iff.2 ⟨h2, fun hxB => ⟨h3 hxB hxp, fun j hj => ?_⟩⟩⟩
    have hpj : p ∈ A (some j) := by_contra fun hpj => h4 j hpj hj
    exact absurd ((h5 j hpj).1 hj) hxi
  -- a point of `G` near which the new member, if it passes through it, agrees with the old
  -- member through `p`, is tame
  have htame'' : ∀ x ∈ G, (x ∈ A none → x ≠ p ∧ ∀ᶠ y in 𝓝 x, (y ∈ A none ↔ y ∈ A (some i))) →
      x ∈ Ω ∩ {z | IsTameAt A z} := by
    intro x hx hxB
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, -⟩ := hG x hx
    refine ⟨h1, isTameAt_option_iff.2 ⟨h2, fun hB => ⟨h3 hB (hxB hB).1, fun j hj => ?_⟩⟩⟩
    have hpj : p ∈ A (some j) := by_contra fun hpj => h4 j hpj hj
    have h6 : ∀ᶠ y in 𝓝 x, (y ∈ A (some j) ↔ y ∈ A (some i)) := by
      filter_upwards [hGo.mem_nhds hx] with y hy using (hG y hy).1.2 j hpj
    filter_upwards [(hxB hB).2, h6] with y hy1 hy2 using hy1.trans hy2.symm
  -- the points of the old member through `p` in the chart disc
  set c : ℝ → ℂ := fun t => e.symm (Complex.I * t) with hc
  have hcmem : ∀ t : ℝ, |t| < r → Complex.I * (t : ℂ) ∈ ball (0 : ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff]
    simpa using ht
  have hcG : ∀ t : ℝ, |t| < r → c t ∈ G ∧ c t ∈ A (some i) ∧ e (c t) = Complex.I * t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hsymm _ (hcmem t ht)
    refine ⟨h2, (heA _ (hGs h2)).2 ?_, h3⟩
    rw [h3]
    simp
  -- one of them is tame
  obtain ⟨t₁, ht₁, hw₁⟩ : ∃ t₁ : ℝ, |t₁| < r ∧ c t₁ ∈ Ω ∩ {z | IsTameAt A z} := by
    by_cases hIB : ∀ t : ℝ, |t| < r → c t ∈ A none
    · -- the new member contains them all: it agrees with the old one near any of them
      have hr2 : |r / 2| < r := by
        rw [abs_of_pos (by linarith)]
        linarith
      obtain ⟨h1, h2, h3⟩ := hcG (r / 2) hr2
      refine ⟨r / 2, hr2, htame'' _ h1 fun hB => ?_⟩
      have hne : c (r / 2) ≠ p := by
        intro h
        rw [h, he0] at h3
        have h4 := congrArg Complex.im h3
        simp at h4
        linarith
      refine ⟨hne, ?_⟩
      -- the arc of these points from `c (r / 4)` to `c (3 * r / 4)` lies on the new member
      have hcinj : ∀ s t : ℝ, |s| < r → |t| < r → c s = c t → s = t := by
        intro s t hs ht hst
        have h4 := congrArg e hst
        rw [(hcG s hs).2.2, (hcG t ht).2.2] at h4
        exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h4)
      have habs : ∀ t ∈ Icc (r / 4) (3 * r / 4), |t| < r := fun t ht => by
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have harc : Jordan.IsArc (c '' Icc (r / 4) (3 * r / 4)) (c (r / 4)) (c (3 * r / 4)) :=
        Jordan.IsArc.of_Icc (by linarith)
          (e.continuousOn_symm.comp (f := fun t : ℝ => Complex.I * (t : ℂ)) (by fun_prop)
            fun t ht => (hsymm _ (hcmem t (habs t ht))).1)
          fun s hs t ht hst => hcinj s t (habs s hs) (habs t ht) hst
      obtain ⟨U, hUo, hgU, hUsub⟩ := exists_isOpen_inter_subset_of_isArc harc (K := A none)
        (fun x hx => by
          obtain ⟨t, ht, rfl⟩ := hx
          exact hIB t (habs t ht))
        ⟨r / 2, ⟨by linarith, by linarith⟩, rfl⟩
        (fun h => by linarith [hcinj _ _ hr2 (habs _ ⟨le_rfl, by linarith⟩) h])
        (fun h => by linarith [hcinj _ _ hr2 (habs _ ⟨by linarith, le_rfl⟩) h])
        ((hG _ h1).1.1.2.2.1 hB hne)
      have hN : e.source ∩ e ⁻¹' ball 0 r ∈ 𝓝 (c (r / 2)) :=
        (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hGs h1, by
          rw [mem_preimage, h3]
          exact hcmem _ hr2⟩
      filter_upwards [hUo.mem_nhds hgU, hN] with y hyU hyN
      constructor
      · intro hyB
        obtain ⟨t, ht, rfl⟩ := hUsub ⟨hyB, hyU⟩
        exact (hcG t (habs t ht)).2.1
      · intro hyi
        have hre : (e y).re = 0 := (heA y hyN.1).1 hyi
        have hey : e y = Complex.I * ((e y).im : ℂ) := by
          apply Complex.ext <;> simp [hre]
        have him : |(e y).im| < r :=
          (Complex.abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hyN.2)
        have hy : y = c (e y).im := by
          simp only [hc]
          rw [← hey, e.left_inv hyN.1]
        rw [hy]
        exact hIB _ him
    · -- one of them is not on the new member
      rw [not_forall] at hIB
      obtain ⟨t, hIB⟩ := hIB
      rw [Classical.not_imp] at hIB
      exact ⟨t, hIB.1, htame'' _ (hcG t hIB.1).1 fun hB => absurd hB hIB.2⟩
  -- a small chart disc around the tame point, of tame points
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (Ω ∩ {z | IsTameAt A z}) ∩ ball 0 r) :=
    (e.isOpen_inter_preimage_symm hWo).inter isOpen_ball
  obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1 hopen (Complex.I * t₁)
    ⟨⟨(hsymm _ (hcmem t₁ ht₁)).1, hw₁⟩, hcmem t₁ ht₁⟩
  have hsubt : ball (0 : ℂ) r ⊆ e.target := fun w hw => (hsymm w hw).1
  have hHpc : IsPreconnected (e.symm '' (ball 0 r ∩ {w | 0 < w.re})) :=
    ((convex_ball 0 r).inter (convex_halfSpace_re_gt 0)).isPreconnected.image _
      (e.continuousOn_symm.mono (inter_subset_left.trans hsubt))
  have hHnc : IsPreconnected (e.symm '' (ball 0 r ∩ {w | w.re < 0})) :=
    ((convex_ball 0 r).inter (convex_halfSpace_re_lt 0)).isPreconnected.image _
      (e.continuousOn_symm.mono (inter_subset_left.trans hsubt))
  have hDc : IsPreconnected (e.symm '' ball (Complex.I * t₁) ρ) :=
    (convex_ball _ ρ).isPreconnected.image _
      (e.continuousOn_symm.mono fun w hw => (hρball hw).1.1)
  have hHW : ∀ w ∈ ball (0 : ℂ) r, w.re ≠ 0 → e.symm w ∈ Ω ∩ {z | IsTameAt A z} := by
    intro w hw hre
    obtain ⟨h1, h2, h3⟩ := hsymm w hw
    refine htame' _ h2 (fun hi' => hre ?_) fun hp' => hre ?_
    · have h4 := (heA _ (hGs h2)).1 hi'
      rwa [h3] at h4
    · rw [← h3, hp', he0]
      simp
  have hρp : dist (Complex.I * (t₁ : ℂ) + ((ρ / 2 : ℝ) : ℂ)) (Complex.I * t₁) < ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hρn : dist (Complex.I * (t₁ : ℂ) - ((ρ / 2 : ℝ) : ℂ)) (Complex.I * t₁) < ρ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  refine ⟨e.source ∩ e ⁻¹' ball 0 r, (e.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨hpe, by rw [mem_preimage, he0]; exact mem_ball_self hr⟩,
    e.symm '' (ball 0 r ∩ {w | 0 < w.re}) ∪ e.symm '' ball (Complex.I * t₁) ρ ∪
      e.symm '' (ball 0 r ∩ {w | w.re < 0}), ?_, ?_, ?_⟩
  · rintro x ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
    · exact hHW w hw.1 (ne_of_gt hw.2)
    · exact (hρball hw).1.2
    · exact hHW w hw.1 (ne_of_lt hw.2)
  · refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_ hHpc hDc) hHnc
    · refine ⟨e.symm (Complex.I * (t₁ : ℂ) - ((ρ / 2 : ℝ) : ℂ)), Or.inr ⟨_, hρn, rfl⟩, _,
        ⟨(hρball hρn).2, ?_⟩, rfl⟩
      simp only [mem_ofPred_eq, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      linarith
    · refine ⟨e.symm (Complex.I * (t₁ : ℂ) + ((ρ / 2 : ℝ) : ℂ)), ⟨_, ⟨(hρball hρp).2, ?_⟩, rfl⟩,
        _, hρp, rfl⟩
      simp only [mem_ofPred_eq, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      linarith
  · rintro x ⟨⟨hxs, hxr⟩, hxΓ, hxW⟩
    have him : (e x).im = 0 := (heΓ x hxs).1 hxΓ
    have hre : (e x).re ≠ 0 := by
      intro hre
      have h0 : e x = 0 := Complex.ext hre him
      exact hpW ((e.injOn hxs hpe (h0.trans he0.symm)) ▸ hxW)
    rcases lt_or_gt_of_ne hre with h | h
    · exact Or.inr ⟨e x, ⟨hxr, h⟩, e.left_inv hxs⟩
    · exact Or.inl (Or.inl ⟨e x, ⟨hxr, h⟩, e.left_inv hxs⟩)

/-- Two points off all members of a finite family of closed sets which lie in one connected
component of the set of the tame points of the family in an open set `Ω` are joined in `Ω` by an
arc through tame points which meets each member in finitely many points, and crosses it there:
the transverse arc for the union of the family in that component. -/
theorem exists_isArc_of_mem_connectedComponentIn {ι : Type*} [Finite ι] {A : ι → Set ℂ}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hA : ∀ i, IsClosed (A i)) {a b : ℂ} (hab : a ≠ b)
    (haA : ∀ i, a ∉ A i) (hbA : ∀ i, b ∉ A i) (ha : a ∈ Ω)
    (hb : b ∈ connectedComponentIn (Ω ∩ {z | IsTameAt A z}) a) :
    ∃ Γ : Set ℂ, Jordan.IsArc Γ a b ∧ Γ ⊆ Ω ∧ (∀ z ∈ Γ, IsTameAt A z) ∧
      ∀ i, (Γ ∩ A i).Finite ∧ ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z := by
  set W := Ω ∩ {z | IsTameAt A z} with hW
  have hWo : IsOpen W := isOpen_inter_setOf_isTameAt hΩ hA
  have haW : a ∈ W := ⟨ha, fun i hi => absurd hi (haA i)⟩
  have hUW : connectedComponentIn W a ⊆ W := connectedComponentIn_subset W a
  have haK : a ∉ ⋃ i, A i := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact haA i hi
  have hbK : b ∉ ⋃ i, A i := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hbA i hi
  obtain ⟨Γ, hΓ, hΓU, hΓK⟩ := exists_isArc_transverse hWo.connectedComponentIn
    (isConnected_connectedComponentIn_iff.2 haW) (isClosed_iUnion_of_finite hA) (fun z hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz.1
      have ht : IsTameAt A z := (hUW hz.2).2
      exact Or.inl ((ht i hi).1.congr_of_eventually (ht.eventually_mem_iff_mem_iUnion hA hi)))
    ⟨mem_connectedComponentIn haW, haK⟩ ⟨hb, hbK⟩ hab
  refine ⟨Γ, hΓ, fun z hz => (hUW (hΓU hz)).1, fun z hz => (hUW (hΓU hz)).2, fun i => ?_⟩
  have hcr : ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z := fun z hz =>
    CrossesAt.congr_of_eventually (hΓK z ⟨hz.1, mem_iUnion.2 ⟨i, hz.2⟩⟩)
      (((hUW (hΓU hz.1)).2.eventually_mem_iff_mem_iUnion hA hz.2).mono fun x hx => hx.symm)
  refine ⟨?_, hcr⟩
  refine (hΓ.isCompact.inter_right (hA i)).finite_of_forall_eventually_eq fun z hz => ?_
  filter_upwards [(hcr z hz).eventually_eq] with y hy hyΓ using hy hyΓ.1 hyΓ.2

/-- **The transverse arc through tame points.**  Let `A i` be finitely many closed subsets of the
plane, each a line or a cross in a planar chart at its points in the connected open set `Ω`.
Two points of `Ω` off all `A i` are joined in `Ω` by an arc which consists of tame points of the
family and meets each `A i` in finitely many points, at each of which the arc and `A i`
cross. -/
theorem exists_isArc_forall_isTameAt {ι : Type*} [Finite ι] {A : ι → Set ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hA : ∀ i, IsClosed (A i))
    (hloc : ∀ i, ∀ z ∈ A i, z ∈ Ω → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross)
    {a b : ℂ} (ha : a ∈ Ω) (hb : b ∈ Ω) (hab : a ≠ b) (haA : ∀ i, a ∉ A i)
    (hbA : ∀ i, b ∉ A i) :
    ∃ Γ : Set ℂ, Jordan.IsArc Γ a b ∧ Γ ⊆ Ω ∧ (∀ z ∈ Γ, IsTameAt A z) ∧
      ∀ i, (Γ ∩ A i).Finite ∧ ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z := by
  have key : ∀ A : ι → Set ℂ, (∀ i, IsClosed (A i)) →
      (∀ i, ∀ z ∈ A i, z ∈ Ω → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross) →
      (∀ i, a ∉ A i) → (∀ i, b ∉ A i) →
      ∃ Γ : Set ℂ, Jordan.IsArc Γ a b ∧ Γ ⊆ Ω ∧ (∀ z ∈ Γ, IsTameAt A z) ∧
        ∀ i, (Γ ∩ A i).Finite ∧ ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z := by
    refine Finite.induction_empty_option (P := fun ι => ∀ A : ι → Set ℂ, (∀ i, IsClosed (A i)) →
      (∀ i, ∀ z ∈ A i, z ∈ Ω → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross) →
      (∀ i, a ∉ A i) → (∀ i, b ∉ A i) →
      ∃ Γ : Set ℂ, Jordan.IsArc Γ a b ∧ Γ ⊆ Ω ∧ (∀ z ∈ Γ, IsTameAt A z) ∧
        ∀ i, (Γ ∩ A i).Finite ∧ ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z) ?_ ?_ ?_ ι
    · -- the statement does not depend on the indexing
      intro α β e h A hA hloc haA hbA
      obtain ⟨Γ, hΓ, hΓΩ, hΓt, hΓA⟩ := h (fun k => A (e k)) (fun k => hA (e k))
        (fun k => hloc (e k)) (fun k => haA (e k)) (fun k => hbA (e k))
      refine ⟨Γ, hΓ, hΓΩ, fun z hz => (isTameAt_comp_equiv e).1 (hΓt z hz), fun i => ?_⟩
      obtain ⟨k, rfl⟩ := e.surjective i
      exact hΓA k
    · -- no member: any arc in `Ω`
      intro A _ _ _ _
      obtain ⟨Γ, hΓΩ, hΓ⟩ := Jordan.exists_isArc_subset_of_isOpen hΩ hΩc ha hb hab
      exact ⟨Γ, hΓ, hΓΩ, fun z _ i => i.elim, fun i => i.elim⟩
    · -- one more member: reroute the arc for the old members at its wild points
      intro α _ h A hA hloc haA hbA
      obtain ⟨Γ₀, hΓ₀, hΓ₀Ω, hΓ₀t, hΓ₀A⟩ := h (fun j => A (some j)) (fun j => hA (some j))
        (fun j => hloc (some j)) (fun j => haA (some j)) (fun j => hbA (some j))
      refine exists_isArc_of_mem_connectedComponentIn hΩ hA hab haA hbA ha ?_
      have haW : a ∈ Ω ∩ {z | IsTameAt A z} := ⟨ha, fun i hi => absurd hi (haA i)⟩
      have hbW : b ∈ Ω ∩ {z | IsTameAt A z} := ⟨hb, fun i hi => absurd hi (hbA i)⟩
      refine hΓ₀.isPreconnected.mem_connectedComponentIn_of_forall_exists_nhds ?_
        (fun p hp => exists_isPreconnected_bypass hΩ hA (hloc none) hΓ₀Ω hΓ₀t
          (fun j => (hΓ₀A j).2) hp) ⟨hΓ₀.left_mem, haW⟩ ⟨hΓ₀.right_mem, hbW⟩
      -- the wild points on the old arc are finitely many
      have hfin : (Γ₀ \ (Ω ∩ {z | IsTameAt A z})).Finite := by
        refine ((finite_inter_setOf_not_planarAt_line (hA none) (hloc none) hΓ₀.isCompact
          hΓ₀Ω).union (finite_iUnion fun j => (hΓ₀A j).1)).subset ?_
        rintro z ⟨hz, hzW⟩
        by_contra hzn
        rw [mem_union, not_or, mem_iUnion, not_exists] at hzn
        refine hzW ⟨hΓ₀Ω hz, isTameAt_option_iff.2 ⟨hΓ₀t z hz, fun hzB => ⟨?_, fun j hj => ?_⟩⟩⟩
        · by_contra hline
          exact hzn.1 ⟨hz, hzB, hline⟩
        · exact absurd ⟨hz, hj⟩ (hzn.2 j)
      rw [← sdiff_sdiff_right_self]
      exact hΓ₀.isPreconnected.subset_closure_diff_of_finite
        ⟨a, hΓ₀.left_mem, b, hΓ₀.right_mem, hab⟩ hfin
  exact key A hA hloc haA hbA

/-- **The transverse arc for a finite family.**  Let `A i` be finitely many closed subsets of the
plane, each a line or a cross in a planar chart at its points in the connected open set `Ω`, and
`F` a finite set.  Two points of `Ω` off all `A i` and off `F` are joined in `Ω` by an arc that
misses `F` and meets each `A i` in finitely many points, at each of which the arc and `A i`
cross.  The members may be wild with respect to each other. -/
theorem exists_isArc_transverse_family {ι : Type*} [Finite ι] {A : ι → Set ℂ} {Ω F : Set ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hA : ∀ i, IsClosed (A i))
    (hloc : ∀ i, ∀ z ∈ A i, z ∈ Ω → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross)
    (hF : F.Finite) {a b : ℂ} (ha : a ∈ Ω) (hb : b ∈ Ω) (hab : a ≠ b) (haA : ∀ i, a ∉ A i)
    (hbA : ∀ i, b ∉ A i) (haF : a ∉ F) (hbF : b ∉ F) :
    ∃ Γ : Set ℂ, Jordan.IsArc Γ a b ∧ Γ ⊆ Ω ∧ Disjoint Γ F ∧
      ∀ i, (Γ ∩ A i).Finite ∧ ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z := by
  obtain ⟨Γ, hΓ, hΓΩ, -, hΓA⟩ := exists_isArc_forall_isTameAt (hΩ.sdiff hF.isClosed)
    (isPreconnected_diff_of_finite hΩ hΩc.isPreconnected hF) hA
    (fun i z hz hzΩ => hloc i z hz hzΩ.1) ⟨ha, haF⟩ ⟨hb, hbF⟩ hab haA hbA
  exact ⟨Γ, hΓ, fun z hz => (hΓΩ hz).1, disjoint_left.2 fun z hz => (hΓΩ hz).2, hΓA⟩

end Plane

end MarkedSurface
