import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Nested compact stages with small components

Let `A 0 ⊇ A 1 ⊇ …` be compact subsets of a metric space whose connected components become
uniformly small.  Their intersection is totally disconnected, a chain of nested components closes
down on a single point, and a map of a dense part `B` of a compact space that sends small
neighbourhoods of each missing point into single components extends continuously.  If the missing
points are separated by components, the extension is an embedding: this is how an infinite tower
whose later storeys lie in small components becomes an embedded compactified tower.

## Main statements

* `TopologicalFour.exists_dist_lt_of_mem_connectedComponentIn`: points in one component of a late
  stage are close;
* `TopologicalFour.isTotallyDisconnected_iInter`: the intersection is totally disconnected;
* `TopologicalFour.exists_tendsto_of_components`: the limit at a missing point;
* `TopologicalFour.exists_isEmbedding_extension`: the embedded compactification;
* `TopologicalFour.iInter_subset_closure_of_components`: nothing else is added by the closure;
* `TopologicalFour.closure_iUnion_subset`, `TopologicalFour.exists_stage_mem_nhdsWithin`: the
  closure of the union of the stages of a tower whose later parts lie in `A k`;
* `TopologicalFour.exists_diam_connectedComponentIn_lt`: stages covered by small separated pieces
  have small components.
-/

open Filter Metric Set Topology

namespace TopologicalFour

variable {X : Type*} [MetricSpace X]

/-- A component of a compact set is compact. -/
theorem isCompact_connectedComponentIn {A : Set X} (hA : IsCompact A) (x : X) :
    IsCompact (connectedComponentIn A x) := by
  by_cases hx : x ∈ A
  · have : CompactSpace A := isCompact_iff_compactSpace.mp hA
    rw [connectedComponentIn_eq_image hx]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · simp [connectedComponentIn_eq_empty hx]

variable {A : ℕ → Set X}

/-- If the components of the compact stages shrink, then two points of one component of a late
stage are close. -/
theorem exists_dist_lt_of_mem_connectedComponentIn (hc : ∀ k, IsCompact (A k))
    (hsmall : ∀ ε > 0, ∃ k, ∀ x ∈ A k, diam (connectedComponentIn (A k) x) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ x y, y ∈ connectedComponentIn (A k) x → dist x y < ε := by
  obtain ⟨k, hk⟩ := hsmall ε hε
  refine ⟨k, fun x y hy => ?_⟩
  have hx : x ∈ A k := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
  exact (dist_le_diam_of_mem (isCompact_connectedComponentIn (hc k) x).isBounded
    (mem_connectedComponentIn hx) hy).trans_lt (hk x hx)

/-- The intersection of compact stages with shrinking components is totally disconnected. -/
theorem isTotallyDisconnected_iInter (hc : ∀ k, IsCompact (A k))
    (hsmall : ∀ ε > 0, ∃ k, ∀ x ∈ A k, diam (connectedComponentIn (A k) x) < ε) :
    IsTotallyDisconnected (⋂ k, A k) := by
  intro t ht hconn x hx y hy
  by_contra hne
  obtain ⟨k, hk⟩ := exists_dist_lt_of_mem_connectedComponentIn hc hsmall (dist_pos.mpr hne)
  exact (hk x y (hconn.subset_connectedComponentIn hx (ht.trans (iInter_subset _ k)) hy)).false

variable {T : Type*} [TopologicalSpace T] {B : Set T} {f : T → X}

/-- A map of `B` that sends, for every stage, some neighbourhood in `B` of the point `e` into one
component of that stage has a limit at `e`.  The limit lies in every stage, in the component of
the nearby values. -/
theorem exists_tendsto_of_components {e : T} [(𝓝[B] e).NeBot] (hc : ∀ k, IsCompact (A k))
    (hsmall : ∀ ε > 0, ∃ k, ∀ x ∈ A k, diam (connectedComponentIn (A k) x) < ε)
    (he : ∀ k, ∃ S ∈ 𝓝[B] e, IsPreconnected (f '' S) ∧ f '' S ⊆ A k) :
    ∃ p ∈ ⋂ k, A k, Tendsto f (𝓝[B] e) (𝓝 p) ∧
      ∀ k, ∀ᶠ x in 𝓝[B] e, p ∈ connectedComponentIn (A k) (f x) := by
  choose S hS hconn hsub using he
  have hmem : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, f y ∈ connectedComponentIn (A k) (f x) :=
    fun k x hx y hy => (hconn k).subset_connectedComponentIn (mem_image_of_mem f hx) (hsub k)
      (mem_image_of_mem f hy)
  have hmap : map f (𝓝[B] e) ≤ 𝓟 (A 0) :=
    tendsto_principal.mpr (mem_of_superset (hS 0) fun x hx => hsub 0 (mem_image_of_mem f hx))
  obtain ⟨p, -, hp⟩ := hc 0 hmap
  have hpmem : ∀ k, ∀ x ∈ S k, p ∈ connectedComponentIn (A k) (f x) := fun k x hx =>
    (isCompact_connectedComponentIn (hc k) _).isClosed.mem_of_mapClusterPt (f := f) hp
      (mem_of_superset (hS k) fun y hy => hmem k x hx y hy)
  refine ⟨p, mem_iInter.mpr fun k => ?_, Metric.tendsto_nhds.mpr fun ε hε => ?_,
    fun k => mem_of_superset (hS k) fun x hx => hpmem k x hx⟩
  · obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (hS k)
    exact connectedComponentIn_subset _ _ (hpmem k x hx)
  · obtain ⟨k, hk⟩ := exists_dist_lt_of_mem_connectedComponentIn hc hsmall hε
    exact mem_of_superset (hS k) fun x hx => hk _ _ (hpmem k x hx)

/-- The closure form of the embedded compactification: an injective map of a dense part `B` of a
compact space, missing the intersection of the stages, whose missing points are seen by single
components at every stage and separated by components, extends to an embedding that carries the
missing points into the intersection, with image the closure of the image of `B`. -/
theorem exists_isEmbedding_extension [CompactSpace T] (hc : ∀ k, IsCompact (A k))
    (hsmall : ∀ ε > 0, ∃ k, ∀ x ∈ A k, diam (connectedComponentIn (A k) x) < ε)
    (hB : Dense B) (hf : ContinuousOn f B) (hinj : InjOn f B)
    (hout : Disjoint (f '' B) (⋂ k, A k))
    (hend : ∀ e ∉ B, ∀ k, ∃ S ∈ 𝓝[B] e, IsPreconnected (f '' S) ∧ f '' S ⊆ A k)
    (hsep : ∀ e ∉ B, ∀ e' ∉ B, e ≠ e' → ∃ k, ∀ᶠ x in 𝓝[B] e, ∀ᶠ y in 𝓝[B] e',
      f y ∉ connectedComponentIn (A k) (f x)) :
    ∃ g : T → X, IsEmbedding g ∧ EqOn g f B ∧ MapsTo g Bᶜ (⋂ k, A k) ∧
      range g = closure (f '' B) := by
  have hne : ∀ t, (𝓝[B] t).NeBot := fun t => mem_closure_iff_nhdsWithin_neBot.mp (hB t)
  have hlim : ∀ t, ∃ y, Tendsto f (𝓝[B] t) (𝓝 y) := fun t => by
    by_cases ht : t ∈ B
    · exact ⟨f t, hf t ht⟩
    · exact let ⟨p, _, hp, _⟩ := exists_tendsto_of_components hc hsmall (hend t ht); ⟨p, hp⟩
  have hcont : Continuous (extendFrom B f) := continuous_extendFrom hB hlim
  have heq : EqOn (extendFrom B f) f B := fun t ht => extendFrom_eq (hB t) (hf t ht)
  have hends : ∀ e ∉ B, extendFrom B f e ∈ ⋂ k, A k ∧
      ∀ k, ∀ᶠ x in 𝓝[B] e, extendFrom B f e ∈ connectedComponentIn (A k) (f x) := fun e he => by
    obtain ⟨p, hpA, hp, hp'⟩ := exists_tendsto_of_components hc hsmall (hend e he)
    rw [extendFrom_eq (hB e) hp]
    exact ⟨hpA, hp'⟩
  have hg : Function.Injective (extendFrom B f) := by
    intro t t' h
    by_cases ht : t ∈ B <;> by_cases ht' : t' ∈ B
    · exact hinj ht ht' (by rwa [heq ht, heq ht'] at h)
    · exact absurd (hends t' ht').1 (hout.notMem_of_mem_left ⟨t, ht, by rw [← h, heq ht]⟩)
    · exact absurd (hends t ht).1 (hout.notMem_of_mem_left ⟨t', ht', by rw [h, heq ht']⟩)
    · by_contra hne'
      obtain ⟨k, hk⟩ := hsep t ht t' ht' hne'
      obtain ⟨x, hx, hxp⟩ := (hk.and ((hends t ht).2 k)).exists
      obtain ⟨y, hy, hyp⟩ := (hx.and ((hends t' ht').2 k)).exists
      refine hy ?_
      rw [← h] at hyp
      rw [connectedComponentIn_eq hxp, ← connectedComponentIn_eq hyp]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_, hyp⟩)
  refine ⟨_, (hcont.isClosedEmbedding hg).isEmbedding, heq, fun e he => (hends e he).1, ?_⟩
  rw [← image_univ, ← hB.closure_eq, image_closure_of_isCompact
    isClosed_closure.isCompact hcont.continuousOn, heq.image_eq]

/-- The closure of a union of compact stages, all but the first `n` of which lie in `A n`, adds
only points of the intersection of the `A n`. -/
theorem closure_iUnion_subset {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n))
    (hc : ∀ n, IsCompact (A n)) (hcover : ∀ m n, K m ⊆ K n ∪ A n) :
    IsCompact (closure (⋃ n, K n)) ∧ closure (⋃ n, K n) ⊆ (⋃ n, K n) ∪ ⋂ n, A n := by
  have hsub : ∀ n, closure (⋃ m, K m) ⊆ K n ∪ A n := fun n =>
    closure_minimal (iUnion_subset fun m => hcover m n) ((hK n).union (hc n)).isClosed
  refine ⟨((hK 0).union (hc 0)).of_isClosed_subset isClosed_closure (hsub 0), fun x hx => ?_⟩
  refine or_iff_not_imp_right.mpr fun hA => ?_
  obtain ⟨n, hn⟩ := not_forall.mp fun h => hA (mem_iInter.mpr h)
  exact mem_iUnion.mpr ⟨n, (hsub n hx).resolve_right hn⟩

/-- Away from the intersection of the `A n` the closure of the union is locally one stage, so the
union carries the topology of its stages there. -/
theorem exists_stage_mem_nhdsWithin {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n))
    (hc : ∀ n, IsCompact (A n)) (hcover : ∀ m n, K m ⊆ K n ∪ A n) {x : X}
    (hx : x ∉ ⋂ n, A n) : ∃ n, K n ∈ 𝓝[closure (⋃ n, K n)] x := by
  obtain ⟨n, hn⟩ := not_forall.mp fun h => hx (mem_iInter.mpr h)
  refine ⟨n, mem_nhdsWithin.mpr ⟨(A n)ᶜ, (hc n).isClosed.isOpen_compl, hn, ?_⟩⟩
  rintro y ⟨hyA, hy⟩
  exact (closure_minimal (iUnion_subset fun m => hcover m n)
    ((hK n).union (hc n)).isClosed hy).resolve_right hyA

/-- A set that meets every component of every stage has the whole intersection in its closure. -/
theorem iInter_subset_closure_of_components (hc : ∀ k, IsCompact (A k))
    (hsmall : ∀ ε > 0, ∃ k, ∀ x ∈ A k, diam (connectedComponentIn (A k) x) < ε) {D : Set X}
    (hD : ∀ k, ∀ x ∈ A k, (connectedComponentIn (A k) x ∩ D).Nonempty) :
    ⋂ k, A k ⊆ closure D := by
  refine fun x hx => Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_dist_lt_of_mem_connectedComponentIn hc hsmall hε
  obtain ⟨d, hd, hdD⟩ := hD k x (mem_iInter.mp hx k)
  exact ⟨d, hdD, hk x d hd⟩

/-- A set covered by finitely many pairwise disjoint closed pieces has its components inside
single pieces. -/
theorem exists_connectedComponentIn_subset {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {K : ι → Set α} (hK : ∀ i, IsClosed (K i)) (hdisj : Pairwise (Function.onFun Disjoint K))
    {S : Set α} (hS : S ⊆ ⋃ i, K i) {x : α} (hx : x ∈ S) :
    ∃ i, connectedComponentIn S x ⊆ K i := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hS hx)
  refine ⟨i, fun y hy => ?_⟩
  have hclosed : IsClosed (⋃ j : {j // j ≠ i}, K j) := isClosed_iUnion_of_finite fun j => hK j
  by_contra hyi
  obtain ⟨z, -, hzi, hz⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
    (K i) _ (hK i) hclosed (fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hS (connectedComponentIn_subset _ _ hz))
      by_cases hji : j = i
      · exact .inl (hji ▸ hj)
      · exact .inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)) ⟨x, mem_connectedComponentIn hx, hi⟩
    ⟨y, hy, by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hS (connectedComponentIn_subset _ _ hy))
      exact mem_iUnion.mpr ⟨⟨j, fun h => hyi (h ▸ hj)⟩, hj⟩⟩
  obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.mp hz
  exact (hdisj hji).notMem_of_mem_left hj hzi

/-- Stages covered by finitely many pairwise disjoint closed pieces, the pieces of late stages
lying in small balls, have components that shrink. -/
theorem exists_diam_connectedComponentIn_lt {ι : ℕ → Type*} [∀ k, Finite (ι k)]
    {K : ∀ k, ι k → Set X} (hK : ∀ k i, IsClosed (K k i))
    (hdisj : ∀ k, Pairwise (Function.onFun Disjoint (K k))) (hA : ∀ k, A k ⊆ ⋃ i, K k i)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hball : ∀ k i, ∃ c, K k i ⊆ closedBall c (r k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ x ∈ A k, diam (connectedComponentIn (A k) x) < ε := by
  obtain ⟨k, hk⟩ := (hr.eventually_lt_const (by positivity : (0 : ℝ) < ε / 3)).exists
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := exists_connectedComponentIn_subset (hK k) (hdisj k) (hA k) hx
  obtain ⟨c, hc⟩ := hball k i
  have hxc := (dist_nonneg (x := x) (y := c)).trans (hc (hi (mem_connectedComponentIn hx)))
  calc diam (connectedComponentIn (A k) x) ≤ diam (closedBall c (r k)) :=
        diam_mono (hi.trans hc) isBounded_closedBall
    _ ≤ 2 * r k := diam_closedBall hxc
    _ < ε := by linarith

end TopologicalFour
