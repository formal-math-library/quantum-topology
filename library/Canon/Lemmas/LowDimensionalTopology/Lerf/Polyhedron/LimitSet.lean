/-
The limit set of a free group with segments near its orbit.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.HullProduct
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.SphereComplement
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.TreeSegments
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The limit set of a free group

A free group of finite rank acts on hyperbolic 3-space with finitely many orbit points in each
ball, and segments between orbit points stay near the orbit.  The sphere points adherent to the
Klein coordinates of the orbit are split into two closed sets by each edge of the tree, and these
partitions separate points.  So they form a totally disconnected set, and the directions off it
are connected.

## Main results

* `LowDimensionalTopology.Polyhedron.isTotallyDisconnected_limitSet`
* `LowDimensionalTopology.Polyhedron.isPreconnected_compl_limitSet`
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {α : Type*} [DecidableEq α] [Finite α]
  {φ : FreeGroup α →* UpperHalfSpace ≃ᵢ UpperHalfSpace} {o : UpperHalfSpace} {R : ℝ}

/-- The points of the sphere adherent to the Klein coordinates of an orbit. -/
def limitSet (φ : FreeGroup α →* UpperHalfSpace ≃ᵢ UpperHalfSpace) (o : UpperHalfSpace) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  closure (klein '' range fun g => φ g o) ∩ sphere 0 1

omit [DecidableEq α] [Finite α] in
/-- The limit set is compact. -/
theorem isCompact_limitSet : IsCompact (limitSet φ o) :=
  (isCompact_sphere _ _).inter_left isClosed_closure

/-- The limit points of one side of an edge. -/
def sideLimit (φ : FreeGroup α →* UpperHalfSpace ≃ᵢ UpperHalfSpace) (o : UpperHalfSpace)
    (e : FreeGroup α × α) (c : ZMod 2) : Set (EuclideanSpace ℝ (Fin 3)) :=
  closure (klein '' ((fun g => φ g o) '' {g | cone e g = c}))

omit [Finite α] in
/-- The two sides of an edge have no common limit point on the sphere. -/
theorem disjoint_sideLimit (hfin : ∀ C, {g | dist o (φ g o) ≤ C}.Finite)
    (hR : ∀ g h x, dist (φ g o) x + dist x (φ h o) = dist (φ g o) (φ h o) →
      ∃ u, dist x (φ u o) ≤ R) (e : FreeGroup α × α) :
    sideLimit φ o e 0 ∩ sideLimit φ o e 1 ∩ sphere 0 1 = ∅ := by
  obtain ⟨D, hD⟩ := exists_near_of_cone_ne hfin exists_isometry_geodesic hR
  rw [eq_empty_iff_forall_notMem]
  rintro ξ ⟨⟨h0, h1⟩, hξ⟩
  have hxi : ξ ∈ closure (klein '' closedBall (φ e.1 o) D) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, hgd⟩ := Metric.mem_closure_iff.1 h0 ε hε
    obtain ⟨_, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, hhd⟩ := Metric.mem_closure_iff.1 h1 ε hε
    have hne : cone e g ≠ cone e h := by rw [hg, hh]; decide
    obtain ⟨x, hx, hxd⟩ := hD e g h hne
    refine ⟨klein x, ⟨x, mem_closedBall.2 hxd, rfl⟩, ?_⟩
    have := (convex_ball ξ ε).segment_subset (x := klein (φ g o)) (y := klein (φ h o))
      (mem_ball'.2 hgd) (mem_ball'.2 hhd) (klein_mem_segment_of_between hx)
    exact mem_ball'.1 this
  rw [((isCompact_closedBall _ _).image lipschitzWith_klein.continuous).isClosed.closure_eq] at hxi
  obtain ⟨x, -, rfl⟩ := hxi
  have := norm_klein_lt_one x
  rw [mem_sphere_zero_iff_norm] at hξ
  linarith

omit [Finite α] in
/-- Every limit point is a limit point of one side. -/
theorem limitSet_subset_sideLimit (e : FreeGroup α × α) :
    limitSet φ o ⊆ sideLimit φ o e 0 ∪ sideLimit φ o e 1 := by
  refine inter_subset_left.trans (Subset.trans (closure_mono ?_) closure_union.subset)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  have : cone e g = 0 ∨ cone e g = 1 := by
    generalize cone e g = c
    revert c
    decide
  rcases this with h | h
  · exact Or.inl ⟨_, ⟨g, h, rfl⟩, rfl⟩
  · exact Or.inr ⟨_, ⟨g, h, rfl⟩, rfl⟩

/-- Two limit points lie on different sides of some edge. -/
theorem exists_mem_sideLimit (hfin : ∀ C, {g | dist o (φ g o) ≤ C}.Finite)
    (hR : ∀ g h x, dist (φ g o) x + dist x (φ h o) = dist (φ g o) (φ h o) →
      ∃ u, dist x (φ u o) ≤ R)
    {ξ η : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ limitSet φ o) (hη : η ∈ limitSet φ o) (hne : ξ ≠ η) :
    ∃ e c c', c ≠ c' ∧ ξ ∈ sideLimit φ o e c ∧ η ∈ sideLimit φ o e c' := by
  classical
  obtain ⟨D, hD⟩ := exists_cone_ne_near dist_add_dist_le_max hfin exists_isometry_geodesic hR
  obtain ⟨a, ha, hlima⟩ := mem_closure_iff_seq_limit.1 hξ.1
  obtain ⟨b, hb, hlimb⟩ := mem_closure_iff_seq_limit.1 hη.1
  have ha' : ∀ n, ∃ g, klein (φ g o) = a n := fun n => by
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := ha n
    exact ⟨g, hg⟩
  have hb' : ∀ n, ∃ g, klein (φ g o) = b n := fun n => by
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hb n
    exact ⟨g, hg⟩
  choose g hg using ha'
  choose h hh using hb'
  set m := (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • η with hm
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.1 hξ.2
  have hη1 : ‖η‖ = 1 := mem_sphere_zero_iff_norm.1 hη.2
  have hm1 : ‖m‖ < 1 := by
    exact norm_combo_lt_of_ne hξ1.le hη1.le hne (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p, hp⟩ := exists_klein_eq hm1
  have hmid : Tendsto (fun n => (1 / 2 : ℝ) • a n + (1 / 2 : ℝ) • b n) atTop (𝓝 (klein p)) :=
    hp ▸ (hlima.const_smul _).add (hlimb.const_smul _)
  have hu : ∀ n, ∃ u, klein u = (1 / 2 : ℝ) • a n + (1 / 2 : ℝ) • b n ∧
      dist (φ (g n) o) u + dist u (φ (h n) o) = dist (φ (g n) o) (φ (h n) o) := fun n =>
    exists_between_of_mem_segment
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hg, hh]⟩
  choose u huk hub using hu
  have hev : ∀ᶠ n in atTop, dist p (u n) < 2 ∧ u n ≠ φ (h n) o := by
    have h1 := hmid.eventually (eventually_dist_lt_of_klein p)
    have h2 : ∀ᶠ n in atTop, (1 / 2 : ℝ) • a n + (1 / 2 : ℝ) • b n ≠ b n := by
      have hlim := hmid.sub hlimb
      refine (hlim.eventually_ne (b₂ := 0) ?_).mono fun n hn h0 => hn (sub_eq_zero.2 h0)
      rw [sub_ne_zero]
      intro h0
      rw [hp] at h0
      rw [h0, hη1] at hm1
      exact lt_irrefl _ hm1
    filter_upwards [h1, h2] with n hn1 hn2
    refine ⟨hn1 _ (huk n), fun h0 => hn2 ?_⟩
    rw [← huk n, h0, hh]
  set E : Set (FreeGroup α × α) := {e | dist p (φ e.1 o) ≤ 2 + D}
  have hEfin : E.Finite := by
    refine (((hfin (dist o p + (2 + D))).prod (finite_univ : (univ : Set α).Finite))).subset ?_
    intro e he
    exact ⟨(dist_triangle o p _).trans (add_le_add le_rfl he), mem_univ _⟩
  have hex : ∀ᶠ n in atTop, ∃ e ∈ E, cone e (g n) ≠ cone e (h n) := by
    filter_upwards [hev] with n ⟨hn, hne'⟩
    obtain ⟨e, he, hed⟩ := hD (g n) (h n) (u n) (hub n) hne'
    exact ⟨e, (dist_triangle p (u n) _).trans (by linarith), he⟩
  obtain ⟨e, c, hfreq⟩ : ∃ e c, ∃ᶠ n in atTop, cone e (g n) = c ∧ cone e (h n) ≠ c := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᶠ n in atTop, ∀ e ∈ E, ∀ c : ZMod 2, cone e (g n) = c → cone e (h n) = c :=
      (hEfin.eventually_all).2 fun e _ => eventually_all.2 fun c => hcon e c
    obtain ⟨n, hn, e, he, hne'⟩ := (hall.and hex).exists
    exact hne' (hn e he _ rfl).symm
  obtain ⟨c', hc'⟩ : ∃ c' : ZMod 2, ∀ x, x ≠ c → x = c' :=
    ⟨c + 1, fun x => (by decide : ∀ x c : ZMod 2, x ≠ c → x = c + 1) x c⟩
  obtain ⟨k, hk, hkspec⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨e, c, c', fun hcc => (hkspec 0).2 ((hc' _ (hkspec 0).2).trans hcc.symm), ?_, ?_⟩
  · exact mem_closure_of_tendsto (hlima.comp hk.tendsto_atTop) (Eventually.of_forall fun n =>
      ⟨_, ⟨g (k n), (hkspec n).1, rfl⟩, hg (k n)⟩)
  · exact mem_closure_of_tendsto (hlimb.comp hk.tendsto_atTop) (Eventually.of_forall fun n =>
      ⟨_, ⟨h (k n), hc' _ (hkspec n).2, rfl⟩, hh (k n)⟩)

/-- **The limit set is totally disconnected.** -/
theorem isTotallyDisconnected_limitSet (hfin : ∀ C, {g | dist o (φ g o) ≤ C}.Finite)
    (hR : ∀ g h x, dist (φ g o) x + dist x (φ h o) = dist (φ g o) (φ h o) →
      ∃ u, dist x (φ u o) ≤ R) : IsTotallyDisconnected (limitSet φ o) := by
  intro t ht htc ξ hξ η hη
  by_contra hne
  obtain ⟨e, c, c', hcc, h1, h2⟩ := exists_mem_sideLimit hfin hR (ht hξ) (ht hη) hne
  obtain ⟨ha, hb⟩ : (t ∩ sideLimit φ o e 0).Nonempty ∧ (t ∩ sideLimit φ o e 1).Nonempty := by
    rcases (by decide : ∀ c c' : ZMod 2, c ≠ c' → c = 0 ∧ c' = 1 ∨ c = 1 ∧ c' = 0) c c' hcc with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨ξ, hξ, h1⟩, ⟨η, hη, h2⟩⟩
    · exact ⟨⟨η, hη, h2⟩, ⟨ξ, hξ, h1⟩⟩
  obtain ⟨z, hz, hz0, hz1⟩ := isPreconnected_closed_iff.1 htc _ _ isClosed_closure isClosed_closure
    (ht.trans (limitSet_subset_sideLimit e)) ha hb
  exact (disjoint_sideLimit hfin hR e).subset ⟨⟨hz0, hz1⟩, (ht hz).2⟩

/-- **The directions off the limit set are connected.** -/
theorem isPreconnected_compl_limitSet (hfin : ∀ C, {g | dist o (φ g o) ≤ C}.Finite)
    (hR : ∀ g h x, dist (φ g o) x + dist x (φ h o) = dist (φ g o) (φ h o) →
      ∃ u, dist x (φ u o) ≤ R) :
    IsPreconnected {u : EuclideanSpace ℝ (Fin 3) | u ≠ 0 ∧ ‖u‖⁻¹ • u ∉ limitSet φ o} :=
  isPreconnected_directions_compl isCompact_limitSet (isTotallyDisconnected_limitSet hfin hR)

end LowDimensionalTopology.Polyhedron
