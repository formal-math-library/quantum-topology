/-
An equivariant map of hyperbolic space of bounded displacement with locally finitely many values.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain

/-!
# Snapping points to finitely many orbit points

Hyperbolic space is covered by countably many open sets of diameter at most two, each disjoint
from its translates by a uniformizing group.  Sending a point to the translate of the centre of
the first of them that has a translate through it gives an equivariant measurable map which
moves points by at most one and takes finitely many values on each compact set.

Route: the first member of a countable cover in place of a locally finite fundamental domain.

## Main results

* `Manifold3.GromovThurston.exists_snap`: the map.
-/

noncomputable section

open MeasureTheory Set Topology

namespace Manifold3.GromovThurston

open Canon Canon.UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

/-- An equivariant measurable map moving points by at most one which takes finitely many values
on compact sets, and countably many in all. -/
structure IsSnap (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (s : UpperHalfSpace3 → UpperHalfSpace3) : Prop where
  measurable : Measurable s
  equivariant : ∀ γ ∈ Γ, ∀ p, s (γ p) = γ (s p)
  dist_le : ∀ p, dist (s p) p ≤ 1
  finite_image : ∀ K, IsCompact K → (s '' K).Finite
  countable_range : (range s).Countable

/-- Hyperbolic space is covered by a sequence of open sets, each in the unit ball of its centre and
met by no translate of itself other than itself. -/
theorem exists_cover_disjoint_smul (h : IsUniformizingGroup Γ X) :
    ∃ (f : ℕ → UpperHalfSpace3) (V : ℕ → Set UpperHalfSpace3), (∀ n, IsOpen (V n)) ∧
      (∀ n, V n ⊆ Metric.ball (f n) 1) ∧ (∀ p, ∃ n, p ∈ V n) ∧
      ∀ n (γ : Γ), ∀ p ∈ V n, γ • p ∈ V n → γ = 1 := by
  choose U hUo hxU hU using h.exists_nhds_disjoint_smul
  obtain ⟨c, hc, hcover⟩ := TopologicalSpace.countable_cover_nhds
    fun x => ((hUo x).inter Metric.isOpen_ball).mem_nhds
      ⟨hxU x, Metric.mem_ball_self (x := x) one_pos⟩
  have hne : c.Nonempty := by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · simp [eq_comm (a := (∅ : Set UpperHalfSpace3))] at hcover
    · exact hne
  obtain ⟨f, hf⟩ := hc.exists_eq_range hne
  refine ⟨f, fun n => U (f n) ∩ Metric.ball (f n) 1, fun n => (hUo _).inter Metric.isOpen_ball,
    fun n => inter_subset_right, fun p => ?_, fun n γ p hp hγp => hU (f n) γ p hp.1 hγp.1⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover ▸ mem_univ p)
  obtain ⟨n, rfl⟩ := hf ▸ hy
  exact ⟨n, hxy⟩

/-- There is an equivariant measurable map moving points by at most one which takes finitely many
values on compact sets, and countably many in all. -/
theorem exists_snap (h : IsUniformizingGroup Γ X) :
    ∃ s, IsSnap Γ s := by
  classical
  have hPD := h.properlyDiscontinuous
  have := h.countable
  obtain ⟨f, V, hVo, hVball, hcover, hU⟩ := exists_cover_disjoint_smul h
  have hex : ∀ p, ∃ n, ∃ γ : Γ, γ⁻¹ • p ∈ V n := fun p =>
    (hcover p).imp fun n hn => ⟨1, by rwa [inv_one, one_smul]⟩
  have huniq : ∀ n p (γ δ : Γ), γ⁻¹ • p ∈ V n → δ⁻¹ • p ∈ V n → γ = δ := fun n p γ δ h1 h2 => by
    have h3 := hU n (δ⁻¹ * γ) (γ⁻¹ • p) h1 (by rw [mul_smul, smul_inv_smul]; exact h2)
    exact (inv_mul_eq_one.1 h3).symm
  have hfirst : ∀ p, ∃ n, ∃ γ : Γ, γ⁻¹ • p ∈ V n ∧ ∀ m < n, ∀ δ : Γ, δ⁻¹ • p ∉ V m :=
    fun p => by
      obtain ⟨γ, hγ⟩ := Nat.find_spec (hex p)
      exact ⟨_, γ, hγ, fun m hm δ hδ => Nat.find_min (hex p) hm ⟨δ, hδ⟩⟩
  choose N g hg hmin using hfirst
  set s : UpperHalfSpace3 → UpperHalfSpace3 := fun p => g p • f (N p)
  have hdist : ∀ p, dist (s p) p ≤ 1 := fun p => by
    have h1 : dist (g p • f (N p)) (g p • ((g p)⁻¹ • p)) = dist (f (N p)) ((g p)⁻¹ • p) :=
      (g p).1.dist_eq _ _
    rw [smul_inv_smul, dist_comm (f (N p))] at h1
    exact h1.le.trans (Metric.mem_ball.1 (hVball _ (hg p))).le
  -- the value of the map on a translate of a member of the cover
  have hspec : ∀ n p (γ : Γ), γ⁻¹ • p ∈ V n → (∀ m < n, ∀ δ : Γ, δ⁻¹ • p ∉ V m) →
      s p = γ • f n := fun n p γ hγ hlt => by
    have hn : N p = n := le_antisymm (not_lt.1 fun hlt' => hmin p n hlt' γ hγ)
      (not_lt.1 fun hlt' => hlt (N p) hlt' (g p) (hg p))
    show g p • f (N p) = _
    rw [huniq (N p) p (g p) γ (hg p) (hn ▸ hγ), hn]
  have heq : ∀ γ ∈ Γ, ∀ p, s (γ p) = γ (s p) := fun γ hγ p => by
    refine (hspec (N p) (γ p) (⟨γ, hγ⟩ * g p) ?_ fun m hm δ hδ => ?_).trans (mul_smul _ _ _)
    · rw [show γ p = (⟨γ, hγ⟩ : Γ) • p from rfl, _root_.mul_inv_rev, mul_smul, inv_smul_smul]
      exact hg p
    · refine hmin p m hm ((⟨γ, hγ⟩ : Γ)⁻¹ * δ) ?_
      rw [_root_.mul_inv_rev, inv_inv, mul_smul]
      exact hδ
  -- the cells
  set A : ℕ × Γ → Set UpperHalfSpace3 := fun i =>
    (fun p => i.2⁻¹ • p) ⁻¹' V i.1 \ ⋃ m ∈ Finset.range i.1, ⋃ δ : Γ, (fun p => δ⁻¹ • p) ⁻¹' V m
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    ((hVo _).preimage (continuous_const_smul _)).measurableSet.diff
      (.biUnion (Finset.range i.1).countable_toSet fun m _ => .iUnion fun δ =>
        ((hVo _).preimage (continuous_const_smul _)).measurableSet)
  have hmem : ∀ p, p ∈ A (N p, g p) := fun p => ⟨hg p, by
    simp only [mem_iUnion, mem_preimage, Finset.mem_range, not_exists]
    exact fun m hm δ hδ => hmin p m hm δ hδ⟩
  have hAs : ∀ i p, p ∈ A i → s p = i.2 • f i.1 := fun i p hp => hspec i.1 p i.2 hp.1
    fun m hm δ hδ => hp.2 (mem_biUnion (Finset.mem_range.2 hm) (mem_iUnion.2 ⟨δ, hδ⟩))
  have hfin : ∀ K, IsCompact K → (s '' K).Finite := fun K hK => by
    have hcomp : IsCompact (Metric.cthickening 1 K) := hK.cthickening
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : ℕ × Γ => (fun p => i.2⁻¹ • p) ⁻¹' V i.1)
      (fun i => (hVo _).preimage (continuous_const_smul _)) fun p _ =>
        mem_iUnion.2 ⟨(N p, g p), hg p⟩
    set M := t.sup Prod.fst
    have hle : ∀ p ∈ K, N p ≤ M := fun p hp => by
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (ht hp)
      exact (not_lt.1 fun hlt => hmin p i.1 hlt i.2 hpi).trans (Finset.le_sup (f := Prod.fst) hi)
    refine ((Finset.range (M + 1)).finite_toSet.biUnion fun n _ =>
      ((finite_disjoint_inter_image (Γ := Γ) (isCompact_singleton (x := f n)) hcomp).image
        fun γ : Γ => γ • f n)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    refine mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle p hp)))
      ⟨g p, ⟨s p, ⟨_, rfl, rfl⟩, ?_⟩, rfl⟩
    exact Metric.mem_cthickening_of_dist_le _ p _ _ hp (hdist p)
  have hrange : (range s).Countable := (countable_range fun i : ℕ × Γ => i.2 • f i.1).mono <| by
    rintro _ ⟨p, rfl⟩
    exact ⟨(N p, g p), rfl⟩
  refine ⟨s, fun B _ => ?_, heq, hdist, hfin, hrange⟩
  have hB : s ⁻¹' B = ⋃ i ∈ {i : ℕ × Γ | i.2 • f i.1 ∈ B}, A i := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun hp => ⟨(N p, g p), hp, hmem p⟩, fun ⟨i, hi, hp⟩ => hAs i p hp ▸ hi⟩
  rw [hB]
  exact MeasurableSet.biUnion (to_countable _) fun i _ => hA i

end Manifold3.GromovThurston
