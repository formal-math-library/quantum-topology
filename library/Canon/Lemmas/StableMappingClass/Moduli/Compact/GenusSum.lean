/-
The genus of the limit of covers over a tree of clusters.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Clusters
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Connected
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Count
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion

/-!
# The genus over a tree of clusters

The clusters of `m` moving points with more than one point are the bodies of a tree: their
children number, over all of them, the bodies and the points less one.  On each body the genera
are counted by the children, the sheets and the ends; on the smooth curve by the points, the
sheets and the points over them.  So the genera of the bodies, with one node for every two ends
that are not over one of the points, add up to the genus of the curve.

## Main results

* `StableMappingClass.Moduli.Cluster.sum_card_children_add_one`: the children in the tree.
* `StableMappingClass.Moduli.genus_count_of_discs`: the genus of the curve, from discs.
* `StableMappingClass.Moduli.genus_count_of_bodies`: the genera of the bodies.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

namespace Cluster

variable {α : Type*} {m : ℕ} {l : Ultrafilter α} {z : Fin m → α → ℂ}

/-- A cluster is a child of one cluster only. -/
theorem eq_of_child_eq_child (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S S' : Finset (Fin m)} (hS : IsCluster l z S) (hS' : IsCluster l z S') (hc : 1 < S.card)
    (hc' : 1 < S'.card) {i i' : Fin m} (hi : i ∈ S) (hi' : i' ∈ S')
    (h : child l z S i = child l z S' i') : S = S' := by
  have hT : i ∈ child l z S' i' := h ▸ mem_child hi
  rcases hS.subset_or_subset_or_disjoint hz hS' with h1 | h1 | h1
  · refine h1.eq_or_ssubset.resolve_right fun hss => ?_
    have h2 := lt_of_lt_of_le (child_ssubset hz hc i) (hS.subset_child hz hc' hss hi)
    rw [child_eq_of_mem hT, ← h] at h2
    exact lt_irrefl _ h2
  · refine (h1.eq_or_ssubset.resolve_right fun hss => ?_).symm
    have h2 := lt_of_lt_of_le (child_ssubset hz hc' i') (hS'.subset_child hz hc hss hi')
    have h3 : i' ∈ child l z S i := h.symm ▸ mem_child hi'
    rw [child_eq_of_mem h3, h] at h2
    exact lt_irrefl _ h2
  · exact absurd ((Finset.mem_filter.1 hT).1) (Finset.disjoint_left.1 h1 hi)

open scoped Classical in
/-- **The children in the tree**: over the clusters with more than one point they number these
clusters and the points, less one. -/
theorem sum_card_children_add_one (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    (hm : 1 < m) {B : Finset (Finset (Fin m))}
    (hB : ∀ S, S ∈ B ↔ IsCluster l z S ∧ 1 < S.card) :
    ∑ S ∈ B, (S.image (child l z S)).card + 1 = B.card + m := by
  classical
  have : NeZero m := ⟨by omega⟩
  set T : Finset (Finset (Fin m)) := Finset.univ.filter fun T => IsCluster l z T with hTdef
  have hBT : B = T.filter fun S => 1 < S.card := by
    ext S
    simp [hB, hTdef]
  have hone : T.filter (fun S => ¬1 < S.card) = Finset.univ.image fun i => {i} := by
    ext S
    simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hS, hc⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1
        (le_antisymm (not_lt.1 hc) (Finset.card_pos.2 hS.1))
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨isCluster_singleton i, by simp⟩
  have hT : T.card = B.card + m := by
    rw [hBT, ← Finset.card_filter_add_card_filter_not (s := T) (fun S => 1 < S.card), hone,
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  have hbij : (B.sigma fun S => S.image (child l z S)).card = (T.erase Finset.univ).card := by
    refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_) fun U hU => ?_
    · obtain ⟨hS, hp2⟩ := Finset.mem_sigma.1 hp
      obtain ⟨i, hi, hip⟩ := Finset.mem_image.1 hp2
      obtain ⟨hSc, hcard⟩ := (hB _).1 hS
      refine Finset.mem_erase.2 ⟨fun h => ?_,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hip ▸ hSc.isCluster_child hz hcard hi⟩⟩
      have hss := child_ssubset hz hcard (l := l) i
      rw [hip, h] at hss
      exact hss.not_subset (Finset.subset_univ _)
    · obtain ⟨hS, hp2⟩ := Finset.mem_sigma.1 hp
      obtain ⟨i, hi, hip⟩ := Finset.mem_image.1 hp2
      obtain ⟨hS', hq2⟩ := Finset.mem_sigma.1 hq
      obtain ⟨i', hi', hiq⟩ := Finset.mem_image.1 hq2
      obtain ⟨hSc, hcard⟩ := (hB _).1 hS
      obtain ⟨hSc', hcard'⟩ := (hB _).1 hS'
      have h1 := eq_of_child_eq_child hz hSc hSc' hcard hcard' hi hi'
        (hip.trans (h.trans hiq.symm))
      exact Sigma.ext h1 (heq_of_eq h)
    · obtain ⟨hne, hU'⟩ := Finset.mem_erase.1 hU
      obtain ⟨S, i, hS, hcard, hi, -, hchild⟩ :=
        (Finset.mem_filter.1 hU').2.exists_parent hz hne
      exact ⟨⟨S, U⟩, Finset.mem_sigma.2 ⟨(hB S).2 ⟨hS, hcard⟩,
        Finset.mem_image.2 ⟨i, hi, hchild⟩⟩, rfl⟩
  rw [Finset.card_sigma] at hbij
  rw [hbij, Finset.card_erase_add_one
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, isCluster_univ⟩), hT]

end Cluster

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- An injective local biholomorphism of the disc is the inverse of a coordinate. -/
theorem exists_coord_of_disc {B : ℂ → X}
    (hB : ∀ u ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω B u)
    (hBi : InjOn B (ball 0 1)) :
    ∃ e : OpenPartialHomeomorph X ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧
      e.target = ball 0 1 ∧ e.source = B '' ball 0 1 ∧ ∀ u, e.symm u = B u := by
  have hloc : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω B (ball 0 1) := fun u => hB u u.2
  have ho : ∀ W, IsOpen W → W ⊆ ball (0 : ℂ) 1 → IsOpen (B '' W) := fun W hW hWb =>
    isOpen_iff_mem_nhds.2 <| by
      rintro _ ⟨u, hu, rfl⟩
      rw [← hloc.isLocalHomeomorphOn.map_nhds_eq (hWb hu)]
      exact image_mem_map (hW.mem_nhds hu)
  have hc : ContinuousOn B (ball 0 1) := fun u hu =>
    (hB u hu).contMDiffAt.continuousAt.continuousWithinAt
  let e : OpenPartialHomeomorph ℂ X := OpenPartialHomeomorph.ofContinuousOpenRestrict
    hBi.bijOn_image.toPartialEquiv hc
    (fun W hW => by
      have h : IsOpen (B '' (Subtype.val '' W)) :=
        ho _ (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap W hW)
          (Subtype.coe_image_subset _ W)
      rw [image_image] at h
      exact h) isOpen_ball
  refine ⟨e.symm, (IsManifold.mem_maximalAtlas_iff_contMDiffOn e.symm).2 ⟨?_, ?_⟩, rfl, rfl,
    fun _ => rfl⟩
  · rintro y ⟨u, hu, rfl⟩
    have h1 : (hB u hu).localInverse (B u) = u :=
      (hB u hu).localInverse_left_inv (hB u hu).localInverse_mem_target
    refine ((hB u hu).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hB u hu).localInverse_eventuallyEq_right,
      (hB u hu).localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
        (h1.symm ▸ isOpen_ball.mem_nhds hu)] with y hy hy'
    exact (congrArg e.symm (show B _ = y from hy).symm).trans (e.left_inv hy')
  · exact fun u hu => (hB u hu).contMDiffAt.contMDiffWithinAt

/-- **The genus of a smooth curve, from discs.**  Let a function be a local biholomorphism off
the centres of disjoint discs, the parameter of an end at `uᵏ` in each, with `k` adding up to `d`
over every end.  Then twice the genus less two is the number of points less one, times `d`, less
the number of discs. -/
theorem genus_count_of_discs {g n : ℕ} (D : StableNodalCurve g n) (hD : D.nodes = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℂ) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) {R : ℝ}
    (hR : 0 < R) {f : D.carrier → ℂ} {Ε : Type*} [Fintype Ε] {o : Ε → Option ι} {k : Ε → ℕ}
    (hk : ∀ s, 0 < k s) {B : Ε → ℂ → D.carrier}
    (hB : ∀ s, ∀ u ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (B s) u)
    (hBi : ∀ s, InjOn (B s) (ball 0 1))
    (hBd : Pairwise (Disjoint on fun s => B s '' ball 0 1))
    (hf : ∀ x, x ∉ range (fun s => B s 0) → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f x)
    (hend : ∀ s, ∀ u ∈ ring 0 1, f (B s u) = endValue p ρ R (o s) (u ^ k s))
    {d : ℕ} (hsum : ∀ e, ∑ s with o s = e, k s = d) :
    2 * (g : ℤ) - 2 = ((Fintype.card ι : ℤ) - 1) * d - Fintype.card Ε := by
  classical
  have := D.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero D hD
  set q := (Fintype.equivFin Ε).symm
  choose e he het hes heB using fun s => exists_coord_of_disc (hB s) (hBi s)
  have hcentre : range (fun a => (e (q a)).symm 0) = range fun s => B s 0 := by
    simp only [heB]
    exact q.surjective.range_comp fun s => B s 0
  have h := finsum_genus_of_ends p hρ hR (o := fun a => o (q a)) (z := fun a => e (q a))
    (k := fun a => k (q a)) (fun a => hk _) (fun a => ⟨he _, het _⟩)
    (fun a b hab => by
      simp only [onFun, hes]
      exact hBd (q.injective.ne hab))
    (fun x hx => hf x (hcentre ▸ hx)) (fun a u hu => by rw [heB]; exact hend _ u hu)
    (fun e' => (hsum e').symm ▸ Finset.sum_equiv q (by simp) fun _ _ => rfl)
  rw [← h]
  have hg := D.genus_eq
  rw [hD] at hg
  have hKs : Nat.card (ConnectedComponents D.carrier) = 1 := Nat.card_unique
  have : Unique (ConnectedComponents D.carrier) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary D.carrier))
  rw [finsum_unique] at hg ⊢
  omega

/-- **The genera of the bodies.**  If twice the genera less two of each body are its children
less one, times `d`, less its ends, the children add up to the bodies and `m` less one, the ends
to `L` and twice `N`, and `2 g - 2 = (m - 1) d - L`, then the genera of a space made of the
bodies, with `N` nodes, are those of genus `g`. -/
theorem genus_count_of_bodies {β : Type*} [Fintype β] {Y : β → Type*}
    [∀ b, TopologicalSpace (Y b)] [∀ b, Finite (ConnectedComponents (Y b))] {Z : Type*}
    [TopologicalSpace Z] {i : ∀ b, Y b → Z} (he : ∀ b, IsOpenEmbedding (i b))
    (hb : Bijective fun p : Σ b, Y b => i p.1 p.2) {g m d L N : ℕ} {c M : β → ℕ}
    (hbody : ∀ b, ∑ᶠ K : ConnectedComponents (Y b),
      (2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ) - 2) =
        ((c b : ℤ) - 1) * d - M b)
    (hc : ∑ b, c b + 1 = Fintype.card β + m) (hM : ∑ b, M b = L + 2 * N)
    (hg : 2 * (g : ℤ) - 2 = ((m : ℤ) - 1) * d - L) :
    (∑ᶠ K : ConnectedComponents Z, Surface.genus {x // ConnectedComponents.mk x = K}) + N + 1 =
      g + Nat.card (ConnectedComponents Z) := by
  classical
  obtain ⟨h1, h2⟩ := sum_genus_and_card_of_partition he hb
  rw [h1, h2]
  have hY : ∀ b, ∑ᶠ K : ConnectedComponents (Y b),
      (2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ) - 2) =
        2 * ((∑ᶠ K : ConnectedComponents (Y b),
          Surface.genus {x // ConnectedComponents.mk x = K} : ℕ) : ℤ) -
          2 * Nat.card (ConnectedComponents (Y b)) := fun b => by
    have := Fintype.ofFinite (ConnectedComponents (Y b))
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, mul_comm (Fintype.card _ : ℤ)]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ => (hY b).symm.trans (hbody b)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one,
    Finset.card_univ] at hsum
  have hc' : (∑ b, (c b : ℤ)) + 1 = Fintype.card β + m := by exact_mod_cast hc
  have hM' : (∑ b, (M b : ℤ)) = L + 2 * N := by exact_mod_cast hM
  rw [hM', show (∑ b, (c b : ℤ)) - (Fintype.card β : ℤ) = (m : ℤ) - 1 by linarith] at hsum
  rw [← Nat.cast_sum, ← Nat.cast_sum] at hsum
  omega

end StableMappingClass.Moduli
