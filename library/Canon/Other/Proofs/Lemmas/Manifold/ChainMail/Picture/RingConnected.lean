import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Strand
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Oriented

/-!
# The ring of an edge is connected

In each tetrahedron round the edge the ring is a bent segment, and these are joined in the
triangles at the edge as the link of the edge is, which is connected.

## Main results

* `Canon.ChainMail.isPreconnected_blockRing`;
* `Canon.ChainMail.isConnected_edgeRing`.
-/

open Set

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

/-- The ring in one tetrahedron is an arc. -/
theorem isPreconnected_blockRing {i j : Fin 4} (hij : i ≠ j) : IsPreconnected (blockRing i j) := by
  obtain ⟨k, l, hki, hkj, hli, hlj, hkl, hall⟩ : ∃ k l, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l ∧
      ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by
    revert i j; decide
  have huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_forall fun m => by simpa using hall m
  have hsum : ∀ f : Fin 4 → ℝ, ∑ m, f m = f i + f j + f k + f l := fun f => by
    rw [← huniv]
    simp [hij, hki.symm, hli.symm, hkj.symm, hlj.symm, hkl]
    ring
  let a : ℝ → ℝ := fun d => (3 / 2 + |d|) / 4
  let φ : ℝ → Fin 4 → ℝ := fun d m => if m = i ∨ m = j then a d
    else if m = k then a d - 1 / 4 - max 0 (-d) else a d - 1 / 4 - max 0 d
  have hφ : Continuous φ := by
    refine continuous_pi fun m => ?_
    simp only [φ, a]
    split_ifs <;> fun_prop
  suffices blockRing i j = φ '' Icc (-(1 / 6)) (1 / 6) by
    rw [this]
    exact isPreconnected_Icc.image φ hφ.continuousOn
  have vi : ∀ d, φ d i = a d := fun d => by simp [φ]
  have vj : ∀ d, φ d j = a d := fun d => by simp [φ]
  have vk : ∀ d, φ d k = a d - 1 / 4 - max 0 (-d) := fun d => by simp [φ, hki, hkj]
  have vl : ∀ d, φ d l = a d - 1 / 4 - max 0 d := fun d => by simp [φ, hli, hlj, hkl.symm]
  refine Subset.antisymm ?_ ?_
  · rintro w ⟨⟨h0, h1⟩, he, hle, m, hmi, hmj, hm⟩
    rw [hsum] at h1
    have hk := hle k hki hkj
    have hl := hle l hli hlj
    have hk0 := h0 k
    have hl0 := h0 l
    have hmax : w k + 1 / 4 = w i ∨ w l + 1 / 4 = w i := by
      rcases hall m with rfl | rfl | rfl | rfl
      · exact absurd rfl hmi
      · exact absurd rfl hmj
      · exact .inl hm
      · exact .inr hm
    refine ⟨w k - w l, ?_, funext fun n => ?_⟩
    · constructor <;> rcases hmax with h | h <;> linarith
    have ha : a (w k - w l) = w i := by
      simp only [a]
      rcases hmax with h | h
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    rcases hall n with rfl | rfl | rfl | rfl
    · rw [vi, ha]
    · rw [vj, ha, he]
    · rw [vk, ha]
      rcases hmax with h | h
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; linarith
    · rw [vl, ha]
      rcases hmax with h | h
      · rw [max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]; linarith
  · rintro _ ⟨d, ⟨hd₀, hd₁⟩, rfl⟩
    have habs : |d| ≤ 1 / 6 := abs_le.2 ⟨hd₀, hd₁⟩
    have ha : a d = (3 / 2 + |d|) / 4 := rfl
    have h0 := abs_nonneg d
    have hp : max 0 d + max 0 (-d) = |d| := by
      rcases le_total 0 d with h | h
      · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (by linarith)]; ring
    have hp0 := le_max_left 0 d
    have hp1 := le_max_left 0 (-d)
    refine ⟨⟨fun n => ?_, ?_⟩, (vi d).trans (vj d).symm, fun n hn hn' => ?_, ?_⟩
    · rcases hall n with rfl | rfl | rfl | rfl <;> simp only [vi, vj, vk, vl] <;> linarith
    · rw [hsum, vi, vj, vk, vl]; linarith
    · rcases hall n with rfl | rfl | rfl | rfl
      · exact absurd rfl hn
      · exact absurd rfl hn'
      · rw [vk, vi]; linarith
      · rw [vl, vi]; linarith
    · rcases le_total 0 d with h | h
      · exact ⟨k, hki, hkj, by rw [vk, vi, max_eq_left (by linarith)]; ring⟩
      · exact ⟨l, hli, hlj, by rw [vl, vi, max_eq_left h]; ring⟩

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The ring of an edge is connected. -/
theorem isConnected_edgeRing [Nontrivial V] (e : T.Simplex 1) : IsConnected (edgeRing T e) := by
  classical
  have hne : e 0 ≠ e 1 := fun h => zero_ne_one (e.injective h)
  have hev : e.vertices = {e 0, e 1} := by
    ext v
    simp [OrderedSimplicialComplex.Simplex.vertices, Fin.exists_fin_two, eq_comm]
  have hcard : e.vertices.card = 2 := by rw [hev, Finset.card_pair hne]
  set G := SimplicialComplex.linkGraph T.toAbstractSimplicialComplex e.vertices
  have hG : G.Connected := T.isSingularManifold.edge_link_connected _ e.2.2 hcard
  set S := edgeRing T e
  -- the points of the ring in the triangles at the edge
  have hP : ∀ u : SimplicialComplex.linkVertices T.toAbstractSimplicialComplex e.vertices,
      ∃ x ∈ S, x.1 u.1 = 1 / 6 ∧ ∀ v, v ∉ insert u.1 e.vertices → x.1 v = 0 := by
    rintro ⟨u, hu, hf⟩
    have hu' : u ≠ e 0 ∧ u ≠ e 1 := by simpa [hev] using hu
    let f : V → ℝ := Pi.single (e 0) (5 / 12) + Pi.single (e 1) (5 / 12) + Pi.single u (1 / 6)
    have fz : ∀ v, v ∉ insert u e.vertices → f v = 0 := fun v hv => by
      simp [hev] at hv
      simp [f, hv.1, hv.2.1, hv.2.2]
    have hmem : f ∈ geometricRealization T.toAbstractSimplicialComplex := by
      refine mem_iUnion₂.2 ⟨_, hf, ⟨fun v => ?_, ?_⟩, fz⟩
      · simp only [f, Pi.add_apply, Pi.single_apply]
        split_ifs <;> norm_num
      · simp only [f, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
          if_true]
        norm_num
    have f0 : f (e 0) = 5 / 12 := by simp [f, hne, hu'.1.symm]
    have f1 : f (e 1) = 5 / 12 := by simp [f, hne.symm, hu'.2.symm]
    have fu : f u = 1 / 6 := by simp [f, hu'.1, hu'.2]
    refine ⟨⟨f, hmem⟩, ⟨f0.trans f1.symm, fun v hv hv' => ?_, u, hu'.1, hu'.2, ?_⟩, fu, fz⟩
    · show f v + 1 / 4 ≤ f (e 0)
      rw [f0]
      rcases eq_or_ne v u with rfl | hvu
      · rw [fu]; norm_num
      · rw [fz v (by simp [hev, hv, hv', hvu])]; norm_num
    · show f u + 1 / 4 = f (e 0)
      rw [f0, fu]; norm_num
  choose P hPS hPu hPz using hP
  -- the pieces in the tetrahedra are connected
  have piece : ∀ t : T.Simplex 3, e.vertices ⊆ t.vertices →
      IsPreconnected (S ∩ tetPart T t) := by
    intro t ht
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (ht (show e 0 ∈ e.vertices by simp [hev]))
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (ht (show e 1 ∈ e.vertices by simp [hev]))
    have hij : i < j := by
      rcases lt_trichotomy i j with h | h | h
      · exact h
      · exact absurd ((hi.symm.trans (congrArg _ h)).trans hj) hne
      · have h₁ := t.2.1 j i h
        rw [hi, hj] at h₁
        exact absurd h₁ (OrderedSimplicialComplex.rel_asymm (e.2.1 0 1 Fin.zero_lt_one))
    have hedge : t.edge i j hij = e := Subtype.ext (funext fun k => by
      fin_cases k
      · exact hi
      · exact hj)
    have hS : S = edgeRing T (t.edge i j hij) := by rw [hedge]
    let g : blockRing i j → Space T := fun w =>
      OrderedSimplicialComplex.Simplex.toRealization t ⟨w.1, w.2.1⟩
    have hg : Continuous g := (OrderedSimplicialComplex.Simplex.toRealization t).continuous.comp
      (continuous_subtype_val.subtype_mk _)
    have hgw : ∀ w, g w ∈ tetPart T t ∧ tetWeights T t (g w) = w.1 := fun w => by
      refine ⟨fun u hu => OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero t _ hu,
        funext fun m => OrderedSimplicialComplex.Simplex.toRealization_apply t _ m⟩
    have e' : S ∩ tetPart T t = range g := by
      refine Subset.antisymm (fun x ⟨hx, hxt⟩ => ⟨⟨tetWeights T t x, ?_⟩, ?_⟩) ?_
      · exact (mem_blockRing_iff hxt hij).2 (hS ▸ hx)
      · refine Subtype.ext (funext fun u => ?_)
        by_cases hu : u ∈ t.vertices
        · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
          exact congrFun (hgw _).2 m
        · rw [(hgw _).1 u hu, hxt u hu]
      · rintro _ ⟨w, rfl⟩
        refine ⟨?_, (hgw w).1⟩
        rw [hS, ← mem_blockRing_iff (hgw w).1 hij, (hgw w).2]
        exact w.2
    rw [e']
    have : PreconnectedSpace (blockRing i j) :=
      Subtype.preconnectedSpace (isPreconnected_blockRing hij.ne)
    exact isPreconnected_range hg
  have inPiece : ∀ u, ∀ t : T.Simplex 3, insert u.1 e.vertices ⊆ t.vertices →
      P u ∈ S ∩ tetPart T t := fun u t ht =>
    ⟨hPS u, fun v hv => hPz u v fun h => hv (ht h)⟩
  have join : ∀ u (t : T.Simplex 3), insert u.1 e.vertices ⊆ t.vertices →
      ∀ y ∈ S ∩ tetPart T t, y ∈ connectedComponentIn S (P u) := fun u t ht y hy =>
    (piece t ((Finset.subset_insert _ _).trans ht)).subset_connectedComponentIn
      (inPiece u t ht) inter_subset_left hy
  obtain ⟨u₀⟩ := hG.nonempty
  have step : ∀ {u w}, G.Adj u w → P w ∈ connectedComponentIn S (P u) := by
    intro u w huw
    have hne' : u.1 ≠ w.1 := fun h => G.ne_of_adj huw (Subtype.ext h)
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 huw
    all_goals
      obtain ⟨t, ht⟩ := OrderedSimplicialComplex.exists_simplex (n := 3) h (by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hcard]
        · first | exact u.2.1 | exact w.2.1
        · simp [hne', hne'.symm, u.2.1, w.2.1])
      refine join u t (by rw [ht]; intro v hv; simp at hv ⊢; tauto) _
        (inPiece w t (by rw [ht]; intro v hv; simp at hv ⊢; tauto))
  have reach : ∀ w, P w ∈ connectedComponentIn S (P u₀) := fun w => by
    have hw := hG.preconnected u₀ w
    rw [SimpleGraph.reachable_iff_reflTransGen] at hw
    induction hw with
    | refl => exact mem_connectedComponentIn (hPS u₀)
    | tail _ hadj ih => rw [connectedComponentIn_eq ih]; exact step hadj
  refine ⟨⟨P u₀, hPS u₀⟩, ?_⟩
  suffices S ⊆ connectedComponentIn S (P u₀) by
    rw [this.antisymm (connectedComponentIn_subset S _)]
    exact isPreconnected_connectedComponentIn
  intro y hy
  obtain ⟨t, ht⟩ := exists_mem_tetPart y (show (1 / 2 : ℝ) < 1 by norm_num)
    (edgeRing_subset_levelSet e hy).1
  obtain ⟨he, -, v, -, -, hv⟩ := id hy
  have hpos : 0 < y.1 (e 0) := by linarith [coord_nonneg y v]
  have hsub : e.vertices ⊆ t.vertices := fun v hv => by
    rw [hev, Finset.mem_insert, Finset.mem_singleton] at hv
    by_contra hn
    rcases hv with rfl | rfl
    · exact hpos.ne' (ht _ hn)
    · exact (he ▸ hpos).ne' (ht _ hn)
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ t.vertices, u ∉ e.vertices :=
    Finset.exists_mem_notMem_of_card_lt_card (by
      rw [hcard, OrderedSimplicialComplex.Simplex.card_vertices]
      norm_num)
  have huf : insert u e.vertices ∈ T.faces :=
    (T.isRelLowerSet_faces t.2.2).2 (Finset.insert_subset hu hsub) (Finset.insert_nonempty _ _)
  rw [connectedComponentIn_eq (reach ⟨u, hu', huf⟩)]
  exact join ⟨u, hu', huf⟩ t (Finset.insert_subset hu hsub) y ⟨hy, ht⟩

end Canon.ChainMail

end
