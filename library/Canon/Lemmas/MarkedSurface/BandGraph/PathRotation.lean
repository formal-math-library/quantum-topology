/-
The closed path of a loop is unique up to the triangle at which it starts.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.LoopPathExists

/-!
# The closed path of a loop is unique up to rotation

Two closed paths of triangles that are followed by homotopic loops give chains of lifted triangles
that are translated by one deck transformation. In the tree of lifted triangles such chains have a
triangle in common, and from there on they agree, as a chain that never turns back is determined by
its ends.

## Main results

* `FareySet.IsTriangleChain.exists_common_side`: two chains translated by one transformation cross a
  common side in the same direction.
* `MarkedSurface.CrossingPath.FollowsLoop.exists_rotation`: the closed path of a loop is unique up
  to rotation.
-/

open Set FareySet FareySet.IdealTriangulation
open scoped Manifold

namespace FareySet

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι}

/-- A chain of triangles that never turns back: the triangle `X j` is left by the side `out j`, and
the next one is entered by the side `inn j`. -/
structure IsTriangleChain (label : Sym2 C → Option ι) (X : ℕ → Fin 3 → C) (out inn : ℕ → Fin 3) :
    Prop where
  isCorner : ∀ j k, IsCorner label (X j k) (X j (k + 1)) (X j (k + 2))
  link : ∀ j, X (j + 1) (inn j) = X j (out j + 1) ∧ X (j + 1) (inn j + 1) = X j (out j)
  turn : ∀ j, inn j ≠ out (j + 1)

namespace IsTriangleChain

variable {X X' : ℕ → Fin 3 → C} {out out' inn inn' : ℕ → Fin 3}
  (h : IsTriangleChain label X out inn) (h' : IsTriangleChain label X' out' inn')

private theorem tripleOnArc_rotate {p q : C} (B : Fin 3 → C) (k : Fin 3) :
    TripleOnArc p q (B k, B (k + 1), B (k + 2)) ↔ TripleOnArc p q (B 0, B 1, B 2) := by
  rw [← cornerAt_vertices, tripleOnArc_cornerAt]

include h in
/-- Another triangle lies beyond one side of a triangle of the chain only. -/
theorem side_unique {j j' : ℕ} {k l : Fin 3}
    (hk : TripleOnArc (X j k) (X j (k + 1)) (X j' 0, X j' 1, X j' 2))
    (hl : TripleOnArc (X j l) (X j (l + 1)) (X j' 0, X j' 1, X j' 2)) : k = l := by
  refine eq_of_tripleOnArc_cornerVertex (c := (X j 0, X j 1, X j 2)) (A := (X j' 0, X j' 1, X j' 2))
    (h.isCorner j 0).1 (h.isCorner j' 0).1 ?_ ?_
  · simpa [cornerVertex_vertices] using hk
  · simpa [cornerVertex_vertices] using hl

variable (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
  (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
  (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)

include h hdiag not_crosses

/-- The first triangle lies behind each side that the chain crosses. -/
theorem tripleOnArc_first (n : ℕ) :
    TripleOnArc (X n (out n + 1)) (X n (out n)) (X 0 0, X 0 1, X 0 2) := by
  induction n with
  | zero => exact (tripleOnArc_rotate _ (out 0)).1 (tripleOnArc_self (h.isCorner 0 (out 0)).1)
  | succ n ih =>
    obtain ⟨e1, e2⟩ := h.link n
    rw [← e1, ← e2] at ih
    refine ((h.isCorner 0 0).tripleOnArc_or hdiag not_crosses
      (h.isCorner (n + 1) (out (n + 1))).2.1).resolve_left fun hb => h.turn n ?_
    exact h.side_unique (j' := 0) ih (by simpa using hb)

/-- The later triangles lie beyond each side that the chain crosses. -/
theorem tripleOnArc_later (j n : ℕ) :
    TripleOnArc (X j (out j)) (X j (out j + 1))
      (X (j + n + 1) 0, X (j + n + 1) 1, X (j + n + 1) 2) := by
  induction n generalizing j with
  | zero =>
    obtain ⟨e1, e2⟩ := h.link j
    rw [← e1, ← e2]
    exact (tripleOnArc_rotate _ (inn j)).1 (tripleOnArc_self (h.isCorner (j + 1) (inn j)).1)
  | succ n ih =>
    obtain ⟨e1, e2⟩ := h.link j
    refine ((h.isCorner (j + (n + 1) + 1) 0).tripleOnArc_or hdiag not_crosses
      (h.isCorner j (out j)).2.1).resolve_right fun hb => h.turn j ?_
    rw [← e1, ← e2] at hb
    have := ih (j + 1)
    rw [show j + 1 + n + 1 = j + (n + 1) + 1 by omega] at this
    exact h.side_unique (by simpa using hb) this

/-- A pair that separates the first triangle from a later one is a side that the chain crosses. -/
theorem exists_of_mem_sepSet {n : ℕ} {t : Sym2 C}
    (ht : t ∈ sepSet label (X 0 0, X 0 1, X 0 2) (X n 0, X n 1, X n 2)) :
    ∃ i < n, t = s(X i (out i), X i (out i + 1)) := by
  induction n with
  | zero => exact absurd ht.2 (not_separates_self (h.isCorner 0 0).1)
  | succ n ih =>
    obtain ⟨e1, e2⟩ := h.link n
    by_cases hte : t = s(X n (out n), X n (out n + 1))
    · exact ⟨n, n.lt_succ_self, hte⟩
    · have hY : IsCorner label (X n (out n + 1)) (X n (out n)) (X (n + 1) (inn n + 2)) := by
        rw [← e1, ← e2]
        exact h.isCorner (n + 1) (inn n)
      have hXn : (X n (out n), X n (out n + 1), X n (out n + 2)) =
          cornerAt (X n 0, X n 1, X n 2) (out n) := (cornerAt_vertices _ _).symm
      have hYn : (X n (out n + 1), X n (out n), X (n + 1) (inn n + 2)) =
          cornerAt (X (n + 1) 0, X (n + 1) 1, X (n + 1) 2) (inn n) := by
        rw [cornerAt_vertices, e1, e2]
      rw [← sepSet_cornerAt label _ _ (inn n), ← hYn] at ht
      have hs := (separates_adjacent_iff hdiag not_crosses (h.isCorner n (out n)) hY ht.1 hte _).2
        ht.2
      obtain ⟨i, hi, e⟩ := ih (by
        rw [← sepSet_cornerAt label _ _ (out n), ← hXn]
        exact ⟨ht.1, hs⟩)
      exact ⟨i, hi.trans n.lt_succ_self, e⟩

include h' finite_crosses in
/-- **Two chains translated by one transformation cross a common side** in the same direction. -/
theorem exists_common_side {G : Type*} [Group G] [MulAction G C]
    (hbtw : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c))
    (hlabel : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    {g : G} {d d' : ℕ} (hd' : 0 < d') (hg : ∀ n k, X (n * d) k = g ^ n • X 0 k)
    (hg' : ∀ n k, X' (n * d') k = g ^ n • X' 0 k) :
    ∃ i j, X' j (out' j) = X i (out i) ∧ X' j (out' j + 1) = X i (out i + 1) := by
  set A : C × C × C := (X' 0 0, X' 0 1, X' 0 2) with hA
  set B : C × C × C := (X 0 0, X 0 1, X 0 2) with hB
  set n := 2 * (sepSet label A B).ncard + 1 with hn
  have hA' : (X' (n * d') 0, X' (n * d') 1, X' (n * d') 2) = g ^ n • A := by
    simp only [hg', hA, Prod.smul_mk]
  have hB' : (X (n * d) 0, X (n * d) 1, X (n * d) 2) = g ^ n • B := by
    simp only [hg, hB, Prod.smul_mk]
  obtain ⟨t, ht, hts⟩ : ∃ t ∈ sepSet label A (g ^ n • A),
      t ∉ sepSet label A B ∪ sepSet label (g ^ n • A) (g ^ n • B) := by
    by_contra! hsub
    have h1 := ncard_le_ncard (fun t ht => hsub t ht)
      ((finite_sepSet finite_crosses (h'.isCorner 0 0).1 (h.isCorner 0 0).1).union (by
        rw [← hA', ← hB']
        exact finite_sepSet finite_crosses (h'.isCorner _ 0).1 (h.isCorner _ 0).1))
    have h2 := ncard_union_le (sepSet label A B) (sepSet label (g ^ n • A) (g ^ n • B))
    rw [ncard_sepSet_smul hbtw hlabel] at h2
    have h3 := ncard_sepSet_chain hdiag not_crosses finite_crosses h'.isCorner h'.link h'.turn
      (n * d')
    rw [hA', ← hA] at h3
    have := Nat.le_mul_of_pos_right n hd'
    omega
  obtain ⟨hl, p, q, rfl, h1, h2⟩ := ht
  have h3 : TripleOnArc p q B :=
    ((h.isCorner 0 0).tripleOnArc_or hdiag not_crosses hl).resolve_right fun hb =>
      hts (Or.inl ⟨hl, p, q, rfl, h1, hb⟩)
  have h4 : TripleOnArc q p (g ^ n • B) := by
    have := (h.isCorner (n * d) 0).tripleOnArc_or hdiag not_crosses hl
    simp only [zero_add, hB'] at this
    exact this.resolve_left fun hb => hts (Or.inr ⟨hl, q, p, Sym2.eq_swap, h2, hb⟩)
  have key : ∀ {Y : ℕ → Fin 3 → C} {o i : ℕ → Fin 3}, IsTriangleChain label Y o i → ∀ m,
      TripleOnArc p q (Y 0 0, Y 0 1, Y 0 2) → TripleOnArc q p (Y m 0, Y m 1, Y m 2) →
      ∃ j, Y j (o j) = q ∧ Y j (o j + 1) = p := by
    intro Y o i hY m hp hq
    obtain ⟨j, -, e⟩ := hY.exists_of_mem_sepSet hdiag not_crosses ⟨hl, p, q, rfl, hp, hq⟩
    have hj := hY.tripleOnArc_first hdiag not_crosses j
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨hp, hj⟩ (not_tripleOnArc_both (hY.isCorner 0 0).1)
    · exact ⟨j, rfl, rfl⟩
  obtain ⟨i, hi, hi'⟩ := key h (n * d) h3 (by rw [hB']; exact h4)
  obtain ⟨j, hj, hj'⟩ := key h' (n * d') h1 (by rw [hA']; exact h2)
  exact ⟨i, j, hj.trans hi.symm, hj'.trans hi'.symm⟩

end IsTriangleChain

end FareySet

namespace MarkedSurface.CrossingPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d d' : ℕ}
  {c : CrossingPath R.triangulation.side d} {c' : CrossingPath R.triangulation.side d'}

/-- The lifted triangles of a closed path, continued by the deck transformation. -/
private theorem exists_isTriangleChain {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
    {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
    {π : C × C × C → Fin R.faceCount × Fin 3}
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hc : c.IsClosed) {g : G} {cl : ℕ → Fin 3 → C}
    (hcl : ∀ i (hi : i < d + 1), L.IsLiftedFace π (c.face ⟨i, hi⟩) (cl i))
    (hlink : ∀ i (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩) = cl i (c.exit ⟨i, hi⟩ + 1) ∧
      cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩))
    (hg : ∀ k, cl d k = g • cl 0 k) :
    ∃ X : ℕ → Fin 3 → C, (∀ m j k, X (m * d + j) k = g ^ m • X j k) ∧
      (∀ j, L.IsLiftedFace π (c.face ⟨j % d, (Nat.mod_lt j hc.1).trans d.lt_succ_self⟩) (X j)) ∧
      IsTriangleChain L.label X (fun j => c.exit ⟨j % d, Nat.mod_lt j hc.1⟩)
        fun j => c.entry ⟨j % d, Nat.mod_lt j hc.1⟩ := by
  obtain ⟨hd, -, hwrap⟩ := hc
  have hlt : ∀ j, j % d < d := fun j => Nat.mod_lt _ hd
  have hface : ∀ j, L.IsLiftedFace π (c.face ⟨j % d, (hlt j).trans d.lt_succ_self⟩)
      fun k => g ^ (j / d) • cl (j % d) k := fun j => (hcl _ _).smul hπ _
  have hsucc : ∀ j, (fun k => g ^ ((j + 1) / d) • cl ((j + 1) % d) k) =
      fun k => g ^ (j / d) • cl (j % d + 1) k := fun j => by
    have h := Nat.div_add_mod j d
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (hlt j)) with hj | hj
    · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique hd).2
        (show j % d + 1 + d * (j / d) = j + 1 ∧ j % d + 1 < d from ⟨by omega, hj⟩)
      simp only [e1, e2]
    · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique hd).2
        (show 0 + d * (j / d + 1) = j + 1 ∧ 0 < d from ⟨by rw [mul_add]; omega, hd⟩)
      funext k
      rw [show j % d + 1 = d from hj]
      simp only [e1, e2, pow_succ, mul_smul, hg]
  refine ⟨fun j k => g ^ (j / d) • cl (j % d) k, fun m j k => ?_, hface, fun j k => (hface j k).1,
    fun j => ?_, fun j => ?_⟩
  · simp only [add_comm (m * d) j, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd,
      add_comm (j / d) m, pow_add, mul_smul]
  · have h1 := fun k => congrFun (hsucc j) k
    exact ⟨(h1 _).trans (congrArg _ (hlink _ (hlt j)).1),
      (h1 _).trans (congrArg _ (hlink _ (hlt j)).2)⟩
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt (hlt j)) with hj | hj
    · exact c.entry_ne_exit _ _ (by
        show j % d + 1 = (j + 1) % d
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hj])
    · exact hwrap _ _ hj (by
        show (j + 1) % d = 0
        rw [← Nat.mod_add_mod, show j % d + 1 = d from hj, Nat.mod_self])

variable [T2Space S] [CompactSpace S] [ConnectedSpace S]

/-- **The closed path of a closed loop is unique up to rotation**: closed paths followed by
homotopic loops run through the same triangles and cross the same arcs in the same order, one
starting `r` crossings later than the other. -/
theorem FollowsLoop.exists_rotation {ζ ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hc : c.FollowsLoop ζ) (hc' : c'.FollowsLoop ζ') (hom : ζ.Homotopic ζ') :
    d = d' ∧ ∃ r : ℕ, ∀ (i : Fin d) (j : Fin d'), (j : ℕ) = (i + r) % d →
      c'.face j.castSucc = c.face i.castSucc ∧ c'.exit j = c.exit i ∧ c'.entry j = c.entry i ∧
        c'.label j = c.label i := by
  obtain rfl := hc.length_eq hc' hom
  refine ⟨rfl, ?_⟩
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  obtain ⟨g, cl, hd, hcl, hlink, hg⟩ := hc.exists_isLoopDeck hom.symm hπ hL
  obtain ⟨g', cl', hd', hcl', hlink', hg'⟩ :=
    hc'.exists_isLoopDeck (ContinuousMap.Homotopic.refl ζ') hπ hL
  obtain ⟨k, rfl⟩ := L.exists_eq_conj hd hd'
  obtain ⟨X, hXg, hX, hXc⟩ := exists_isTriangleChain hπ hc.1 (cl := fun i a => k • cl i a)
    (g := k * g * k⁻¹) (fun i hi => (hcl i hi).smul hπ k)
    (fun i hi => ⟨congrArg (k • ·) (hlink i hi).1, congrArg (k • ·) (hlink i hi).2⟩)
    (fun a => by rw [hg, ← mul_smul, ← mul_smul, inv_mul_cancel_right])
  obtain ⟨Y, hYg, hY, hYc⟩ := exists_isTriangleChain hπ hc'.1 hcl' hlink' hg'
  have hd0 : 0 < d := hc.1.1
  obtain ⟨i, j, h1, h2⟩ := hXc.exists_common_side hYc L.label_eq_none_of_isDiag L.not_crosses
    L.finite_crosses L.btw_smul L.label_smul hd0 (fun n a => hXg n 0 a) (fun n a => hYg n 0 a)
  have hnext : ∀ m a, Y (m + (d - 1) + 1) a = (k * g * k⁻¹) • Y m a ∧
      X (m + (d - 1) + 1) a = (k * g * k⁻¹) • X m a := fun m a => by
    have e : m + (d - 1) + 1 = 1 * d + m := by omega
    rw [e, hYg, hXg, pow_one]
    exact ⟨rfl, rfl⟩
  have hlater := fun m => hYc.tripleOnArc_later L.label_eq_none_of_isDiag L.not_crosses m (d - 1)
  have hlater' := fun m => hXc.tripleOnArc_later L.label_eq_none_of_isDiag L.not_crosses m (d - 1)
  have step : ∀ m n, Y m = X n →
      c'.exit ⟨m % d, Nat.mod_lt _ hd0⟩ = c.exit ⟨n % d, Nat.mod_lt _ hd0⟩ →
      c'.entry ⟨m % d, Nat.mod_lt _ hd0⟩ = c.entry ⟨n % d, Nat.mod_lt _ hd0⟩ ∧
        Y (m + 1) = X (n + 1) := fun m n e hx => by
    have h1 := hYc.link m
    have h2 := hXc.link n
    simp only [e, hx] at h1
    exact ((hY (m + 1)).eq_of_two (hX (n + 1)) (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)).2
  have key : ∀ m, Y (j + m) = X (i + m) ∧ c'.exit ⟨(j + m) % d, Nat.mod_lt _ hd0⟩ =
      c.exit ⟨(i + m) % d, Nat.mod_lt _ hd0⟩ := by
    intro m
    induction m with
    | zero => exact ((hY j).eq_of_two (hX i) h1 h2).2.symm
    | succ m ih =>
      have e := (step _ _ ih.1 ih.2).2
      refine ⟨e, hXc.side_unique (j := i + m + 1) (j' := i + m + 1 + (d - 1) + 1) ?_ (hlater' _)⟩
      have := hlater (j + m + 1)
      simp only [(hnext _ _).1, e] at this
      simp only [(hnext _ _).2]
      exact this
  refine ⟨j + (d - 1) * i, fun a b hb => ?_⟩
  have e1 : (i + (a + (d - 1) * i)) % d = a := by
    rw [show i + (a + (d - 1) * i) = a + d * i by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
      rw [Nat.succ_sub_one, Nat.succ_mul]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2]
  have e2 : (j + (a + (d - 1) * i)) % d = b := by
    rw [hb]
    congr 1
    omega
  obtain ⟨hYX, hx⟩ := key (a + (d - 1) * i)
  have hn := (step _ _ hYX hx).1
  have hf := ((hY _).eq_of_two (hX _) (k := 0) (k' := 0) (congrFun hYX 0) (congrFun hYX 1)).1
  simp only [e1, e2, Fin.eta] at hx hn
  simp only [e1, e2] at hf
  refine ⟨hf, hx, hn, Sum.inl_injective (β := Fin R.segmentCount)
    ((c'.side_exit b).symm.trans (Eq.trans ?_ (c.side_exit a)))⟩
  rw [hx]
  exact congrArg (fun f => R.triangulation.side f (c.exit a)) hf

end MarkedSurface.CrossingPath
