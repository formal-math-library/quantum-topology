/-
The number of crossings of the closed paths of one loop.
-/
import Canon.Lemmas.FareySet.DualTree
import Canon.Lemmas.MarkedSurface.BandGraph.LoopValue
import Canon.Lemmas.MarkedSurface.SnakeGraph.RealisationChart

/-!
# All closed paths of one loop cross equally often

In the tree of lifted triangles a chain that never turns back moves one step away from its first
triangle at each crossing. A closed path gives a periodic chain, so the crossings are the
translation length of its deck transformation, and that is the same for conjugates and inverses.

## Main results

* `FareySet.ncard_sepSet_chain`: a chain that does not turn back.
* `MarkedSurface.CrossingPath.FollowsLoop.length_eq`: the crossings depend only on the loop.
* `MarkedSurface.CrossingPath.FollowsLoop.not_nullhomotopic`: contractible loops follow no path.
-/

open Set FareySet FareySet.IdealTriangulation
open scoped Manifold

namespace FareySet

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι}

omit [CircularOrder C] in
/-- The corner of a triangle at a vertex. -/
theorem cornerAt_vertices (X : Fin 3 → C) (k : Fin 3) :
    cornerAt (X 0, X 1, X 2) k = (X k, X (k + 1), X (k + 2)) := by
  fin_cases k <;> rfl

omit [CircularOrder C] in
/-- The vertices of a triangle. -/
theorem cornerVertex_vertices (X : Fin 3 → C) (k : Fin 3) :
    cornerVertex (X 0, X 1, X 2) k = X k := by
  fin_cases k <;> rfl

/-- Separation is symmetric. -/
theorem sepSet_comm (A B : C × C × C) : sepSet label A B = sepSet label B A := by
  ext t
  constructor <;> rintro ⟨ht, p, q, rfl, h1, h2⟩ <;> exact ⟨ht, q, p, Sym2.eq_swap, h2, h1⟩

section Tree

variable (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
  (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
  (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)

include hdiag not_crosses finite_crosses in
/-- The number of separating pairs satisfies the triangle inequality. -/
theorem ncard_sepSet_le {X Y Z : Fin 3 → C} (hX : IsCorner label (X 0) (X 1) (X 2))
    (hY : IsCorner label (Y 0) (Y 1) (Y 2)) (hZ : IsCorner label (Z 0) (Z 1) (Z 2)) :
    (sepSet label (X 0, X 1, X 2) (Z 0, Z 1, Z 2)).ncard ≤
      (sepSet label (X 0, X 1, X 2) (Y 0, Y 1, Y 2)).ncard +
        (sepSet label (Y 0, Y 1, Y 2) (Z 0, Z 1, Z 2)).ncard := by
  refine (ncard_le_ncard ?_ ((finite_sepSet finite_crosses hX.1 hY.1).union
    (finite_sepSet finite_crosses hY.1 hZ.1))).trans (ncard_union_le _ _)
  rintro t ⟨ht, p, q, rfl, h1, h2⟩
  rcases hY.tripleOnArc_or hdiag not_crosses ht with h | h
  · exact Or.inr ⟨ht, p, q, rfl, h, h2⟩
  · exact Or.inl ⟨ht, p, q, rfl, h1, h⟩

include hdiag not_crosses finite_crosses in
/-- **A chain of triangles that never turns back** is separated from its first triangle by one
more pair at each step. -/
theorem ncard_sepSet_chain {X : ℕ → Fin 3 → C} {out inn : ℕ → Fin 3}
    (hX : ∀ j k, IsCorner label (X j k) (X j (k + 1)) (X j (k + 2)))
    (hlink : ∀ j, X (j + 1) (inn j) = X j (out j + 1) ∧ X (j + 1) (inn j + 1) = X j (out j))
    (hturn : ∀ j, inn j ≠ out (j + 1)) (n : ℕ) :
    (sepSet label (X 0 0, X 0 1, X 0 2) (X n 0, X n 1, X n 2)).ncard = n := by
  have hrot : ∀ {p q : C} (B : Fin 3 → C) (k : Fin 3),
      TripleOnArc p q (B k, B (k + 1), B (k + 2)) ↔ TripleOnArc p q (B 0, B 1, B 2) :=
    fun {p q} B k => by rw [← cornerAt_vertices, tripleOnArc_cornerAt]
  have h3 : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k := by decide
  suffices key : ∀ n, (sepSet label (X 0 0, X 0 1, X 0 2) (X n 0, X n 1, X n 2)).ncard = n ∧
      ¬ TripleOnArc (X n (out n)) (X n (out n + 1)) (X 0 0, X 0 1, X 0 2) from (key n).1
  intro n
  induction n with
  | zero =>
    refine ⟨?_, fun h => not_tripleOnArc_self (hX 0 (out 0)).1 ((hrot _ _).2 h)⟩
    rw [show sepSet label (X 0 0, X 0 1, X 0 2) (X 0 0, X 0 1, X 0 2) = ∅ from
      eq_empty_of_forall_notMem fun t ht => not_separates_self (hX 0 0).1 ht.2, ncard_empty]
  | succ n ih =>
    obtain ⟨hn, hout⟩ := ih
    obtain ⟨e1, e2⟩ := hlink n
    have hY : IsCorner label (X n (out n + 1)) (X n (out n)) (X (n + 1) (inn n + 2)) := by
      rw [← e1, ← e2]
      exact hX (n + 1) (inn n)
    rcases ncard_sepSet_adjacent hdiag not_crosses finite_crosses (hX 0 0) (hX n (out n)) hY with
      ⟨h, -⟩ | ⟨h, hcard⟩
    · exact absurd ((hrot _ 0).1 (by simpa using h)) hout
    · have hXn : (X n (out n), X n (out n + 1), X n (out n + 2)) =
          cornerAt (X n 0, X n 1, X n 2) (out n) := (cornerAt_vertices _ _).symm
      have hYn : (X n (out n + 1), X n (out n), X (n + 1) (inn n + 2)) =
          cornerAt (X (n + 1) 0, X (n + 1) 1, X (n + 1) 2) (inn n) := by
        rw [cornerAt_vertices, e1, e2]
      rw [hXn, hYn, sepSet_cornerAt, sepSet_cornerAt] at hcard
      simp only [zero_add] at hcard h
      refine ⟨by rw [hcard, hn], fun hbad => hturn n ?_⟩
      refine eq_of_tripleOnArc_cornerVertex (c := (X (n + 1) 0, X (n + 1) 1, X (n + 1) 2))
        (A := (X 0 0, X 0 1, X 0 2))
        (hX (n + 1) 0).1 (hX 0 0).1 ?_ ?_
      · rw [← e1, ← e2] at h
        simpa [cornerVertex_vertices] using h
      · simpa [cornerVertex_vertices] using hbad

end Tree

/-! ### Translation lengths -/

section Action

variable {G : Type*} [Group G] [MulAction G C]
  (hbtw : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c))
  (hlabel : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)

include hbtw hlabel in
/-- A separating pair is moved to a separating pair. -/
theorem mem_sepSet_smul (g : G) {A B : C × C × C} {t : Sym2 C} (ht : t ∈ sepSet label A B) :
    Sym2.map (fun x => g • x) t ∈ sepSet label (g • A) (g • B) := by
  obtain ⟨hs, p, q, rfl, h1, h2⟩ := ht
  have hon : ∀ {u w x : C}, OnArc u w x → OnArc (g • u) (g • w) (g • x) := by
    rintro u w x (rfl | rfl | h)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (sbtw_smul_of_btw_smul hbtw g h))]
  exact ⟨by rw [hlabel]; exact hs, g • p, g • q, Sym2.map_mk _ _ _,
    ⟨hon h1.1, hon h1.2.1, hon h1.2.2⟩, ⟨hon h2.1, hon h2.2.1, hon h2.2.2⟩⟩

include hbtw hlabel in
/-- The group keeps the number of separating pairs. -/
theorem ncard_sepSet_smul (g : G) (A B : C × C × C) :
    (sepSet label (g • A) (g • B)).ncard = (sepSet label A B).ncard := by
  rw [← ncard_image_of_injective (sepSet label A B)
    (Sym2.map.injective (MulAction.injective (β := C) g))]
  congr 1
  refine subset_antisymm (fun t ht => ?_) (fun t ht => ?_)
  · refine ⟨Sym2.map (fun x => g⁻¹ • x) t, ?_, ?_⟩
    · simpa using mem_sepSet_smul hbtw hlabel g⁻¹ ht
    · rw [Sym2.map_map]
      simp
  · obtain ⟨u, hu, rfl⟩ := ht
    exact mem_sepSet_smul hbtw hlabel g hu

variable (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
  (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
  (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)

include hbtw hlabel in
/-- A translate of a triangle is a triangle. -/
theorem isCorner_smul_of_btw (g : G) {a b c : C} (h : IsCorner label a b c) :
    IsCorner label (g • a) (g • b) (g • c) :=
  ⟨sbtw_smul_of_btw_smul hbtw g h.1, by rw [← Sym2.map_mk, hlabel]; exact h.2.1,
    by rw [← Sym2.map_mk, hlabel]; exact h.2.2.1, by rw [← Sym2.map_mk, hlabel]; exact h.2.2.2⟩

include hbtw hlabel hdiag not_crosses finite_crosses in
/-- A chain of `d` steps from a triangle to its translate by `g`, not turning back at the end
either: `g ^ n` moves the triangle `n * d` steps. -/
theorem ncard_sepSet_pow {d : ℕ} (hd : 0 < d) {X : ℕ → Fin 3 → C} {out inn : ℕ → Fin 3} {g : G}
    (hX : ∀ i ≤ d, ∀ k, IsCorner label (X i k) (X i (k + 1)) (X i (k + 2)))
    (hlink : ∀ i < d, X (i + 1) (inn i) = X i (out i + 1) ∧ X (i + 1) (inn i + 1) = X i (out i))
    (hturn : ∀ i < d, inn i ≠ out ((i + 1) % d)) (hg : ∀ k, X d k = g • X 0 k) (n : ℕ) :
    (sepSet label (X 0 0, X 0 1, X 0 2) (g ^ n • (X 0 0, X 0 1, X 0 2))).ncard = n * d := by
  let Y : ℕ → Fin 3 → C := fun j k => g ^ (j / d) • X (j % d) k
  have hlt : ∀ j, j % d < d := fun j => Nat.mod_lt _ hd
  have hY : ∀ j, Y (j + 1) = fun k => g ^ (j / d) • X (j % d + 1) k := fun j => by
    have h := Nat.div_add_mod j d
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (hlt j)) with hj | hj
    · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique hd).2
        (show j % d + 1 + d * (j / d) = j + 1 ∧ j % d + 1 < d from ⟨by omega, hj⟩)
      funext k
      simp only [Y, e1, e2]
    · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique hd).2
        (show 0 + d * (j / d + 1) = j + 1 ∧ 0 < d from ⟨by rw [mul_add]; omega, hd⟩)
      funext k
      rw [show j % d + 1 = d from hj]
      simp only [Y, e1, e2, pow_succ, mul_smul, hg]
  have key := ncard_sepSet_chain hdiag not_crosses finite_crosses (X := Y)
    (out := fun j => out (j % d)) (inn := fun j => inn (j % d))
    (fun j k => isCorner_smul_of_btw hbtw hlabel _ (hX _ (hlt j).le k))
    (fun j => by
      rw [hY]
      exact ⟨congrArg _ (hlink _ (hlt j)).1, congrArg _ (hlink _ (hlt j)).2⟩)
    (fun j => by
      rw [← Nat.mod_add_mod]
      exact hturn _ (hlt j)) (n * d)
  simpa [Y, Nat.mul_div_cancel _ hd, Nat.mul_mod_left] using key

include hbtw hlabel hdiag not_crosses finite_crosses in
/-- The translation length is no larger than that of a conjugate of the map or of its inverse. -/
theorem translation_le {A B : Fin 3 → C} (hA : IsCorner label (A 0) (A 1) (A 2))
    (hB : IsCorner label (B 0) (B 1) (B 2)) {g g' h : G}
    (hgg : g' = h * g * h⁻¹ ∨ g' = h * g⁻¹ * h⁻¹) {a b : ℕ}
    (hga : ∀ n : ℕ, (sepSet label (A 0, A 1, A 2) (g ^ n • (A 0, A 1, A 2))).ncard = n * a)
    (hgb : ∀ n : ℕ, (sepSet label (B 0, B 1, B 2) (g' ^ n • (B 0, B 1, B 2))).ncard = n * b) :
    b ≤ a := by
  set A' := fun k => h • A k with hA'def
  have hA' : IsCorner label (A' 0) (A' 1) (A' 2) := isCorner_smul_of_btw hbtw hlabel h hA
  have hpow : ∀ n : ℕ, (sepSet label (A' 0, A' 1, A' 2) (g' ^ n • (A' 0, A' 1, A' 2))).ncard =
      n * a := by
    intro n
    have e : ((A' 0, A' 1, A' 2) : C × C × C) = h • (A 0, A 1, A 2) := rfl
    rcases hgg with rfl | rfl <;> rw [e, conj_pow, ← mul_smul, inv_mul_cancel_right, mul_smul,
      ncard_sepSet_smul hbtw hlabel]
    · exact hga n
    · rw [← ncard_sepSet_smul hbtw hlabel (g ^ n), inv_pow, smul_inv_smul, sepSet_comm]
      exact hga n
  by_contra hab
  set D := (sepSet label (B 0, B 1, B 2) (A' 0, A' 1, A' 2)).ncard
  set n := 2 * D + 1
  have hB' : ∀ {u : Fin 3 → C}, IsCorner label (u 0) (u 1) (u 2) →
      IsCorner label (g' ^ n • u 0) (g' ^ n • u 1) (g' ^ n • u 2) :=
    fun hu => isCorner_smul_of_btw hbtw hlabel _ hu
  have t1 := ncard_sepSet_le hdiag not_crosses finite_crosses (X := B) (Y := A')
    (Z := fun k => g' ^ n • B k) hB hA' (hB' hB)
  have t2 := ncard_sepSet_le hdiag not_crosses finite_crosses (X := A')
    (Y := fun k => g' ^ n • A' k) (Z := fun k => g' ^ n • B k) hA' (hB' hA') (hB' hB)
  have t3 : (sepSet label (g' ^ n • A' 0, g' ^ n • A' 1, g' ^ n • A' 2)
      (g' ^ n • B 0, g' ^ n • B 1, g' ^ n • B 2)).ncard = D :=
    (ncard_sepSet_smul hbtw hlabel (g' ^ n) (A' 0, A' 1, A' 2) (B 0, B 1, B 2)).trans
      (congrArg ncard (sepSet_comm _ _))
  have e1 := hpow n
  have e2 := hgb n
  simp only [Prod.smul_mk] at e1 e2 t1 t2
  have : n * (a + 1) ≤ n * b := Nat.mul_le_mul_left n (by omega)
  rw [Nat.mul_add, mul_one] at this
  omega

end Action

end FareySet

namespace MarkedSurface.CrossingPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d d' : ℕ}
  {c : CrossingPath R.triangulation.side d} {c' : CrossingPath R.triangulation.side d'}

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- The translation length of the deck transformation of a closed path. -/
private theorem ncard_sepSet_deck {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
    {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
    {π : C × C × C → Fin R.faceCount × Fin 3} {n : ℕ} {q : CrossingPath R.triangulation.side n}
    (hq : q.IsClosed) {g : G} {cl : ℕ → Fin 3 → C}
    (hcl : ∀ i (hi : i < n + 1), L.IsLiftedFace π (q.face ⟨i, hi⟩) (cl i))
    (hlink : ∀ i (hi : i < n), cl (i + 1) (q.entry ⟨i, hi⟩) = cl i (q.exit ⟨i, hi⟩ + 1) ∧
      cl (i + 1) (q.entry ⟨i, hi⟩ + 1) = cl i (q.exit ⟨i, hi⟩))
    (hg : ∀ k, cl n k = g • cl 0 k) (m : ℕ) :
    (sepSet L.label (cl 0 0, cl 0 1, cl 0 2) (g ^ m • (cl 0 0, cl 0 1, cl 0 2))).ncard = m * n := by
  obtain ⟨hn, -, hwrap⟩ := hq
  refine ncard_sepSet_pow L.btw_smul L.label_smul L.label_eq_none_of_isDiag L.not_crosses
    L.finite_crosses hn (out := fun i => if h : i < n then q.exit ⟨i, h⟩ else 0)
    (inn := fun i => if h : i < n then q.entry ⟨i, h⟩ else 0)
    (fun i hi k => (hcl i (by omega) k).1) (fun i hi => ?_) (fun i hi => ?_) hg m
  · simp only [dif_pos hi]
    exact hlink i hi
  · have hi' := Nat.mod_lt (i + 1) hn
    simp only [dif_pos hi, dif_pos hi']
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
    · exact q.entry_ne_exit _ _ (show i + 1 = (i + 1) % n from (Nat.mod_eq_of_lt h).symm)
    · exact hwrap ⟨i, hi⟩ ⟨_, hi'⟩ h (by
        show (i + 1) % n = 0
        rw [show i + 1 = n from h, Nat.mod_self])

/-- **The closed paths of one closed loop have the same number of crossings.** -/
theorem FollowsLoop.length_eq {ζ ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hc : c.FollowsLoop ζ) (hc' : c'.FollowsLoop ζ') (hom : ζ.Homotopic ζ') : d = d' := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  obtain ⟨g, cl, hd, hcl, hlink, hg⟩ := hc.exists_isLoopDeck hom.symm hπ hL
  obtain ⟨g', cl', hd', hcl', hlink', hg'⟩ :=
    hc'.exists_isLoopDeck (ContinuousMap.Homotopic.refl ζ') hπ hL
  obtain ⟨k, hk⟩ := L.exists_eq_conj hd hd'
  obtain ⟨k', hk'⟩ := L.exists_eq_conj hd' hd
  exact le_antisymm
    (translation_le L.btw_smul L.label_smul L.label_eq_none_of_isDiag L.not_crosses
      L.finite_crosses (hcl' 0 (by omega) 0).1 (hcl 0 (by omega) 0).1 (Or.inl hk')
      (ncard_sepSet_deck hc'.1 hcl' hlink' hg') (ncard_sepSet_deck hc.1 hcl hlink hg))
    (translation_le L.btw_smul L.label_smul L.label_eq_none_of_isDiag L.not_crosses
      L.finite_crosses (hcl 0 (by omega) 0).1 (hcl' 0 (by omega) 0).1 (Or.inl hk)
      (ncard_sepSet_deck hc.1 hcl hlink hg) (ncard_sepSet_deck hc'.1 hcl' hlink' hg'))

/-- **A contractible closed loop follows no closed path.** -/
theorem FollowsLoop.not_nullhomotopic {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hc : c.FollowsLoop ζ) : ¬ ζ.Nullhomotopic := by
  rintro ⟨x, hx⟩
  have hcl := hc.1
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  obtain ⟨g, cl, ⟨K, hK, hKp, hKg⟩, hface, hlink, hg⟩ := hc.exists_isLoopDeck hx.symm hπ hL
  have := L.isQuotientCoveringMap.isCancelSMul
  obtain ⟨k, hk⟩ := L.exists_smul_eq_lift (L := fun _ : ℝ => K 0) (L' := K) continuous_const hK
    fun s => by rw [hKp, hKp]; rfl
  obtain rfl : k = 1 := IsCancelSMul.right_cancel _ _ (K 0) ((hk 0).trans (one_smul G _).symm)
  obtain rfl : g = 1 := IsCancelSMul.right_cancel _ _ (K 0) (by
    rw [← hKg, ← hk (0 + 1)])
  have h1 := ncard_sepSet_deck hcl hface hlink hg 1
  rw [one_pow, one_smul, one_mul] at h1
  rw [show sepSet L.label (cl 0 0, cl 0 1, cl 0 2) (cl 0 0, cl 0 1, cl 0 2) = ∅ from
    eq_empty_of_forall_notMem fun u hu => not_separates_self (hface 0 (by omega) 0).1.1 hu.2,
    ncard_empty] at h1
  exact hcl.1.ne h1

/-- **The closed paths of one essential loop have the same number of crossings.** -/
theorem RunsAround.length_eq {ℓ : EssentialLoop (𝓡∂ 2) M} (hc : c.RunsAround ℓ)
    (hc' : c'.RunsAround ℓ) : d = d' := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  have key : ∀ {n : ℕ} {q : CrossingPath R.triangulation.side n}, q.RunsAround ℓ →
      ∃ (f : ℝ → {x : S // x ∉ (↑M : Set S)}) (g : G) (A : Fin 3 → C),
        Continuous f ∧ Function.Periodic f 1 ∧
        (∀ s t, f s = f t → ∃ k : ℤ, t = s + k) ∧
        ℓ.IsRepresentative (range fun s => (f s).1) ∧ IsLoopDeck p f g ∧
        IsCorner L.label (A 0) (A 1) (A 2) ∧
        ∀ m : ℕ, (sepSet L.label (A 0, A 1, A 2) (g ^ m • (A 0, A 1, A 2))).ncard = m * n := by
    intro n q hq
    obtain ⟨f, g, cl, hf, hfp, hfi, hr, hdeck, hcl, hlink, hg⟩ := hq.exists_isLoopDeck hπ hL
    exact ⟨f, g, cl 0, hf, hfp, hfi, hr, hdeck, (hcl 0 (by omega) 0).1,
      ncard_sepSet_deck hq.1 hcl hlink hg⟩
  obtain ⟨f, g, A, hf, hfp, hfi, hr, hd, hA, hn⟩ := key hc
  obtain ⟨f', g', A', hf', hfp', hfi', hr', hd', hA', hn'⟩ := key hc'
  obtain ⟨h, hh⟩ := EssentialLoop.exists_deck_conj L hf hfp hfi hf' hfp' hfi' hr hr' hd hd'
  obtain ⟨h', hh'⟩ := EssentialLoop.exists_deck_conj L hf' hfp' hfi' hf hfp hfi hr' hr hd' hd
  exact le_antisymm
    (translation_le L.btw_smul L.label_smul L.label_eq_none_of_isDiag L.not_crosses
      L.finite_crosses hA' hA hh' hn' hn)
    (translation_le L.btw_smul L.label_smul L.label_eq_none_of_isDiag L.not_crosses
      L.finite_crosses hA hA' hh hn hn')

end MarkedSurface.CrossingPath
