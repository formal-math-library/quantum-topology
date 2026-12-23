/-
The vertex links of a cube complex that is CAT(0) with the length metric.
-/
import Canon.Lemmas.SharedLemmasB.MidpointInequality
import Canon.Lemmas.RefinedNotions.CubeMetric.Near
import Canon.Lemmas.Topology.CubeComplex.CATZero.SquareGraph
import Canon.Lemmas.Topology.CubeComplex.EndMap

/-!
# The links of a CAT(0) complex

Let the length metric of a cube complex be CAT(0).  The distance from a point of an edge to a point
of a cube near its end is that in the cube when the edge is a side of the cube, and that at a right
angle otherwise.  As midpoints are unique, the sides at a corner of a cube are different and
determine the cube; and if all of them are adjacent to a further edge, then a short piece of a
geodesic from a point between them to this edge runs in a larger cube with all these sides.

## Main result

* `RefinedNotions.CubeMetric.isNonpositivelyCurved`: the link of every vertex is a flag complex.
-/

open Set Function Metric CubeComplex Filter Topology

universe u

namespace RefinedNotions.CubeMetric

section Cube

variable {n : ℕ}

theorem sq_cubeDist_update (z q : Cube n) (i : Fin n) (t : unitInterval) :
    cubeDist z (update q i t) ^ 2 =
      cubeDist z q ^ 2 - ((z i : ℝ) - q i) ^ 2 + ((z i : ℝ) - t) ^ 2 := by
  rw [sq_cubeDist, sq_cubeDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self,
    Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

theorem cubeDist_le {z w : Cube n} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |(z i : ℝ) - w i| ≤ r) :
    cubeDist z w ≤ n * r := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [sq_cubeDist]
  refine (Finset.sum_le_card_nsmul _ _ (r ^ 2) fun i _ => sq_le_sq' ?_ ?_).trans ?_
  · linarith [neg_abs_le ((z i : ℝ) - w i), h i]
  · exact (le_abs_self _).trans (h i)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
    exact_mod_cast Nat.le_self_pow two_ne_zero n

theorem sq_cubeDist_cubeMid (z w q : Cube n) : cubeDist q (cubeMid z w) ^ 2 =
    (cubeDist q z ^ 2 + cubeDist q w ^ 2) / 2 - cubeDist z w ^ 2 / 4 := by
  simp only [sq_cubeDist, cubeMid]
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cubeDist_cubeMid (z w : Cube n) :
    cubeDist z (cubeMid z w) = cubeDist z w / 2 ∧ cubeDist w (cubeMid z w) = cubeDist z w / 2 := by
  have h : 0 ≤ cubeDist z w / 2 := div_nonneg (cubeDist_nonneg z w) zero_le_two
  constructor <;> refine (sq_eq_sq₀ (cubeDist_nonneg _ _) h).1 ?_ <;> rw [sq_cubeDist_cubeMid]
  · rw [cubeDist_self]
    ring
  · rw [cubeDist_self, cubeDist_comm w]
    ring

/-- The point of a cube with the coordinates `u` seen from the corner `c`. -/
def seenFrom (c : Fin n → Bool) (u : Cube n) : Cube n :=
  fun i => turn (c i) (u i)

theorem seenFrom_zero (c : Fin n → Bool) : seenFrom c 0 = corner c :=
  funext fun i => by cases h : c i <;> simp [seenFrom, corner, turn, endPoint, h]

theorem seenFrom_update (c : Fin n → Bool) (i : Fin n) (s : unitInterval) :
    seenFrom c (update 0 i s) = update (corner c) i (turn (c i) s) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [seenFrom]
  · rw [update_of_ne hj, seenFrom, update_of_ne hj]
    exact congrFun (seenFrom_zero c) j

theorem seenFrom_cubeMid (c : Fin n → Bool) (u w : Cube n) :
    seenFrom c (cubeMid u w) = cubeMid (seenFrom c u) (seenFrom c w) :=
  funext fun i => Subtype.ext <| by
    simp only [seenFrom, cubeMid, coe_turn]
    split_ifs <;> ring

theorem cubeDist_seenFrom (c : Fin n → Bool) (u w : Cube n) :
    cubeDist (seenFrom c u) (seenFrom c w) = cubeDist u w := by
  refine (sq_eq_sq₀ (cubeDist_nonneg _ _) (cubeDist_nonneg _ _)).1 ?_
  rw [sq_cubeDist, sq_cubeDist]
  exact Finset.sum_congr rfl fun i _ => (sq_eq_sq_iff_abs_eq_abs _ _).2 (abs_turn_sub _ _ _)

theorem isInterior_seenFrom {c : Fin n → Bool} {u : Cube n} (h₀ : ∀ i, 0 < (u i : ℝ))
    (h₁ : ∀ i, (u i : ℝ) < 1) : IsInterior (seenFrom c u) :=
  fun i => turn_mem_Ioo _ ⟨h₀ i, h₁ i⟩

theorem update_le (s : unitInterval) (i k : Fin n) : update (0 : Cube n) i s k ≤ s := by
  rcases eq_or_ne k i with rfl | hk
  · rw [update_self]
  · rw [update_of_ne hk]
    exact s.2.1

theorem sq_cubeDist_update_zero (u : Cube n) (i : Fin n) (s : unitInterval) :
    cubeDist (update 0 i s) u ^ 2 = s ^ 2 + cubeDist 0 u ^ 2 - 2 * s * u i := by
  rw [cubeDist_comm, sq_cubeDist_update, cubeDist_comm]
  simp only [Pi.zero_apply, Icc.coe_zero]
  ring

theorem sq_cubeDist_zero_update (i : Fin n) (s : unitInterval) :
    cubeDist (0 : Cube n) (update 0 i s) ^ 2 = s ^ 2 := by
  rw [cubeDist_comm, sq_cubeDist_update_zero, cubeDist_self]
  simp

end Cube

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- The point of an edge at distance `s` from an end. -/
def edgePoint (a : K.End) (s : unitInterval) : X :=
  K.map a.1 fun _ => turn a.2 s

/-- The number `L` is at least the distance between a point `z` of a cube near its corner `q` and
the point of an edge at distance `s` from the end `a` at this corner, if the edge is a side of the
cube; or `L` is at least the distance at a right angle. -/
def Reaches (a : K.End) (s : unitInterval) {n : ℕ} (e : K.cell n) (q z : Cube n) (L : ℝ) : Prop :=
  ∃ c : Fin n → Bool, q = corner c ∧ (√((s : ℝ) ^ 2 + cubeDist z q ^ 2) ≤ L ∨
    ∃ i, K.side e c i = a ∧ cubeDist z (update q i (turn (c i) s)) ≤ L)

variable {a : K.End} {s : unitInterval} {m n : ℕ} {e : K.cell n} {L : ℝ}

theorem map_seenFrom_update (c : Fin n → Bool) (i : Fin n) (s : unitInterval) :
    K.map e (seenFrom c (update 0 i s)) = edgePoint (K.side e c i) s := by
  rw [seenFrom_update]
  exact K.isEdgeAt_side e c i s

theorem Reaches.le {q z : Cube n} (h : Reaches a s e q z L) : cubeDist z q ≤ s + L := by
  obtain ⟨c, rfl, h | ⟨i, -, h⟩⟩ := h
  · refine le_trans (Real.le_sqrt_of_sq_le ?_) (h.trans (by linarith [s.2.1]))
    linarith [sq_nonneg (s : ℝ)]
  · have h1 := sq_cubeDist_update (corner c) (corner c) i (turn (c i) s)
    have h2 : cubeDist (corner c) (update (corner c) i (turn (c i) s)) = s := by
      refine (sq_eq_sq₀ (cubeDist_nonneg _ _) s.2.1).1 (h1.trans ?_)
      rw [cubeDist_self, coe_turn]
      cases hc : c i <;> simp [corner, endPoint, hc]
    linarith [cubeDist_triangle z (update (corner c) i (turn (c i) s)) (corner c),
      cubeDist_comm (corner c) (update (corner c) i (turn (c i) s))]

theorem Reaches.step {q z z' : Cube n} (h : Reaches a s e q z L) :
    Reaches a s e q z' (L + cubeDist z z') := by
  have hz := cubeDist_comm z z'
  obtain ⟨c, hq, h⟩ := h
  refine ⟨c, hq, h.imp (fun h => ?_) fun ⟨i, hi, h⟩ => ⟨i, hi, ?_⟩⟩
  · have h0 := cubeDist_nonneg z z'
    have h1 := cubeDist_triangle z' z q
    refine Real.sqrt_le_iff.2 ⟨add_nonneg ((Real.sqrt_nonneg _).trans h) h0, ?_⟩
    have h2 := (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h)).1 h
    have h3 : cubeDist z q ≤ L := le_trans (Real.le_sqrt_of_sq_le (by
      linarith [sq_nonneg (s : ℝ)])) h
    have h4 := pow_le_pow_left₀ (cubeDist_nonneg _ _) h1 2
    have h5 := mul_le_mul_of_nonneg_right h3 h0
    rw [← hz] at h4
    linarith
  · linarith [cubeDist_triangle z' z (update q i (turn (c i) s))]

theorem reaches_face {φ : Subcube m n} {e' : K.cell m} {q z : Cube m} (hφ : K.IsFace e φ e') :
    Reaches a s e (φ.apply q) (φ.apply z) L ↔ Reaches a s e' q z L := by
  have key : ∀ (c : Fin m → Bool) (i : Fin m),
      update (φ.apply (corner c)) (φ.free i) (turn (φ.applyCorner c (φ.free i)) s) =
        φ.apply (update (corner c) i (turn (c i) s)) := fun c i => by
    rw [φ.apply_update, φ.applyCorner_free, turn_xor]
  constructor
  · rintro ⟨c, hq, h⟩
    obtain ⟨c', rfl⟩ : ∃ c', q = corner c' := ⟨fun k => xor (φ.flip k) (c (φ.free k)), by
      rw [← φ.pull_apply q, hq]
      exact funext fun k => turn_endPoint _ _⟩
    obtain rfl : c = φ.applyCorner c' := funext fun j => StandardCube.endPoint_injective
      (congrFun (hq.symm.trans (φ.apply_corner c')) j)
    refine ⟨c', rfl, ?_⟩
    rcases h with h | ⟨i, hi, h⟩
    · exact Or.inl (by rwa [cubeDist_apply] at h)
    by_cases hr : i ∈ range φ.free
    · obtain ⟨i, rfl⟩ := hr
      rw [key, cubeDist_apply] at h
      exact Or.inr ⟨i, (hφ.side_eq c' i).symm.trans hi, h⟩
    · refine Or.inl (le_trans (Real.sqrt_le_iff.2 ⟨cubeDist_nonneg _ _, ?_⟩) h)
      rw [sq_cubeDist_update, cubeDist_apply, φ.apply_fixed _ hr, φ.apply_fixed _ hr,
        φ.applyCorner_fixed _ hr, coe_turn]
      refine le_of_eq ?_
      cases φ.value i <;> simp [endPoint, add_comm]
  · rintro ⟨c, rfl, h⟩
    refine ⟨φ.applyCorner c, φ.apply_corner c, h.imp (fun h => by rwa [cubeDist_apply])
      fun ⟨i, hi, h⟩ => ⟨φ.free i, (hφ.side_eq c i).trans hi, by rwa [key, cubeDist_apply]⟩⟩

theorem near_seenFrom {c : Fin n → Bool} {u : Cube n}
    (hs : (n + 1) * (s : ℝ) < K.mesh (K.map e (corner c))) (hu : ∀ k, u k ≤ s) :
    K.Near (K.map e (corner c)) e (seenFrom c u) (corner c) := ⟨rfl, fun k => by
  rw [show corner c k = turn (c k) 0 from (congrFun (seenFrom_zero c) k).symm, seenFrom,
    abs_turn_sub, Icc.coe_zero, sub_zero, abs_of_nonneg (u k).2.1]
  refine lt_of_le_of_lt ?_ hs
  have h1 : (u k : ℝ) ≤ s := hu k
  have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) s.2.1
  linarith⟩

/-- There is at most one corner near a point. -/
theorem eq_of_near {x : X} {z : Cube n} {c c' : Fin n → Bool} (h : K.Near x e z (corner c))
    (h' : K.Near x e z (corner c')) : c = c' :=
  funext fun j => StandardCube.endPoint_injective (congrFun (h.unique h') j)

theorem exists_small (K : CubeComplex X) (x : X) (n : ℕ) :
    ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 / 2 ∧ (n + 1) * (s : ℝ) < K.mesh x := by
  have hx : 0 < K.mesh x := (K.exists_mesh x).choose_spec.1
  have hn : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨r, hr₀, hr⟩ := exists_between (lt_min one_half_pos (div_pos hx hn))
  have h1 := hr.trans_le (min_le_left _ _)
  exact ⟨⟨r, hr₀.le, by linarith⟩, hr₀, h1, (lt_div_iff₀' hn).1 (hr.trans_le (min_le_right _ _))⟩

/-- Some of the sides at a corner of a cube are the sides at a corner of a face. -/
theorem exists_endsAt_eq {A : Set K.End} {c : Fin n → Bool} (h : A ⊆ K.endsAt e c) :
    ∃ (m : ℕ) (e' : K.cell m) (c' : Fin m → Bool), K.endsAt e' c' = A := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i => K.side e c i ∈ A
  obtain ⟨e', ψ, hr, hv, hψ⟩ := K.exists_face_of e
    (⟨(I.orderEmbOfFin rfl).toEmbedding, fun _ => false, c⟩ : Subcube I.card n)
  have hI : ∀ i, i ∈ range ψ.free ↔ K.side e c i ∈ A := fun i => by
    rw [hr]
    change i ∈ range (I.orderEmbOfFin rfl) ↔ _
    rw [Finset.range_orderEmbOfFin]
    simp [I]
  have hc : ψ.applyCorner (fun k => xor (ψ.flip k) (c (ψ.free k))) = c := funext fun j => by
    by_cases hj : j ∈ range ψ.free
    · obtain ⟨k, rfl⟩ := hj
      simp
    · rw [ψ.applyCorner_fixed _ hj, hv j (hr ▸ hj)]
  refine ⟨_, e', fun k => xor (ψ.flip k) (c (ψ.free k)), ?_⟩
  rw [endsAt_eq_range]
  refine Subset.antisymm ?_ fun a ha => ?_
  · rintro _ ⟨k, rfl⟩
    rw [← hψ.side_eq, hc]
    exact (hI _).1 ⟨k, rfl⟩
  · obtain ⟨i, rfl⟩ := (endsAt_eq_range K e c).subset (h ha)
    obtain ⟨k, rfl⟩ := (hI i).2 ha
    exact ⟨k, by rw [← hψ.side_eq, hc]⟩

variable {M : Type*} [MetricSpace M] {p : X → M}
  (hp : ∀ x y : X, edist (p x) (p y) = edist (α := LengthSpace K) x y)
include hp

theorem dist_map_le (e : K.cell n) (z w : Cube n) :
    dist (p (K.map e z)) (p (K.map e w)) ≤ cubeDist z w := by
  rw [← edist_le_ofReal (cubeDist_nonneg z w), hp]
  exact edist_map_le e z w

/-- **The distance from a point of an edge** to a point near its end. -/
theorem exists_corner {z : Cube n}
    (h : s + dist (p (edgePoint a s)) (p (K.map e z)) < K.mesh a.origin) :
    ∃ c, K.Near a.origin e z (corner c) ∧
      (s ^ 2 + cubeDist z (corner c) ^ 2 ≤ dist (p (edgePoint a s)) (p (K.map e z)) ^ 2 ∨
        ∃ i, K.side e c i = a ∧
          cubeDist z (seenFrom c (update 0 i s)) ≤ dist (p (edgePoint a s)) (p (K.map e z))) := by
  set D := dist (p (edgePoint a s)) (p (K.map e z)) with hD
  have key : ∀ L, D < L → s + L < K.mesh a.origin →
      ∃ c, K.Near a.origin e z (corner c) ∧ Reaches a s e (corner c) z L := fun L hL hLm => by
    have hL0 : 0 < L := dist_nonneg.trans_lt hL
    obtain ⟨L', hL', hc⟩ := exists_chain_of_edist_lt (r := L) (show
      edist (α := LengthSpace K) (edgePoint a s : X) (K.map e z) < _ by
        rw [← hp, edist_dist, ← hD]
        exact (ENNReal.ofReal_lt_ofReal_iff hL0).2 hL)
    obtain ⟨q, hq, c, rfl, h⟩ := exists_near_of_chain (P := fun e q z L => Reaches a s e q z L)
      (x := a.origin) (r := s) reaches_face Reaches.step Reaches.le hc (by linarith)
      (e := a.1) (q := corner fun _ => a.2) (z := fun _ => turn a.2 s) rfl ⟨rfl, fun j => by
        refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (by linarith : (s : ℝ) ≤ s + L) hLm)
        rw [coe_turn]
        cases a.2 <;> simp [corner, endPoint, abs_of_nonneg s.2.1]⟩
      ⟨_, rfl, Or.inr ⟨0, Cocycle.side_edge a, le_of_eq <| by
        rw [show update (corner fun _ => a.2) 0 (turn a.2 s) = fun _ => turn a.2 s from
          funext fun j => by rw [Subsingleton.elim j 0, update_self], cubeDist_self]⟩⟩
      (e' := e) (z' := z) rfl
    exact ⟨c, hq, c, rfl, h.imp (fun h => h.trans hL'.le) fun ⟨i, hi, h⟩ => ⟨i, hi, h.trans hL'.le⟩⟩
  obtain ⟨L₀, hDL, hLm⟩ := exists_between (lt_sub_iff_add_lt'.2 h)
  obtain ⟨c, hc, -⟩ := key L₀ hDL (lt_sub_iff_add_lt'.1 hLm)
  refine ⟨c, hc, ?_⟩
  by_contra hn
  push Not at hn
  have h₁ : ∀ᶠ L in 𝓝[>] D, L < √((s : ℝ) ^ 2 + cubeDist z (corner c) ^ 2) :=
    (eventually_lt_nhds ((Real.lt_sqrt dist_nonneg).2 hn.1)).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ L in 𝓝[>] D, ∀ i, K.side e c i = a → L < cubeDist z (seenFrom c (update 0 i s)) :=
    eventually_all.2 fun i => by
      by_cases hi : K.side e c i = a
      · exact ((eventually_lt_nhds (hn.2 i hi)).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
      · exact .of_forall fun _ h => absurd h hi
  obtain ⟨L, h₁, h₂, h₃⟩ := (h₁.and (h₂.and (Ioo_mem_nhdsGT hDL))).exists
  obtain ⟨c', hc', c'', e₁, h⟩ := key L h₃.1 (by linarith [h₃.2])
  obtain rfl := eq_of_near hc hc'
  obtain rfl := eq_of_near hc (e₁ ▸ hc')
  rcases h with h | ⟨i, hi, h⟩
  · exact absurd h₁ h.not_gt
  · exact absurd (h₂ i hi) (by rwa [seenFrom_update, not_lt])

/-- Where the distance in a cube is that in the complex, middles are midpoints. -/
theorem isMidpoint_map {z w : Cube n} (h : cubeDist z w ≤ dist (p (K.map e z)) (p (K.map e w))) :
    IsMidpoint (p (K.map e (cubeMid z w))) (p (K.map e z)) (p (K.map e w)) := by
  have h₁ := dist_map_le hp e z (cubeMid z w)
  have h₂ := dist_map_le hp e (cubeMid z w) w
  rw [(cubeDist_cubeMid z w).1] at h₁
  rw [cubeDist_comm, (cubeDist_cubeMid z w).2] at h₂
  have h₃ := dist_triangle (p (K.map e z)) (p (K.map e (cubeMid z w))) (p (K.map e w))
  exact ⟨by linarith, by linarith⟩

/-- Near a point the distance in a cube is that in the complex. -/
theorem cubeDist_le_dist_of_near {x : X} {z q : Cube n} (h : K.Near x e z q)
    (hd : dist (p x) (p (K.map e z)) < K.mesh x) :
    cubeDist z q ≤ dist (p x) (p (K.map e z)) := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨r', hr', hlt⟩ := exists_between (lt_min hr hd)
  obtain ⟨q', hq', hq⟩ := exists_near_of_edist_lt (x := x) (r := r') (by
    rw [← hp, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hr')).2 hr')
    (hlt.trans_le (min_le_right _ _)).le rfl
  rw [h.unique hq']
  exact (hq.trans (hlt.trans_le (min_le_left _ _))).le

/-- The distance in a cube from a point of a side to a point near the corner is that in the complex,
unless the side occurs at the corner again and is closer there. -/
theorem cubeDist_le_dist {c : Fin n → Bool} {u : Cube n} {i : Fin n}
    (hs : (n + 1) * (s : ℝ) < K.mesh (K.map e (corner c))) (hu : ∀ k, u k ≤ s)
    (hi : ∀ k, K.side e c k = K.side e c i → u k ≤ u i) :
    cubeDist (seenFrom c (update 0 i s)) (seenFrom c u) ≤
      dist (p (K.map e (seenFrom c (update 0 i s)))) (p (K.map e (seenFrom c u))) := by
  rw [cubeDist_seenFrom, map_seenFrom_update]
  have hs0 := s.2.1
  have hle : dist (p (edgePoint (K.side e c i) s)) (p (K.map e (seenFrom c u))) ≤ n * (s : ℝ) := by
    rw [← map_seenFrom_update]
    refine (dist_map_le hp _ _ _).trans ?_
    rw [cubeDist_seenFrom]
    refine cubeDist_le hs0 fun k => ?_
    have h1 : (u k : ℝ) ≤ s := hu k
    have h2 := (u k).2.1
    rcases eq_or_ne k i with rfl | hk
    · rw [update_self, abs_of_nonneg (sub_nonneg.2 h1)]
      linarith
    · rw [update_of_ne hk]
      simpa [abs_of_nonneg h2] using h1
  have hv : K.map e (corner c) = (K.side e c i).origin := (K.origin_side e c i).symm
  obtain ⟨c', hc', h⟩ := exists_corner hp (a := K.side e c i) (s := s) (e := e)
    (z := seenFrom c u) (by
      rw [← hv]
      linarith)
  obtain rfl := eq_of_near (hv ▸ near_seenFrom hs hu) hc'
  have h0 := (u i).2.1
  rcases h with h | ⟨k, hk, h⟩
  · refine le_of_sq_le_sq (le_trans ?_ h) dist_nonneg
    rw [sq_cubeDist_update_zero, ← seenFrom_zero, cubeDist_seenFrom, cubeDist_comm u]
    linarith [mul_nonneg hs0 h0]
  · rw [cubeDist_seenFrom, cubeDist_comm] at h
    refine le_trans (le_of_sq_le_sq ?_ (cubeDist_nonneg _ _)) h
    have h1 : (u k : ℝ) ≤ u i := hi k hk
    rw [sq_cubeDist_update_zero, sq_cubeDist_update_zero]
    linarith [mul_le_mul_of_nonneg_left h1 hs0]

variable (hM : IsCATZeroSet (univ : Set M)) (hinj : Injective p)
include hM hinj

/-- A point in the middle of a geodesic is determined by the ends. -/
theorem map_cubeMid_eq {e' : K.cell m} {z w : Cube n} {z' w' : Cube m}
    (h : cubeDist z w ≤ dist (p (K.map e z)) (p (K.map e w)))
    (h' : cubeDist z' w' ≤ dist (p (K.map e' z')) (p (K.map e' w')))
    (hz : K.map e z = K.map e' z') (hw : K.map e w = K.map e' w') :
    K.map e (cubeMid z w) = K.map e' (cubeMid z' w') := by
  refine hinj (dist_eq_zero.1 (hM.dist_eq_zero_of_isMidpoint (mem_univ _) (mem_univ _) (mem_univ _)
    (mem_univ _) (isMidpoint_map hp h) ?_))
  rw [hz, hw]
  exact isMidpoint_map hp h'

/-- The sides at a corner of a cube are different. -/
theorem side_injective (e : K.cell n) (c : Fin n → Bool) : Injective (K.side e c) := by
  intro i j hij
  by_contra hne
  obtain ⟨s, hs₀, hs₁, hs⟩ := exists_small K (K.map e (corner c)) n
  have key : ∀ i, cubeDist (seenFrom c (update 0 i s)) (seenFrom c fun _ => s) ≤
      dist (p (K.map e (seenFrom c (update 0 i s)))) (p (K.map e (seenFrom c fun _ => s))) :=
    fun i => cubeDist_le_dist hp hs (fun _ => le_rfl) fun _ _ => le_rfl
  have h := map_cubeMid_eq hp hM hinj (key i) (key j)
    (by rw [map_seenFrom_update, map_seenFrom_update, hij]) rfl
  rw [← seenFrom_cubeMid, ← seenFrom_cubeMid] at h
  have hint : ∀ i, IsInterior (seenFrom c (cubeMid (update 0 i s) fun _ => s)) := fun i => by
    have h0 : ∀ k, ((update (0 : Cube n) i s k : unitInterval) : ℝ) ≤ s := update_le s i
    refine isInterior_seenFrom (fun k => ?_) fun k => ?_ <;> simp only [cubeMid]
    · linarith [(update (0 : Cube n) i s k).2.1]
    · linarith [h0 k]
  have h := K.eq_of_interior_eq (hint i) (hint j) h
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
  have h := congrArg Subtype.val (Involutive.injective (turn_turn _) (congrFun h i))
  simp only [cubeMid, update_self, update_of_ne hne, Pi.zero_apply, Icc.coe_zero] at h
  linarith

/-- A corner of a cube is determined by its sides. -/
theorem eq_of_endsAt_eq {e e' : K.cell (n + 1)} {c c' : Fin (n + 1) → Bool}
    (h : K.endsAt e c = K.endsAt e' c') : e = e' ∧ c = c' := by
  rw [endsAt_eq_range, endsAt_eq_range] at h
  have hi := side_injective hp hM hinj e c
  have hi' := side_injective hp hM hinj e' c'
  choose τ hτ using fun i => h.subset (mem_range_self i)
  have hτi : Injective τ := fun i j hij => hi (by rw [← hτ, ← hτ, hij])
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi)
  have hσ : ∀ i, K.side e' c' (σ i) = K.side e c i := hτ
  have hv : K.map e (corner c) = K.map e' (corner c') := by
    rw [← K.origin_side e c 0, ← hσ, K.origin_side]
  obtain ⟨s, hs₀, hs₁, hs⟩ := exists_small K (K.map e (corner c)) (n + 1)
  have hupd : ∀ i, update (0 : Cube (n + 1)) i s ∘ σ.symm = update (0 : Cube (n + 1)) (σ i) s :=
    fun i => update_comp_equiv _ σ.symm i s
  have hend : ∀ i, K.map e (seenFrom c (update 0 i s)) =
      K.map e' (seenFrom c' (update 0 (σ i) s)) := fun i => by
    rw [map_seenFrom_update, map_seenFrom_update, hσ]
  have key : ∀ A : Finset (Fin (n + 1)), A.Nonempty → ∃ u : Cube (n + 1), (∀ i, u i ≤ s) ∧
      (∀ i ∈ A, 0 < (u i : ℝ)) ∧
        K.map e (seenFrom c u) = K.map e' (seenFrom c' (u ∘ σ.symm)) := fun A hA => by
    induction hA using Finset.Nonempty.cons_induction with
    | singleton i =>
      refine ⟨update 0 i s, update_le s i, fun k hk => ?_, by rw [hupd, hend]⟩
      rwa [Finset.mem_singleton.1 hk, update_self]
    | cons i A _ _ ih =>
      obtain ⟨u, hu, hA, he⟩ := ih
      have h0 := fun k => (update (0 : Cube (n + 1)) i s k).2.1
      refine ⟨cubeMid (update 0 i s) u, fun k => ?_, fun k hk => ?_, ?_⟩
      · have h1 : (_ : ℝ) ≤ s := update_le s i k
        have h2 : (u k : ℝ) ≤ s := hu k
        exact show (_ + _) / 2 ≤ (s : ℝ) by linarith
      · simp only [cubeMid]
        rcases Finset.mem_cons.1 hk with rfl | hk
        · rw [update_self]
          linarith [(u k).2.1]
        · linarith [h0 k, hA k hk]
      · rw [seenFrom_cubeMid, map_cubeMid_eq hp hM hinj
          (cubeDist_le_dist hp hs hu fun k hk => (hi hk ▸ le_rfl))
          (cubeDist_le_dist hp (hv ▸ hs) (fun k => hu (σ.symm k)) fun k hk => (hi' hk ▸ le_rfl))
          (hend i) he, ← seenFrom_cubeMid, ← hupd]
        rfl
  obtain ⟨u, hu, hA, he⟩ := key Finset.univ Finset.univ_nonempty
  have hu₀ := fun i => hA i (Finset.mem_univ i)
  have hu₁ : ∀ i, (u i : ℝ) < 1 / 2 := fun i => lt_of_le_of_lt (hu i) hs₁
  have h := K.eq_of_interior_eq (isInterior_seenFrom hu₀ fun i => (hu₁ i).trans one_half_lt_one)
    (isInterior_seenFrom (fun i => hu₀ (σ.symm i)) fun i => (hu₁ (σ.symm i)).trans one_half_lt_one)
    he
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
  refine ⟨h.1, funext fun k => ?_⟩
  have h := congrArg Subtype.val (congrFun h.2 k)
  simp only [seenFrom, coe_turn] at h
  have h1 := hu₁ k
  have h2 := hu₁ (σ.symm k)
  cases hc : c k <;> cases hc' : c' k <;> simp [hc, hc'] at h ⊢ <;> linarith

/-- If all sides at a corner of a cube are adjacent to an end `a`, then between them there is a
point that is at most as far from a point of the edge of `a` as at a right angle. -/
theorem exists_sq_dist_le {c : Fin n → Bool} (ha : ∀ i, K.Adjacent a (K.side e c i))
    (hs : (n + 1) * (s : ℝ) < K.mesh (K.map e (corner c))) (hs₀ : 0 < (s : ℝ)) {A : Finset (Fin n)}
    (hA : A.Nonempty) : ∃ u : Cube n, (∀ i, u i ≤ s) ∧ (∀ i ∈ A, 0 < (u i : ℝ)) ∧
      dist (p (edgePoint a s)) (p (K.map e (seenFrom c u))) ^ 2 ≤ s ^ 2 + cubeDist 0 u ^ 2 := by
  have hi := side_injective hp hM hinj e c
  have hedge : ∀ i, dist (p (edgePoint a s)) (p (K.map e (seenFrom c (update 0 i s)))) ^ 2 ≤
      2 * s ^ 2 := fun i => by
    obtain ⟨e₂, c₂, k, l, hkl, rfl, hl⟩ := (ha i).exists_sides
    rw [map_seenFrom_update, ← hl, ← map_seenFrom_update, ← map_seenFrom_update]
    refine (pow_le_pow_left₀ dist_nonneg (dist_map_le hp _ _ _) 2).trans_eq ?_
    rw [cubeDist_seenFrom, sq_cubeDist_update_zero, sq_cubeDist_zero_update, update_of_ne hkl]
    simp [two_mul]
  induction hA using Finset.Nonempty.cons_induction with
  | singleton i =>
    refine ⟨update 0 i s, update_le s i, fun k hk => ?_, ?_⟩
    · rwa [Finset.mem_singleton.1 hk, update_self]
    · rw [sq_cubeDist_zero_update]
      linarith [hedge i]
  | cons i A _ _ ih =>
    obtain ⟨u, hu, hA, hd⟩ := ih
    have h0 := fun k => (update (0 : Cube n) i s k).2.1
    refine ⟨cubeMid (update 0 i s) u, fun k => ?_, fun k hk => ?_, ?_⟩
    · have h1 : (_ : ℝ) ≤ s := update_le s i k
      have h2 : (u k : ℝ) ≤ s := hu k
      exact show (_ + _) / 2 ≤ (s : ℝ) by linarith
    · simp only [cubeMid]
      rcases Finset.mem_cons.1 hk with rfl | hk
      · rw [update_self]
        linarith [(u k).2.1]
      · linarith [h0 k, hA k hk]
    · have hle := cubeDist_le_dist hp (i := i) hs hu fun k hk => (hi hk ▸ le_rfl)
      have h1 := hM.sq_dist_le _ (mem_univ (p (edgePoint a s))) _ (mem_univ _) _ (mem_univ _) _
        (mem_univ _) (isMidpoint_map hp hle)
      have h2 := pow_le_pow_left₀ (cubeDist_nonneg _ _) hle 2
      rw [cubeDist_seenFrom] at h2
      rw [← seenFrom_cubeMid] at h1
      rw [sq_cubeDist_cubeMid, sq_cubeDist_zero_update]
      linarith [hedge i]

/-- **The flag condition for one more end.** -/
theorem exists_subset_endsAt (hgeo : HasGeodesics M) (hsurj : Surjective p) {c : Fin n → Bool}
    (ha : ∀ i, K.Adjacent a (K.side e c i)) (hn : n ≠ 0) :
    ∃ (m : ℕ) (e' : K.cell m) (c' : Fin m → Bool), insert a (K.endsAt e c) ⊆ K.endsAt e' c' := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨s, hs₀, -, hs⟩ := exists_small K (K.map e (corner c)) (n + 2)
  push_cast at hs
  have hns := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hs₀.le
  have hs' : (n + 1) * (s : ℝ) < K.mesh (K.map e (corner c)) := by linarith
  obtain ⟨u, hu, hu₀, hD⟩ := exists_sq_dist_le hp hM hinj ha hs' hs₀
    (Finset.univ_nonempty (α := Fin n))
  have hv : K.map e (corner c) = a.origin := by rw [(ha 0).origin_eq, K.origin_side]
  have hnear : K.Near a.origin e (seenFrom c u) (corner c) := hv ▸ near_seenFrom hs' hu
  rw [hv] at hs
  set N := cubeDist 0 u with hN
  set y := K.map e (seenFrom c u) with hy
  set D := dist (p (edgePoint a s)) (p y) with hDdef
  have hNs : N ≤ n * s := cubeDist_le hs₀.le fun k => by
    have h1 : (u k : ℝ) ≤ s := hu k
    simpa [abs_of_nonneg (u k).2.1] using h1
  have hN₀ : 0 < N := lt_of_lt_of_le (by simpa using (hu₀ 0 (Finset.mem_univ 0)).ne')
    (abs_sub_le_cubeDist 0 u 0)
  have hNu : cubeDist (seenFrom c u) (corner c) = N := by
    rw [← seenFrom_zero, cubeDist_seenFrom, cubeDist_comm]
  have hle : ∀ {x : ℝ}, x ^ 2 ≤ s ^ 2 + N ^ 2 → x ≤ (n + 1) * s := fun h => by
    refine le_of_sq_le_sq (h.trans ?_) (by linarith)
    linarith [pow_le_pow_left₀ hN₀.le hNs 2, mul_nonneg hns hs₀.le]
  -- the angle at the corner is right
  have hND : N < D := by
    obtain ⟨c', hc', h⟩ := exists_corner hp (a := a) (s := s) (e := e) (z := seenFrom c u) (by
      linarith [hle hD])
    obtain rfl := eq_of_near hnear hc'
    rcases h with h | ⟨i, hi, -⟩
    · rw [hNu] at h
      exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg (by linarith [pow_pos hs₀ 2])
    · exact absurd hi.symm (ha i).1
  -- the distances from the other edges
  have hd : ∀ i, dist (p (edgePoint (K.side e c i) s)) (p y) ^ 2 < s ^ 2 + N ^ 2 := fun i => by
    rw [← map_seenFrom_update]
    refine (pow_le_pow_left₀ dist_nonneg (dist_map_le hp _ _ _) 2).trans_lt ?_
    rw [cubeDist_seenFrom, sq_cubeDist_update_zero]
    linarith [mul_pos hs₀ (hu₀ i (Finset.mem_univ i))]
  have hNy : N ≤ dist (p a.origin) (p y) := by
    rw [← hNu]
    refine cubeDist_le_dist_of_near hp hnear (lt_of_le_of_lt ?_ (by linarith : N < _))
    rw [← hNu, cubeDist_comm, ← hv]
    exact dist_map_le hp _ _ _
  obtain ⟨γ, h0, h1, hγ⟩ := hgeo (p y) (p (edgePoint a s))
  rw [dist_comm, ← hDdef] at hγ
  obtain ⟨r, ⟨hr₀, hr₁⟩, hrN, hrs, hr⟩ : ∃ r : ℝ, r ∈ Ioo 0 1 ∧ r * D < N ∧ r * D < s ∧
      ∀ i, (dist (p (edgePoint (K.side e c i) s)) (p y) + r * D) ^ 2 < s ^ 2 + (N - r * D) ^ 2 := by
    have h {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
        ∀ᶠ r in 𝓝[>] 0, f r < g r :=
      ((hf.tendsto 0).eventually_lt (hg.tendsto 0) h).filter_mono nhdsWithin_le_nhds
    refine (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) <| (h (by fun_prop) (by fun_prop) ?_).and
      <| (h (by fun_prop) (by fun_prop) ?_).and <| eventually_all.2 fun i =>
        h (by fun_prop) (by fun_prop) ?_).exists
    · simpa using hN₀
    · simpa using hs₀
    · simpa using hd i
  obtain ⟨x, hx⟩ := hsurj (γ r)
  obtain ⟨m, e', z, -, rfl⟩ := K.exists_interior x
  have hry : dist (p y) (p (K.map e' z)) = r * D := by
    rw [hx, ← h0, hγ 0 (by simp) r ⟨hr₀.le, hr₁.le⟩, zero_sub, abs_neg, abs_of_pos hr₀, mul_comm]
  have hrw : dist (p (edgePoint a s)) (p (K.map e' z)) = (1 - r) * D := by
    rw [hx, ← h1, hγ 1 (by simp) r ⟨hr₀.le, hr₁.le⟩, abs_of_pos (sub_pos.2 hr₁), mul_comm]
  have hrD := mul_pos hr₀ (hN₀.trans hND)
  obtain ⟨c', hc', h⟩ := exists_corner hp (a := a) (s := s) (e := e') (z := z) (by
    rw [hrw]
    linarith [hle hD])
  have hNz : N - r * D ≤ cubeDist z (corner c') := by
    have h := dist_map_le hp e' (corner c') z
    rw [hc'.1, cubeDist_comm] at h
    linarith [dist_triangle (p a.origin) (p (K.map e' z)) (p y), dist_comm (p y) (p (K.map e' z))]
  have hNz := pow_le_pow_left₀ (sub_nonneg.2 hrN.le) hNz 2
  refine ⟨m, e', c', insert_subset ?_ ?_⟩
  · rw [endsAt_eq_range]
    rcases h with h | ⟨i, hi, -⟩
    · rw [hrw] at h
      nlinarith [mul_lt_mul_of_pos_left hND hrD]
    · exact ⟨i, hi⟩
  · rw [endsAt_eq_range, endsAt_eq_range]
    rintro _ ⟨i, rfl⟩
    have hd' := dist_triangle (p (edgePoint (K.side e c i) s)) (p y) (p (K.map e' z))
    rw [hry] at hd'
    have hvi : a.origin = (K.side e c i).origin := by rw [K.origin_side, hv]
    obtain ⟨c'', hc'', h⟩ := exists_corner hp (a := K.side e c i) (s := s) (e := e') (z := z) (by
      rw [← hvi]
      linarith [hle (hd i).le])
    obtain rfl := eq_of_near hc' (hvi ▸ hc'')
    rcases h with h | ⟨j, hj, -⟩
    · linarith [pow_le_pow_left₀ dist_nonneg hd' 2, hr i]
    · exact ⟨j, hj⟩

/-- **The vertex links of a CAT(0) complex** are flag complexes. -/
theorem isNonpositivelyCurved (hgeo : HasGeodesics M) (hsurj : Surjective p) :
    K.IsNonpositivelyCurved := by
  refine ⟨fun n e c i j a hi hj => side_injective hp hM hinj e c (hi.eq_side.symm.trans hj.eq_side),
    fun n e e' c c' => eq_of_endsAt_eq hp hM hinj, fun s hs hadj => ?_⟩
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨1, a.1, fun _ => a.2, ?_⟩
    rw [endsAt_eq_range, range_unique, Fin.default_eq_zero, Cocycle.side_edge,
      Finset.coe_singleton]
  | cons a s ha hs ih =>
    rw [Finset.coe_cons] at hadj ⊢
    obtain ⟨n, e, c, h⟩ := ih (hadj.mono (subset_insert _ _))
    have hmem : ∀ i, K.side e c i ∈ s := fun i => by
      rw [← Finset.mem_coe, ← h, endsAt_eq_range]
      exact mem_range_self i
    obtain ⟨m, e', c', h'⟩ := exists_subset_endsAt hp hM hinj hgeo hsurj (e := e) (c := c)
      (fun i => hadj (mem_insert _ _) (mem_insert_of_mem _ (hmem i)) fun h => ha (h ▸ hmem i)) (by
        rintro rfl
        obtain ⟨b, hb⟩ := hs
        rw [← Finset.mem_coe, ← h, endsAt_eq_range] at hb
        obtain ⟨i, -⟩ := hb
        exact i.elim0)
    exact exists_endsAt_eq (h ▸ h')

end RefinedNotions.CubeMetric
