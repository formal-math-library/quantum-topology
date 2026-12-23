/-
Locally CAT(0) cube complexes have flag links.
-/
import Canon.Lemmas.Checks.CATZero.LocallyCATZero
import Canon.Lemmas.Topology.CubeComplex.LinkCondition.Coordinates
import Canon.Topology.SpecialCubeComplex

/-!
# Locally CAT(0) cube complexes have flag links

Suppose that every point of a cube complex has a ball that is CAT(0) for the length metric. Then two
points of such a ball have only one midpoint. If two sides at a corner had one end, or two corners
the same ends, there would be two midpoints. If ends were pairwise adjacent without spanning a
cube, although all but one of them always do, the midpoints of two sides of a small triangle would
be more than half as far apart as the ends of these sides.

## Main results

* `CubeComplex.isNonpositivelyCurved_of_isCATZero_ball`: the links are flag simplicial complexes.
-/

noncomputable section

universe u

namespace EMetric

/-- In a CAT(0) space the midpoints of two sides are at most half as far apart as the ends of
these sides. -/
theorem IsCATZero.edist_midpoint_le {E : Type*} [PseudoEMetricSpace E] (h : IsCATZero E)
    {x y z m m' : E} {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hxm : edist x m ≤ ENNReal.ofReal (a / 2)) (hmy : edist m y ≤ ENNReal.ofReal (a / 2))
    (hxy : ENNReal.ofReal a ≤ edist x y)
    (hxm' : edist x m' ≤ ENNReal.ofReal (b / 2)) (hmz : edist m' z ≤ ENNReal.ofReal (b / 2))
    (hxz : ENNReal.ofReal b ≤ edist x z) (hyz : edist y z ≤ ENNReal.ofReal d) :
    edist m m' ≤ ENNReal.ofReal (d / 2) := by
  have hfin : ∀ p q : E, edist p q ≠ ⊤ := fun p q => by
    obtain ⟨γ, L, hL, rfl, rfl, hγ⟩ := h.2.1 p q
    rw [hγ 0 (Set.left_mem_Icc.2 hL) L (Set.right_mem_Icc.2 hL)]
    exact ENNReal.ofReal_ne_top
  let _ : EMetricSpace E :=
    { ‹PseudoEMetricSpace E› with eq_of_edist_eq_zero := fun {p q} => h.1 p q }
  let _ : MetricSpace E := EMetricSpace.toMetricSpace hfin
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hxm hmy hxm' hmz hyz ⊢
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hxy hxz
  have mid : ∀ {p q r : E} {c : ℝ}, dist p q ≤ c / 2 → dist q r ≤ c / 2 → c ≤ dist p r →
      Metric.IsMidpoint q p r := fun {p q r c} h1 h2 h3 => by
    have := dist_triangle p q r
    exact ⟨by linarith, by linarith⟩
  have h1 := Checks.LocallyCATZero.sq_dist_mid_le h (x := m) (mid hxm' hmz hxz)
  have h2 := Checks.LocallyCATZero.sq_dist_mid_le h (x := z) (mid hxm hmy hxy)
  rw [dist_comm m x, (mid hxm hmy hxy).1] at h1
  rw [dist_comm z m, dist_comm z x, dist_comm z y] at h2
  refine le_trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)
    (div_le_div_of_nonneg_right hyz zero_le_two)
  linarith

end EMetric

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {m n : ℕ}

/-- In the complex two points of a cube are at most as far apart as in the cube. -/
theorem edist_fromCorner_le {e : K.cell n} {c : Fin n → Bool} {x y : Cube n} {d : ℝ} (hd : 0 ≤ d)
    (h : ∑ i, ((x i : ℝ) - y i) ^ 2 ≤ d ^ 2) {p q : K.LengthSpace}
    (hp : K.fromCorner e c x = p) (hq : K.fromCorner e c y = q) :
    edist p q ≤ ENNReal.ofReal d := by
  subst hp hq
  refine (Metric.Glued.lengthDist_le_dist (κ := K.euclideanMap) ⟨n, e⟩
    (WithLp.toLp 2 fun i => turn (c i) (x i)) (WithLp.toLp 2 fun i => turn (c i) (y i))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine le_of_pow_le_pow_left₀ two_ne_zero hd (le_trans (le_of_eq ?_) h)
  rw [EuclideanCube.sq_dist_eq]
  exact Finset.sum_congr rfl fun i _ => (sq_eq_sq_iff_abs_eq_abs _ _).2 (abs_turn_sub _ _ _)

/-- In a cube changing one coordinate is a step of that length. -/
theorem edist_update_le {e : K.cell n} {c : Fin n → Bool} {x : Cube n} {i : Fin n}
    {t : unitInterval} {d : ℝ} (h : |(x i : ℝ) - t| ≤ d) {p q : K.LengthSpace}
    (hp : K.fromCorner e c x = p) (hq : K.fromCorner e c (Function.update x i t) = q) :
    edist p q ≤ ENNReal.ofReal d := by
  refine edist_fromCorner_le ((abs_nonneg _).trans h) ?_ hp hq
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Function.update_of_ne hj]) (by simp),
    Function.update_self]
  exact sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2

/-- The points of a cube with small coordinates at a corner are close to the vertex. -/
theorem mem_eball_of_le {e : K.cell n} {c : Fin n → Bool} {x : Cube n} {t r : ℝ}
    (hx : ∀ i, (x i : ℝ) ≤ t) (hr : n * t < r) (hr0 : 0 < r) {p v : K.LengthSpace}
    (hp : K.fromCorner e c x = p) (hv : K.fromCorner e c 0 = v) :
    p ∈ Metric.eball v (ENNReal.ofReal r) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have : x = 0 := Subsingleton.elim _ _
    subst hp hv this
    exact Metric.mem_eball_self (ENNReal.ofReal_pos.2 hr0)
  have ht : 0 ≤ t := (x ⟨0, hn⟩).2.1.trans (hx _)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  refine (edist_fromCorner_le (d := n * t) (by positivity) ?_ hp hv).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hr0).2 hr)
  calc ∑ i, ((x i : ℝ) - (0 : Cube n) i) ^ 2 ≤ ∑ _i : Fin n, t ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          simpa using pow_le_pow_left₀ (x i).2.1 (hx i) 2
    _ = n * t ^ 2 := by simp
    _ ≤ (n * t) ^ 2 := by nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.2 hn1) (sq_nonneg t)]

/-- Midpoints in a ball that is CAT(0) are unique. -/
theorem eq_of_isCATZero_eball {v x y m m' : K.LengthSpace} {r : ENNReal} {a : ℝ}
    (h : EMetric.IsCATZero (Metric.eball v r)) (hx : x ∈ Metric.eball v r)
    (hy : y ∈ Metric.eball v r) (hm : m ∈ Metric.eball v r) (hm' : m' ∈ Metric.eball v r)
    (ha : 0 ≤ a) (hxy : ENNReal.ofReal a ≤ edist x y)
    (h1 : edist x m ≤ ENNReal.ofReal (a / 2)) (h2 : edist m y ≤ ENNReal.ofReal (a / 2))
    (h3 : edist x m' ≤ ENNReal.ofReal (a / 2)) (h4 : edist m' y ≤ ENNReal.ofReal (a / 2)) :
    m = m' := by
  have := h.edist_midpoint_le (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (z := ⟨y, hy⟩) (m := ⟨m, hm⟩)
    (m' := ⟨m', hm'⟩) ha ha le_rfl h1 h2 hxy h3 h4 hxy (by simp)
  rw [zero_div, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at this
  exact congrArg Subtype.val (h.1 _ _ this)

/-- **The sides at a corner of a cube have different ends** when the complex is locally CAT(0). -/
theorem eq_of_isEdgeAt_of_isEdgeAt (h : ∀ x : K.LengthSpace, ∃ r : ℝ, 0 < r ∧
    EMetric.IsCATZero (Metric.eball x (ENNReal.ofReal r))) {e : K.cell n} {c : Fin n → Bool}
    {i j : Fin n} {a : K.End} (hi : K.IsEdgeAt e c i a) (hj : K.IsEdgeAt e c j a) : i = j := by
  by_contra hij
  let pt : Cube n → K.LengthSpace := K.fromCorner e c
  obtain ⟨r, hr, hcat⟩ := h (pt 0)
  obtain ⟨t, ht, ht8, htr⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 16 ∧ n * (2 * t) < r := by
    refine ⟨min (1 / 16) (r / (4 * (n + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : min (1 / 16) (r / (4 * (n + 1))) ≤ r / (4 * ((n : ℝ) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [(by positivity : 0 < min (1 / 16) (r / (4 * ((n : ℝ) + 1))))]
  let s : unitInterval := ⟨t, ht.le, by linarith⟩
  let s' : unitInterval := ⟨2 * t, by linarith, by linarith⟩
  have hs : (s : ℝ) = t := rfl
  have hs' : (s' : ℝ) = 2 * t := rfl
  let P : Cube n := Function.update 0 i s'
  let P' : Cube n := Function.update 0 j s'
  let D : Cube n := Function.update P j s'
  let M : Cube n := Function.update P j s
  let M' : Cube n := Function.update P' i s
  have hP : pt P = pt P' := (isEdgeAt_iff.1 hi s').trans (isEdgeAt_iff.1 hj s').symm
  have hball : ∀ x : Cube n, (∀ k, (x k : ℝ) ≤ 2 * t) →
      pt x ∈ Metric.eball (pt 0) (ENNReal.ofReal r) :=
    fun x hx => mem_eball_of_le hx htr hr rfl rfl
  have hup : ∀ {x : Cube n} (k : Fin n) {b : unitInterval}, (∀ k, (x k : ℝ) ≤ 2 * t) →
      (b : ℝ) ≤ 2 * t → ∀ l, (Function.update x k b l : ℝ) ≤ 2 * t := fun k _ hx hb l => by
    rcases eq_or_ne l k with rfl | hl
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hl]
      exact hx l
  have h0 : ∀ k, ((0 : Cube n) k : ℝ) ≤ 2 * t := fun k => by simpa using ht.le
  have hPt := hup i (b := s') h0 le_rfl
  have hP't := hup j (b := s') h0 le_rfl
  have hDt := hup j (b := s') hPt le_rfl
  have hMt := hup j (b := s) hPt (by linarith)
  have hM't := hup i (b := s) hP't (by linarith)
  have hji : j ≠ i := fun h => hij h.symm
  have hDM' : Function.update M' i s' = D := by
    simp only [M', P', D, P, Function.update_idem, Function.update_comm hij]
  have heq : pt M = pt M' := by
    refine eq_of_isCATZero_eball hcat (hball P hPt) (hball D hDt) (hball M hMt) (hball M' hM't)
      (a := 2 * t) (by linarith) ?_ ?_ ?_ ?_ ?_
    · refine K.secondCoord.ofReal_le_edist (e := e) (e' := e)
        (fun k => (hPt k).trans_lt (by linarith)) (fun k => (hDt k).trans_lt (by linarith))
        (by linarith) ?_ rfl rfl
      rw [secondCoord_update, zero_sub, abs_neg]
      refine (le_secondCoord e c hij ?_ ?_).trans (le_abs_self _)
      · simp [hij, hs']
      · simp [hs']
    · refine edist_update_le (i := j) (t := s) ?_ rfl rfl
      simp [P, Function.update_of_ne hji, hs, abs_of_pos ht]
    · refine edist_update_le (x := M) (i := j) (t := s') ?_ rfl (by rw [Function.update_idem])
      simp only [M, Function.update_self, hs, hs']
      rw [abs_le]
      constructor <;> linarith
    · rw [hP]
      refine edist_update_le (i := i) (t := s) ?_ rfl rfl
      simp [P', Function.update_of_ne hij, hs, abs_of_pos ht]
    · refine edist_update_le (x := M') (i := i) (t := s') ?_ rfl (by rw [hDM'])
      simp only [M', Function.update_self, hs, hs']
      rw [abs_le]
      constructor <;> linarith
  have := eq_of_fromCorner_eq (K := K) (e := e) (c := c) (fun k => (hMt k).trans_lt (by linarith))
    (fun k => (hM't k).trans_lt (by linarith)) (fun k => ?_) heq
  · have h1 := congrArg Subtype.val (congrFun this j)
    simp only [Function.update_self, Function.update_of_ne hji, hs, hs'] at h1
    linarith
  · have hne : s ≠ 0 ∧ s' ≠ 0 :=
      ⟨fun h => ht.ne' (congrArg Subtype.val h), fun h => by
        have := congrArg Subtype.val h
        rw [hs'] at this
        simp at this
        linarith⟩
    rcases eq_or_ne k i with rfl | hki
    · simp [Function.update_of_ne hij, hne.1, hne.2]
    rcases eq_or_ne k j with rfl | hkj
    · simp [Function.update_of_ne hji, hne.1, hne.2]
    · simp [Function.update_of_ne hki, Function.update_of_ne hkj]

/-- The end of an edge seen as a cube. -/
theorem side_eq_self (e : K.cell 1) (c : Fin 1 → Bool) (i : Fin 1) : K.side e c i = (e, c 0) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine (IsEdgeAt.eq_side fun t => ?_).symm
  congr 1
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp

/-- Two cubes with the same ends apart from one at each are glued along the faces opposite to these,
when corners of smaller cubes are determined by their ends. -/
theorem fromCorner_update_eq
    (hinj : ∀ {n : ℕ} (e : K.cell n) (c : Fin n → Bool), Function.Injective (K.side e c))
    (heq : ∀ {e e' : K.cell (n + 1)} {c c' : Fin (n + 1) → Bool},
      K.endsAt e c = K.endsAt e' c' → e = e' ∧ c = c')
    {e e' : K.cell (n + 2)} {c c' : Fin (n + 2) → Bool} {k k' : Fin (n + 2)}
    (h : K.endsAt e c \ {K.side e c k} = K.endsAt e' c' \ {K.side e' c' k'}) (t : unitInterval) :
    K.fromCorner e c (Function.update (fun _ => t) k 0) =
      K.fromCorner e' c' (Function.update (fun _ => t) k' 0) := by
  obtain ⟨ι, e₀, c₀, hι, hf⟩ := K.exists_isCornerFace e c (s := Finset.univ.erase k) (m := n + 1)
    (by simp)
  obtain ⟨ι', e₁, c₁, hι', hf'⟩ := K.exists_isCornerFace e' c' (s := Finset.univ.erase k')
    (m := n + 1) (by simp)
  obtain ⟨rfl, rfl⟩ : e₀ = e₁ ∧ c₀ = c₁ := heq <| by
    rw [hf.endsAt_eq, hf'.endsAt_eq, hι, hι', Finset.coe_erase, Finset.coe_erase,
      Finset.coe_univ, Set.image_sdiff (hinj e c), Set.image_sdiff (hinj e' c'), Set.image_univ,
      Set.image_univ, ← endsAt_eq_range, ← endsAt_eq_range, Set.image_singleton,
      Set.image_singleton, h]
  have hext : ∀ {ι : Fin (n + 1) ↪ Fin (n + 2)} {k : Fin (n + 2)},
      Set.range ι = (Finset.univ.erase k : Finset (Fin (n + 2))) →
        Function.extend ι (fun _ => t) 0 = Function.update (fun _ => t) k 0 :=
    fun {ι k} hι => funext fun j => by
      rcases eq_or_ne j k with rfl | hj
      · refine (Function.extend_apply' _ _ _ ?_).trans
          (Function.update_self j (0 : unitInterval) fun _ => t).symm
        change j ∉ Set.range ι
        simp [hι]
      · obtain ⟨i, rfl⟩ : j ∈ Set.range ι := by simp [hι, hj]
        exact (ι.injective.extend_apply _ _ i).trans
          (Function.update_of_ne hj (0 : unitInterval) fun _ => t).symm
  rw [← hext hι, ← hext hι']
  exact (hf _).trans (hf' _).symm

/-- **A corner of a cube is determined by its ends** when the complex is locally CAT(0). -/
theorem eq_of_endsAt_eq (h : ∀ x : K.LengthSpace, ∃ r : ℝ, 0 < r ∧
    EMetric.IsCATZero (Metric.eball x (ENNReal.ofReal r))) {n : ℕ} {e e' : K.cell (n + 1)}
    {c c' : Fin (n + 1) → Bool} (hc : K.endsAt e c = K.endsAt e' c') : e = e' ∧ c = c' := by
  have hinj : ∀ {n : ℕ} (e : K.cell n) (c : Fin n → Bool), Function.Injective (K.side e c) :=
    fun e c i j hij => eq_of_isEdgeAt_of_isEdgeAt h (K.isEdgeAt_side e c i)
      (hij ▸ K.isEdgeAt_side e c j)
  induction n with
  | zero =>
    rw [endsAt_eq_range, endsAt_eq_range] at hc
    obtain ⟨i, hi⟩ := hc ▸ Set.mem_range_self (f := K.side e c) 0
    rw [side_eq_self, side_eq_self] at hi
    refine ⟨(congrArg Prod.fst hi).symm, funext fun j => ?_⟩
    obtain rfl := Fin.fin_one_eq_zero j
    exact (congrArg Prod.snd hi).symm
  | succ n ih =>
    classical
    set N : ℝ := n + 2 with hN
    have hN0 : 0 < N := by positivity
    obtain ⟨k, hk⟩ : ∃ k, K.side e' c' k = K.side e c 0 := by
      have := Set.mem_range_self (f := K.side e c) 0
      rwa [← endsAt_eq_range, hc, endsAt_eq_range] at this
    let pt : Cube (n + 2) → K.LengthSpace := K.fromCorner e c
    let pt' : Cube (n + 2) → K.LengthSpace := K.fromCorner e' c'
    have hv : pt 0 = pt' 0 := by
      change K.fromCorner e c 0 = K.fromCorner e' c' 0
      rw [fromCorner_zero, fromCorner_zero, ← K.origin_side e c 0, ← hk, K.origin_side]
    obtain ⟨r, hr, hcat⟩ := h (pt 0)
    obtain ⟨t, ht, ht8, htr⟩ : ∃ t : ℝ, 0 < t ∧ 2 * N * t ≤ 1 / 4 ∧ N * (2 * t) < r := by
      refine ⟨min (1 / 8) (r / 4) / N, by positivity, ?_, ?_⟩
      · rw [mul_assoc, mul_div_cancel₀ _ hN0.ne']
        linarith [min_le_left (1 / 8) (r / 4)]
      · rw [mul_left_comm, mul_div_cancel₀ _ hN0.ne']
        linarith [min_le_right (1 / 8) (r / 4)]
    have ht16 : t ≤ 1 / 16 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    let s : unitInterval := ⟨t, ht.le, by linarith⟩
    let s' : unitInterval := ⟨2 * t, by linarith, by linarith⟩
    have hs : (s : ℝ) = t := rfl
    have hs' : (s' : ℝ) = 2 * t := rfl
    let A : Fin (n + 2) → Cube (n + 2) := fun k => Function.update 0 k s'
    let B : Fin (n + 2) → Cube (n + 2) := fun k => Function.update (fun _ => s') k 0
    have hA : pt (A 0) = pt' (A k) := (isEdgeAt_iff.1 (K.isEdgeAt_side e c 0) s').trans
      (isEdgeAt_iff.1 (hk ▸ K.isEdgeAt_side e' c' k) s').symm
    have hB : pt (B 0) = pt' (B k) := fromCorner_update_eq hinj ih (by rw [hc, hk]) s'
    have hA0 : ∀ k j, A k j = 0 ∨ A k j = s' := fun k j => by
      rcases eq_or_ne j k with rfl | hj
      · exact .inr (Function.update_self ..)
      · exact .inl (Function.update_of_ne hj ..)
    have hB0 : ∀ k j, B k j = 0 ∨ B k j = s' := fun k j => by
      rcases eq_or_ne j k with rfl | hj
      · exact .inl (Function.update_self ..)
      · exact .inr (Function.update_of_ne hj ..)
    have hle : ∀ {x : Cube (n + 2)}, (∀ j, x j = 0 ∨ x j = s') → ∀ j, (x j : ℝ) ≤ 2 * t :=
      fun hx j => by
        rcases hx j with h | h
        · simp [h, ht.le]
        · exact (congrArg Subtype.val h).le
    have hM : pt (fun _ => s) = pt' fun _ => s := by
      have hsq : √N * √N = N := Real.mul_self_sqrt hN0.le
      have hlow : ENNReal.ofReal (2 * √N * t) ≤ edist (pt (A 0)) (pt (B 0)) := by
        let R := Finset.univ.image (K.side e c)
        let u : K.End → ℝ := fun a =>
          if a = K.side e c 0 then -(1 / √N) else if a ∈ R then 1 / √N else 0
        have hu : ∀ s : Finset K.End, ∑ a ∈ s, u a ^ 2 ≤ 1 := fun s => by
          have hR : (R.card : ℝ) = N := by
            rw [Finset.card_image_of_injective _ (hinj e c), Finset.card_univ, Fintype.card_fin]
            push_cast
            ring
          calc ∑ a ∈ s, u a ^ 2 ≤ ∑ a ∈ s, if a ∈ R then 1 / N else 0 :=
                Finset.sum_le_sum fun a _ => by
                  have h1 : (1 / √N) ^ 2 = 1 / N := by rw [div_pow, one_pow, Real.sq_sqrt hN0.le]
                  by_cases h0 : a = K.side e c 0
                  · have hR0 : a ∈ R := h0 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
                    simp only [u, if_pos h0, if_pos hR0, neg_sq, h1, le_refl]
                  · by_cases hR0 : a ∈ R
                    · simp only [u, if_neg h0, if_pos hR0, h1, le_refl]
                    · simp [u, if_neg h0, if_neg hR0]
            _ = ((s.filter (· ∈ R)).card : ℝ) * (1 / N) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ N * (1 / N) := by
                gcongr
                rw [← hR]
                exact Nat.cast_le.2 (Finset.card_le_card fun a ha => (Finset.mem_filter.1 ha).2)
            _ = 1 := mul_one_div_cancel hN0.ne'
        have hu0 : u (K.side e c 0) = -(1 / √N) := if_pos rfl
        have hu1 : ∀ i : Fin (n + 1), u (K.side e c i.succ) = 1 / √N := fun i => by
          simp only [u]
          rw [if_neg ((hinj e c).ne (Fin.succ_ne_zero i)),
            if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
        refine (linearCoord hinj u hu).ofReal_le_edist (e := e) (e' := e)
          (fun i => (hle (hA0 0) i).trans_lt (by linarith))
          (fun i => (hle (hB0 0) i).trans_lt (by linarith)) ?_ ?_ rfl rfl
        · have : 1 ≤ √N := Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
          have h2 : √N ≤ N := by nlinarith
          nlinarith
        · simp only [linearCoord, Fin.sum_univ_succ (n := n + 1), A, B, Function.update_self,
            Function.update_of_ne (Fin.succ_ne_zero _), hu0, hu1, hs',
            Pi.zero_apply, Set.Icc.coe_zero, mul_zero, Finset.sum_const_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          have hq : N * (1 / √N) = √N := by rw [mul_one_div, Real.div_sqrt]
          refine (le_of_eq ?_).trans (neg_le_abs _)
          linear_combination (-2 * t) * hq
      have hup : ∀ x : Cube (n + 2), (∀ j, x j = 0 ∨ x j = s') →
          ∑ i, ((x i : ℝ) - (fun _ => s : Cube (n + 2)) i) ^ 2 ≤ (2 * √N * t / 2) ^ 2 :=
        fun x hx => by
          have h1 : ∀ i, ((x i : ℝ) - (fun _ => s : Cube (n + 2)) i) ^ 2 = t ^ 2 := fun i => by
            rcases hx i with h | h
            · simp [h, hs]
            · simp only [h, hs, hs']
              ring
          rw [Finset.sum_congr rfl fun i _ => h1 i]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          nlinarith
      have hmem : ∀ x : Cube (n + 2), (∀ i, (x i : ℝ) ≤ 2 * t) →
          pt x ∈ Metric.eball (pt 0) (ENNReal.ofReal r) := fun x hx =>
        mem_eball_of_le hx (by push_cast; exact htr) hr rfl rfl
      refine eq_of_isCATZero_eball hcat (a := 2 * √N * t) (hmem _ (hle (hA0 0)))
        (hmem _ (hle (hB0 0))) (hmem _ fun _ => by linarith)
        (mem_eball_of_le (t := t) (fun _ => le_rfl) (by push_cast; nlinarith) hr rfl hv.symm)
        (by positivity) hlow ?_ ?_ ?_ ?_
      · exact edist_fromCorner_le (by positivity) (hup _ (hA0 0)) rfl rfl
      · rw [edist_comm]
        exact edist_fromCorner_le (by positivity) (hup _ (hB0 0)) rfl rfl
      · rw [hA]
        exact edist_fromCorner_le (by positivity) (hup _ (hA0 k)) rfl rfl
      · rw [hB, edist_comm]
        exact edist_fromCorner_le (by positivity) (hup _ (hB0 k)) rfl rfl
    have hint : ∀ c : Fin (n + 2) → Bool, IsInterior fun i => turn (c i) s := fun c i =>
      turn_mem_Ioo _ ⟨ht, by linarith⟩
    have := K.eq_of_interior_eq (hint c) (hint c') hM
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at this
    exact ⟨this.1, funext fun j =>
      (eq_of_turn_eq (by linarith) (by linarith) (congrFun this.2 j)).1⟩

/-- **Pairwise adjacent ends span a cube** when the complex is locally CAT(0). -/
theorem exists_endsAt_eq (h : ∀ x : K.LengthSpace, ∃ r : ℝ, 0 < r ∧
    EMetric.IsCATZero (Metric.eball x (ENNReal.ofReal r))) (s : Finset K.End) (hne : s.Nonempty)
    (hs : (s : Set K.End).Pairwise K.Adjacent) :
    ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool), K.endsAt e c = s := by
  classical
  have hinj : ∀ {n : ℕ} (e : K.cell n) (c : Fin n → Bool), Function.Injective (K.side e c) :=
    fun e c i j hij => eq_of_isEdgeAt_of_isEdgeAt h (K.isEdgeAt_side e c i)
      (hij ▸ K.isEdgeAt_side e c j)
  induction s using Finset.strongInduction with
  | H s ih =>
    by_contra hcon
    -- no corner has all the ends in `s`
    have hnot : ∀ {n : ℕ} (e : K.cell n) (c : Fin n → Bool), ¬ (s : Set K.End) ⊆ K.endsAt e c :=
      fun {n} e c hsub => by
        obtain ⟨ι, e₀, c₀, hι, hf⟩ := K.exists_isCornerFace e c
          (s := Finset.univ.filter fun i => K.side e c i ∈ s) rfl
        refine hcon ⟨_, e₀, c₀, ?_⟩
        rw [hf.endsAt_eq, hι]
        ext a
        constructor
        · rintro ⟨i, hi, rfl⟩
          simpa using hi
        · intro ha
          have := hsub ha
          rw [endsAt_eq_range] at this
          obtain ⟨i, rfl⟩ := this
          exact ⟨i, by simpa using ha, rfl⟩
    -- so `s` has at least three elements
    have h3 : 2 < s.card := by
      by_contra hle
      have hpos := hne.card_pos
      obtain h1 | h2 : s.card = 1 ∨ s.card = 2 := by omega
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
        refine hcon ⟨1, a.1, fun _ => a.2, ?_⟩
        rw [endsAt_eq_range, Finset.coe_singleton]
        ext b
        simp [side_eq_self, eq_comm]
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
        obtain ⟨-, e, c, hec⟩ := hs (Finset.mem_coe.2 (Finset.mem_insert_self a {b}))
          (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hab
        exact hcon ⟨2, e, c, by simp [hec]⟩
    obtain ⟨n, hn⟩ : ∃ n, s.card = n + 3 := ⟨s.card - 3, by omega⟩
    have hface : ∀ a ∈ s, ∃ (e : K.cell (n + 2)) (c : Fin (n + 2) → Bool),
        K.endsAt e c = (s.erase a : Finset K.End) := fun a ha => by
      obtain ⟨m, e, c, hec⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
        (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega))
        (hs.mono (by simp))
      have hm : m = n + 2 := by
        have h1 : Finset.univ.image (K.side e c) = s.erase a := Finset.coe_injective <| by
          rw [← hec, endsAt_eq_range, Finset.coe_image, Finset.coe_univ, Set.image_univ]
        have h2 := congrArg Finset.card h1
        rw [Finset.card_image_of_injective _ (hinj e c), Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem ha] at h2
        omega
      subst hm
      exact ⟨e, c, hec⟩
    obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23⟩ := Finset.two_lt_card.1 h3
    obtain ⟨e₁, c₁, he₁⟩ := hface a₁ ha₁
    obtain ⟨e₂, c₂, he₂⟩ := hface a₂ ha₂
    obtain ⟨e₃, c₃, he₃⟩ := hface a₃ ha₃
    have hdir : ∀ {a b : K.End} {e : K.cell (n + 2)} {c : Fin (n + 2) → Bool},
        K.endsAt e c = (s.erase a : Finset K.End) → b ∈ s → b ≠ a → ∃ k, K.side e c k = b :=
      fun {a b e c} he hb hba => by
        have : b ∈ K.endsAt e c := he ▸ Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hba, hb⟩)
        rwa [endsAt_eq_range] at this
    obtain ⟨k₁₂, hk₁₂⟩ := hdir he₁ ha₂ h12.symm
    obtain ⟨k₁₃, hk₁₃⟩ := hdir he₁ ha₃ h13.symm
    obtain ⟨k₂₁, hk₂₁⟩ := hdir he₂ ha₁ h12
    obtain ⟨k₂₃, hk₂₃⟩ := hdir he₂ ha₃ h23.symm
    obtain ⟨k₃₁, hk₃₁⟩ := hdir he₃ ha₁ h13
    obtain ⟨k₃₂, hk₃₂⟩ := hdir he₃ ha₂ h23
    -- the vertex
    let v : K.LengthSpace := K.fromCorner e₁ c₁ 0
    have hv₂ : K.fromCorner e₂ c₂ 0 = v := by
      change K.fromCorner e₂ c₂ 0 = K.fromCorner e₁ c₁ 0
      rw [fromCorner_zero, fromCorner_zero, ← K.origin_side e₂ c₂ k₂₃, hk₂₃, ← hk₁₃, K.origin_side]
    have hv₃ : K.fromCorner e₃ c₃ 0 = v := by
      change K.fromCorner e₃ c₃ 0 = K.fromCorner e₁ c₁ 0
      rw [fromCorner_zero, fromCorner_zero, ← K.origin_side e₃ c₃ k₃₂, hk₃₂, ← hk₁₂, K.origin_side]
    obtain ⟨r, hr, hcat⟩ := h v
    obtain ⟨t, ht, ht8, htr⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 8 ∧ ((n + 2 : ℕ) : ℝ) * t < r := by
      have hN : (1 : ℝ) ≤ (n + 2 : ℕ) := Nat.one_le_cast.2 (by omega)
      refine ⟨min (1 / 8) (r / 2) / (n + 2 : ℕ), by positivity, ?_, ?_⟩
      · exact (div_le_self (by positivity) hN).trans (min_le_left _ _)
      · rw [mul_div_cancel₀ _ (by positivity)]
        linarith [min_le_right (1 / 8) (r / 2)]
    let q : unitInterval := ⟨t, ht.le, by linarith⟩
    have hq : (q : ℝ) = t := rfl
    let D : Cube (n + 2) := fun _ => q
    let F : Fin (n + 2) → Cube (n + 2) := fun k => Function.update D k 0
    have hF : ∀ k i, (F k i : ℝ) ≤ t := fun k i => by
      rcases eq_or_ne i k with rfl | hi
      · simp [F, ht.le]
      · simp [F, D, Function.update_of_ne hi, hq]
    -- steps into the common faces
    have hstep : ∀ {e : K.cell (n + 2)} {c : Fin (n + 2) → Bool} {k : Fin (n + 2)}
        {x y : K.LengthSpace}, K.fromCorner e c D = x → K.fromCorner e c (F k) = y →
          edist x y ≤ ENNReal.ofReal (2 * t / 2) := fun {e c k x y} hx hy =>
      edist_update_le (by simp [D, hq, abs_of_pos ht]) hx hy
    have hstep' : ∀ {e : K.cell (n + 2)} {c : Fin (n + 2) → Bool} {k : Fin (n + 2)}
        {x y : K.LengthSpace}, K.fromCorner e c D = x → K.fromCorner e c (F k) = y →
          edist y x ≤ ENNReal.ofReal (2 * t / 2) := fun {e c k x y} hx hy => by
      rw [edist_comm]
      exact hstep hx hy
    have hcom : ∀ {a b : K.End} {e e' : K.cell (n + 2)} {c c' : Fin (n + 2) → Bool}
        {k k' : Fin (n + 2)}, K.endsAt e c = (s.erase a : Finset K.End) →
          K.endsAt e' c' = (s.erase b : Finset K.End) → K.side e c k = b → K.side e' c' k' = a →
            K.fromCorner e' c' (F k') = K.fromCorner e c (F k) :=
      fun {a b e e' c c' k k'} he he' hk hk' =>
        (fromCorner_update_eq hinj (fun h' => eq_of_endsAt_eq h h') (by
          rw [he, he', hk, hk', Finset.coe_erase, Finset.coe_erase, Set.sdiff_sdiff_comm]) q).symm
    have hin : ∀ {a : K.End} {e : K.cell (n + 2)} {c : Fin (n + 2) → Bool},
        K.endsAt e c = (s.erase a : Finset K.End) → ∀ hne : (s.erase a).Nonempty,
          (s.erase a).inf' hne (coordAt · e c D) = t := fun {a e c} he hne => by
      have hco : ∀ d ∈ s.erase a, coordAt d e c D = t := fun d hd => by
        obtain ⟨i, rfl⟩ := hdir he (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
        exact coordAt_side (hinj e c) i D
      obtain ⟨b, hb⟩ := hne
      exact le_antisymm ((Finset.inf'_le _ hb).trans (hco b hb).le)
        ((Finset.le_inf'_iff _ _).2 fun d hd => (hco d hd).ge)
    have hout : ∀ {a b : K.End} {e : K.cell (n + 2)} {c : Fin (n + 2) → Bool},
        K.endsAt e c = (s.erase a : Finset K.End) → a ∈ s.erase b → ∀ hne : (s.erase b).Nonempty,
          (s.erase b).inf' hne (coordAt · e c D) = 0 := fun {a b e c} he ha hne =>
      le_antisymm ((Finset.inf'_le _ ha).trans (coordAt_eq_zero (by simp [he]) D).le)
        ((Finset.le_inf'_iff _ _).2 fun d _ => coordAt_nonneg d e c D)
    -- the points in the middle of two faces are far apart
    have hgap : ∀ {a b : K.End} {e e' : K.cell (n + 2)} {c c' : Fin (n + 2) → Bool}
        {x y : K.LengthSpace}, a ≠ b → a ∈ s → b ∈ s → K.endsAt e c = (s.erase a : Finset K.End) →
          K.endsAt e' c' = (s.erase b : Finset K.End) → K.fromCorner e c D = x →
            K.fromCorner e' c' D = y → ENNReal.ofReal (2 * t) ≤ edist x y :=
      fun {a b e e' c c' x y} hab ha hb he he' hx hy => by
        have hb' := Finset.mem_erase.2 ⟨hab.symm, hb⟩
        have ha' := Finset.mem_erase.2 ⟨hab, ha⟩
        have hna : (s.erase a).Nonempty := ⟨b, hb'⟩
        have hnb : (s.erase b).Nonempty := ⟨a, ha'⟩
        refine (gapCoord hinj hnot hab hna hnb).ofReal_le_edist (fun i => ?_) (fun i => ?_)
          (by linarith) ?_ hx hy
        · simp only [D, hq]; linarith
        · simp only [D, hq]; linarith
        · simp only [gapCoord]
          rw [hin he, hout he ha', hin he', hout he' hb', sub_zero, zero_sub, sub_neg_eq_add,
            abs_of_pos (by linarith)]
          linarith
    -- the points `x₁`, `x₂`, `x₃` in the middle of three faces, and the midpoints
    let x₁ : K.LengthSpace := K.fromCorner e₁ c₁ D
    let x₂ : K.LengthSpace := K.fromCorner e₂ c₂ D
    let x₃ : K.LengthSpace := K.fromCorner e₃ c₃ D
    let m₁ : K.LengthSpace := K.fromCorner e₂ c₂ (F k₂₃)
    let m₂ : K.LengthSpace := K.fromCorner e₁ c₁ (F k₁₂)
    let m₃ : K.LengthSpace := K.fromCorner e₁ c₁ (F k₁₃)
    have hmem : ∀ {e : K.cell (n + 2)} {c : Fin (n + 2) → Bool} {x : Cube (n + 2)},
        K.fromCorner e c 0 = v → (∀ i, (x i : ℝ) ≤ t) → ∀ y : K.LengthSpace,
          K.fromCorner e c x = y → y ∈ Metric.eball v (ENNReal.ofReal r) :=
      fun hv hx y hy => mem_eball_of_le hx htr hr hy hv
    have hD : ∀ i, (D i : ℝ) ≤ t := fun _ => le_rfl
    have h23' : edist x₂ x₃ ≤ ENNReal.ofReal (2 * t) := by
      refine (edist_triangle x₂ m₁ x₃).trans ?_
      rw [show 2 * t = 2 * t / 2 + 2 * t / 2 by ring,
        ENNReal.ofReal_add (by linarith) (by linarith)]
      exact add_le_add (hstep rfl rfl) (hstep' rfl (hcom he₂ he₃ hk₂₃ hk₃₂))
    have key := hcat.edist_midpoint_le (a := 2 * t) (b := 2 * t) (d := 2 * t)
      (x := ⟨x₁, hmem rfl hD _ rfl⟩) (y := ⟨x₂, hmem hv₂ hD _ rfl⟩) (z := ⟨x₃, hmem hv₃ hD _ rfl⟩)
      (m := ⟨m₂, hmem rfl (hF _) _ rfl⟩) (m' := ⟨m₃, hmem rfl (hF _) _ rfl⟩)
      (by linarith) (by linarith) (by linarith) (hstep rfl rfl)
      (hstep' rfl (hcom he₁ he₂ hk₁₂ hk₂₁)) (hgap h12 ha₁ ha₂ he₁ he₂ rfl rfl) (hstep rfl rfl)
      (hstep' rfl (hcom he₁ he₃ hk₁₃ hk₃₁)) (hgap h13 ha₁ ha₃ he₁ he₃ rfl rfl) h23'
    -- but the midpoints are further apart
    let u : K.End → ℝ := fun a => if a = a₃ then 7 / 10 else if a = a₂ then -(7 / 10) else 0
    have hu : ∀ s : Finset K.End, ∑ a ∈ s, u a ^ 2 ≤ 1 := fun s => by
      have h1 : ∀ a ∈ s, u a ^ 2 ≤ (if a = a₃ then 49 / 100 else 0) +
          if a = a₂ then 49 / 100 else 0 := fun a _ => by
        simp only [u]
        split_ifs <;> norm_num
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      split_ifs <;> norm_num
    have hlow : ENNReal.ofReal (7 / 5 * t) ≤ edist m₂ m₃ := by
      refine (linearCoord hinj u hu).ofReal_le_edist (e := e₁) (e' := e₁)
        (fun i => (hF k₁₂ i).trans_lt (by linarith)) (fun i => (hF k₁₃ i).trans_lt (by linarith))
        (by linarith) ?_ rfl rfl
      have hsum : ∀ {i j : Fin (n + 2)}, i ≠ j → (∀ l, l ≠ i → l ≠ j → u (K.side e₁ c₁ l) = 0) →
          ∑ l, u (K.side e₁ c₁ l) * (F i l : ℝ) = u (K.side e₁ c₁ j) * t := fun {i j} hij hl => by
        rw [Finset.sum_eq_single j (fun l _ hlj => ?_) (by simp)]
        · simp [F, D, Function.update_of_ne hij.symm, hq]
        · rcases eq_or_ne l i with rfl | hli
          · simp [F]
          · rw [hl l hli hlj, zero_mul]
      have hk : k₁₂ ≠ k₁₃ := fun h => h23 (by rw [← hk₁₂, ← hk₁₃, h])
      have hu0 : ∀ l, l ≠ k₁₂ → l ≠ k₁₃ → u (K.side e₁ c₁ l) = 0 := fun l h2 h3 => by
        simp only [u]
        rw [if_neg (hk₁₃ ▸ (hinj e₁ c₁).ne h3), if_neg (hk₁₂ ▸ (hinj e₁ c₁).ne h2)]
      simp only [linearCoord]
      rw [hsum hk hu0, hsum hk.symm fun l h3 h2 => hu0 l h2 h3, hk₁₂, hk₁₃]
      simp only [u, if_true, if_neg h23]
      rw [abs_of_pos (by linarith)]
      linarith
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (hlow.trans key)
    linarith

variable (K) in
/-- **Locally CAT(0) cube complexes have flag links.** -/
theorem isNonpositivelyCurved_of_isCATZero_ball (h : ∀ x : K.LengthSpace, ∃ r : ℝ, 0 < r ∧
    EMetric.IsCATZero (Metric.eball x (ENNReal.ofReal r))) : K.IsNonpositivelyCurved :=
  ⟨fun _ _ _ _ _ _ hi hj => eq_of_isEdgeAt_of_isEdgeAt h hi hj,
    fun _ _ _ _ _ hc => eq_of_endsAt_eq h hc, exists_endsAt_eq h⟩

end CubeComplex
