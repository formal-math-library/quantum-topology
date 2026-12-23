/-
Cube complexes of median graphs are CAT(0).
-/
import Canon.Lemmas.SharedLemmasB.MidpointInequality
import Canon.Lemmas.RefinedNotions.CubeMetric.Coordinates
import Canon.Lemmas.RefinedNotions.CubeMetric.Gluing
import Canon.Lemmas.RefinedNotions.CubeMetric.ThinSides

/-!
# Cube complexes of median graphs are CAT(0)

A finite convex set of vertices has a side all of whose vertices are next to the other side.  So its
cubes are those of the other side and those of a product of a smaller convex set with an interval,
and the gluing theorem applies.

## Main definitions

* `RefinedNotions.CubeMetric.IsCubeSpace S φ`: a metric space with the coordinates `φ` in a median
  graph, whose distance is that of the broken lines in the cubes.

## Main results

* `RefinedNotions.CubeMetric.IsCubeSpace.isCATZero`
-/

open Set Function Metric CubeComplex HalfspaceSystem

namespace RefinedNotions.CubeMetric

variable {V P M : Type*} {S : HalfspaceSystem V P} {T T' : Set V} {ξ η ξ' η' : P → ℝ}

/-- The square of the Euclidean distance of two points of a cube. -/
noncomputable def sqDist (ξ η : P → ℝ) : ℝ :=
  ∑ᶠ p, (ξ p - η p) ^ 2

/-- A sum of squares splits at one hyperplane. -/
theorem sqDist_eq_add (h : {p | ξ p ≠ η p}.Finite) (w : P)
    (hne : ∀ p ≠ w, (ξ' p - η' p) ^ 2 = (ξ p - η p) ^ 2) (hw : ξ' w = η' w) :
    sqDist ξ η = sqDist ξ' η' + (ξ w - η w) ^ 2 := by
  classical
  have hs : ∀ p, p ∉ insert w h.toFinset → ξ p = η p := fun p hp => by
    by_contra hne
    exact hp (Finset.mem_insert_of_mem (h.mem_toFinset.2 hne))
  rw [sqDist, sqDist, finsum_eq_sum_of_support_subset (s := insert w h.toFinset) _ fun p hp => ?_,
    finsum_eq_sum_of_support_subset (s := insert w h.toFinset) _ fun p hp => ?_,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self w h.toFinset),
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self w h.toFinset), hw, sub_self,
    Finset.sum_congr rfl fun p hp => hne p (Finset.ne_of_mem_erase hp)]
  · ring
  · by_contra hp'
    have hpw : p ≠ w := fun e => hp' (e ▸ Finset.mem_insert_self p _)
    exact hp (by simp only [hne p hpw, hs p hp', sub_self]; simp)
  · by_contra hp'
    exact hp (by simp only [hs p hp', sub_self]; simp)

/-- The Euclidean distance grows with the differences of the coordinates. -/
theorem sqDist_le (h : {p | ξ p ≠ η p}.Finite) (hle : ∀ p, (ξ' p - η' p) ^ 2 ≤ (ξ p - η p) ^ 2) :
    sqDist ξ' η' ≤ sqDist ξ η := by
  refine finsum_le_finsum' (h.subset fun p hp e => ?_) (h.subset fun p hp e => ?_) hle
  · exact hp (le_antisymm ((hle p).trans_eq (by rw [e]; simp)) (sq_nonneg _))
  · exact hp (by simp [e])

/-- A point of a cube differs from the middle of the cube in finitely many coordinates. -/
theorem finite_ne_of_midpoint (h : IsPoint S T (midpoint ℝ ξ η)) (hξ : ∀ p, ξ p ∈ Icc (0 : ℝ) 1)
    (hη : ∀ p, η p ∈ Icc (0 : ℝ) 1) : {p | ξ p ≠ η p}.Finite := by
  refine h.finite.subset fun p hp => ?_
  have h1 := hξ p
  have h2 := hη p
  rw [mem_ofPred_eq, midpoint_apply]
  rcases lt_or_gt_of_ne hp with h3 | h3 <;>
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- There is a broken line of length `L` from `x` to the point, with each piece in a cube with
corners in `T`. -/
inductive BrokenLine (S : HalfspaceSystem V P) (φ : M → P → ℝ) (T : Set V) (x : M) : M → ℝ → Prop
  | refl : BrokenLine S φ T x x 0
  | step {y z : M} {L : ℝ} (h : BrokenLine S φ T x y L)
      (hyz : IsPoint S T (midpoint ℝ (φ y) (φ z))) :
      BrokenLine S φ T x z (L + √(sqDist (φ y) (φ z)))

/-- The metric space is that of the points with coordinates in a median graph: each family of
coordinates occurs once, and the distance is the infimum of the lengths of broken lines. -/
structure IsCubeSpace [MetricSpace M] (S : HalfspaceSystem V P) (φ : M → P → ℝ) : Prop where
  injective : Injective φ
  isPoint : ∀ x, IsPoint S univ (φ x)
  surjective : ∀ ξ, IsPoint S univ ξ → ∃ x, φ x = ξ
  dist_le : ∀ x y, IsPoint S univ (midpoint ℝ (φ x) (φ y)) → dist x y ≤ √(sqDist (φ x) (φ y))
  exists_brokenLine : ∀ x y, ∀ ε > 0, ∃ L ≤ dist x y + ε, BrokenLine S φ univ x y L

variable [MetricSpace M] {φ : M → P → ℝ} (h : IsCubeSpace S φ)

/-- The points of the cubes with corners in a set. -/
def region (S : HalfspaceSystem V P) (φ : M → P → ℝ) (T : Set V) : Set M :=
  {x | IsPoint S T (φ x)}

include h

/-- **The projection to a convex set** does not increase lengths. -/
theorem IsCubeSpace.exists_projection (hT : S.IsConvex T) (hne : T.Nonempty) :
    ∃ ρ : M → M, (∀ x, φ (ρ x) = gateCoord S T (φ x)) ∧ (∀ x, ρ x ∈ region S φ T) ∧
      (∀ x ∈ region S φ T, ρ x = x) ∧ ∀ x y, ∀ ε > 0, ∃ L ≤ dist x y + ε,
        BrokenLine S φ T (ρ x) (ρ y) L := by
  have hp := fun x => isPoint_gateCoord hT hne (h.isPoint x)
  choose ρ hρ using fun x => h.surjective _ ((hp x).mono (subset_univ T))
  refine ⟨ρ, hρ, fun x => ?_, fun x hx => h.injective ?_, fun x y ε hε => ?_⟩
  · rw [region, mem_ofPred_eq, hρ]
    exact hp x
  · rw [hρ, hx.gateCoord_eq]
  obtain ⟨L, hL, hxy⟩ := h.exists_brokenLine x y ε hε
  suffices h : ∃ L' ≤ L, BrokenLine S φ T (ρ x) (ρ y) L' from
    h.imp fun L' h => ⟨h.1.trans hL, h.2⟩
  clear hL
  induction hxy with
  | refl => exact ⟨0, le_rfl, .refl⟩
  | @step y z L _ hyz ih =>
    obtain ⟨L', hL', h'⟩ := ih
    refine ⟨_, add_le_add hL' (Real.sqrt_le_sqrt ?_), h'.step (z := ρ z) ?_⟩
    · refine sqDist_le (finite_ne_of_midpoint hyz (h.isPoint y).mem_Icc (h.isPoint z).mem_Icc)
        fun p => ?_
      rw [hρ, hρ, gateCoord, gateCoord]
      split_ifs
      · rfl
      all_goals simp [sq_nonneg]
    · rw [hρ, hρ, ← gateCoord_midpoint]
      exact isPoint_gateCoord hT hne hyz

omit [MetricSpace M] h in
/-- Minkowski's inequality in the plane. -/
theorem sq_add_sq_le {A B L a b c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (h₁ : A ^ 2 + B ^ 2 ≤ L ^ 2)
    (h₂ : a ^ 2 + b ^ 2 ≤ c ^ 2) : (A + a) ^ 2 + (B + b) ^ 2 ≤ (L + c) ^ 2 := by
  have h3 : (A * a + B * b) ^ 2 ≤ (L * c) ^ 2 := by
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul h₁ h₂ (by positivity) (sq_nonneg L))
    linarith [sq_nonneg (A * b - B * a)]
  linarith [abs_le_of_sq_le_sq' h3 (mul_nonneg hL hc)]

omit [MetricSpace M] h in
/-- The interval is a CAT(0) set. -/
theorem isCATZeroSet_Icc : IsCATZeroSet (Icc (0 : ℝ) 1) where
  exists_midpoint y hy z hz := by
    refine ⟨(y + z) / 2, ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩, ?_, ?_⟩
    · rw [Real.dist_eq, Real.dist_eq, show y - (y + z) / 2 = (y - z) / 2 by ring, abs_div, abs_two]
    · rw [Real.dist_eq, Real.dist_eq, show (y + z) / 2 - z = (y - z) / 2 by ring, abs_div, abs_two]
  sq_dist_le x _ y _ z _ m _ h := by
    have h1 := congrArg (· ^ 2) h.1
    have h2 := congrArg (· ^ 2) h.2
    simp only [Real.dist_eq, div_pow, sq_abs] at h1 h2 ⊢
    have h3 : 2 * m - y - z = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by linear_combination 2 * h1 + 2 * h2)
    linear_combination ((y + z) / 4 - x + m / 2) * h3

section Prism

variable {H N : Set V} {w : P} {b : Bool} (hH : S.IsConvex H) (hne : H.Nonempty)
  (hb : ∀ v ∈ H, S.side w v = b) (hup : ∀ v ∈ H, ∃ u, S.Step v w u)
  (hN : ∀ u, u ∈ N ↔ u ∈ H ∨ ∃ v ∈ H, S.Step v w u)

omit [MetricSpace M] h in
include hb hup hN in
/-- The points above a point of the base. -/
theorem isPoint_update (h : IsPoint S H ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) [DecidableEq P] :
    IsPoint S N (update ξ w s) := by
  classical
  refine ⟨fun p => ?_, (h.finite.insert w).subset fun p hp => ?_, fun c => ?_⟩
  · rcases eq_or_ne p w with rfl | hpw
    · rwa [update_self]
    · rw [update_of_ne hpw]
      exact h.mem_Icc p
  · rcases eq_or_ne p w with rfl | hpw
    · exact mem_insert _ _
    · rw [mem_ofPred_eq, update_of_ne hpw] at hp
      exact mem_insert_of_mem _ hp
  · obtain ⟨v, hv, hvc⟩ := h.exists_corner c
    obtain ⟨u, hu⟩ := hup v hv
    by_cases e : S.side w v = if s = 0 then false else if s = 1 then true else c w
    · refine ⟨v, (hN v).2 (Or.inl hv), fun p => ?_⟩
      rcases eq_or_ne p w with rfl | hpw
      · rwa [update_self]
      · rw [update_of_ne hpw, hvc]
    · refine ⟨u, (hN u).2 (Or.inr ⟨v, hv, hu⟩), fun p => ?_⟩
      rcases eq_or_ne p w with rfl | hpw
      · rw [update_self]
        exact (Bool.eq_not_of_ne hu.side_ne.symm).trans (Bool.eq_not_of_ne (Ne.symm e)).symm
      · rw [update_of_ne hpw, ← hu.side_eq hpw, hvc]

omit [MetricSpace M] h in
include hb hN in
/-- The point of the base below a point. -/
theorem isPoint_update_base (h : IsPoint S N ξ) [DecidableEq P] :
    IsPoint S H (update ξ w (if b then 1 else 0)) := by
  refine ⟨fun p => ?_, h.finite.subset fun p hp => ?_, fun c => ?_⟩
  · rcases eq_or_ne p w with rfl | hpw
    · rw [update_self]
      split_ifs <;> simp
    · rw [update_of_ne hpw]
      exact h.mem_Icc p
  · rcases eq_or_ne p w with rfl | hpw
    · rw [mem_ofPred_eq, update_self] at hp
      cases b <;> simp at hp
    · rwa [mem_ofPred_eq, update_of_ne hpw] at hp
  · obtain ⟨u, hu, huc⟩ := h.exists_corner c
    have key : ∀ v ∈ H, (∀ p ≠ w, S.side p v = S.side p u) → ∀ p, S.side p v =
        if update ξ w (if b then 1 else 0) p = 0 then false else
          if update ξ w (if b then 1 else 0) p = 1 then true else c p := fun v hv hvu p => by
      rcases eq_or_ne p w with rfl | hpw
      · rw [update_self, hb v hv]
        cases b <;> simp
      · rw [update_of_ne hpw, hvu p hpw, huc]
    rcases (hN u).1 hu with hu | ⟨v, hv, hvu⟩
    · exact ⟨u, hu, key u hu fun _ _ => rfl⟩
    · exact ⟨v, hv, key v hv fun p hp => hvu.side_eq hp⟩

omit [MetricSpace M] h in
include hb in
/-- The projection to the base does not depend on the coordinate of the prism. -/
theorem gateCoord_update (ξ : P → ℝ) (s : ℝ) [DecidableEq P] :
    gateCoord S H (update ξ w s) = gateCoord S H ξ := by
  funext p
  rcases eq_or_ne p w with rfl | hpw
  · have : ¬∃ t ∈ H, ∃ t' ∈ H, S.side p t ≠ S.side p t' := by
      rintro ⟨t, ht, t', ht', e⟩
      exact e ((hb t ht).trans (hb t' ht').symm)
    rw [gateCoord, gateCoord, if_neg this, if_neg this]
  · rw [gateCoord, gateCoord, update_of_ne hpw]

include hH hne hb hup hN in
/-- **A prism over a CAT(0) region** is a CAT(0) region. -/
theorem IsCubeSpace.prism (hr : IsCATZeroRegion (region S φ H)) :
    IsCATZeroRegion (region S φ N) := by
  classical
  obtain ⟨ρ, hρ, hρH, hρid, hρL⟩ := h.exists_projection hH hne
  have hρN : ∀ y ∈ region S φ N, φ (ρ y) = update (φ y) w (if b then 1 else 0) := fun y hy => by
    rw [hρ, ← gateCoord_update hb, (isPoint_update_base hb hN hy).gateCoord_eq]
  have hlift : ∀ x ∈ region S φ H, ∀ s ∈ Icc (0 : ℝ) 1, ∃ y ∈ region S φ N, ρ y = x ∧ φ y w = s :=
    fun x hx s hs => by
      have h1 := isPoint_update hb hup hN hx hs
      obtain ⟨y, hy⟩ := h.surjective _ (h1.mono (subset_univ _))
      refine ⟨y, ?_, h.injective ?_, by rw [hy, update_self]⟩
      · rwa [region, mem_ofPred_eq, hy]
      · rw [hρ, hy, gateCoord_update hb, IsPoint.gateCoord_eq hx]
  -- broken lines are at least as long as in the product
  have hlow : ∀ {y z L}, BrokenLine S φ univ y z L →
      0 ≤ L ∧ dist (ρ y) (ρ z) ^ 2 + (φ y w - φ z w) ^ 2 ≤ L ^ 2 := fun {y z L} hL => by
    induction hL with
    | refl => simp
    | @step z z' L _ hz ih =>
      refine ⟨add_nonneg ih.1 (Real.sqrt_nonneg _), ?_⟩
      have h1 := h.dist_le (ρ z) (ρ z') (by
        rw [hρ, hρ, ← gateCoord_midpoint]
        exact (isPoint_gateCoord hH hne hz).mono (subset_univ _))
      have hfin := finite_ne_of_midpoint hz (h.isPoint z).mem_Icc (h.isPoint z').mem_Icc
      have h2 : sqDist (φ (ρ z)) (φ (ρ z')) + (φ z w - φ z' w) ^ 2 ≤ sqDist (φ z) (φ z') := by
        rw [sqDist_eq_add hfin w (ξ' := update (φ z) w 0) (η' := update (φ z') w 0)
          (fun p hp => by rw [update_of_ne hp, update_of_ne hp]) (by simp)]
        refine add_le_add_left (sqDist_le (hfin.subset fun p hp e => hp ?_) fun p => ?_) _
        · rcases eq_or_ne p w with rfl | hpw
          · simp
          · rw [update_of_ne hpw, update_of_ne hpw, e]
        · rw [hρ, hρ, ← gateCoord_update hb (φ z) 0, ← gateCoord_update hb (φ z') 0]
          simp only [gateCoord]
          split_ifs
          · rfl
          all_goals simp [sq_nonneg]
      have h3 : dist (ρ z) (ρ z') ^ 2 + (φ z w - φ z' w) ^ 2 ≤ √(sqDist (φ z) (φ z')) ^ 2 := by
        have h0 : 0 ≤ sqDist (φ (ρ z)) (φ (ρ z')) := finsum_nonneg fun p => sq_nonneg _
        have := pow_le_pow_left₀ dist_nonneg h1 2
        rw [Real.sq_sqrt h0] at this
        rw [Real.sq_sqrt (le_trans (by positivity) h2)]
        linarith
      refine le_trans ?_ (sq_add_sq_le ih.1 (Real.sqrt_nonneg _) ih.2 h3)
      have := pow_le_pow_left₀ dist_nonneg (dist_triangle (ρ y) (ρ z) (ρ z')) 2
      rw [sub_add_sub_cancel]
      linarith
  -- a broken line in the base is lifted with constant slope
  have hnear : ∀ y ∈ region S φ N, ∀ z ∈ region S φ N,
      IsPoint S H (midpoint ℝ (φ (ρ y)) (φ (ρ z))) → dist y z ≤ √(sqDist (φ (ρ y)) (φ (ρ z)) + (φ y w - φ z w) ^ 2) := fun y hy z hz hyz => by
    have h1 : IsPoint S N (midpoint ℝ (φ y) (φ z)) := by
      convert isPoint_update hb hup hN hyz (s := midpoint ℝ (φ y) (φ z) w) ?_ using 1
      · funext p
        rcases eq_or_ne p w with rfl | hpw
        · rw [update_self]
        · rw [update_of_ne hpw, hρN y hy, hρN z hz, midpoint_apply, midpoint_apply,
            update_of_ne hpw, update_of_ne hpw]
      · have h1 := (h.isPoint y).mem_Icc w
        have h2 := (h.isPoint z).mem_Icc w
        rw [midpoint_apply]
        exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    refine (h.dist_le y z (h1.mono (subset_univ _))).trans_eq ?_
    rw [sqDist_eq_add (finite_ne_of_midpoint h1 (h.isPoint y).mem_Icc (h.isPoint z).mem_Icc) w
      (ξ' := φ (ρ y)) (η' := φ (ρ z)) (fun p hp => ?_) ?_]
    · rw [hρN y hy, hρN z hz, update_self, update_self]
    · rw [hρN y hy, hρN z hz, update_of_ne hp, update_of_ne hp]
  have hup' : ∀ y ∈ region S φ N, ∀ {x L}, BrokenLine S φ H (ρ y) x L → 0 ≤ L ∧
      ∀ z ∈ region S φ N, ρ z = x → dist y z ≤ √(L ^ 2 + (φ y w - φ z w) ^ 2) :=
    fun y hy {x L} hL => by
      induction hL with
      | refl =>
        refine ⟨le_rfl, fun z hz hzy => (hnear y hy z hz ?_).trans_eq ?_⟩
        · rw [hzy, midpoint_self]
          exact hρH y
        · rw [hzy]
          simp [sqDist]
      | @step x x' L hx hxx ih =>
        refine ⟨add_nonneg ih.1 (Real.sqrt_nonneg _), fun z hz hzx => ?_⟩
        set c := √(sqDist (φ x) (φ x'))
        have hc : 0 ≤ c := Real.sqrt_nonneg _
        have hx : x ∈ region S φ H := hxx.of_midpoint (h.isPoint x).mem_Icc (h.isPoint x').mem_Icc
        obtain ⟨k, hk, hk₁, hk₂⟩ : ∃ k ∈ Icc (0 : ℝ) 1,
            k * (L + c) = L ∧ (1 - k) * (L + c) = c := by
          rcases eq_or_lt_of_le (add_nonneg ih.1 hc) with h0 | h0
          · exact ⟨0, by simp, by linarith [ih.1], by linarith [ih.1]⟩
          · refine ⟨L / (L + c), ⟨div_nonneg ih.1 h0.le, (div_le_one h0).2 (by linarith)⟩,
              div_mul_cancel₀ _ h0.ne', ?_⟩
            rw [sub_mul, div_mul_cancel₀ _ h0.ne']
            ring
        have hk' := sub_nonneg.2 hk.2
        have hy' := (h.isPoint y).mem_Icc w
        have hz' := (h.isPoint z).mem_Icc w
        obtain ⟨q, hq, hqx, hqw⟩ := hlift x hx ((1 - k) * φ y w + k * φ z w)
          ⟨add_nonneg (mul_nonneg hk' hy'.1) (mul_nonneg hk.1 hz'.1), by
            linarith [mul_le_mul_of_nonneg_left hy'.2 hk', mul_le_mul_of_nonneg_left hz'.2 hk.1]⟩
        have h1 := ih.2 q hq hqx
        have h2 := hnear q hq z hz (by rwa [hqx, hzx])
        refine (dist_triangle y q z).trans ((add_le_add h1 h2).trans_eq ?_)
        have h0 : 0 ≤ sqDist (φ x) (φ x') := finsum_nonneg fun p => sq_nonneg _
        rw [hqx, hzx, hqw, ← Real.sq_sqrt h0]
        change √(L ^ 2 + _) + √(c ^ 2 + _) = _
        rw [show L ^ 2 + (φ y w - ((1 - k) * φ y w + k * φ z w)) ^ 2 =
            k ^ 2 * ((L + c) ^ 2 + (φ y w - φ z w) ^ 2) by
              linear_combination (-(L + k * (L + c))) * hk₁,
          show c ^ 2 + ((1 - k) * φ y w + k * φ z w - φ z w) ^ 2 =
            (1 - k) ^ 2 * ((L + c) ^ 2 + (φ y w - φ z w) ^ 2) by
              linear_combination (-(c + (1 - k) * (L + c))) * hk₂,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.1,
          Real.sqrt_sq hk', ← add_mul, add_sub_cancel, one_mul]
  have hdist : ∀ y ∈ region S φ N, ∀ z ∈ region S φ N,
      dist y z ^ 2 = dist (ρ y) (ρ z) ^ 2 + (φ y w - φ z w) ^ 2 := fun y hy z hz => by
    refine le_antisymm ?_ ?_
    · rw [← Real.le_sqrt dist_nonneg (by positivity)]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨L, hL, hyz⟩ := hρL (ρ y) (ρ z) ε hε
      rw [hρid _ (hρH y), hρid _ (hρH z)] at hyz
      obtain ⟨hL0, hL'⟩ := hup' y hy hyz
      refine (hL' z hz rfl).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      have h1 := sq_add_sq_le (Real.sqrt_nonneg (dist (ρ y) (ρ z) ^ 2 + (φ y w - φ z w) ^ 2)) hε.le
        (Real.sq_sqrt (by positivity)).ge (a := ε) (b := 0) (by simp)
      have h2 := pow_le_pow_left₀ hL0 hL 2
      rw [add_zero] at h1
      linarith
    · rw [← Real.sqrt_le_left dist_nonneg]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨L, hL, hyz⟩ := h.exists_brokenLine y z ε hε
      exact ((Real.sqrt_le_left (hlow hyz).1).2 (hlow hyz).2).trans hL
  have hmaps : ∀ y ∈ region S φ N, ρ y ∈ region S φ H ∧ φ y w ∈ Icc (0 : ℝ) 1 := fun y hy =>
    ⟨hρH y, (h.isPoint y).mem_Icc w⟩
  refine ⟨?_, hr.isCATZeroSet.of_sq_dist_eq isCATZeroSet_Icc (fun p hp q hq => by
    rw [hdist p hp q hq, Real.dist_eq, sq_abs]) hmaps hlift⟩
  choose! g hg hgρ hgw using hlift
  have himg : (fun q : M × ℝ => g q.1 q.2) '' region S φ H ×ˢ Icc (0 : ℝ) 1 = region S φ N := by
    refine Subset.antisymm (image_subset_iff.2 fun q hq => hg _ hq.1 _ hq.2) fun y hy => ?_
    have hm := hmaps y hy
    refine ⟨(ρ y, φ y w), hm, dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩
    rw [hdist _ (hg _ hm.1 _ hm.2) y hy, hgρ _ hm.1 _ hm.2, hgw _ hm.1 _ hm.2]
    simp
  rw [← himg]
  refine (hr.isCompact.prod isCompact_Icc).image_of_continuousOn
    (LipschitzOnWith.of_dist_le_mul (K := 2) fun q hq q' hq' => ?_).continuousOn
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hdist _ (hg _ hq.1 _ hq.2) _ (hg _ hq'.1 _ hq'.2), hgρ _ hq.1 _ hq.2, hgρ _ hq'.1 _ hq'.2,
    hgw _ hq.1 _ hq.2, hgw _ hq'.1 _ hq'.2, ← sq_abs (q.2 - q'.2), ← Real.dist_eq]
  have hd := (Prod.dist_eq (x := q) (y := q')).symm
  have h1 := pow_le_pow_left₀ dist_nonneg ((le_max_left _ _).trans_eq hd) 2
  have h2 := pow_le_pow_left₀ dist_nonneg ((le_max_right _ _).trans_eq hd) 2
  push_cast
  nlinarith [sq_nonneg (dist q q')]

end Prism

omit [MetricSpace M] h in
/-- A point of both sets of cubes is a point of the cubes with corners in both sets. -/
theorem IsPoint.inter (h : IsPoint S T ξ) (h' : IsPoint S T' ξ) : IsPoint S (T ∩ T') ξ := by
  refine ⟨h.mem_Icc, h.finite, fun c => ?_⟩
  obtain ⟨v, hv, hvc⟩ := h.exists_corner c
  obtain ⟨v', hv', hvc'⟩ := h'.exists_corner c
  obtain rfl : v = v' := S.ext_side _ _ fun p => by rw [hvc, hvc']
  exact ⟨v, ⟨hv, hv'⟩, hvc⟩

omit [MetricSpace M] h in
/-- The cubes with one corner are points. -/
theorem IsPoint.eq_of_subsingleton (hT : T.Subsingleton) (h : IsPoint S T ξ) (h' : IsPoint S T η) :
    ξ = η := by
  obtain ⟨v, hv, hvc⟩ := h.exists_corner fun _ => true
  have key : ∀ {ζ}, IsPoint S T ζ → ∀ p, ζ p = if S.side p v then 1 else 0 := fun {ζ} hζ p => by
    obtain ⟨u, hu, huc⟩ := hζ.exists_corner fun _ => true
    obtain ⟨u', hu', huc'⟩ := hζ.exists_corner fun _ => false
    have e := huc p
    have e' := huc' p
    rw [hT hu hv] at e
    rw [hT hu' hv] at e'
    by_cases a : ζ p = 0
    · simp [a, e]
    by_cases b : ζ p = 1
    · simp [b, e]
    · simp [a, b] at e e'
      simp [e] at e'
  exact funext fun p => (key h p).trans (key h' p).symm

/-- **Cube complexes of finite median graphs are CAT(0).** -/
theorem IsCubeSpace.isCATZeroRegion (hT : S.IsConvex T) (hfin : T.Finite) (hne : T.Nonempty) :
    IsCATZeroRegion (region S φ T) := by
  obtain ⟨n, hn⟩ : ∃ n, T.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  rcases T.subsingleton_or_nontrivial with hs | hnt
  · have : (region S φ T).Subsingleton := fun x hx y hy =>
      h.injective (IsPoint.eq_of_subsingleton hs hx hy)
    exact ⟨this.finite.isCompact, fun y hy z hz => ⟨y, hy, by simp [this hy hz, IsMidpoint]⟩,
      fun x hx y hy z hz m hm _ => by simp [this hx hm, this hy hm, this hz hm]⟩
  obtain ⟨w, b, ⟨v₀, hv₀, hv₀b⟩, ⟨v₁, hv₁, hv₁b⟩, hthin⟩ := exists_thin_side hT hfin hnt
  -- the thick side, its border, and the prism between the two sides
  set T₀ := {v ∈ T | S.side w v = !b}
  set H := T ∩ S.carrierSide w !b
  set N := H ∪ {v ∈ T | S.side w v = b}
  have hstep : ∀ {v u}, v ∈ T → S.Step v w u → u ∈ T ∧ S.side w u = !S.side w v := by
    refine fun {v u} hv hs => ⟨?_, Bool.eq_not_of_ne hs.side_ne.symm⟩
    by_cases hvb : S.side w v = b
    · exact mem_of_step hT hv hv₀ hs fun e => hv₀b (e.symm.trans hvb)
    · exact mem_of_step hT hv hv₁ hs fun e => hvb (e.trans hv₁b)
  have hHT₀ : H ⊆ T₀ := fun v hv => ⟨hv.1, hv.2.1⟩
  have hcard : ∀ {A : Set V}, A ⊆ T₀ → A.ncard < n := fun {A} hA => hn ▸ Set.ncard_lt_ncard
    ⟨fun v hv => (hA hv).1, fun h => by simpa [hv₁b] using (hA (h hv₁)).2⟩ hfin
  have hHne : H.Nonempty := by
    obtain ⟨u, hs⟩ := hthin v₁ hv₁ hv₁b
    have hu := hstep hv₁ hs
    exact ⟨u, hu.1, hv₁b ▸ hu.2, v₁, hs.symm⟩
  have hN : ∀ u, u ∈ N ↔ u ∈ H ∨ ∃ v ∈ H, S.Step v w u := fun u => by
    refine or_congr Iff.rfl ⟨fun hu => ?_, fun ⟨v, hv, hs⟩ => ?_⟩
    · obtain ⟨v, hs⟩ := hthin u hu.1 hu.2
      have hv := hstep hu.1 hs
      exact ⟨v, ⟨hv.1, hu.2 ▸ hv.2, u, hs.symm⟩, hs.symm⟩
    · have hu := hstep hv.1 hs
      exact ⟨hu.1, by rw [hu.2, hv.2.1, Bool.not_not]⟩
  have hHc : S.IsConvex H := hT.inter (isConvex_carrierSide w !b)
  have ih₀ : IsCATZeroRegion (region S φ T₀) := ih _ (hcard subset_rfl)
    (hT.inter (isConvex_halfspace w !b)) (hfin.subset fun v hv => hv.1)
    ⟨v₀, hv₀, Bool.eq_not_of_ne hv₀b⟩ rfl
  have ihH := ih _ (hcard hHT₀) hHc (hfin.subset fun v hv => hv.1) hHne rfl
  have hprism := h.prism hHc hHne (fun v hv => hv.2.1) (fun v hv => hv.2.2) hN ihH
  have hNT : N ⊆ T := union_subset (fun v hv => hv.1) fun v hv => hv.1
  have hinter : region S φ T₀ ∩ region S φ N = region S φ H := by
    refine Subset.antisymm (fun x hx => (IsPoint.inter hx.1 hx.2).mono fun v hv => ?_) fun x hx =>
      ⟨IsPoint.mono hx hHT₀, IsPoint.mono hx subset_union_left⟩
    rcases hv.2 with hv' | hv'
    · exact hv'
    · exact absurd (hv.1.2.symm.trans hv'.2) (by simp)
  have hcover : ∀ ξ, IsPoint S T ξ → IsPoint S T₀ ξ ∨ IsPoint S N ξ := fun ξ hξ => by
    classical
    by_cases hw : ξ w = if b then 0 else 1
    · refine Or.inl ⟨hξ.mem_Icc, hξ.finite, fun c => ?_⟩
      obtain ⟨v, hv, hvc⟩ := hξ.exists_corner c
      exact ⟨v, ⟨hv, by rw [hvc, hw]; cases b <;> simp⟩, hvc⟩
    · refine Or.inr ⟨hξ.mem_Icc, hξ.finite, fun c => ?_⟩
      obtain ⟨v, hv, hvc⟩ := hξ.exists_corner c
      by_cases hvb : S.side w v = b
      · exact ⟨v, Or.inr ⟨hv, hvb⟩, hvc⟩
      obtain ⟨u, hu, huc⟩ := hξ.exists_corner (update c w b)
      have hub : S.side w u = b := by
        rw [huc, update_self]
        revert hw
        cases b <;> simp +contextual
      refine ⟨v, Or.inl ⟨hv, Bool.eq_not_of_ne hvb, u, fun q => ?_⟩, hvc⟩
      rcases eq_or_ne q w with rfl | hq
      · simpa [hub] using hvb
      · simp [hvc, huc, hq]
  have hunion : region S φ T = region S φ T₀ ∪ region S φ N :=
    Subset.antisymm (fun x hx => hcover _ hx) (union_subset (fun x hx => IsPoint.mono hx fun v hv =>
      hv.1) fun x hx => IsPoint.mono hx hNT)
  rw [hunion]
  refine ih₀.union hprism (hinter ▸ ihH.hasDivisions) fun x hx y hy => ?_
  rw [hinter]
  obtain ⟨a, ha, hmin⟩ := ihH.isCompact.exists_isMinOn
    ((h.exists_projection hHc hHne).elim fun ρ hρ => ⟨ρ x, hρ.2.1 x⟩)
    (f := fun a => dist x a + dist a y) (by fun_prop)
  refine ⟨a, ha, le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (dist_triangle x a y)⟩
  obtain ⟨ρ, -, -, hρ, hL⟩ := h.exists_projection hT hne
  obtain ⟨L, hL, hxy⟩ := hL x y ε hε
  rw [hρ x (hunion.symm.subset (Or.inl hx)), hρ y (hunion.symm.subset (Or.inr hy))] at hxy
  suffices key : ∃ a ∈ region S φ H, dist x a + dist a y ≤ L by
    obtain ⟨a', ha', h'⟩ := key
    exact (hmin ha').trans (h'.trans hL)
  -- the first piece of the broken line in the prism starts in the border
  have key : ∀ {z L}, BrokenLine S φ T x z L → (z ∈ region S φ T₀ ∧ dist x z ≤ L) ∨
      ∃ a ∈ region S φ H, dist x a + dist a z ≤ L := fun {z L} hL => by
    induction hL with
    | refl => exact Or.inl ⟨hx, (dist_self x).le⟩
    | @step z z' L hl hz ih =>
      have hd := h.dist_le z z' (hz.mono (subset_univ _))
      have hz₁ := (h.isPoint z).mem_Icc
      have hz₂ := (h.isPoint z').mem_Icc
      rcases ih with ⟨h₁, h₂⟩ | ⟨a, ha, h₂⟩
      · rcases hcover _ hz with h₃ | h₃
        · exact Or.inl ⟨(midpoint_comm (R := ℝ) (φ z) (φ z') ▸ h₃).of_midpoint hz₂ hz₁,
            (dist_triangle _ _ _).trans (add_le_add h₂ hd)⟩
        · exact Or.inr ⟨z, hinter.subset ⟨h₁, h₃.of_midpoint hz₁ hz₂⟩, add_le_add h₂ hd⟩
      · exact Or.inr ⟨a, ha, by linarith [dist_triangle a z z']⟩
  rcases key hxy with ⟨h₁, h₂⟩ | h₂
  · exact ⟨y, hinter.subset ⟨h₁, hy⟩, by rwa [dist_self, add_zero]⟩
  · exact h₂

/-- Finitely many points lie in finitely many cubes with the corners in a convex set. -/
theorem IsCubeSpace.exists_region (A : Set M) (hA : A.Finite) :
    ∃ T : Set V, S.IsConvex T ∧ T.Finite ∧ A ⊆ region S φ T := by
  choose v hv hvc using fun (x : M) (b : Bool) => (h.isPoint x).exists_corner fun _ => b
  refine ⟨S.hull ((fun x => v x true) '' A ∪ (fun x => v x false) '' A), isConvex_hull _,
    finite_hull ((hA.image _).union (hA.image _)), fun x hx =>
      ⟨(h.isPoint x).mem_Icc, (h.isPoint x).finite, fun c => ?_⟩⟩
  obtain ⟨u, -, huc⟩ := (h.isPoint x).exists_corner c
  refine ⟨u, fun p b hb => ?_, huc⟩
  rw [← hb (v x (c p)) (by
    cases c p
    exacts [Or.inr ⟨x, hx, rfl⟩, Or.inl ⟨x, hx, rfl⟩]), hvc, huc]

/-- **Cube complexes of median graphs are CAT(0).** -/
theorem IsCubeSpace.isCATZero : EMetric.IsCATZero M := by
  have key : ∀ A : Set M, A.Finite → A.Nonempty → ∃ s, A ⊆ s ∧ IsCATZeroRegion s :=
    fun A hA ⟨x, hx⟩ => by
      obtain ⟨T, hT, hfin, hsub⟩ := h.exists_region A hA
      exact ⟨_, hsub, h.isCATZeroRegion hT hfin
        (((hsub hx).exists_corner fun _ => true).imp fun v hv => hv.1)⟩
  refine SharedLemmasB.MidpointInequality.isCATZero_iff_hasGeodesics.2
    ⟨fun y z => ?_, fun y _ z _ => ?_, fun x _ y _ z _ m _ hm => ?_⟩
  · obtain ⟨s, hs, hr⟩ := key {y, z} (by simp) (by simp)
    obtain ⟨γ, h₀, h₁, -, hγ⟩ := hr.exists_geodesic (hs (mem_insert y _)) (hs (by simp : z ∈ _))
    exact ⟨γ, h₀, h₁, hγ⟩
  · obtain ⟨s, hs, hr⟩ := key {y, z} (by simp) (by simp)
    exact (hr.isCATZeroSet.exists_midpoint y (hs (by simp)) z (hs (by simp))).imp
      fun m hm => ⟨mem_univ m, hm.2⟩
  · obtain ⟨s, hs, hr⟩ := key {x, y, z, m} (by simp) (by simp)
    exact hr.isCATZeroSet.sq_dist_le x (hs (by simp)) y (hs (by simp)) z (hs (by simp)) m
      (hs (by simp)) hm

end RefinedNotions.CubeMetric
