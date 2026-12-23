import Canon.Topology.MilnorJoin

/-!
# Equivariant maps into Milnor's infinite join

Two continuous maps into the infinite join `E G` that are equivariant along one homomorphism are
homotopic through such maps: the first is moved into the odd positions, the second into the even
positive ones, and between two points with disjoint supports the join interpolates linearly.

A homomorphism `ι : K → G` such that finitely many continuous functions `wₐ` share out `G`, are
invariant under left translation by `ι K` and have equivariant maps `{wₐ ≠ 0} → K` gives an
equivariant map `E G → E K` in the direction opposite to `ι`.

## Main results

* `MilnorJoin.exists_equivariant_homotopy`: equivariant maps into `E G` are equivariantly
  homotopic.
* `MilnorJoin.exists_map_of_shares`: the map `E G → E K`.
-/

open Function Set Topology unitInterval

namespace MilnorJoin

variable {G : Type*}

/-- The sequence with `f p` in the position `2 p + c` and `z` in the other positions. -/
def atDouble {α : Type*} (c : ℕ) (f : ℕ → α) (z : α) (i : ℕ) : α :=
  if c ≤ i ∧ 2 ∣ i - c then f ((i - c) / 2) else z

theorem atDouble_double {α : Type*} (c : ℕ) (f : ℕ → α) (z : α) (p : ℕ) :
    atDouble c f z (2 * p + c) = f p := by
  rw [atDouble, if_pos ⟨by omega, by omega⟩]
  congr
  omega

theorem atDouble_of_not {α : Type*} {c i : ℕ} (f : ℕ → α) (z : α) (h : ∀ p, 2 * p + c ≠ i) :
    atDouble c f z i = z := by
  rw [atDouble, if_neg]
  rintro ⟨h1, q, hq⟩
  exact h q (by omega)

theorem sum_range_atDouble (c : ℕ) (f : ℕ → ℝ) {N M : ℕ} (hN : ∀ p, N ≤ p → f p = 0)
    (hM : 2 * N + c ≤ M) :
    ∑ i ∈ Finset.range M, atDouble c f 0 i = ∑ p ∈ Finset.range N, f p := by
  rw [← Finset.sum_subset (s₁ := (Finset.range N).image fun p => 2 * p + c)]
  · rw [Finset.sum_image fun a _ b _ h => by omega]
    exact Finset.sum_congr rfl fun p _ => atDouble_double c f 0 p
  · intro i hi
    simp only [Finset.mem_image, Finset.mem_range] at hi ⊢
    obtain ⟨p, hp, rfl⟩ := hi
    omega
  · intro i _ hi
    by_cases h : ∃ p, 2 * p + c = i
    · obtain ⟨p, rfl⟩ := h
      rw [atDouble_double]
      exact hN p (not_lt.1 fun hp => hi (Finset.mem_image_of_mem _ (Finset.mem_range.2 hp)))
    · exact atDouble_of_not f 0 fun p hp => h ⟨p, hp⟩

/-- When the coordinate `q` has not yet left its position, no lower one has begun to move. -/
theorem stay_eq_one_of_lt {p q : ℕ} {s : ℝ} (h : p < q) (hq : stay q s ≠ 0) : stay p s = 1 := by
  induction q, h using Nat.le_induction with
  | base => exact stay_eq_one_of_ne_zero hq
  | succ q _ ih => exact ih (by rw [stay_eq_one_of_ne_zero hq]; exact one_ne_zero)

section Move

variable [One G]

open Classical in
/-- The point at the time `s` while every coordinate `p` moves to the position `2 p + c`, the
higher ones first. -/
noncomputable def moveDouble (c : ℕ) (x : Point G) (s : ℝ) : Point G :=
  ofBound
    (fun i => x.weight i * stay i s + atDouble c (fun p => x.weight p * (1 - stay p s)) 0 i)
    (fun i => if x.weight i * stay i s ≠ 0 then x.coord i
      else atDouble c (fun p => if x.weight p * (1 - stay p s) ≠ 0 then x.coord p else 1) 1 i)
    (2 * (exists_bound x).choose + c)
    (fun i => by
      refine add_nonneg (mul_nonneg (x.weight_nonneg i) (stay_nonneg i s)) ?_
      unfold atDouble
      split
      · exact mul_nonneg (x.weight_nonneg _) (sub_nonneg.2 (stay_le_one _ s))
      · exact le_rfl)
    (fun i hi => by
      have hN := (exists_bound x).choose_spec
      rw [hN i (by omega), zero_mul, zero_add]
      unfold atDouble
      split
      · simp only []
        rw [hN _ (by omega), zero_mul]
      · rfl)
    (by
      have hN := (exists_bound x).choose_spec
      rw [Finset.sum_add_distrib, sum_range_atDouble c _
          (fun p hp => by rw [hN p hp, zero_mul]) le_rfl,
        ← Finset.sum_subset (s₁ := Finset.range (exists_bound x).choose)
          (Finset.range_mono (by omega))
          (fun i _ hi => by rw [hN i (by simpa using hi), zero_mul]),
        ← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_range_weight x hN)
      ring)
    (fun i hi => by
      have h0 : 0 ≤ atDouble c (fun p => x.weight p * (1 - stay p s)) 0 i := by
        unfold atDouble
        split
        · exact mul_nonneg (x.weight_nonneg _) (sub_nonneg.2 (stay_le_one _ s))
        · exact le_rfl
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg
        (mul_nonneg (x.weight_nonneg i) (stay_nonneg i s)) h0).1 hi
      rw [if_neg (not_not.2 h1)]
      unfold atDouble at h2 ⊢
      split
      · rename_i h
        rw [if_pos h] at h2
        exact if_neg (not_not.2 h2)
      · rfl)

theorem moveDouble_weight (c : ℕ) (x : Point G) (s : ℝ) (i : ℕ) :
    (moveDouble c x s).weight i =
      x.weight i * stay i s + atDouble c (fun p => x.weight p * (1 - stay p s)) 0 i :=
  rfl

open Classical in
theorem moveDouble_coord (c : ℕ) (x : Point G) (s : ℝ) (i : ℕ) :
    (moveDouble c x s).coord i = if x.weight i * stay i s ≠ 0 then x.coord i
      else atDouble c (fun p => if x.weight p * (1 - stay p s) ≠ 0 then x.coord p else 1) 1 i :=
  rfl

theorem moveDouble_zero (c : ℕ) (x : Point G) : moveDouble c x 0 = x := by
  ext i
  · simp [moveDouble_weight, atDouble]
  · by_cases h : x.weight i = 0
    · simp [moveDouble_coord, atDouble, h, x.coord_eq_one i h]
    · simp [moveDouble_coord, h]

/-- After the move the positions that are not of the form `2 p + c` are empty. -/
theorem moveDouble_one_weight_eq_zero {c i : ℕ} (x : Point G) (h : ∀ p, 2 * p + c ≠ i) :
    (moveDouble c x 1).weight i = 0 := by
  simp [moveDouble_weight, atDouble_of_not _ _ h]

variable [TopologicalSpace G]

theorem continuous_moveDouble {c : ℕ} (hc : 0 < c) :
    Continuous fun q : Point G × ℝ => moveDouble c q.1 q.2 := by
  have hw : ∀ p, Continuous fun q : Point G × ℝ => q.1.weight p := fun p =>
    (continuous_weight p).comp continuous_fst
  have hs : ∀ p, Continuous fun q : Point G × ℝ => stay p q.2 := fun p =>
    (continuous_stay p).comp continuous_snd
  have hg : ∀ p, ContinuousOn (fun q : Point G × ℝ => q.1.coord p)
      {q | q.1.weight p ≠ 0} := fun p =>
    (continuousOn_coord p).comp continuous_fst.continuousOn fun q hq => hq
  refine continuous_iff.2 fun i => ?_
  have hA : IsOpen {q : Point G × ℝ | q.1.weight i * stay i q.2 ≠ 0} :=
    isOpen_ne_fun ((hw i).mul (hs i)) continuous_const
  have hcA : ContinuousOn (fun q : Point G × ℝ => (moveDouble c q.1 q.2).coord i)
      {q | q.1.weight i * stay i q.2 ≠ 0} :=
    ((hg i).mono fun q hq => left_ne_zero_of_mul hq).congr fun q hq => by
      simp only [moveDouble_coord]
      exact if_pos hq
  by_cases h : ∃ p, 2 * p + c = i
  · obtain ⟨p, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · simp only [moveDouble_weight, atDouble_double]
      exact ((hw _).mul (hs _)).add ((hw p).mul (continuous_const.sub (hs p)))
    · have hB : IsOpen {q : Point G × ℝ | q.1.weight p * (1 - stay p q.2) ≠ 0} :=
        isOpen_ne_fun ((hw p).mul (continuous_const.sub (hs p))) continuous_const
      have hcB : ContinuousOn (fun q : Point G × ℝ => (moveDouble c q.1 q.2).coord (2 * p + c))
          {q | q.1.weight p * (1 - stay p q.2) ≠ 0} :=
        ((hg p).mono fun q hq => left_ne_zero_of_mul hq).congr fun q hq => by
          have hq' : q.1.weight p * (1 - stay p q.2) ≠ 0 := hq
          have h1 : q.1.weight (2 * p + c) * stay (2 * p + c) q.2 = 0 := by
            by_contra hne
            have := stay_eq_one_of_lt (by omega : p < 2 * p + c) (right_ne_zero_of_mul hne)
            exact hq' (by rw [this, sub_self, mul_zero])
          simp only [moveDouble_coord, atDouble_double]
          rw [if_neg (not_not.2 h1), if_pos hq']
      refine (hcA.union_of_isOpen hcB hA hB).mono fun q hq => ?_
      have hq' : (moveDouble c q.1 q.2).weight (2 * p + c) ≠ 0 := hq
      by_contra hne
      refine hq' ?_
      rw [moveDouble_weight, atDouble_double, not_not.1 fun h => hne (Or.inl h),
        not_not.1 fun h => hne (Or.inr h), add_zero]
  · have h' : ∀ p, 2 * p + c ≠ i := fun p hp => h ⟨p, hp⟩
    refine ⟨?_, hcA.mono fun q hq => ?_⟩
    · simp only [moveDouble_weight, atDouble_of_not _ _ h', add_zero]
      exact (hw i).mul (hs i)
    · have hq' : (moveDouble c q.1 q.2).weight i ≠ 0 := hq
      rwa [moveDouble_weight, atDouble_of_not _ _ h', add_zero] at hq'

end Move

theorem smul_moveDouble [Group G] (g : G) (c : ℕ) (x : Point G) (s : ℝ) :
    moveDouble c (g • x) s = g • moveDouble c x s := by
  ext i
  · rfl
  · by_cases hw : (moveDouble c x s).weight i = 0
    · have hw' : (moveDouble c (g • x) s).weight i = 0 := hw
      rw [Point.coord_eq_one _ _ hw', smul_coord, if_pos hw]
    · rw [smul_coord_of_ne hw]
      simp only [moveDouble_coord, smul_weight]
      by_cases h1 : x.weight i * stay i s ≠ 0
      · simp [h1, smul_coord_of_ne (left_ne_zero_of_mul h1)]
      · simp only [h1, if_false, atDouble]
        split
        · rename_i hi
          have h2 : x.weight ((i - c) / 2) * (1 - stay ((i - c) / 2) s) ≠ 0 := by
            intro h2
            refine hw ?_
            rw [moveDouble_weight, not_not.1 h1, zero_add, atDouble, if_pos hi]
            exact h2
          simp [h2, smul_coord_of_ne (left_ne_zero_of_mul h2)]
        · rename_i hi
          refine absurd ?_ hw
          rw [moveDouble_weight, not_not.1 h1, zero_add, atDouble, if_neg hi]

section Join

variable [One G]

open Classical in
/-- The point at the time `t` of the segment from the copy of `x` in the odd positions to the
copy of `y` in the even positive positions. -/
noncomputable def joinAt (x y : Point G) (t : I) : Point G :=
  Point.mk
    (fun i => (1 - (t : ℝ)) * (moveDouble 1 x 1).weight i + t * (moveDouble 2 y 1).weight i)
    (fun i => if (1 - (t : ℝ)) * (moveDouble 1 x 1).weight i ≠ 0 then (moveDouble 1 x 1).coord i
      else if (t : ℝ) * (moveDouble 2 y 1).weight i ≠ 0 then (moveDouble 2 y 1).coord i else 1)
    (fun i => add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (Point.weight_nonneg _ i))
      (mul_nonneg t.2.1 (Point.weight_nonneg _ i)))
    (((moveDouble 1 x 1).finite_support.union (moveDouble 2 y 1).finite_support).subset
      fun i hi => by
        by_contra h
        simp only [mem_union, mem_support, not_or, not_not] at h
        exact hi (by simp [h.1, h.2]))
    (by
      rw [finsum_add_distrib, ← mul_finsum, ← mul_finsum, Point.sum_weight,
        Point.sum_weight]
      · ring
      · exact (Point.finite_support _).subset (support_mul_subset_right _ _)
      · exact (Point.finite_support _).subset (support_mul_subset_right _ _))
    (fun i hi => by
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg
        (mul_nonneg (sub_nonneg.2 t.2.2) (Point.weight_nonneg _ i))
        (mul_nonneg t.2.1 (Point.weight_nonneg _ i))).1 hi
      rw [if_neg (not_not.2 h1), if_neg (not_not.2 h2)])

theorem joinAt_weight (x y : Point G) (t : I) (i : ℕ) :
    (joinAt x y t).weight i =
      (1 - (t : ℝ)) * (moveDouble 1 x 1).weight i + t * (moveDouble 2 y 1).weight i :=
  rfl

open Classical in
theorem joinAt_coord (x y : Point G) (t : I) (i : ℕ) :
    (joinAt x y t).coord i =
      if (1 - (t : ℝ)) * (moveDouble 1 x 1).weight i ≠ 0 then (moveDouble 1 x 1).coord i
      else if (t : ℝ) * (moveDouble 2 y 1).weight i ≠ 0 then (moveDouble 2 y 1).coord i else 1 :=
  rfl

theorem joinAt_zero (x y : Point G) : joinAt x y 0 = moveDouble 1 x 1 := by
  ext i
  · simp [joinAt_weight]
  · by_cases h : (moveDouble 1 x 1).weight i = 0
    · simp [joinAt_coord, h, Point.coord_eq_one _ _ h]
    · simp [joinAt_coord, h]

theorem joinAt_one (x y : Point G) : joinAt x y 1 = moveDouble 2 y 1 := by
  ext i
  · simp [joinAt_weight]
  · by_cases h : (moveDouble 2 y 1).weight i = 0
    · simp [joinAt_coord, h, Point.coord_eq_one _ _ h]
    · simp [joinAt_coord, h]

theorem moveDouble_one_disjoint (x y : Point G) (i : ℕ) :
    (moveDouble 1 x 1).weight i = 0 ∨ (moveDouble 2 y 1).weight i = 0 := by
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact Or.inl (moveDouble_one_weight_eq_zero x fun p => by omega)
  · exact Or.inr (moveDouble_one_weight_eq_zero y fun p => by omega)

variable [TopologicalSpace G]

theorem continuous_joinAt :
    Continuous fun q : (Point G × Point G) × I => joinAt q.1.1 q.1.2 q.2 := by
  have ho : Continuous fun q : (Point G × Point G) × I => moveDouble 1 q.1.1 1 :=
    (continuous_moveDouble one_pos).comp
      (continuous_fst.fst.prodMk (continuous_const (y := (1 : ℝ))))
  have he : Continuous fun q : (Point G × Point G) × I => moveDouble 2 q.1.2 1 :=
    (continuous_moveDouble two_pos).comp
      (continuous_fst.snd.prodMk (continuous_const (y := (1 : ℝ))))
  have ht : Continuous fun q : (Point G × Point G) × I => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  refine continuous_iff.2 fun i => ⟨?_, ?_⟩
  · exact ((continuous_const.sub ht).mul ((continuous_weight i).comp ho)).add
      (ht.mul ((continuous_weight i).comp he))
  · have hA : IsOpen {q : (Point G × Point G) × I |
        (1 - (q.2 : ℝ)) * (moveDouble 1 q.1.1 1).weight i ≠ 0} :=
      isOpen_ne_fun ((continuous_const.sub ht).mul ((continuous_weight i).comp ho))
        continuous_const
    have hB : IsOpen {q : (Point G × Point G) × I |
        (q.2 : ℝ) * (moveDouble 2 q.1.2 1).weight i ≠ 0} :=
      isOpen_ne_fun (ht.mul ((continuous_weight i).comp he)) continuous_const
    have hcA : ContinuousOn (fun q : (Point G × Point G) × I => (joinAt q.1.1 q.1.2 q.2).coord i)
        {q | (1 - (q.2 : ℝ)) * (moveDouble 1 q.1.1 1).weight i ≠ 0} :=
      (((continuousOn_coord i).comp ho.continuousOn fun q hq => right_ne_zero_of_mul hq)).congr
        fun q hq => by
          simp only [joinAt_coord, Function.comp_apply]
          exact if_pos hq
    have hcB : ContinuousOn (fun q : (Point G × Point G) × I => (joinAt q.1.1 q.1.2 q.2).coord i)
        {q | (q.2 : ℝ) * (moveDouble 2 q.1.2 1).weight i ≠ 0} :=
      (((continuousOn_coord i).comp he.continuousOn fun q hq => right_ne_zero_of_mul hq)).congr
        fun q hq => by
          have hq' : (q.2 : ℝ) * (moveDouble 2 q.1.2 1).weight i ≠ 0 := hq
          have h1 := (moveDouble_one_disjoint q.1.1 q.1.2 i).resolve_right
            (right_ne_zero_of_mul hq')
          simp only [joinAt_coord, Function.comp_apply]
          rw [if_neg (not_not.2 (by rw [h1, mul_zero])), if_pos hq']
    refine (hcA.union_of_isOpen hcB hA hB).mono fun q hq => ?_
    have hq' : (joinAt q.1.1 q.1.2 q.2).weight i ≠ 0 := hq
    by_contra hne
    refine hq' ?_
    rw [joinAt_weight, not_not.1 fun h => hne (Or.inl h), not_not.1 fun h => hne (Or.inr h),
      add_zero]

end Join

theorem smul_joinAt [Group G] (g : G) (x y : Point G) (t : I) :
    joinAt (g • x) (g • y) t = g • joinAt x y t := by
  ext i
  · simp only [joinAt_weight, smul_moveDouble, smul_weight]
  · by_cases hw : (joinAt x y t).weight i = 0
    · have hw' : (joinAt (g • x) (g • y) t).weight i = 0 := by
        rwa [joinAt_weight, smul_moveDouble, smul_moveDouble, smul_weight, smul_weight]
      rw [Point.coord_eq_one _ _ hw', smul_coord, if_pos hw]
    · rw [smul_coord_of_ne hw]
      simp only [joinAt_coord, smul_moveDouble, smul_weight]
      by_cases h1 : (1 - (t : ℝ)) * (moveDouble 1 x 1).weight i ≠ 0
      · simp [h1, smul_coord_of_ne (right_ne_zero_of_mul h1)]
      · have h2 : (t : ℝ) * (moveDouble 2 y 1).weight i ≠ 0 := by
          intro h2
          exact hw (by rw [joinAt_weight, not_not.1 h1, h2, add_zero])
        simp [h1, h2, smul_coord_of_ne (right_ne_zero_of_mul h2)]

/-- Two continuous maps into the infinite join of `G` that are equivariant along a homomorphism
into `G` are homotopic through maps that are equivariant along it. -/
theorem exists_equivariant_homotopy [Group G] [TopologicalSpace G] {Γ P : Type*} [Group Γ]
    [TopologicalSpace P] [MulAction Γ P] (φ : Γ →* G) {f₀ f₁ : P → Point G}
    (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (h₀ : ∀ γ p, f₀ (γ • p) = φ γ • f₀ p)
    (h₁ : ∀ γ p, f₁ (γ • p) = φ γ • f₁ p) :
    ∃ h : P × I → Point G, Continuous h ∧ (∀ r γ p, h (γ • p, r) = φ γ • h (p, r)) ∧
      (∀ p, h (p, 0) = f₀ p) ∧ ∀ p, h (p, 1) = f₁ p := by
  have hM : ∀ (c : ℕ), 0 < c → ∀ f : C(P, Point G),
      ∃ (g : C(P, Point G)) (F : f.Homotopy g),
        (∀ p, g p = moveDouble c (f p) 1) ∧ ∀ r p, F (r, p) = moveDouble c (f p) (r : ℝ) :=
    fun c hc f => ⟨⟨fun p => moveDouble c (f p) 1,
        (continuous_moveDouble hc).comp (f.continuous.prodMk continuous_const)⟩,
      { toFun := fun a => moveDouble c (f a.2) (a.1 : ℝ)
        continuous_toFun := (continuous_moveDouble hc).comp
          ((f.continuous.comp continuous_snd).prodMk
            (continuous_subtype_val.comp continuous_fst))
        map_zero_left := fun p => moveDouble_zero c (f p)
        map_one_left := fun _ => rfl }, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨o, F₁, ho, hF₁⟩ := hM 1 one_pos ⟨f₀, hf₀⟩
  obtain ⟨e, F₃, he, hF₃⟩ := hM 2 two_pos ⟨f₁, hf₁⟩
  let F₂ : o.Homotopy e :=
    { toFun := fun a => joinAt (f₀ a.2) (f₁ a.2) a.1
      continuous_toFun := continuous_joinAt.comp
        (((hf₀.comp continuous_snd).prodMk (hf₁.comp continuous_snd)).prodMk continuous_fst)
      map_zero_left := fun p => (joinAt_zero _ _).trans (ho p).symm
      map_one_left := fun p => (joinAt_one _ _).trans (he p).symm }
  have hF₂ : ∀ r p, F₂ (r, p) = joinAt (f₀ p) (f₁ p) r := fun _ _ => rfl
  let F := (F₁.trans F₂).trans F₃.symm
  refine ⟨fun a => F (a.2, a.1), F.continuous.comp (continuous_snd.prodMk continuous_fst),
    fun r γ p => ?_, fun p => F.apply_zero p, fun p => F.apply_one p⟩
  simp only [F, ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.symm_apply]
  split_ifs
  · rw [hF₁, hF₁]
    exact (congrArg (moveDouble 1 · _) (h₀ γ p)).trans (smul_moveDouble _ _ _ _)
  · rw [hF₂, hF₂, h₀, h₁, smul_joinAt]
  · rw [hF₃, hF₃]
    exact (congrArg (moveDouble 2 · _) (h₁ γ p)).trans (smul_moveDouble _ _ _ _)

section Shares

variable {K : Type*} [Group K] [Group G] [TopologicalSpace K] [TopologicalSpace G]

/-- A homomorphism `ι : K → G` with finitely many invariant shares `wₐ` of `G` and equivariant
maps `rₐ` to `K` where they do not vanish gives an equivariant map `E G → E K`. -/
theorem exists_map_of_shares (ι : K →* G) {M : ℕ} (w : Fin M → G → ℝ) (r : Fin M → G → K)
    (hwc : ∀ a, Continuous (w a)) (hw0 : ∀ a g, 0 ≤ w a g) (hw1 : ∀ g, ∑ a, w a g = 1)
    (hwι : ∀ a k g, w a (ι k * g) = w a g)
    (hrc : ∀ a, ContinuousOn (r a) {g | w a g ≠ 0})
    (hrι : ∀ a k g, w a g ≠ 0 → r a (ι k * g) = k * r a g) :
    ∃ R : C(Point G, Point K), ∀ k x, R (ι k • x) = k • R x := by
  classical
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · simpa using hw1 1
    · exact h
  let pos : ℕ → Fin M := fun j => ⟨j % M, Nat.mod_lt _ hM⟩
  let W : Point G → ℕ → ℝ := fun x j => x.weight (j / M) * w (pos j) (x.coord (j / M))
  let C : Point G → ℕ → K := fun x j => if W x j = 0 then 1 else r (pos j) (x.coord (j / M))
  have hle : ∀ a g, w a g ≤ 1 := fun a g =>
    (Finset.single_le_sum (fun b _ => hw0 b g) (Finset.mem_univ a)).trans_eq (hw1 g)
  have hbound : ∀ x, ∀ N, (∀ i, N ≤ i → x.weight i = 0) → ∀ j, N * M ≤ j → W x j = 0 :=
    fun x N hN j hj => by simp [W, hN _ ((Nat.le_div_iff_mul_le hM).2 hj)]
  have hsum : ∀ x N, (∀ i, N ≤ i → x.weight i = 0) →
      ∑ j ∈ Finset.range (N * M), W x j = 1 := fun x N hN => by
    rw [Finset.sum_range, ← (finProdFinEquiv (m := N) (n := M)).sum_comp,
      Fintype.sum_prod_type]
    have e : ∀ (i : Fin N) (a : Fin M),
        W x (finProdFinEquiv (i, a) : Fin (N * M)) = x.weight i * w a (x.coord i) := fun i a => by
      have hd : ((a : ℕ) + M * i) / M = i := by
        rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt a.2, Nat.zero_add]
      have hr : pos ((a : ℕ) + M * i) = a := Fin.ext (by simp [pos, Nat.mod_eq_of_lt a.2])
      simp only [W, finProdFinEquiv_apply_val, hd, hr]
    simp only [e, ← Finset.mul_sum, hw1, mul_one]
    rw [← Finset.sum_range]
    exact sum_range_weight x hN
  let R : Point G → Point K := fun x =>
    ofBound (W x) (C x) ((exists_bound x).choose * M)
      (fun j => mul_nonneg (x.weight_nonneg _) (hw0 _ _))
      (hbound x _ (exists_bound x).choose_spec) (hsum x _ (exists_bound x).choose_spec)
      (fun j hj => if_pos hj)
  have hR : Continuous R := by
    refine continuous_iff.2 fun j => ⟨?_, ?_⟩
    · change Continuous fun x => W x j
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases h : x.weight (j / M) = 0
      · have h0 : W x j = 0 := by simp [W, h]
        rw [ContinuousAt, h0]
        refine squeeze_zero (fun y => mul_nonneg (y.weight_nonneg _) (hw0 _ _))
          (fun y => mul_le_of_le_one_right (y.weight_nonneg _) (hle _ _)) ?_
        simpa [h] using (continuous_weight (j / M)).continuousAt.tendsto (x := x)
      · exact (continuous_weight _).continuousAt.mul (((hwc _).continuousAt).comp
          ((continuousOn_coord _).continuousAt ((isOpen_weight_ne_zero _).mem_nhds h)))
    · refine ((hrc (pos j)).comp ((continuousOn_coord (j / M)).mono ?_) ?_).congr ?_
      · exact fun x hx => left_ne_zero_of_mul (show W x j ≠ 0 from hx)
      · exact fun x hx => right_ne_zero_of_mul (show W x j ≠ 0 from hx)
      · exact fun x hx => if_neg (show W x j ≠ 0 from hx)
  refine ⟨⟨R, hR⟩, fun k x => ?_⟩
  have hW : ∀ j, W (ι k • x) j = W x j := fun j => by
    by_cases h : x.weight (j / M) = 0
    · simp [W, h]
    · simp only [W, smul_weight, smul_coord_of_ne h, hwι]
  ext j
  · exact hW j
  · show C (ι k • x) j = (k • R x).coord j
    by_cases h : W x j = 0
    · rw [smul_coord, if_pos (show (R x).weight j = 0 from h)]
      exact if_pos (by rw [hW]; exact h)
    · rw [smul_coord_of_ne (show (R x).weight j ≠ 0 from h)]
      show C (ι k • x) j = k * C x j
      have hx : x.weight (j / M) ≠ 0 := left_ne_zero_of_mul h
      simp only [C, hW, if_neg h, smul_coord_of_ne hx]
      exact hrι _ _ _ (right_ne_zero_of_mul h)

end Shares

end MilnorJoin
