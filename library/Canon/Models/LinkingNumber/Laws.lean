import Canon.Models.LinkingNumber.Header

noncomputable section
open Set Topology
open scoped unitInterval
namespace Linking.Laws

variable {c : C(I × I, E) → ℤ}

/-- Curves separated horizontally at every common height do not pass each other. -/
theorem pass_sep (hc : IsCount c) (α β : C(I, E))
    (h : ∀ u v, (α u).2.2 = (β v).2.2 → (α u).1 ≠ (β v).1) : pass c α β = 0 := by
  refine hc.van _ fun p hp => h p.1 p.2 ?_ ?_
  · obtain ⟨-, -, h3⟩ := hp
    simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
      ContinuousMap.snd_apply, Prod.snd_sub] at h3
    exact sub_eq_zero.1 h3
  · obtain ⟨h1, -, -⟩ := hp
    simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
      ContinuousMap.snd_apply, Prod.fst_sub] at h1
    exact sub_eq_zero.1 h1

/-- A horizontal segment behind a vertical one passes it once. -/
theorem pass_cross (hc : IsCount c) :
    pass c ⟨fun u => ((u : ℝ) - 1 / 2, 1, 0), by fun_prop⟩
      ⟨fun v => (0, 0, 1 / 2 - (v : ℝ)), by fun_prop⟩ = 1 := by
  rw [← hc.std]
  unfold pass
  congr 1
  ext p <;> simp

/-- The passage count is invariant under a homotopy of the two curves which keeps them
disjoint, and at each end either keeps the end off the ray of the other curve or keeps the
curve closed. -/
theorem pass_homotopy (hc : IsCount c) (A B : C(I × I, E))
    (hne : ∀ t u v, A (t, u) ≠ B (t, v))
    (hA : (∀ t v, A (t, 0) - B (t, v) ∉ ray ∧ A (t, 1) - B (t, v) ∉ ray) ∨
      ∀ t, A (t, 0) = A (t, 1))
    (hB : (∀ t u, A (t, u) - B (t, 0) ∉ ray ∧ A (t, u) - B (t, 1) ∉ ray) ∨
      ∀ t, B (t, 0) = B (t, 1)) :
    pass c (A.comp ⟨fun u => (0, u), by fun_prop⟩) (B.comp ⟨fun v => (0, v), by fun_prop⟩) =
      pass c (A.comp ⟨fun u => (1, u), by fun_prop⟩) (B.comp ⟨fun v => (1, v), by fun_prop⟩) := by
  let H : C(I × I × I, E) := ⟨fun p => A (p.1, p.2.1) - B (p.1, p.2.2), by fun_prop⟩
  have key := hc.cube H (fun p => sub_ne_zero.2 (hne _ _ _))
  have e0 : ∀ e : I, face H 0 e = (A.comp ⟨fun u => (e, u), by fun_prop⟩).comp
      ContinuousMap.fst - (B.comp ⟨fun v => (e, v), by fun_prop⟩).comp ContinuousMap.snd :=
    fun e => ContinuousMap.ext fun p => rfl
  have h1 : c (face H 1 1) = c (face H 1 0) := by
    rcases hA with h | h
    · rw [hc.van _ fun p => (h p.1 p.2).2, hc.van _ fun p => (h p.1 p.2).1]
    · congr 1; ext p : 1
      show A (p.1, 1) - B (p.1, p.2) = A (p.1, 0) - B (p.1, p.2)
      rw [h]
  have h2 : c (face H 2 1) = c (face H 2 0) := by
    rcases hB with h | h
    · rw [hc.van _ fun p => (h p.1 p.2).2, hc.van _ fun p => (h p.1 p.2).1]
    · congr 1; ext p : 1
      show A (p.1, p.2) - B (p.1, 1) = A (p.1, p.2) - B (p.1, 0)
      rw [h]
  unfold pass
  rw [← e0, ← e0]
  omega

/-- `(u, a) ↦ u (1 + a) / 2`. -/
def mid (p : I × I) : I :=
  ⟨(p.1 : ℝ) * (1 + p.2) / 2, by
    obtain ⟨⟨u, hu0, hu1⟩, ⟨a, ha0, ha1⟩⟩ := p
    constructor <;> dsimp only <;> nlinarith⟩

lemma continuous_mid : Continuous mid := by
  unfold mid; fun_prop

/-- The first half `u ↦ α (u / 2)` of a curve. -/
def half₁ (α : C(I, E)) : C(I, E) := α.comp ⟨fun u => mid (u, 0), by
  have := continuous_mid; fun_prop⟩

/-- The second half `u ↦ α ((1 + u) / 2)` of a curve. -/
def half₂ (α : C(I, E)) : C(I, E) := α.comp ⟨fun a => mid (1, a), by
  have := continuous_mid; fun_prop⟩

/-- Subdivision: passages of a curve behind a closed curve, or behind a curve whose ends stay off
its rays, add up over the two halves. -/
theorem pass_split (hc : IsCount c) (α β : C(I, E))
    (hβ : β 0 = β 1 ∨ ∀ u, α u - β 0 ∉ ray ∧ α u - β 1 ∉ ray)
    (hne : ∀ u v, α u ≠ β v) : pass c α β = pass c (half₁ α) β + pass c (half₂ α) β := by
  let H : C(I × I × I, E) := ⟨fun p => α (mid (p.2.1, p.1)) - β p.2.2, by
    have := continuous_mid; fun_prop⟩
  have key := hc.cube H (fun p => sub_ne_zero.2 (hne _ _))
  have f01 : face H 0 1 = α.comp ContinuousMap.fst - β.comp ContinuousMap.snd := by
    ext p : 1
    show α (mid (p.1, 1)) - β p.2 = α p.1 - β p.2
    congr 2; apply Subtype.ext; simp [mid]; ring
  have f00 : face H 0 0 = (half₁ α).comp ContinuousMap.fst - β.comp ContinuousMap.snd :=
    ContinuousMap.ext fun p => rfl
  have f11 : face H 1 1 = (half₂ α).comp ContinuousMap.fst - β.comp ContinuousMap.snd :=
    ContinuousMap.ext fun p => rfl
  have f10 : c (face H 1 0) = 0 := by
    have : face H 1 0 = (⟨fun v => α 0 - β v, by fun_prop⟩ : C(I, E)).comp ContinuousMap.snd := by
      ext p : 1
      show α (mid (0, p.1)) - β p.2 = α 0 - β p.2
      congr 2; apply Subtype.ext; simp [mid]
    rw [this]
    exact (hc.deg _ fun v => sub_ne_zero.2 (hne _ _)).2
  have f2 : c (face H 2 1) = c (face H 2 0) := by
    rcases hβ with hβ | hβ
    · congr 1; ext p : 1
      show α (mid (p.2, p.1)) - β 1 = α (mid (p.2, p.1)) - β 0
      rw [hβ]
    · rw [hc.van _ fun p => (hβ _).2, hc.van _ fun p => (hβ _).1]
  unfold pass
  rw [f01, f00, f11, f10, f2] at key
  omega

/-- Subdivision of the second curve, when the ends of the first stay off its rays. -/
theorem pass_split₂ (hc : IsCount c) (α β : C(I, E))
    (hend : ∀ v, α 0 - β v ∉ ray ∧ α 1 - β v ∉ ray)
    (hne : ∀ u v, α u ≠ β v) : pass c α β = pass c α (half₁ β) + pass c α (half₂ β) := by
  let H : C(I × I × I, E) := ⟨fun p => α p.2.1 - β (mid (p.2.2, p.1)), by
    have := continuous_mid; fun_prop⟩
  have key := hc.cube H (fun p => sub_ne_zero.2 (hne _ _))
  have f01 : face H 0 1 = α.comp ContinuousMap.fst - β.comp ContinuousMap.snd := by
    ext p : 1
    show α p.1 - β (mid (p.2, 1)) = α p.1 - β p.2
    congr 2; apply Subtype.ext; simp [mid]; ring
  have f00 : face H 0 0 = α.comp ContinuousMap.fst - (half₁ β).comp ContinuousMap.snd :=
    ContinuousMap.ext fun p => rfl
  have f1 : c (face H 1 1) = 0 ∧ c (face H 1 0) = 0 :=
    ⟨hc.van _ fun p => (hend _).2, hc.van _ fun p => (hend _).1⟩
  have f20 : c (face H 2 0) = 0 := by
    have : face H 2 0 = (⟨fun u => α u - β 0, by fun_prop⟩ : C(I, E)).comp ContinuousMap.snd := by
      ext p : 1
      show α p.2 - β (mid (0, p.1)) = α p.2 - β 0
      congr 2; apply Subtype.ext; simp [mid]
    rw [this]
    exact (hc.deg _ fun u => sub_ne_zero.2 (hne _ _)).2
  have f21 : face H 2 1 = (α.comp ContinuousMap.fst - (half₂ β).comp ContinuousMap.snd).comp
      ContinuousMap.prodSwap := ContinuousMap.ext fun p => rfl
  have hs := hc.swap (α.comp ContinuousMap.fst - (half₂ β).comp ContinuousMap.snd)
    (fun p => sub_ne_zero.2 (hne _ _))
  unfold pass
  rw [f01, f00, f1.1, f1.2, f20, f21, hs] at key
  omega

/-- A triangle in the plane `y = 1`: the segment `z = 0` from `x = -½` to `x = ½` and back
through `(0, 1, -1)`. -/
def triA : C(I, E) := ⟨fun w => (1 / 2 - 2 * |(w : ℝ) - 1 / 2|, 1,
  -2 * max 0 (1 / 2 - 2 * |(w : ℝ) - 3 / 4|)), by fun_prop⟩

/-- A triangle in the plane `x = 0`: the segment `y = 0` from `z = ½` to `z = -½` and back
through `(0, 3, 0)`; it links `triA` once. -/
def triB : C(I, E) := ⟨fun w => (0, 3 * max 0 (1 - |4 * (w : ℝ) - 3|),
  |2 * (w : ℝ) - 1| - 1 / 2), by fun_prop⟩

lemma triA_apply (w : I) : triA w = (1 / 2 - 2 * |(w : ℝ) - 1 / 2|, 1,
    -2 * max 0 (1 / 2 - 2 * |(w : ℝ) - 3 / 4|)) := rfl

lemma triB_apply (w : I) : triB w = (0, 3 * max 0 (1 - |4 * (w : ℝ) - 3|),
    |2 * (w : ℝ) - 1| - 1 / 2) := rfl

/-- The only passage of `triA` behind `triB` is at `u = v = ¼`, at distance `1`. -/
lemma tri_hit {u v : I} (h : triA u - triB v ∈ ray) :
    (u : ℝ) = 1 / 4 ∧ (v : ℝ) = 1 / 4 ∧ (triA u - triB v).2.1 = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [triA_apply, triB_apply] at h1 h2 h3 ⊢
  obtain ⟨u, hu0, hu1⟩ := u
  obtain ⟨v, hv0, hv1⟩ := v
  change (1 / 2 - 2 * |u - 1 / 2|) - 0 = 0 at h1
  change 0 ≤ 1 - 3 * max 0 (1 - |4 * v - 3|) at h2
  change -2 * max 0 (1 / 2 - 2 * |u - 3 / 4|) - (|2 * v - 1| - 1 / 2) = 0 at h3
  change u = 1 / 4 ∧ v = 1 / 4 ∧ 1 - 3 * max 0 (1 - |4 * v - 3|) = 1
  have hB := abs_nonneg (2 * v - 1)
  obtain rfl : u = 1 / 4 := by
    rcases abs_cases (u - 1 / 2) with ⟨e1, -⟩ | ⟨e1, -⟩
    · exfalso
      obtain rfl : u = 3 / 4 := by rw [e1] at h1; linarith
      norm_num [max_def] at h3
      linarith
    · rw [e1] at h1; linarith
  have e2 : max 0 (1 / 2 - 2 * |(1 / 4 : ℝ) - 3 / 4|) = 0 := by
    norm_num [abs_of_nonpos, max_def]
  rw [e2] at h3
  obtain rfl : v = 1 / 4 := by
    rcases abs_cases (2 * v - 1) with ⟨e, -⟩ | ⟨e, -⟩
    · exfalso
      obtain rfl : v = 3 / 4 := by rw [e] at h3; linarith
      norm_num [max_def] at h2
    · rw [e] at h3; linarith
  norm_num [abs_of_nonpos, max_def]

lemma tri_ne (u v : I) : triA u ≠ triB v := by
  intro h
  have h0 : triA u - triB v ∈ ray := by rw [h, sub_self]; exact ⟨rfl, le_rfl, rfl⟩
  have := (tri_hit h0).2.2
  rw [h, sub_self] at this
  exact zero_ne_one this

lemma mid_one (a : I) : (1 / 2 : ℝ) ≤ mid (1, a) := by
  obtain ⟨a, ha0, ha1⟩ := a
  show (1 / 2 : ℝ) ≤ 1 * (1 + a) / 2
  linarith

lemma mid_zero (u : I) : ((mid (u, 0) : I) : ℝ) = u / 2 := by
  simp [mid]

/-- Two linked triangles pass each other once. -/
theorem pass_tri (hc : IsCount c) : pass c triA triB = 1 := by
  have hB : triB 0 = triB 1 := by
    rw [triB_apply, triB_apply]; norm_num
  rw [pass_split hc _ _ (.inl hB) tri_ne]
  have h2 : pass c (half₂ triA) triB = 0 := hc.van _ fun p hp => by
    have h := (tri_hit (u := mid (1, p.1)) (v := p.2) hp).1
    linarith [mid_one p.1]
  have hend : ∀ v, half₁ triA 0 - triB v ∉ ray ∧ half₁ triA 1 - triB v ∉ ray := fun v =>
    ⟨fun hp => by
      have h := (tri_hit (u := mid (0, 0)) (v := v) hp).1
      rw [mid_zero] at h; norm_num at h,
    fun hp => by
      have h := (tri_hit (u := mid (1, 0)) (v := v) hp).1
      rw [mid_zero] at h; norm_num at h⟩
  rw [h2, add_zero, pass_split₂ hc _ _ hend (fun u v => tri_ne _ _)]
  have h3 : pass c (half₁ triA) (half₂ triB) = 0 := hc.van _ fun p hp => by
    have h := (tri_hit (u := mid (p.1, 0)) (v := mid (1, p.2)) hp).2.1
    linarith [mid_one p.2]
  rw [h3, add_zero, ← hc.std]
  unfold pass
  congr 1
  ext p : 1
  show triA (mid (p.1, 0)) - triB (mid (p.2, 0)) = ((p.1 : ℝ) - 1 / 2, 1, (p.2 : ℝ) - 1 / 2)
  rw [triA_apply, triB_apply, mid_zero, mid_zero]
  obtain ⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩ := p
  dsimp only
  rw [abs_of_nonpos (show u / 2 - 1 / 2 ≤ 0 by linarith),
    abs_of_nonpos (show u / 2 - 3 / 4 ≤ 0 by linarith),
    abs_of_nonpos (show 4 * (v / 2) - 3 ≤ 0 by linarith),
    abs_of_nonpos (show 2 * (v / 2) - 1 ≤ 0 by linarith),
    max_eq_left (show 1 / 2 - 2 * -(u / 2 - 3 / 4) ≤ 0 by linarith),
    max_eq_left (show 1 - -(4 * (v / 2) - 3) ≤ 0 by linarith)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- The vertical segment of `std`. -/
def segV : C(I, E) := ⟨fun v => (0, 0, 1 / 2 - (v : ℝ)), by fun_prop⟩

/-- Reversing the horizontal segment reverses the passage. -/
theorem pass_flip (hc : IsCount c) :
    pass c ⟨fun u => (1 / 2 - (u : ℝ), 1, 0), by fun_prop⟩ segV = -1 := by
  let K : C(I, E) := ⟨fun u => (1 - |2 * (u : ℝ) - 1| - 1 / 2, 1, 0), by fun_prop⟩
  have hne : ∀ u v, K u ≠ segV v := fun u v h => by
    have := congrArg (fun p : E => p.2.1) h
    norm_num [K, segV] at this
  have hoff : ∀ u, K u - segV 0 ∉ ray ∧ K u - segV 1 ∉ ray := fun u =>
    ⟨fun h => by have := h.2.2; norm_num [K, segV] at this,
     fun h => by have := h.2.2; norm_num [K, segV] at this⟩
  have hs := pass_split hc K segV (.inr hoff) hne
  have e1 : half₁ K = ⟨fun u => ((u : ℝ) - 1 / 2, 1, 0), by fun_prop⟩ := by
    ext u : 1
    obtain ⟨u, hu0, hu1⟩ := u
    show (1 - |2 * (u * (1 + 0) / 2) - 1| - 1 / 2, (1 : ℝ), (0 : ℝ)) = (u - 1 / 2, 1, 0)
    rw [abs_of_nonpos (by linarith)]
    ext <;> simp only <;> ring
  have e2 : half₂ K = ⟨fun u => (1 / 2 - (u : ℝ), 1, 0), by fun_prop⟩ := by
    ext u : 1
    obtain ⟨u, hu0, hu1⟩ := u
    show (1 - |2 * (1 * (1 + u) / 2) - 1| - 1 / 2, (1 : ℝ), (0 : ℝ)) = (1 / 2 - u, 1, 0)
    rw [abs_of_nonneg (by linarith)]
    ext <;> simp only <;> ring
  have h1 : pass c (half₁ K) segV = 1 := by
    rw [e1, ← hc.std]; unfold pass; congr 1; ext p <;> simp [segV]
  let A : C(I × I, E) := ⟨fun p => ((p.1 : ℝ) * (1 - |2 * (p.2 : ℝ) - 1|) - 1 / 2, 1, 0),
    by fun_prop⟩
  let B : C(I × I, E) := segV.comp ContinuousMap.snd
  have hh := pass_homotopy hc A B
    (fun t u v h => by have := congrArg (fun p : E => p.2.1) h; simp [A, B, segV] at this)
    (.inr fun t => by norm_num [A])
    (.inl fun t u => ⟨fun h => by have := h.2.2; simp [A, B, segV] at this,
      fun h => by have := h.2.2; norm_num [A, B, segV] at this⟩)
  have h0 : pass c (A.comp ⟨fun u => (0, u), by fun_prop⟩)
      (B.comp ⟨fun v => (0, v), by fun_prop⟩) = 0 := by
    have : (A.comp ⟨fun u => (0, u), by fun_prop⟩).comp ContinuousMap.fst -
        (B.comp ⟨fun v => (0, v), by fun_prop⟩).comp ContinuousMap.snd =
        (⟨fun v => ((-1 / 2 : ℝ), (1 : ℝ), (0 : ℝ)) - segV v, by fun_prop⟩ : C(I, E)).comp
          ContinuousMap.snd := by
      ext p <;> norm_num [A, B, segV]
    unfold pass; rw [this]
    exact (hc.deg _ fun v h => by
      have := congrArg (fun p : E => p.2.1) h; simp [segV] at this).2
  have hK : A.comp ⟨fun u => (1, u), by fun_prop⟩ = K := by
    ext u <;> simp [A, K]
  have hB1 : B.comp ⟨fun v => (1, v), by fun_prop⟩ = segV := by
    ext v <;> simp [B, segV]
  rw [h0, hK, hB1, hs, h1, e2] at hh
  omega

/-- The only passage of `triB` behind `triA` is at `u = ¾`, `v = ¼`. -/
lemma tri_hit' {u v : I} (h : triB u - triA v ∈ ray) : (u : ℝ) = 3 / 4 ∧ (v : ℝ) = 1 / 4 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [triA_apply, triB_apply] at h1 h2 h3
  obtain ⟨u, hu0, hu1⟩ := u
  obtain ⟨v, hv0, hv1⟩ := v
  change 0 - (1 / 2 - 2 * |v - 1 / 2|) = 0 at h1
  change 0 ≤ 3 * max 0 (1 - |4 * u - 3|) - 1 at h2
  change |2 * u - 1| - 1 / 2 - -2 * max 0 (1 / 2 - 2 * |v - 3 / 4|) = 0 at h3
  change u = 3 / 4 ∧ v = 1 / 4
  have hB := abs_nonneg (2 * u - 1)
  obtain rfl : v = 1 / 4 := by
    rcases abs_cases (v - 1 / 2) with ⟨e1, -⟩ | ⟨e1, -⟩
    · exfalso
      obtain rfl : v = 3 / 4 := by rw [e1] at h1; linarith
      norm_num [max_def] at h3
      linarith
    · rw [e1] at h1; linarith
  have e2 : max 0 (1 / 2 - 2 * |(1 / 4 : ℝ) - 3 / 4|) = 0 := by
    norm_num [abs_of_nonpos, max_def]
  rw [e2] at h3
  refine ⟨?_, rfl⟩
  rcases abs_cases (2 * u - 1) with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e] at h3; linarith
  · exfalso
    obtain rfl : u = 1 / 4 := by rw [e] at h3; linarith
    norm_num [max_def] at h2

/-- `triB` passes `triA` once. -/
theorem pass_tri' (hc : IsCount c) : pass c triB triA = 1 := by
  have hA : triA 0 = triA 1 := by
    rw [triA_apply, triA_apply]; norm_num
  have hne : ∀ u v, triB u ≠ triA v := fun u v h => tri_ne v u h.symm
  rw [pass_split hc _ _ (.inl hA) hne]
  have h1 : pass c (half₁ triB) triA = 0 := hc.van _ fun p hp => by
    have h := (tri_hit' (u := mid (p.1, 0)) (v := p.2) hp).1
    rw [mid_zero] at h
    linarith [p.1.2.2]
  have hend : ∀ v, half₂ triB 0 - triA v ∉ ray ∧ half₂ triB 1 - triA v ∉ ray := fun v =>
    ⟨fun hp => by
      have h := (tri_hit' (u := mid (1, 0)) (v := v) hp).1
      simp [mid] at h; norm_num at h,
    fun hp => by
      have h := (tri_hit' (u := mid (1, 1)) (v := v) hp).1
      simp [mid] at h; norm_num at h⟩
  rw [h1, zero_add, pass_split₂ hc _ _ hend (fun u v => hne _ _)]
  have h2 : pass c (half₂ triB) (half₂ triA) = 0 := hc.van _ fun p hp => by
    have h := (tri_hit' (u := mid (1, p.1)) (v := mid (1, p.2)) hp).2
    linarith [mid_one p.2]
  rw [h2, add_zero]
  let G := (half₂ triB).comp ContinuousMap.fst - (half₁ triA).comp ContinuousMap.snd
  have hG := hc.swap G fun p h => hne _ _ (sub_eq_zero.1 h)
  let A : C(I × I, E) := ⟨fun p => (1 / 2 - (p.2 : ℝ), (p.1 : ℝ), 0), by fun_prop⟩
  let B : C(I × I, E) := ⟨fun p => (0, (1 - (p.1 : ℝ)) * (1 - 3 * max 0 (1 - |2 * (p.2 : ℝ) - 1|)),
    1 / 2 - (p.2 : ℝ)), by fun_prop⟩
  have hh := pass_homotopy hc A B
    (fun t u v h => by
      have hx := congrArg (fun p : E => p.2.2) h
      have hy := congrArg (fun p : E => p.2.1) h
      simp only [A, B, ContinuousMap.coe_mk] at hx hy
      have hv : (v : ℝ) = 1 / 2 := by linarith
      rw [hv] at hy
      norm_num [max_def] at hy
      linarith [t.2.2])
    (.inl fun t v => ⟨fun h => by have := h.1; norm_num [A, B] at this,
      fun h => by have := h.1; norm_num [A, B] at this⟩)
    (.inl fun t u => ⟨fun h => by have := h.2.2; norm_num [A, B] at this,
      fun h => by have := h.2.2; norm_num [A, B] at this⟩)
  have hA1 : A.comp ⟨fun u => (1, u), by fun_prop⟩ =
      ⟨fun u => (1 / 2 - (u : ℝ), 1, 0), by fun_prop⟩ := by
    ext u <;> simp [A]
  have hB1 : B.comp ⟨fun v => (1, v), by fun_prop⟩ = segV := by
    ext v <;> simp [B, segV]
  rw [hA1, hB1, pass_flip hc] at hh
  have hsw : G.comp ContinuousMap.prodSwap = (A.comp ⟨fun u => (0, u), by fun_prop⟩).comp
      ContinuousMap.fst - (B.comp ⟨fun v => (0, v), by fun_prop⟩).comp ContinuousMap.snd := by
    ext p : 1
    obtain ⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩ := p
    show triB (mid (1, ⟨v, hv0, hv1⟩)) - triA (mid (⟨u, hu0, hu1⟩, 0)) = _
    rw [triA_apply, triB_apply, mid_zero]
    change (0, 3 * max 0 (1 - |4 * (1 * (1 + v) / 2) - 3|), |2 * (1 * (1 + v) / 2) - 1| - 1 / 2) -
      (1 / 2 - 2 * |u / 2 - 1 / 2|, (1 : ℝ), -2 * max 0 (1 / 2 - 2 * |u / 2 - 3 / 4|)) =
      (1 / 2 - u, (0 : ℝ), (0 : ℝ)) - (0, (1 - 0) * (1 - 3 * max 0 (1 - |2 * v - 1|)), 1 / 2 - v)
    rw [show 4 * (1 * (1 + v) / 2) - 3 = 2 * v - 1 by ring,
      show 2 * (1 * (1 + v) / 2) - 1 = v by ring, abs_of_nonneg hv0,
      abs_of_nonpos (show u / 2 - 1 / 2 ≤ 0 by linarith),
      abs_of_nonpos (show u / 2 - 3 / 4 ≤ 0 by linarith),
      max_eq_left (show 1 / 2 - 2 * -(u / 2 - 3 / 4) ≤ 0 by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  unfold pass at hh ⊢
  rw [← hsw, hG] at hh
  show c G = 1
  omega

end Linking.Laws
