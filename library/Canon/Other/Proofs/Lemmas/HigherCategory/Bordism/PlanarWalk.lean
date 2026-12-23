import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarSketch

/-!
# Walks as planar grids

A walk is given by the regions it visits at the natural numbers, the region `p` lying between the
levels `p - 1` and `p`, and by marks at some of them which are below or above all levels. It is
drawn as a sketch by steps of the smooth transition. Faces and degeneracies of walks are walks,
and a walk only depends on the regions between its marks; if it is monotone, only on the sides at
the marks.

## Main definitions

* `Canon.Bordism.walk`: the type of a walk.

## Main results

* `Canon.Bordism.map_walk`: restrictions of walks.
* `Canon.Bordism.walk_eq_of_monotone`: monotone walks with the same sides at the marks are equal.
-/

open CategoryTheory Opposite Set Simplicial Real Filter Topology
open scoped ContDiff

namespace Canon.Bordism

variable {r : ℕ}

/-- The smooth step from `A` to `B` inside `(p + 1/4, p + 3/4)`. -/
noncomputable def smoothStep (A B : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  A + (B - A) * smoothTransition (2 * (t - p) - 1 / 2)

theorem smoothStep_of_le (A B : ℝ) (p : ℕ) {t : ℝ} (ht : t ≤ p + 1 / 4) :
    smoothStep A B p t = A := by
  rw [smoothStep, smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem smoothStep_of_ge (A B : ℝ) (p : ℕ) {t : ℝ} (ht : p + 3 / 4 ≤ t) :
    smoothStep A B p t = B := by
  rw [smoothStep, smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]

/-- A step is regular near a level which is far from its two ends. -/
theorem deriv_smoothStep_ne_zero {A B c : ℝ} {p : ℕ} {t : ℝ} (hA : 1 / 4 ≤ |A - c|)
    (hB : p + 1 / 4 < t → 1 / 4 ≤ |B - c|) (h : |smoothStep A B p t - c| < 1 / 4) :
    deriv (smoothStep A B p) t ≠ 0 := by
  rcases le_or_gt t (p + 1 / 4) with h₁ | h₁
  · rw [smoothStep_of_le A B p h₁] at h; linarith
  rcases le_or_gt (p + 3 / 4 : ℝ) t with h₂ | h₂
  · rw [smoothStep_of_ge A B p h₂] at h; linarith [hB h₁]
  have hAB : B - A ≠ 0 := fun e ↦ by
    rw [smoothStep, e] at h; simp at h; linarith
  have hd : HasDerivAt (smoothStep A B p)
      ((B - A) * (deriv smoothTransition (2 * (t - p) - 1 / 2) * (2 * 1))) t := by
    refine ((HasDerivAt.comp t (h₂ := smoothTransition) ?_ ((((hasDerivAt_id' t).sub_const
      (p : ℝ)).const_mul 2).sub_const (1 / 2))).const_mul (B - A)).const_add A
    exact (smoothTransition.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp)).differentiableAt
      |>.hasDerivAt
  rw [hd.deriv]
  exact mul_ne_zero hAB (mul_ne_zero
    (deriv_smoothTransition_pos (by linarith) (by linarith)).ne' (by norm_num))

/-- The function with the value `w p` near `p` for `p ≤ L`, joined by steps. -/
noncomputable def heightFn (w : ℕ → ℝ) (L : ℕ) (t : ℝ) : ℝ :=
  w 0 + ∑ p ∈ Finset.range L, (w (p + 1) - w p) * smoothTransition (2 * (t - p) - 1 / 2)

theorem contDiff_heightFn (w : ℕ → ℝ) (L : ℕ) : ContDiff ℝ ∞ (heightFn w L) :=
  contDiff_const.add (ContDiff.sum fun _ _ ↦ contDiff_const.mul
    (smoothTransition.contDiff.comp (by fun_prop)))

theorem heightFn_of_le (w : ℕ → ℝ) (L : ℕ) {t : ℝ} (ht : t ≤ 1 / 4) : heightFn w L t = w 0 := by
  refine add_eq_left.2 (Finset.sum_eq_zero fun p _ ↦ ?_)
  rw [smoothTransition.zero_of_nonpos (by linarith [p.cast_nonneg (α := ℝ)]), mul_zero]

theorem heightFn_of_ge (w : ℕ → ℝ) (L : ℕ) {t : ℝ} (ht : (L : ℝ) - 1 / 4 ≤ t) :
    heightFn w L t = w L := by
  rw [heightFn, Finset.sum_congr rfl fun p hp ↦ ?_, Finset.sum_range_sub]
  · ring
  · have : (p : ℝ) + 1 ≤ L := by exact_mod_cast Finset.mem_range.1 hp
    rw [smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Between neighbouring numbers the function is one step. -/
theorem heightFn_eq_smoothStep (w : ℕ → ℝ) {L p : ℕ} (hp : p < L) {t : ℝ}
    (ht : t ∈ Ioo ((p : ℝ) - 1 / 4) (p + 5 / 4)) :
    heightFn w L t = smoothStep (w p) (w (p + 1)) p t := by
  induction L, (hp : p + 1 ≤ L) using Nat.le_induction with
  | base =>
    rw [heightFn, Finset.sum_range_succ, Finset.sum_congr rfl fun q hq ↦ ?_,
      Finset.sum_range_sub]
    · rw [smoothStep]; ring
    · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast Finset.mem_range.1 hq
      rw [smoothTransition.one_of_one_le (by linarith [ht.1]), mul_one]
  | succ L hL ih =>
    have : (p : ℝ) + 1 ≤ L := by exact_mod_cast hL
    rw [heightFn, Finset.sum_range_succ,
      smoothTransition.zero_of_nonpos (show 2 * (t - L) - 1 / 2 ≤ 0 by linarith [ht.2]), mul_zero,
      add_zero]
    exact ih

/-- A height function is regular near a level far from its values. -/
theorem deriv_heightFn_ne_zero (w : ℕ → ℝ) (L : ℕ) {c : ℝ} (hw : ∀ p, 1 / 4 ≤ |w p - c|)
    {t : ℝ} (h : |heightFn w L t - c| < 1 / 4) : deriv (heightFn w L) t ≠ 0 := by
  rcases le_or_gt t (1 / 4) with h₁ | h₁
  · rw [heightFn_of_le w L h₁] at h; linarith [hw 0]
  rcases le_or_gt ((L : ℝ) - 1 / 4) t with h₂ | h₂
  · rw [heightFn_of_ge w L h₂] at h; linarith [hw L]
  have hp₀ : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hp₁ : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have hp : ⌊t⌋₊ < L := by
    have : (⌊t⌋₊ : ℝ) < L := by linarith
    exact_mod_cast this
  have e : heightFn w L =ᶠ[𝓝 t] smoothStep (w ⌊t⌋₊) (w (⌊t⌋₊ + 1)) ⌊t⌋₊ :=
    eventually_of_mem (Ioo_mem_nhds (show (⌊t⌋₊ : ℝ) - 1 / 4 < t by linarith)
      (show t < ⌊t⌋₊ + 5 / 4 by linarith)) fun x hx ↦ heightFn_eq_smoothStep w hp hx
  rw [e.deriv_eq]
  rw [e.eq_of_nhds] at h
  exact deriv_smoothStep_ne_zero (hw _) (fun _ ↦ hw _) h

theorem monotone_heightFn {w : ℕ → ℝ} {L : ℕ} {ε : ℝ}
    (hw : ∀ p < L, 0 ≤ ε * (w (p + 1) - w p)) : Monotone fun t ↦ ε * heightFn w L t := by
  intro s t hst
  simp only [heightFn, mul_add, Finset.mul_sum, ← mul_assoc]
  gcongr with p hp
  · exact hw p (Finset.mem_range.1 hp)
  · exact smoothTransition.monotone (by linarith)

/-- A function made of steps between the marks, with values at the numbers between them far from
all levels and on one side of them at the marks, gives a sketch. -/
theorem isSketch_of_steps {k : Fin (r + 2 + 0) → ℕ} {f : ℝ → ℝ} {C : ∀ i, Fin (k i + 1) → ℝ}
    {e : ℝ} {μ : Fin (k (planarFst 0 r) + 1) → ℕ} {w : ℕ → ℝ} (hC : ∀ i, Monotone (C i))
    (hμ : ∀ i, C (planarFst 0 r) i + e = μ i)
    (hf : ∀ p, μ 0 ≤ p → p ≤ μ (Fin.last _) → ∀ x ∈ Ioo ((p : ℝ) - 1 / 4) (p + 5 / 4),
      f (x - e) = smoothStep (w p) (w (p + 1)) p x)
    (hw : ∀ p, μ 0 ≤ p → p ≤ μ (Fin.last _) → ∀ j, 1 / 4 ≤ |w p - C (planarSnd 0 r) j|)
    (hs : ∀ i, (∀ j, C (planarSnd 0 r) j + 1 / 4 ≤ w (μ i)) ∨
      ∀ j, w (μ i) + 1 / 4 ≤ C (planarSnd 0 r) j) : IsSketch f C := by
  have hμ' : ∀ i, μ 0 ≤ μ i ∧ μ i ≤ μ (Fin.last _) := fun i ↦ by
    constructor <;>
      refine (Nat.cast_le (α := ℝ)).1 ?_ <;> rw [← hμ, ← hμ] <;> gcongr
    · exact hC _ (Fin.zero_le _)
    · exact hC _ (Fin.le_last _)
  refine ⟨hC, fun t ht j hj ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, t = x - e := ⟨t + e, by ring⟩
    have hx₀ : (μ 0 : ℝ) - 1 / 8 ≤ x := by linarith [ht.1, hμ 0]
    have hx₁ : x ≤ μ (Fin.last _) + 1 / 8 := by linarith [ht.2, hμ (Fin.last _)]
    obtain ⟨p, hp₀, hp₁, hpx, hxp, hstep⟩ : ∃ p : ℕ, μ 0 ≤ p ∧ p ≤ μ (Fin.last _) ∧
        (p : ℝ) - 1 / 4 < x ∧ x < p + 5 / 4 ∧
        ((p : ℝ) + 1 / 4 < x → p + 1 ≤ μ (Fin.last _)) := by
      rcases lt_or_ge x (μ 0) with h | h
      · exact ⟨μ 0, le_rfl, (hμ' _).2, by linarith, by linarith, fun h' ↦ by linarith⟩
      · have hx : 0 ≤ x := (Nat.cast_nonneg _).trans h
        have h₁ := Nat.floor_le hx
        have h₂ := Nat.lt_floor_add_one x
        refine ⟨⌊x⌋₊, Nat.le_floor h, ?_, by linarith, by linarith, fun h' ↦ ?_⟩
        · have : (⌊x⌋₊ : ℝ) < (μ (Fin.last _) + 1 : ℕ) := by push_cast; linarith
          exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
        · have : (⌊x⌋₊ : ℝ) < μ (Fin.last _) := by linarith
          exact_mod_cast this
    have ev : f =ᶠ[𝓝 (x - e)] fun t ↦ smoothStep (w p) (w (p + 1)) p (t + e) :=
      eventually_of_mem (Ioo_mem_nhds (show (p : ℝ) - 1 / 4 - e < x - e by linarith)
        (show x - e < p + 5 / 4 - e by linarith)) fun t ht ↦ by
          have := hf p hp₀ hp₁ (t + e) ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rwa [add_sub_cancel_right] at this
    rw [ev.deriv_eq, deriv_comp_add_const, sub_add_cancel]
    rw [hf p hp₀ hp₁ x ⟨hpx, hxp⟩] at hj
    exact deriv_smoothStep_ne_zero (hw p hp₀ hp₁ j)
      (fun h ↦ hw _ (hp₀.trans (Nat.le_succ p)) (hstep h) j) hj
  · refine (hs i).imp (fun H t ht j ↦ ?_) fun H t ht j ↦ ?_ <;>
      have := hf (μ i) (hμ' i).1 (hμ' i).2 (t + e)
        ⟨by linarith [ht.1, hμ i], by linarith [ht.2, hμ i]⟩ <;>
      rw [add_sub_cancel_right, smoothStep_of_le _ _ _ (by linarith [ht.2, hμ i])] at this <;>
      linarith [H j]

/-- Regions `R` with marks `μ`, of which there are `a + 1`, are a walk among `b + 1` levels. -/
abbrev IsWalk (a b : ℕ) (R μ : ℕ → ℕ) : Prop :=
  (∀ i < a, μ i ≤ μ (i + 1)) ∧ ∀ i < a + 1, R (μ i) = 0 ∨ b < R (μ i)

theorem IsWalk.monotone_marks {a b : ℕ} {R μ : ℕ → ℕ} (h : IsWalk a b R μ) :
    ∀ {i i' : ℕ}, i ≤ i' → i' ≤ a → μ i ≤ μ i' := fun {i i'} hii hi' ↦ by
  induction i', hii using Nat.le_induction with
  | base => exact le_rfl
  | succ i' _ ih => exact (ih (by omega)).trans (h.1 i' hi')

/-- The centres of a walk: the marks, the levels, and `0` in the other directions. -/
noncomputable def walkCentres (v : MultiSimplex (r + 2 + 0)) (μ : ℕ → ℕ) :
    ∀ i, Fin ((v i).len + 1) → ℝ :=
  fun i p ↦ if (i : ℕ) = 0 then (μ p : ℝ) else if (i : ℕ) = 1 then ((p : ℕ) : ℝ) else 0

@[simp] theorem walkCentres_fst (v : MultiSimplex (r + 2 + 0)) (μ : ℕ → ℕ) (p) :
    walkCentres v μ (planarFst 0 r) p = μ p := by simp [walkCentres, planarFst]

@[simp] theorem walkCentres_snd (v : MultiSimplex (r + 2 + 0)) (μ : ℕ → ℕ) (p) :
    walkCentres v μ (planarSnd 0 r) p = (p : ℕ) := by simp [walkCentres, planarSnd]

theorem monotone_walkCentres (v : MultiSimplex (r + 2 + 0)) {b : ℕ} {R μ : ℕ → ℕ}
    (h : IsWalk (v (planarFst 0 r)).len b R μ) (i) : Monotone (walkCentres v μ i) := by
  intro p p' hp
  unfold walkCentres
  split_ifs with h₀ h₁
  · obtain rfl : i = planarFst 0 r := Fin.ext h₀
    exact Nat.cast_le.2 (h.monotone_marks hp p'.is_le)
  · exact Nat.cast_le.2 hp
  · exact le_rfl

/-- The height of a walk at a number, constant beyond `M`. -/
noncomputable def walkHeight (R : ℕ → ℕ) (M p : ℕ) : ℝ := R (min p M) - 1 / 2

/-- The function of a walk with last mark `M`. -/
noncomputable def walkFn (R : ℕ → ℕ) (M : ℕ) : ℝ → ℝ := heightFn (walkHeight R M) (M + 1)

theorem walkFn_eq_smoothStep (R : ℕ → ℕ) {M p : ℕ} (hp : p ≤ M) {t : ℝ}
    (ht : t ∈ Ioo ((p : ℝ) - 1 / 4) (p + 5 / 4)) :
    walkFn R M t = smoothStep (walkHeight R M p) (walkHeight R M (p + 1)) p t :=
  heightFn_eq_smoothStep _ (Nat.lt_succ_of_le hp) ht

theorem abs_nat_sub_half (m n : ℕ) : (1 / 4 : ℝ) ≤ abs ((m : ℝ) - 1 / 2 - n) := by
  rcases Nat.lt_or_ge n m with h | h
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))
  · have : (m : ℝ) ≤ n := by exact_mod_cast h
    exact le_abs.2 (Or.inr (by linarith))

theorem isSketch_walk (v : MultiSimplex (r + 2 + 0)) {R μ : ℕ → ℕ}
    (h : IsWalk (v (planarFst 0 r)).len (v (planarSnd 0 r)).len R μ) :
    IsSketch (walkFn R (μ (v (planarFst 0 r)).len)) (walkCentres v μ) := by
  refine isSketch_of_steps (μ := fun i ↦ μ i) (e := 0)
    (w := walkHeight R (μ (v (planarFst 0 r)).len))
    (monotone_walkCentres v h) (fun i ↦ by simp) (fun p _ hp x hx ↦ ?_) (fun p _ _ j ↦ ?_)
    fun i ↦ ?_
  · rw [sub_zero, walkFn_eq_smoothStep R (by simpa using hp) hx]
  · rw [walkCentres_snd]; exact abs_nat_sub_half _ _
  · simp only [walkCentres_snd, walkHeight, min_eq_left (h.monotone_marks i.is_le le_rfl)]
    rcases h.2 i i.isLt with h₀ | h₀
    · refine Or.inr fun j ↦ ?_
      rw [h₀, Nat.cast_zero]
      linarith [(j : ℕ).cast_nonneg (α := ℝ)]
    · refine Or.inl fun j ↦ ?_
      have : ((j : ℕ) : ℝ) + 1 ≤ R (μ i) := by exact_mod_cast j.is_le.trans_lt h₀
      linarith

/-- The type of a walk. -/
noncomputable def walk (v : MultiSimplex (r + 2 + 0)) (R μ : ℕ → ℕ)
    (h : IsWalk (v (planarFst 0 r)).len (v (planarSnd 0 r)).len R μ) :
    ((planarTypes 0 r).obj (op v)) _⦋0⦌ :=
  sketchType v _ (contDiff_heightFn _ _) _ (isSketch_walk v h)

/-- The maps `g` and `e` of indices take the regions `R` with marks `μ` to `R'` with `μ'`, moved
back by `d`. -/
abbrev Sends {a b a' b' : ℕ} (g : Fin (a' + 1) → Fin (a + 1)) (e : Fin (b' + 1) → Fin (b + 1))
    (R μ R' μ' : ℕ → ℕ) (d : ℕ) : Prop :=
  (∀ i : Fin (a' + 1), μ (g i) = μ' i + d) ∧
    ∀ p < μ' a' + 1, μ' 0 ≤ p → ∀ j : Fin (b' + 1), (e j : ℕ) < R (p + d) ↔ (j : ℕ) < R' p

/-- A restriction of a walk. -/
theorem map_walk {v v' : MultiSimplex (r + 2 + 0)} (u : v' ⟶ v) {R μ R' μ' : ℕ → ℕ}
    (h : IsWalk (v (planarFst 0 r)).len (v (planarSnd 0 r)).len R μ)
    (h' : IsWalk (v' (planarFst 0 r)).len (v' (planarSnd 0 r)).len R' μ') (d : ℕ)
    (hs : Sends (u (planarFst 0 r)).toOrderHom (u (planarSnd 0 r)).toOrderHom R μ R' μ' d) :
    ((planarTypes 0 r).map u.op).app (op ⦋0⦌) (walk v R μ h) = walk v' R' μ' h' := by
  set M := μ (v (planarFst 0 r)).len
  set M' := μ' (v' (planarFst 0 r)).len
  refine (map_sketchType u _ _ _ _).trans (sketchType_eq_of_path
    (fun x ↦ (1 - x.2) * walkFn R M (x.1 + x.2 * d) + x.2 * walkFn R' M' (x.1 - (1 - x.2) * d))
    (((contDiff_const.sub contDiff_snd).mul ((contDiff_heightFn _ _).comp
        (contDiff_fst.add (contDiff_snd.mul contDiff_const)))).add
      (contDiff_snd.mul ((contDiff_heightFn _ _).comp
        (contDiff_fst.sub ((contDiff_const.sub contDiff_snd).mul contDiff_const)))))
    (fun τ hτ ↦ ?_) (fun t ↦ by simp [walkFn, M]) fun t ↦ by simp [walkFn, M'])
  refine isSketch_of_steps (μ := fun i ↦ μ' i) (e := -((1 - τ) * d))
    (w := fun p ↦ (1 - τ) * walkHeight R M (p + d) + τ * walkHeight R' M' p)
    (fun i ↦ (((monotone_walkCentres v h i).comp (u i).toOrderHom.monotone).const_mul
      (by linarith [hτ.2])).add ((monotone_walkCentres v' h' i).const_mul hτ.1))
    (fun i ↦ ?_) (fun p _ hp x hx ↦ ?_) (fun p hp₀ hp j ↦ ?_) fun i ↦ ?_
  · simp only [walkCentres_fst, hs.1 i]
    push_cast
    ring
  · have hp' : p ≤ M' := by simpa using hp
    have hd : p + d ≤ M := by
      have := hs.1 (Fin.last _)
      simp only [Fin.val_last] at this
      have := h.monotone_marks
        ((u (planarFst 0 r)).toOrderHom (Fin.last _)).is_le le_rfl
      omega
    have e₁ : x - -((1 - τ) * d) + τ * d = x + d := by ring
    have e₂ : x - -((1 - τ) * d) - (1 - τ) * d = x := by ring
    rw [e₁, e₂, walkFn_eq_smoothStep R' hp' hx, walkFn_eq_smoothStep R hd
      (by constructor <;> push_cast <;> linarith [hx.1, hx.2])]
    have e₃ : x + (d : ℝ) - (p + d : ℕ) = x - p := by push_cast; ring
    simp only [smoothStep, e₃, add_right_comm p 1 d]
    ring
  all_goals
    have hM : ∀ q, q ≤ M' → q + d ≤ M := fun q hq ↦ by
      have := hs.1 (Fin.last _)
      simp only [Fin.val_last] at this
      have := h.monotone_marks
        ((u (planarFst 0 r)).toOrderHom (Fin.last _)).is_le le_rfl
      omega
  · have hp' : p ≤ M' := by simpa using hp
    simp only [walkCentres_snd, walkHeight, min_eq_left hp', min_eq_left (hM p hp')]
    have hj := hs.2 p (Nat.lt_succ_of_le hp') (by simpa using hp₀) j
    rcases Nat.lt_or_ge (j : ℕ) (R' p) with h₁ | h₁
    · have h₂ : (((u (planarSnd 0 r)).toOrderHom j : ℕ) : ℝ) + 1 ≤ R (p + d) := by
        exact_mod_cast hj.2 h₁
      have h₁' : ((j : ℕ) : ℝ) + 1 ≤ R' p := by exact_mod_cast h₁
      exact le_abs.2 (Or.inl (by nlinarith [hτ.1, hτ.2]))
    · have h₂ : (R (p + d) : ℝ) ≤ ((u (planarSnd 0 r)).toOrderHom j : ℕ) := by
        exact_mod_cast not_lt.1 (mt hj.1 h₁.not_gt)
      have h₁' : (R' p : ℝ) ≤ (j : ℕ) := by exact_mod_cast h₁
      exact le_abs.2 (Or.inr (by nlinarith [hτ.1, hτ.2]))
  · have hi : μ' i ≤ M' := h'.monotone_marks i.is_le le_rfl
    simp only [walkCentres_snd, walkHeight, min_eq_left hi, min_eq_left (hM _ hi)]
    have hj := hs.2 (μ' i) (Nat.lt_succ_of_le hi) (h'.monotone_marks (Nat.zero_le _) i.is_le)
    rcases h'.2 i i.isLt with h₀ | h₀
    · refine Or.inr fun j ↦ ?_
      have h₁ : (R (μ' i + d) : ℝ) ≤ ((u (planarSnd 0 r)).toOrderHom j : ℕ) := by
        exact_mod_cast not_lt.1 (mt (hj j).1 (by omega))
      have h₁' : (R' (μ' i) : ℝ) ≤ (j : ℕ) := by rw [h₀, Nat.cast_zero]; exact Nat.cast_nonneg _
      nlinarith [hτ.1, hτ.2]
    · refine Or.inl fun j ↦ ?_
      have h₁ : (j : ℕ) < R' (μ' i) := j.is_le.trans_lt h₀
      have h₂ : (((u (planarSnd 0 r)).toOrderHom j : ℕ) : ℝ) + 1 ≤ R (μ' i + d) := by
        exact_mod_cast (hj j).2 h₁
      have h₁' : ((j : ℕ) : ℝ) + 1 ≤ R' (μ' i) := by exact_mod_cast h₁
      nlinarith [hτ.1, hτ.2]

/-- Monotone walks with the same sides at their marks are equal. -/
theorem walk_eq_of_monotone {v : MultiSimplex (r + 2 + 0)} {R μ R' μ' : ℕ → ℕ}
    {h : IsWalk (v (planarFst 0 r)).len (v (planarSnd 0 r)).len R μ}
    {h' : IsWalk (v (planarFst 0 r)).len (v (planarSnd 0 r)).len R' μ'}
    (hm : ((∀ p < μ (v (planarFst 0 r)).len, R p ≤ R (p + 1)) ∧
        ∀ p < μ' (v (planarFst 0 r)).len, R' p ≤ R' (p + 1)) ∨
      ((∀ p < μ (v (planarFst 0 r)).len, R (p + 1) ≤ R p) ∧
        ∀ p < μ' (v (planarFst 0 r)).len, R' (p + 1) ≤ R' p))
    (hs : ∀ i < (v (planarFst 0 r)).len + 1, R (μ i) = 0 ↔ R' (μ' i) = 0) :
    walk v R μ h = walk v R' μ' h' := by
  have key : ∀ (ε : ℝ) (S : ℕ → ℕ) (M : ℕ),
      (∀ p < M, 0 ≤ ε * ((S (p + 1) : ℝ) - S p)) → Monotone fun t ↦ ε * walkFn S M t :=
    fun ε S M hS ↦ monotone_heightFn fun p hp ↦ by
      rcases (Nat.lt_succ_iff.1 hp).eq_or_lt with rfl | hp'
      · simp [walkHeight]
      · simpa [walkHeight, min_eq_left hp'.le, min_eq_left (Nat.succ_le_of_lt hp')] using hS p hp'
  have hreg : ∀ (S ν : ℕ → ℕ) t j,
      |walkFn S (ν (v (planarFst 0 r)).len) t - walkCentres v μ (planarSnd 0 r) j| < 1 / 4 →
        deriv (walkFn S (ν (v (planarFst 0 r)).len)) t ≠ 0 := fun S ν t j ↦
    deriv_heightFn_ne_zero _ _ fun p ↦ by rw [walkCentres_snd]; exact abs_nat_sub_half _ _
  have hside : ∀ (S ν : ℕ → ℕ) (i : Fin ((v (planarFst 0 r)).len + 1)),
      IsWalk (v (planarFst 0 r)).len (v (planarSnd 0 r)).len S ν →
      (walkFn S (ν (v (planarFst 0 r)).len) (walkCentres v ν (planarFst 0 r) i) ≤
        walkCentres v μ (planarSnd 0 r) 0 ↔ S (ν i) = 0) := fun S ν i hν ↦ by
    have hi := hν.monotone_marks i.is_le le_rfl
    rw [walkCentres_fst, walkCentres_snd, walkFn_eq_smoothStep S hi
      ⟨by linarith, by linarith⟩, smoothStep_of_le _ _ _ (by linarith), walkHeight,
      min_eq_left hi]
    refine ⟨fun h₀ ↦ ?_, fun h₀ ↦ by simp [h₀]⟩
    by_contra hne
    have : (1 : ℝ) ≤ S (ν i) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
    simp at h₀
    linarith
  have hC : ∀ i, i ≠ planarFst 0 r → walkCentres v μ' i = walkCentres v μ i := fun i hi ↦ by
    funext p
    have : (i : ℕ) ≠ 0 := fun e ↦ hi (Fin.ext e)
    simp [walkCentres, this]
  have hsides : ∀ i : Fin ((v (planarFst 0 r)).len + 1),
      walkFn R (μ (v (planarFst 0 r)).len) (walkCentres v μ (planarFst 0 r) i) ≤
        walkCentres v μ (planarSnd 0 r) 0 ↔
      walkFn R' (μ' (v (planarFst 0 r)).len) (walkCentres v μ' (planarFst 0 r) i) ≤
        walkCentres v μ (planarSnd 0 r) 0 := fun i ↦
    (hside R μ i h).trans ((hs i i.isLt).trans (hside R' μ' i h').symm)
  rcases hm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact sketchType_eq_of_monotone (Or.inl rfl) (key 1 R _ fun p hp ↦ by simpa using h₁ p hp)
      (key 1 R' _ fun p hp ↦ by simpa using h₂ p hp) (hreg R μ) (hreg R' μ') hC hsides
  · exact sketchType_eq_of_monotone (Or.inr rfl) (key (-1) R _ fun p hp ↦ by simpa using h₁ p hp)
      (key (-1) R' _ fun p hp ↦ by simpa using h₂ p hp) (hreg R μ) (hreg R' μ') hC hsides

end Canon.Bordism
