/-
Coordinates of the points near a vertex of a cube complex.
-/
import Canon.Lemmas.Topology.CubeComplex.LinkCondition.CornerFunction

/-!
# Coordinates near a vertex of a cube complex

Functions of the coordinates at the corners of the cubes that do not increase distances: the second
largest coordinate; a linear function with coefficients of norm at most `1`, when the sides at a
corner have different ends; and the difference of two least coordinates, when no corner has all the
ends concerned.

## Main definitions

* `CubeComplex.secondCoord`, `CubeComplex.linearCoord`, `CubeComplex.gapCoord`: these functions.
* `CubeComplex.coordAt`: the coordinate that belongs to an end.
-/

noncomputable section

open scoped NNReal

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {m n : ℕ}

/-- The supremum of finitely many numbers changes at most as much as one of them. -/
theorem abs_sup_sub_sup_le {κ : Type*} (s : Finset κ) (f g : κ → ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ q ∈ s, |(f q : ℝ) - g q| ≤ δ) : |((s.sup f : ℝ≥0) : ℝ) - (s.sup g : ℝ≥0)| ≤ δ := by
  have key : ∀ f g : κ → ℝ≥0, (∀ q ∈ s, |(f q : ℝ) - g q| ≤ δ) →
      ((s.sup f : ℝ≥0) : ℝ) ≤ (s.sup g : ℝ≥0) + δ := fun f g h => by
    have : s.sup f ≤ s.sup g + ⟨δ, hδ⟩ := Finset.sup_le fun q hq => by
      have h1 : (g q : ℝ) ≤ (s.sup g : ℝ≥0) := NNReal.coe_le_coe.2 (Finset.le_sup hq)
      exact NNReal.coe_le_coe.1 (show (f q : ℝ) ≤ (s.sup g : ℝ≥0) + δ by
        linarith [(abs_le.1 (h q hq)).2])
    exact NNReal.coe_le_coe.2 this
  have h1 := key f g h
  have h2 := key g f fun q hq => by rw [abs_sub_comm]; exact h q hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Each coordinate changes at most by the distance. -/
theorem abs_sub_le_sqrt_sum (x y : Cube n) (i : Fin n) :
    |(x i : ℝ) - y i| ≤ √(∑ i, ((x i : ℝ) - y i) ^ 2) :=
  Real.abs_le_sqrt <| Finset.single_le_sum (f := fun i => ((x i : ℝ) - y i) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The bound of a square by a sum of squares from that of the absolute value. -/
theorem sq_le_of_abs_le_sqrt {a : ℝ} {x y : Cube n} (h : |a| ≤ √(∑ i, ((x i : ℝ) - y i) ^ 2)) :
    a ^ 2 ≤ ∑ i, ((x i : ℝ) - y i) ^ 2 := by
  rw [← sq_abs, ← Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ((x i : ℝ) - y i))]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

variable (K) in
/-- The second largest coordinate. -/
def secondCoord : K.CornerFunction where
  toFun _ _ x := (Finset.univ.sup fun q : Fin _ × Fin _ =>
    if q.1 = q.2 then 0 else unitInterval.toNNReal (x q.1) ⊓ unitInterval.toNNReal (x q.2) : ℝ≥0)
  face {_ _ _ _ ι _ _} _ y := by
    refine congrArg NNReal.toReal (le_antisymm (Finset.sup_le fun q _ => ?_)
      (Finset.sup_le fun q _ => ?_))
    · split_ifs with hq
      · exact zero_le
      by_cases h1 : q.1 ∈ Set.range ι
      · by_cases h2 : q.2 ∈ Set.range ι
        · obtain ⟨i, hi⟩ := h1
          obtain ⟨j, hj⟩ := h2
          rw [← hi, ← hj, ι.injective.extend_apply, ι.injective.extend_apply]
          refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ (i, j)))
          rw [if_neg]
          rintro (rfl : i = j)
          exact hq (hi.symm.trans hj)
        · rw [Function.extend_apply' _ _ _ h2]
          exact inf_le_right.trans zero_le
      · rw [Function.extend_apply' _ _ _ h1]
        exact inf_le_left.trans zero_le
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ (ι q.1, ι q.2)))
      simp only [ι.injective.extend_apply, ι.injective.eq_iff]
  sq_sub_le e c x y := by
    refine sq_le_of_abs_le_sqrt (abs_sup_sub_sup_le _ _ _ (Real.sqrt_nonneg _) fun q _ => ?_)
    split_ifs
    · simp
    · exact (abs_min_sub_min_le_max _ _ _ _).trans
        (max_le (abs_sub_le_sqrt_sum x y _) (abs_sub_le_sqrt_sum x y _))

/-- On an edge the second largest coordinate vanishes. -/
theorem secondCoord_update (e : K.cell n) (c : Fin n → Bool) (i : Fin n) (t : unitInterval) :
    K.secondCoord.toFun e c (Function.update 0 i t) = 0 := by
  refine NNReal.coe_eq_zero.2 <| nonpos_iff_eq_zero.1 <| Finset.sup_le fun q _ => ?_
  split_ifs with hq
  · exact le_rfl
  rcases eq_or_ne q.1 i with h | h
  · rw [Function.update_of_ne fun h' => hq (h.trans h'.symm)]
    exact inf_le_right
  · rw [Function.update_of_ne h]
    exact inf_le_left

/-- Two coordinates bound the second largest one from below. -/
theorem le_secondCoord (e : K.cell n) (c : Fin n → Bool) {x : Cube n} {i j : Fin n} (hij : i ≠ j)
    {t : ℝ} (hi : t ≤ x i) (hj : t ≤ x j) : t ≤ K.secondCoord.toFun e c x := by
  have h := Finset.le_sup (f := fun q : Fin n × Fin n => if q.1 = q.2 then (0 : ℝ≥0) else
    unitInterval.toNNReal (x q.1) ⊓ unitInterval.toNNReal (x q.2)) (Finset.mem_univ (i, j))
  rw [if_neg hij, ← NNReal.coe_le_coe, NNReal.coe_min] at h
  exact (le_min hi hj).trans h

/-- A linear function of the coordinates, when the sides at each corner have different ends. -/
def linearCoord
    (hinj : ∀ {n : ℕ} (e : K.cell n) (c : Fin n → Bool), Function.Injective (K.side e c))
    (u : K.End → ℝ) (hu : ∀ s : Finset K.End, ∑ a ∈ s, u a ^ 2 ≤ 1) : K.CornerFunction where
  toFun e c x := ∑ i, u (K.side e c i) * x i
  face {_ _ _ _ ι _ _} h y := (Fintype.sum_of_injective ι ι.injective _ _ (fun j hj => by
    rw [Function.extend_apply' _ _ _ hj]; simp) fun i => by
      rw [h.side_eq, ι.injective.extend_apply]).symm
  sq_sub_le e c x y := by
    classical
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_)
    rw [← Finset.sum_image (f := fun a => u a ^ 2) (hinj e c).injOn]
    exact hu _

/-- The coordinate that belongs to an end, `0` at corners where this end is missing. -/
def coordAt (a : K.End) (e : K.cell n) (c : Fin n → Bool) (x : Cube n) : ℝ :=
  open Classical in ∑ i, if K.side e c i = a then (x i : ℝ) else 0

theorem coordAt_nonneg (a : K.End) (e : K.cell n) (c : Fin n → Bool) (x : Cube n) :
    0 ≤ coordAt a e c x :=
  Finset.sum_nonneg fun i _ => by split_ifs; exacts [(x i).2.1, le_rfl]

theorem IsCornerFace.coordAt_eq {e : K.cell n} {c : Fin n → Bool} {ι : Fin m ↪ Fin n}
    {e₀ : K.cell m} {c₀ : Fin m → Bool} (h : K.IsCornerFace e c ι e₀ c₀) (a : K.End) (y : Cube m) :
    coordAt a e c (Function.extend ι y 0) = coordAt a e₀ c₀ y :=
  (Fintype.sum_of_injective ι ι.injective _ _ (fun j hj => by
    rw [Function.extend_apply' _ _ _ hj]; simp) fun i => by
      rw [h.side_eq, ι.injective.extend_apply]).symm

theorem coordAt_eq_zero {a : K.End} {e : K.cell n} {c : Fin n → Bool} (h : a ∉ K.endsAt e c)
    (x : Cube n) : coordAt a e c x = 0 :=
  Finset.sum_eq_zero fun i _ => if_neg fun hi => h (K.endsAt_eq_range e c ▸ ⟨i, hi⟩)

theorem coordAt_side {e : K.cell n} {c : Fin n → Bool} (h : Function.Injective (K.side e c))
    (i : Fin n) (x : Cube n) : coordAt (K.side e c i) e c x = x i := by
  refine (Finset.sum_eq_single i (fun j _ hj => if_neg (h.ne hj)) (by simp)).trans (if_pos rfl)

/-- The infimum of finitely many numbers changes at most as much as one of them. -/
theorem abs_inf'_sub_inf'_le {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {f g : κ → ℝ} {δ : ℝ}
    (h : ∀ q ∈ s, |f q - g q| ≤ δ) : |s.inf' hs f - s.inf' hs g| ≤ δ := by
  have key : ∀ f g : κ → ℝ, (∀ q ∈ s, |f q - g q| ≤ δ) → s.inf' hs f - δ ≤ s.inf' hs g :=
    fun f g h => (Finset.le_inf'_iff _ _).2 fun q hq => by
      linarith [Finset.inf'_le f hq, (abs_le.1 (h q hq)).2]
  have h1 := key f g h
  have h2 := key g f fun q hq => by rw [abs_sub_comm]; exact h q hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

open Classical in
/-- The least coordinate apart from `a` less the least one apart from `b`, when no corner has all
the ends in `s`: on each cube at least one of the two vanishes. -/
def gapCoord
    (hinj : ∀ {n : ℕ} (e : K.cell n) (c : Fin n → Bool), Function.Injective (K.side e c))
    {s : Finset K.End}
    (hs : ∀ {n : ℕ} (e : K.cell n) (c : Fin n → Bool), ¬ (s : Set K.End) ⊆ K.endsAt e c)
    {a b : K.End} (hab : a ≠ b) (ha : (s.erase a).Nonempty) (hb : (s.erase b).Nonempty) :
    K.CornerFunction where
  toFun e c x := (s.erase a).inf' ha (coordAt · e c x) - (s.erase b).inf' hb (coordAt · e c x)
  face h y := by simp only [h.coordAt_eq]
  sq_sub_le {n} e c x y := by
    have hco : ∀ d,
        |coordAt d e c x - coordAt d e c y| ≤ √(∑ i, ((x i : ℝ) - y i) ^ 2) := fun d => by
      by_cases hd : d ∈ K.endsAt e c
      · rw [endsAt_eq_range] at hd
        obtain ⟨i, rfl⟩ := hd
        rw [coordAt_side (hinj e c), coordAt_side (hinj e c)]
        exact abs_sub_le_sqrt_sum x y i
      · rw [coordAt_eq_zero hd, coordAt_eq_zero hd, sub_zero, abs_zero]
        exact Real.sqrt_nonneg _
    have hzero : ∀ {d a' : K.End} (hne : (s.erase a').Nonempty), d ∈ s.erase a' →
        d ∉ K.endsAt e c → ∀ x : Cube n,
          (s.erase a').inf' hne (coordAt · e c x) = 0 := fun {d a'} _ hd hde x =>
      le_antisymm ((Finset.inf'_le _ hd).trans (coordAt_eq_zero hde x).le)
        ((Finset.le_inf'_iff _ _).2 fun a _ => coordAt_nonneg a e c x)
    obtain ⟨d, hds, hde⟩ := Set.not_subset.1 (hs e c)
    refine sq_le_of_abs_le_sqrt ?_
    by_cases hda : d = a
    · have hd : d ∈ s.erase b := Finset.mem_erase.2 ⟨hda ▸ hab, hds⟩
      rw [hzero _ hd hde, hzero _ hd hde, sub_zero, sub_zero]
      exact abs_inf'_sub_inf'_le _ fun q _ => hco q
    · have hd : d ∈ s.erase a := Finset.mem_erase.2 ⟨hda, hds⟩
      rw [hzero _ hd hde, hzero _ hd hde, zero_sub, zero_sub, neg_sub_neg, abs_sub_comm]
      exact abs_inf'_sub_inf'_le _ fun q _ => hco q

end CubeComplex
