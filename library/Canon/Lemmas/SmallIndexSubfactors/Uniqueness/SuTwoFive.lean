import Canon.Lemmas.SmallIndexSubfactors.Duality.Click
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Fourier
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.FrameGeneration
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.ShapeMatching
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SuTwoFiveSquare

/-!
# The pair of graphs of the even part of `su(2)` at level five determines the lattice

In frames along the square the traces of alternating products of the minimal projections of
`A 0 2` and `A 1 3` are the overlaps of the cells. In a standard lattice the clicks of the two
branches at depth two have orthogonal supports over `A 0 2`, which is the equation of
`SuTwoFiveSquare`. So two standard λ-lattices matched with the square are isomorphic.

## Main results

* `SmallIndexSubfactors.suTwoFive_tr_word`: the traces.
* `SmallIndexSubfactors.suTwoFiveTurn_values`: the equation for a standard lattice.
* `SmallIndexSubfactors.suTwoFiveGraded_isomorphic`: the uniqueness.
-/

open LambdaLattice
open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- A lattice matched with the square has the modulus `suTwoFiveD`. -/
theorem suTwoFive_modulus_eq {p : suTwoFiveGraded.topShape.V → 𝔄}
    (h : IsRowShape L 0 suTwoFiveGraded.topShape p) : L.modulus = suTwoFiveD := by
  have h' := h.sum_weight (Sum.inl 0)
  rw [Fintype.sum_sum_type] at h'
  simpa [GradedSquare.crossRel, suTwoFiveAdj, Fin.sum_univ_three] using h'.symm

/-- Every vertex of depth at most two occurs at the level two, every odd one at the level
three. -/
private theorem suTwoFive_at : ∀ x : Fin 3, suTwoFiveGraded.topShape.At (.inl x) 2 ∧
    suTwoFiveGraded.bottomShape.At (.inl x) 2 ∧ suTwoFiveGraded.topShape.At (.inr x) 3 := by
  decide

/-- Every even vertex is joined to the vertex of depth one. -/
private theorem suTwoFiveAdj_zero : ∀ x, suTwoFiveAdj x 0 = true := by decide

section Row

variable {i : ℕ} (F : RowFrame L i suTwoFiveGraded.topShape) (hm : L.modulus = suTwoFiveD)
include hm

/-- The first two levels of a row. -/
private theorem suTwoFiveRow_levels :
    F.proj (.inr 0) 1 = 1 ∧ F.proj (.inl 0) 2 = L.e (i + 1) ∧
      ∀ x, ∃ c : ℂ, star c * c = 1 ∧ F.hop (.inr 0) (.inl x) 1 = c • F.proj (.inl x) 2 := by
  have hv : suTwoFiveGraded.topShape.adj suTwoFiveGraded.topShape.base (.inr 0) := by decide
  have hw : suTwoFiveGraded.topShape.weight (.inr 0) = L.modulus := hm.symm
  have h1 := F.proj_one_eq_one hv hw
  refine ⟨h1, ?_, fun x => F.exists_hop_eq_smul (by decide) (suTwoFiveAdj_zero x)
    (by rw [h1, one_mul])⟩
  change F.proj suTwoFiveGraded.topShape.base (0 + 2) = _
  rw [F.proj_succ_succ _ 0 GradedShape.at_base, F.proj_base, one_mul, Nat.add_zero]

/-- The second level is spanned by the projections of the even vertices. -/
private theorem suTwoFiveRow_eq_sum {a : 𝔄} (ha : a ∈ L.alg i (i + 2)) :
    a = ∑ x : Fin 3, (L.tr (F.proj (.inl x) 2 * a) / L.tr (F.proj (.inl x) 2)) •
      F.proj (.inl x) 2 := by
  have h := F.eq_sum_smul_proj (v := .inr 0) (by decide) hm.symm ha
  rw [Fintype.sum_sum_type] at h
  simpa [GradedSquare.crossRel, suTwoFiveAdj_zero] using h

end Row

section Frames

variable {F : RowFrame L 0 suTwoFiveGraded.topShape}
  {E : RowFrame L 1 suTwoFiveGraded.bottomShape}

/-- A cell on top of the vertex of depth one from the values. -/
private theorem suTwoFive_top_cell (V : VertFrame F E suTwoFiveGraded.sideShape) (x y u : Fin 3) :
    V.cell (.inl x) (.inr y) (.inr 0) (.inl u) = conj (suTwoFiveGraded.values V x u 0 y) *
      (suTwoFiveGraded.topShape.foldRatio L.modulus (.inl x) (.inr y) /
        suTwoFiveGraded.bottomShape.foldRatio L.modulus (.inr 0) (.inl u)) := by
  by_cases hc : suTwoFiveGraded.IsCell x u 0 y
  · have hG := GradedShape.foldRatio_ne_zero (G := suTwoFiveGraded.topShape) L.modulus_pos
      (.inl x) (.inr y)
    have hH := GradedShape.foldRatio_ne_zero (G := suTwoFiveGraded.bottomShape) L.modulus_pos
      (.inr 0) (.inl u)
    rw [suTwoFiveGraded.values_eq V hc, map_mul, map_div₀, Complex.conj_conj,
      show conj (suTwoFiveGraded.bottomShape.foldRatio L.modulus (.inr 0) (.inl u)) = _ from
        GradedShape.star_foldRatio L.modulus _ _,
      show conj (suTwoFiveGraded.topShape.foldRatio L.modulus (.inl x) (.inr y)) = _ from
        GradedShape.star_foldRatio L.modulus _ _]
    field_simp
  · have h1 : ¬ suTwoFiveGraded.sideShape.IsSquare
        (.inr y : Fin 3 ⊕ Fin 3) (.inl x) (.inl u : Fin 3 ⊕ Fin 3) (.inr 0) := fun h =>
      hc ((suTwoFiveGraded.isSquare_iff).1 h)
    rw [show suTwoFiveGraded.values V x u 0 y = 0 from if_neg h1, map_zero, zero_mul]
    exact if_neg fun h => h1 h.flip

/-- The vertical edges above the vertex of depth one, cut by the projections of `A 0 2`. -/
private theorem exists_proj_mul_vert (hm : L.modulus = suTwoFiveD)
    (V : VertFrame F E suTwoFiveGraded.sideShape) :
    ∃ s κ : Fin 3 → ℂ, (∀ u, conj (s u) * s u = 1) ∧ (∀ x, conj (κ x) * κ x = 1) ∧
      ∀ x y u, suTwoFiveAdj u y = true →
        F.proj (.inl x) 2 * V.vert (.inr y) (.inl u) 2 =
          (conj (s u) * V.cell (.inl x) (.inr y) (.inr 0) (.inl u) * κ x) •
            F.hop (.inl x) (.inr y) 2 := by
  choose s hs hsE using (suTwoFiveRow_levels (i := 1) E hm).2.2
  have hv : ∀ x, ∃ r : ℂ, conj r * r = 1 ∧
      V.vert (.inl x) (.inr 0) 1 = r • F.proj (.inl x) 2 := by
    intro x
    have hx : suTwoFiveGraded.sideShape.vadj (.inl x) (.inr 0) := suTwoFiveAdj_zero x
    have hz : suTwoFiveGraded.bottomShape.At (.inr 0) 1 := by decide
    have hmem := V.vert_mem _ _ 1 hx hz
    have h := suTwoFiveRow_eq_sum (i := 0) F hm hmem
    have h' := congrArg (· * F.proj (.inl x) 2) h
    simp only [Finset.sum_mul, smul_mul_assoc] at h'
    rw [V.vert_mul_proj hx hz, Finset.sum_eq_single x (fun b _ hb => by
      have h0 := F.ortho (.inl b) (.inl x) 2 (fun e => hb (Sum.inl.inj e)) (suTwoFive_at b).1
        (suTwoFive_at x).1 1 (one_mem _)
      rw [mul_one] at h0
      rw [h0, smul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      F.proj_mul_proj (suTwoFive_at x).1] at h'
    refine ⟨_, ?_, h'⟩
    set r : ℂ := L.tr (F.proj (.inl x) 2 * V.vert (.inl x) (.inr 0) 1) /
      L.tr (F.proj (.inl x) 2)
    have h1 := congrArg L.tr (V.star_vert_mul_vert _ _ 1 hx hz)
    rw [h', star_smul, smul_mul_smul_comm, F.star_proj (suTwoFive_at x).1,
      F.proj_mul_proj (suTwoFive_at x).1, map_smul, smul_eq_mul] at h1
    exact mul_right_cancel₀ (F.tr_proj_ne_zero (suTwoFive_at x).1) (h1.trans (one_mul _).symm)
  choose κ hκ hκV using hv
  refine ⟨s, κ, hs, hκ, fun x y u huy => ?_⟩
  have hzu : suTwoFiveGraded.bottomShape.adj (.inr 0) (.inl u) := suTwoFiveAdj_zero u
  have hyu : suTwoFiveGraded.sideShape.vadj (.inr y) (.inl u) := huy
  have hsum := V.hop_mul_vert_eq_sum (j := 1) (c := .inr 0) (by decide) hzu hyu
  rw [hsE u, smul_mul_assoc, V.proj_mul_vert _ _ 2 hyu (suTwoFive_at u).2.1,
    Fintype.sum_sum_type] at hsum
  rw [add_comm, Finset.sum_eq_zero fun a _ => if_neg fun h => Bool.false_ne_true h.1,
    zero_add] at hsum
  have h2 := congrArg (conj (s u) • ·) hsum
  simp only [smul_smul, show conj (s u) * s u = 1 from hs u, one_smul] at h2
  rw [h2, Finset.smul_sum, Finset.mul_sum, Finset.sum_eq_single x]
  · by_cases hxy : suTwoFiveGraded.topShape.adj (.inl x) (.inr y)
    · rw [if_pos ⟨suTwoFiveAdj_zero x, hxy⟩, hκV,
        V.cellAt_eq_cell ⟨hxy, hzu, suTwoFiveAdj_zero x, hyu⟩ (by decide)]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc,
        F.proj_mul_hop _ _ 2 hxy (suTwoFive_at x).1]
    · rw [if_neg fun h => hxy h.2, smul_zero, mul_zero,
        show V.cell (.inl x) (.inr y) (.inr 0) (.inl u) = 0 from if_neg fun h => hxy h.1,
        mul_zero, zero_mul, zero_smul]
  · intro b _ hb
    have h0 := F.ortho (.inl x) (.inl b) 2 (fun e => hb (Sum.inl.inj e).symm) (suTwoFive_at x).1
      (suTwoFive_at b).1 1 (one_mem _)
    rw [mul_one] at h0
    split_ifs
    · rw [hκV]
      simp only [smul_mul_assoc, mul_smul_comm, ← mul_assoc, h0, zero_mul, smul_zero]
    · rw [smul_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The traces of alternating products of the two second levels are the overlaps.** -/
theorem suTwoFive_tr_word (hm : L.modulus = suTwoFiveD)
    (V : VertFrame F E suTwoFiveGraded.sideShape) (i x j x' : Fin 3) :
    L.tr (E.proj (.inl i) 2 * F.proj (.inl x) 2 * E.proj (.inl j) 2 * F.proj (.inl x') 2) =
      suTwoFiveOverlap (suTwoFiveGraded.values V) i x j x' / (suTwoFiveD : ℂ) ^ 5 := by
  obtain ⟨s, κ, hs, hκ, hP⟩ := exists_proj_mul_vert hm V
  set v : Fin 3 → Fin 3 → 𝔄 := fun u y => V.vert (.inr y) (.inl u) 2 with hvdef
  set α : Fin 3 → Fin 3 → Fin 3 → ℂ :=
    fun x y u => conj (s u) * V.cell (.inl x) (.inr y) (.inr 0) (.inl u) * κ x with hα
  have hsum : ∀ u, E.proj (.inl u) 2 =
      ∑ y, (if suTwoFiveAdj u y = true then v u y * star (v u y) else 0) := by
    intro u
    rw [← V.sum_vert _ 2 (suTwoFive_at u).2.1, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun a _ => if_neg
        (fun h : suTwoFiveGraded.sideShape.vadj (.inl a) (.inl u) => Bool.false_ne_true h),
      zero_add]
    rfl
  have hcut : ∀ u u' x y y', suTwoFiveAdj u y = true → suTwoFiveAdj u' y' = true →
      star (v u y) * F.proj (.inl x) 2 * v u' y' =
        if y = y' then (conj (α x y u) * α x y u') • F.proj (.inr y) 3 else 0 := by
    intro u u' x y y' hu hu'
    have hx := (suTwoFive_at x).1
    rw [show star (v u y) * F.proj (.inl x) 2 * v u' y' =
      star (F.proj (.inl x) 2 * v u y) * (F.proj (.inl x) 2 * v u' y') by
        rw [star_mul, F.star_proj hx, mul_assoc (star (v u y)) (F.proj (.inl x) 2)
          (F.proj (.inl x) 2 * v u' y'), ← mul_assoc (F.proj (.inl x) 2) (F.proj (.inl x) 2),
          F.proj_mul_proj hx, ← mul_assoc],
      hP x y u hu, hP x y' u' hu', star_smul, smul_mul_smul_comm]
    by_cases hxy : suTwoFiveGraded.topShape.adj (.inl x) (.inr y)
    · split_ifs with hyy
      · subst hyy
        rw [F.star_hop_mul_hop _ _ 2 hxy hx]
        rfl
      · by_cases hxy' : suTwoFiveGraded.topShape.adj (.inl x) (.inr y')
        · rw [F.star_hop_mul_hop_ne hxy hxy' (fun e => hyy (Sum.inr.inj e)) hx, smul_zero]
        · rw [show V.cell (.inl x) (.inr y') (.inr 0) (.inl u') = 0 from
            if_neg fun h => hxy' h.1]
          simp
    · rw [show V.cell (.inl x) (.inr y) (.inr 0) (.inl u) = 0 from if_neg fun h => hxy h.1]
      simp [hα, show V.cell (.inl x) (.inr y) (.inr 0) (.inl u) = 0 from if_neg fun h => hxy h.1]
  have hterm : ∀ y, suTwoFiveAdj i y = true → suTwoFiveAdj j y = true →
      L.tr ((star (v i y) * F.proj (.inl x) 2 * v j y) *
        (star (v j y) * F.proj (.inl x') 2 * v i y)) =
      ((suTwoFiveGraded.wU i * suTwoFiveGraded.wX x * suTwoFiveGraded.wU j *
        suTwoFiveGraded.wX x' : ℝ) : ℂ) * (((suTwoFiveGraded.wY y)⁻¹ : ℂ) *
        (suTwoFiveGraded.values V x i 0 y * conj (suTwoFiveGraded.values V x j 0 y) *
          (suTwoFiveGraded.values V x' j 0 y * conj (suTwoFiveGraded.values V x' i 0 y)))) /
        (suTwoFiveD : ℂ) ^ 5 := by
    intro y hi hj
    rw [hcut i j x y y hi hj, hcut j i x' y y hj hi, if_pos rfl, if_pos rfl, smul_mul_smul_comm,
      F.proj_mul_proj (suTwoFive_at y).2.2, map_smul, smul_eq_mul,
      F.tr_proj _ 3 (suTwoFive_at y).2.2]
    simp only [hα, suTwoFive_top_cell, map_mul, map_div₀, Complex.conj_conj,
      show ∀ a b, conj (suTwoFiveGraded.topShape.foldRatio L.modulus a b) =
        suTwoFiveGraded.topShape.foldRatio L.modulus a b from GradedShape.star_foldRatio _,
      Sum.elim_inr]
    set a := suTwoFiveGraded.topShape.foldRatio L.modulus (.inl x) (.inr y) with ha
    set a' := suTwoFiveGraded.topShape.foldRatio L.modulus (.inl x') (.inr y) with ha'
    set b := suTwoFiveGraded.bottomShape.foldRatio L.modulus (.inr 0) (.inl i) with hb
    set b' := suTwoFiveGraded.bottomShape.foldRatio L.modulus (.inr 0) (.inl j) with hb'
    have hwy := suTwoFiveGraded.wY_pos y
    have ea : ∀ z, suTwoFiveGraded.topShape.foldRatio L.modulus (.inl z) (.inr y) *
        suTwoFiveGraded.topShape.foldRatio L.modulus (.inl z) (.inr y) =
        ((suTwoFiveD * suTwoFiveGraded.wX z / suTwoFiveGraded.wY y : ℝ) : ℂ) := fun z => by
      rw [← hm]
      refine GradedSquare.sqrt_mul_sqrt_div ?_
      have := suTwoFiveGraded.wX_pos z
      have := L.modulus_pos
      positivity
    have eb : ∀ u, suTwoFiveGraded.bottomShape.foldRatio L.modulus (.inr 0) (.inl u) *
        suTwoFiveGraded.bottomShape.foldRatio L.modulus (.inr 0) (.inl u) =
        ((suTwoFiveD * suTwoFiveD / suTwoFiveGraded.wU u : ℝ) : ℂ) := fun u => by
      rw [← hm]
      refine (GradedSquare.sqrt_mul_sqrt_div ?_).trans (by simp [hm])
      have := suTwoFiveGraded.wU_pos u
      have := suTwoFiveGraded.wZ_pos 0
      have := L.modulus_pos
      positivity
    have hb0 : b ≠ 0 := GradedShape.foldRatio_ne_zero L.modulus_pos _ _
    have hb0' : b' ≠ 0 := GradedShape.foldRatio_ne_zero L.modulus_pos _ _
    have hprod : a / b * (a / b') * (a' / b' * (a' / b)) = a * a * (a' * a') /
        (b * b * (b' * b')) := by
      field_simp
    rw [ea x, ea x', eb i, eb j] at hprod
    have hwi := (suTwoFiveGraded.wU_pos i).ne'
    have hwj := (suTwoFiveGraded.wU_pos j).ne'
    have hwy' := hwy.ne'
    have hD : suTwoFiveD ≠ 0 := by linarith [suTwoFiveD_bounds.1]
    calc _ = (conj (s i) * s i) * (conj (s j) * s j) * (conj (κ x) * κ x) *
          (conj (κ x') * κ x') * (a / b * (a / b') * (a' / b' * (a' / b))) *
          ((suTwoFiveGraded.values V x i 0 y * conj (suTwoFiveGraded.values V x j 0 y) *
            (suTwoFiveGraded.values V x' j 0 y * conj (suTwoFiveGraded.values V x' i 0 y)))) *
          ((suTwoFiveGraded.wY y / L.modulus ^ 3 : ℝ) : ℂ) := by ring
      _ = _ := by
        rw [hs, hs, hκ, hκ, hprod, hm]
        push_cast
        field_simp
  rw [show E.proj (.inl i) 2 * F.proj (.inl x) 2 * E.proj (.inl j) 2 * F.proj (.inl x') 2 =
    E.proj (.inl i) 2 * (F.proj (.inl x) 2 * (E.proj (.inl j) 2 * F.proj (.inl x') 2)) by
      simp only [mul_assoc], hsum i, Finset.sum_mul, map_sum]
  simp only [suTwoFiveOverlap, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hsum j]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, ite_mul, zero_mul,
    mul_ite, mul_zero, apply_ite L.tr, map_zero]
  have key : ∀ y', suTwoFiveAdj i y = true → suTwoFiveAdj j y' = true →
      L.tr (v i y * star (v i y) * (F.proj (.inl x) 2 * (v j y' * star (v j y') *
        F.proj (.inl x') 2))) =
      L.tr ((star (v i y) * F.proj (.inl x) 2 * v j y') *
        (star (v j y') * F.proj (.inl x') 2 * v i y)) := fun y' _ _ => by
    rw [show v i y * star (v i y) * (F.proj (.inl x) 2 * (v j y' * star (v j y') *
      F.proj (.inl x') 2)) = v i y * (star (v i y) * F.proj (.inl x) 2 * v j y' *
        (star (v j y') * F.proj (.inl x') 2)) by simp only [mul_assoc], L.tr_mul_comm]
    simp only [mul_assoc]
  by_cases hi : suTwoFiveAdj i y = true
  · simp only [if_pos hi]
    rw [Finset.sum_eq_single y]
    · by_cases hj : suTwoFiveAdj j y = true
      · rw [if_pos hj, key y hi hj, hterm y hi hj]
      · rw [if_neg hj, show suTwoFiveGraded.values V x j 0 y = 0 from if_neg fun h => hj h.2.2.1]
        simp
    · intro y' _ hy
      split_ifs with hj
      · rw [key y' hi hj, hcut i j x y y' hi hj, if_neg (Ne.symm hy), zero_mul, map_zero]
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp [hi, show suTwoFiveGraded.values V x i 0 y = 0 from if_neg fun h => hi h.2.2.1]

/-- **The cells of a standard λ-lattice satisfy the equation.** -/
theorem suTwoFiveTurn_values (hst : L.IsStandard) (hm : L.modulus = suTwoFiveD)
    (V : VertFrame F E suTwoFiveGraded.sideShape) :
    suTwoFiveTurn (suTwoFiveGraded.values V) = 0 := by
  set W := suTwoFiveGraded.values V
  set P : Fin 3 → 𝔄 := fun x => F.proj (.inl x) 2 with hPdef
  set R : Fin 3 → 𝔄 := fun u => E.proj (.inl u) 2 with hRdef
  have hPm : ∀ x, P x ∈ L.alg 0 2 := fun x => F.proj_mem _ 2 (suTwoFive_at x).1
  have hRm : ∀ u, R u ∈ L.alg 1 3 := fun u => E.proj_mem _ 2 (suTwoFive_at u).2.1
  have hP0 : P 0 = L.e 1 := (suTwoFiveRow_levels (i := 0) F hm).2.1
  have hR0 : R 0 = L.e 2 := (suTwoFiveRow_levels (i := 1) E hm).2.1
  have hword : ∀ i x j x', L.tr (R i * P x * R j * P x') =
      suTwoFiveOverlap W i x j x' / (suTwoFiveD : ℂ) ^ 5 := suTwoFive_tr_word hm V
  have hd : (suTwoFiveD : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith [suTwoFiveD_bounds.1])
  -- the click of a branch in the basis of `A 1 3`
  have hclick : ∀ a, click L 1 2 (L.shift (P a)) = ∑ i, (suTwoFiveOverlap W i 0 0 a /
      (suTwoFiveGraded.wU i : ℂ) / suTwoFiveD) • R i := by
    intro a
    conv_lhs => rw [suTwoFiveRow_eq_sum (i := 1) E hm (click_mem 1 2 (L.shift (P a)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hw : (suTwoFiveGraded.wU i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (suTwoFiveGraded.wU_pos i).ne'
    rw [L.tr_mul_comm, tr_click_shift_mul (hPm a) (hRm i), tr_click_mul _ (hPm a),
      show L.asc 0 2 = P 0 * R 0 by rw [hP0, hR0]; simp [asc_succ],
      ← mul_assoc (R i), hword, E.tr_proj _ 2 (suTwoFive_at i).2.1, hm]
    simp only [Sum.elim_inl, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp
  funext x x'
  have horth : star (L.shift (P 1)) * L.shift (P 2) = 0 := by
    rw [← shift_star, ← shift_mul, show star (P 1) = P 1 from F.star_proj (suTwoFive_at 1).1]
    have h := F.ortho (.inl 1) (.inl 2) 2 (by decide) (suTwoFive_at 1).1 (suTwoFive_at 2).1 1
      (one_mem _)
    rw [mul_one] at h
    rw [show P 1 * P 2 = 0 from h, shift_zero]
  have he : ∀ a, L.shift (P a) * L.asc (0 + 1) 2 =
      click L 1 2 (L.shift (P a)) * L.e (0 + 2 + 1) := fun a =>
    (click_mul_e (i := 1) (k := 2) (by omega) (shift_mem (hPm a))).symm
  have h0 := cond_star_mul_mul_eq_zero hst 0 (k := 2) (by omega) (hPm x) (shift_mem (hPm 1))
    (click_mem 1 2 (L.shift (P 1))) (click_mem 1 2 (L.shift (P 2))) (he 1) (he 2) horth
  have h1 := congrArg (fun z => L.tr (z * P x')) h0
  simp only [zero_mul, map_zero, L.tr_cond_mul _ _ _ _ (hPm x')] at h1
  rw [hclick 1, hclick 2, star_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, map_sum] at h1
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, star_smul, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul] at h1
  simp only [show ∀ i, star (R i) = R i from fun i => E.star_proj (suTwoFive_at i).2.1,
    hword] at h1
  simp only [suTwoFiveTurn, Pi.zero_apply]
  refine mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 7 hd)) ?_
  rw [mul_zero]
  refine Eq.trans ?_ h1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.star_def, map_div₀, Complex.conj_ofReal]
  field_simp

end Frames

/-- **Uniqueness for the pair of graphs of the even part of `su(2)` at level five.** Two standard
λ-lattices whose graphs are matched with the square are isomorphic. -/
theorem suTwoFiveGraded_isomorphic {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅]
    [StarModule ℂ 𝔅] {L' : LambdaLattice 𝔅} (hst : L.IsStandard) (hst' : L'.IsStandard)
    {f : suTwoFiveGraded.topShape.V ≃ L.PrincipalVertex}
    {g : suTwoFiveGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : suTwoFiveGraded.topShape.V ≃ L'.PrincipalVertex}
    {g' : suTwoFiveGraded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L suTwoFiveGraded.topShape suTwoFiveGraded.bottomShape
      suTwoFiveGraded.sideShape f g)
    (h' : IsShapeMatching L' suTwoFiveGraded.topShape suTwoFiveGraded.bottomShape
      suTwoFiveGraded.sideShape f' g') : L.Isomorphic L' := by
  have hm := suTwoFive_modulus_eq (isRowShape_zero f h.depth_left h.adj_left h.wt_left)
  have hm' := suTwoFive_modulus_eq (isRowShape_zero f' h'.depth_left h'.adj_left h'.wt_left)
  obtain ⟨F, E, -, -, ⟨V⟩⟩ := h.exists_frames
  obtain ⟨F', E', -, -, ⟨V'⟩⟩ := h'.exists_frames
  exact suTwoFiveGraded.isomorphic_of_gaugeEq (hm.trans hm'.symm) (by decide) V V'
    (GradedSquare.Symmetry.refl suTwoFiveGraded)
    (suTwoFive_gaugeEq (suTwoFiveGraded.isBiunitary_values V)
      (suTwoFiveGraded.isBiunitary_values V') (suTwoFiveTurn_values hst hm V)
      (suTwoFiveTurn_values hst' hm' V'))

end SmallIndexSubfactors

end
