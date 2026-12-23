import Canon.Lemmas.SmallIndexSubfactors.Duality.Click
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Fourier
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.FrameGeneration
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.GradedSquare

/-!
# The clicks at a hub of depth one

Let one vertex of depth one in each row of a square be joined to all even vertices. The traces
of alternating products of the minimal projections of `A 0 2` and `A 1 3` are then sums over the
cells above the two hubs, so they determine the clicks of the minimal projections of `A 0 2`. In a
standard lattice the clicks of orthogonal projections have orthogonal supports over `A 0 2`, which
gives a bilinear equation in those cells.

## Main definitions

* `FarTopology.Subfactor.Hub`: the two hubs.
* `FarTopology.Subfactor.Hub.overlap`, `FarTopology.Subfactor.Hub.turn`: the trace of a word of
  four projections and the equation, both invariant under gauge.

## Main results

* `FarTopology.Subfactor.Hub.tr_word`: the traces.
* `FarTopology.Subfactor.Hub.turn_values`: the equation for a standard lattice.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z] [DecidableEq U]

/-- A vertex of depth one in each row, joined to all even vertices on either side. -/
structure Hub (S : GradedSquare X Y Z U) where
  /-- The hub of the row `0`. -/
  y₀ : Y
  /-- The hub of the row `1`. -/
  z₀ : Z
  wZ_z₀ : S.wZ z₀ = S.wY y₀
  top_y₀ : ∀ x, S.top x y₀
  left_z₀ : ∀ x, S.left x z₀
  bottom_z₀ : ∀ u, S.bottom z₀ u

namespace Hub

variable {S : GradedSquare X Y Z U} (K : Hub S)

/-- The trace, times `d ^ 5`, of the product of the projections `i`, `j` of the row `1` and `x`,
`x'` of the row `0` in the order `i, x, j, x'`, in terms of the cells. -/
def overlap (W : Cells X Y Z U) (i : U) (x : X) (j : U) (x' : X) : ℂ :=
  ((S.wU i * S.wX x * S.wU j * S.wX x' : ℝ) : ℂ) *
    ∑ y, ((S.wY y)⁻¹ : ℂ) *
      (W x i K.z₀ y * conj (W x j K.z₀ y) * (W x' j K.z₀ y * conj (W x' i K.z₀ y)))

/-- The expectation of `x` between the clicks of `a` and `b`, paired with `x'`. -/
def turn (W : Cells X Y Z U) (a b x x' : X) : ℂ :=
  ∑ i, ∑ j, conj (K.overlap W i S.x₀ S.u₀ a / (S.wU i : ℂ)) *
    (K.overlap W j S.x₀ S.u₀ b / (S.wU j : ℂ)) * K.overlap W i x j x'

omit [Fintype X] [Fintype Z] [Fintype U] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  [DecidableEq U] in
/-- The overlaps are invariant under gauge. -/
theorem overlap_act (g : Edge X Y Z U → Circle) (W : Cells X Y Z U) (i : U) (x : X) (j : U)
    (x' : X) : K.overlap (act g W) i x j x' = K.overlap W i x j x' := by
  simp only [overlap]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  simp only [act, phase, Circle.coe_mul, map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  field_simp

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  [DecidableEq U] in
/-- The equation is invariant under gauge. -/
theorem turn_act (g : Edge X Y Z U → Circle) (W : Cells X Y Z U) (a b x x' : X) :
    K.turn (act g W) a b x x' = K.turn W a b x x' := by
  simp only [turn, overlap_act]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {F : RowFrame L 0 S.topShape} {E : RowFrame L 1 S.bottomShape}

include K in
/-- Every even vertex occurs at the level two. -/
private theorem at_two :
    (∀ x, S.topShape.At (.inl x) 2) ∧ ∀ u, S.bottomShape.At (.inl u) 2 := by
  refine ⟨fun x => ?_, fun u => ?_⟩
  · have h₀ := S.dist_top _ _ (K.top_y₀ S.x₀)
    have h := S.dist_top _ _ (K.top_y₀ x)
    have := S.even_dX x
    rw [S.dX_base] at h₀
    simp only [GradedShape.At, Sum.elim_inl]
    omega
  · have h₀ := S.dist_bottom _ _ (K.bottom_z₀ S.u₀)
    have h := S.dist_bottom _ _ (K.bottom_z₀ u)
    have := S.even_dU u
    rw [S.dU_base] at h₀
    simp only [GradedShape.At, Sum.elim_inl]
    omega

include K in
/-- An odd vertex above the hub of the row `1` occurs at the level three. -/
private theorem at_three {y : Y} {u : U} (h : S.right y u) : S.topShape.At (.inr y) 3 :=
  S.sideShape.at_succ (show S.sideShape.vadj (Sum.inr y) (Sum.inl u) from h) (K.at_two.2 u)

/-- The hubs occur at the level one. -/
private theorem at_one :
    S.topShape.At (.inr K.y₀) 1 ∧ S.bottomShape.At (.inr K.z₀) 1 :=
  ⟨GradedShape.at_base.succ (show S.topShape.adj (.inl S.x₀) (.inr K.y₀) from K.top_y₀ _),
    GradedShape.at_base.succ (show S.bottomShape.adj (.inl S.u₀) (.inr K.z₀) from K.bottom_z₀ _)⟩

variable (hm : L.modulus = S.wY K.y₀)
include hm

omit [Fintype Z] [Fintype U] [DecidableEq Z] [DecidableEq U] in
/-- The first two levels of the row `0`. -/
private theorem top_levels (F : RowFrame L 0 S.topShape) :
    F.proj (.inl S.x₀) 2 = L.e 1 ∧ ∀ a ∈ L.alg 0 2,
      a = ∑ x : X, (L.tr (F.proj (.inl x) 2 * a) / L.tr (F.proj (.inl x) 2)) •
        F.proj (.inl x) 2 := by
  have hv : S.topShape.adj S.topShape.base (.inr K.y₀) := K.top_y₀ _
  refine ⟨?_, fun a ha => ?_⟩
  · change F.proj S.topShape.base (0 + 2) = _
    rw [F.proj_succ_succ _ 0 GradedShape.at_base, F.proj_base, one_mul]
  · have h := F.eq_sum_smul_proj (v := .inr K.y₀) hv hm.symm ha
    rw [Fintype.sum_sum_type] at h
    simpa [GradedSquare.crossRel, K.top_y₀] using h

/-- The first two levels of the row `1`. -/
private theorem bottom_levels (E : RowFrame L 1 S.bottomShape) :
    E.proj (.inl S.u₀) 2 = L.e 2 ∧
      (∀ u, ∃ c : ℂ, star c * c = 1 ∧
        E.hop (.inr K.z₀) (.inl u) 1 = c • E.proj (.inl u) 2) ∧
      ∀ a ∈ L.alg 1 3, a = ∑ u : U, (L.tr (E.proj (.inl u) 2 * a) /
        L.tr (E.proj (.inl u) 2)) • E.proj (.inl u) 2 := by
  have hv : S.bottomShape.adj S.bottomShape.base (.inr K.z₀) := K.bottom_z₀ _
  have hw : S.bottomShape.weight (.inr K.z₀) = L.modulus := K.wZ_z₀.trans hm.symm
  have h1 := E.proj_one_eq_one hv hw
  refine ⟨?_, fun u => E.exists_hop_eq_smul K.at_one.2 (K.bottom_z₀ u) (by rw [h1, one_mul]),
    fun a ha => ?_⟩
  · change E.proj S.bottomShape.base (0 + 2) = _
    rw [E.proj_succ_succ _ 0 GradedShape.at_base, E.proj_base, one_mul]
  · have h := E.eq_sum_smul_proj (v := .inr K.z₀) hv hw ha
    rw [Fintype.sum_sum_type] at h
    simpa [GradedSquare.crossRel, K.bottom_z₀] using h

omit hm in
/-- A cell on top of the hub from the values. -/
private theorem top_cell (V : VertFrame F E S.sideShape) (x : X) (y : Y) (u : U) :
    V.cell (.inl x) (.inr y) (.inr K.z₀) (.inl u) = conj (S.values V x u K.z₀ y) *
      (S.topShape.foldRatio L.modulus (.inl x) (.inr y) /
        S.bottomShape.foldRatio L.modulus (.inr K.z₀) (.inl u)) := by
  by_cases hc : S.IsCell x u K.z₀ y
  · have hG := GradedShape.foldRatio_ne_zero (G := S.topShape) L.modulus_pos (.inl x) (.inr y)
    have hH := GradedShape.foldRatio_ne_zero (G := S.bottomShape) L.modulus_pos
      (.inr K.z₀) (.inl u)
    rw [S.values_eq V hc, map_mul, map_div₀, Complex.conj_conj,
      show conj (S.bottomShape.foldRatio L.modulus (.inr K.z₀) (.inl u)) = _ from
        GradedShape.star_foldRatio L.modulus _ _,
      show conj (S.topShape.foldRatio L.modulus (.inl x) (.inr y)) = _ from
        GradedShape.star_foldRatio L.modulus _ _]
    field_simp
  · have h1 : ¬ S.sideShape.IsSquare (.inr y : X ⊕ Y) (.inl x) (.inl u : U ⊕ Z) (.inr K.z₀) :=
      fun h => hc ((S.isSquare_iff).1 h)
    rw [show S.values V x u K.z₀ y = 0 from if_neg h1, map_zero, zero_mul]
    exact if_neg fun h => h1 h.flip

/-- The vertical edges above the hub, cut by the projections of `A 0 2`. -/
private theorem exists_proj_mul_vert (V : VertFrame F E S.sideShape) :
    ∃ (s : U → ℂ) (κ : X → ℂ), (∀ u, conj (s u) * s u = 1) ∧ (∀ x, conj (κ x) * κ x = 1) ∧
      ∀ x y u, S.right y u = true →
        F.proj (.inl x) 2 * V.vert (.inr y) (.inl u) 2 =
          (conj (s u) * V.cell (.inl x) (.inr y) (.inr K.z₀) (.inl u) * κ x) •
            F.hop (.inl x) (.inr y) 2 := by
  have hat := K.at_two
  choose s hs hsE using (K.bottom_levels hm E).2.1
  have hv : ∀ x, ∃ r : ℂ, conj r * r = 1 ∧
      V.vert (.inl x) (.inr K.z₀) 1 = r • F.proj (.inl x) 2 := by
    intro x
    have hx : S.sideShape.vadj (.inl x) (.inr K.z₀) := K.left_z₀ x
    have hz := K.at_one.2
    have h := (K.top_levels hm F).2 _ (V.vert_mem _ _ 1 hx hz)
    have h' := congrArg (· * F.proj (.inl x) 2) h
    simp only [Finset.sum_mul, smul_mul_assoc] at h'
    rw [V.vert_mul_proj hx hz, Finset.sum_eq_single x (fun b _ hb => by
      have h0 := F.ortho (.inl b) (.inl x) 2 (fun e => hb (Sum.inl.inj e)) (hat.1 b) (hat.1 x) 1
        (one_mem _)
      rw [mul_one] at h0
      rw [h0, smul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      F.proj_mul_proj (hat.1 x)] at h'
    refine ⟨_, ?_, h'⟩
    set r : ℂ := L.tr (F.proj (.inl x) 2 * V.vert (.inl x) (.inr K.z₀) 1) /
      L.tr (F.proj (.inl x) 2)
    have h1 := congrArg L.tr (V.star_vert_mul_vert _ _ 1 hx hz)
    rw [h', star_smul, smul_mul_smul_comm, F.star_proj (hat.1 x), F.proj_mul_proj (hat.1 x),
      map_smul, smul_eq_mul] at h1
    exact mul_right_cancel₀ (F.tr_proj_ne_zero (hat.1 x)) (h1.trans (one_mul _).symm)
  choose κ hκ hκV using hv
  refine ⟨s, κ, hs, hκ, fun x y u huy => ?_⟩
  have hzu : S.bottomShape.adj (.inr K.z₀) (.inl u) := K.bottom_z₀ u
  have hyu : S.sideShape.vadj (.inr y) (.inl u) := huy
  have hsum := V.hop_mul_vert_eq_sum (j := 1) (c := .inr K.z₀) K.at_one.2 hzu hyu
  rw [hsE u, smul_mul_assoc, V.proj_mul_vert _ _ 2 hyu (hat.2 u),
    Fintype.sum_sum_type] at hsum
  rw [add_comm, Finset.sum_eq_zero fun a _ => if_neg fun h => Bool.false_ne_true h.1,
    zero_add] at hsum
  have h2 := congrArg (conj (s u) • ·) hsum
  simp only [smul_smul, show conj (s u) * s u = 1 from hs u, one_smul] at h2
  rw [h2, Finset.smul_sum, Finset.mul_sum, Finset.sum_eq_single x]
  · by_cases hxy : S.topShape.adj (.inl x) (.inr y)
    · rw [if_pos ⟨K.left_z₀ x, hxy⟩, hκV,
        V.cellAt_eq_cell ⟨hxy, hzu, K.left_z₀ x, hyu⟩ K.at_one.2]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc,
        F.proj_mul_hop _ _ 2 hxy (hat.1 x)]
    · rw [if_neg fun h => hxy h.2, smul_zero, mul_zero,
        show V.cell (.inl x) (.inr y) (.inr K.z₀) (.inl u) = 0 from if_neg fun h => hxy h.1,
        mul_zero, zero_mul, zero_smul]
  · intro b _ hb
    have h0 := F.ortho (.inl x) (.inl b) 2 (fun e => hb (Sum.inl.inj e).symm) (hat.1 x)
      (hat.1 b) 1 (one_mem _)
    rw [mul_one] at h0
    split_ifs
    · rw [hκV]
      simp only [smul_mul_assoc, mul_smul_comm, ← mul_assoc, h0, zero_mul, smul_zero]
    · rw [smul_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The traces of alternating products of the two second levels are the overlaps.** -/
theorem tr_word (V : VertFrame F E S.sideShape) (i : U) (x : X) (j : U) (x' : X) :
    L.tr (E.proj (.inl i) 2 * F.proj (.inl x) 2 * E.proj (.inl j) 2 * F.proj (.inl x') 2) =
      K.overlap (S.values V) i x j x' / (L.modulus : ℂ) ^ 5 := by
  obtain ⟨s, κ, hs, hκ, hP⟩ := exists_proj_mul_vert K hm V
  have hat := K.at_two
  set v : U → Y → 𝔄 := fun u y => V.vert (.inr y) (.inl u) 2 with hvdef
  set α : X → Y → U → ℂ :=
    fun x y u => conj (s u) * V.cell (.inl x) (.inr y) (.inr K.z₀) (.inl u) * κ x with hα
  have hsum : ∀ u, E.proj (.inl u) 2 =
      ∑ y, (if S.right y u = true then v u y * star (v u y) else 0) := by
    intro u
    rw [← V.sum_vert _ 2 (hat.2 u), Fintype.sum_sum_type,
      Finset.sum_eq_zero fun a _ => if_neg
        (fun h : S.sideShape.vadj (.inl a) (.inl u) => Bool.false_ne_true h), zero_add]
    rfl
  have hcut : ∀ u u' x y y', S.right y u = true → S.right y' u' = true →
      star (v u y) * F.proj (.inl x) 2 * v u' y' =
        if y = y' then (conj (α x y u) * α x y u') • F.proj (.inr y) 3 else 0 := by
    intro u u' x y y' hu hu'
    have hx := hat.1 x
    rw [show star (v u y) * F.proj (.inl x) 2 * v u' y' =
      star (F.proj (.inl x) 2 * v u y) * (F.proj (.inl x) 2 * v u' y') by
        rw [star_mul, F.star_proj hx, mul_assoc (star (v u y)) (F.proj (.inl x) 2)
          (F.proj (.inl x) 2 * v u' y'), ← mul_assoc (F.proj (.inl x) 2) (F.proj (.inl x) 2),
          F.proj_mul_proj hx, ← mul_assoc],
      hP x y u hu, hP x y' u' hu', star_smul, smul_mul_smul_comm]
    by_cases hxy : S.topShape.adj (.inl x) (.inr y)
    · split_ifs with hyy
      · subst hyy
        rw [F.star_hop_mul_hop _ _ 2 hxy hx]
        rfl
      · by_cases hxy' : S.topShape.adj (.inl x) (.inr y')
        · rw [F.star_hop_mul_hop_ne hxy hxy' (fun e => hyy (Sum.inr.inj e)) hx, smul_zero]
        · rw [show V.cell (.inl x) (.inr y') (.inr K.z₀) (.inl u') = 0 from
            if_neg fun h => hxy' h.1]
          simp
    · rw [show V.cell (.inl x) (.inr y) (.inr K.z₀) (.inl u) = 0 from if_neg fun h => hxy h.1]
      simp [hα,
        show V.cell (.inl x) (.inr y) (.inr K.z₀) (.inl u) = 0 from if_neg fun h => hxy h.1]
  have hterm : ∀ y, S.right y i = true → S.right y j = true →
      L.tr ((star (v i y) * F.proj (.inl x) 2 * v j y) *
        (star (v j y) * F.proj (.inl x') 2 * v i y)) =
      ((S.wU i * S.wX x * S.wU j * S.wX x' : ℝ) : ℂ) * (((S.wY y)⁻¹ : ℂ) *
        (S.values V x i K.z₀ y * conj (S.values V x j K.z₀ y) *
          (S.values V x' j K.z₀ y * conj (S.values V x' i K.z₀ y)))) /
        (L.modulus : ℂ) ^ 5 := by
    intro y hi hj
    rw [hcut i j x y y hi hj, hcut j i x' y y hj hi, if_pos rfl, if_pos rfl, smul_mul_smul_comm,
      F.proj_mul_proj (K.at_three hi), map_smul, smul_eq_mul,
      F.tr_proj _ 3 (K.at_three hi)]
    simp only [hα, K.top_cell, map_mul, map_div₀, Complex.conj_conj,
      show ∀ a b, conj (S.topShape.foldRatio L.modulus a b) =
        S.topShape.foldRatio L.modulus a b from GradedShape.star_foldRatio _,
      show ∀ a b, conj (S.bottomShape.foldRatio L.modulus a b) =
        S.bottomShape.foldRatio L.modulus a b from GradedShape.star_foldRatio _,
      Sum.elim_inr]
    set a := S.topShape.foldRatio L.modulus (.inl x) (.inr y) with ha
    set a' := S.topShape.foldRatio L.modulus (.inl x') (.inr y) with ha'
    set b := S.bottomShape.foldRatio L.modulus (.inr K.z₀) (.inl i) with hb
    set b' := S.bottomShape.foldRatio L.modulus (.inr K.z₀) (.inl j) with hb'
    have hwy := S.wY_pos y
    have ea : ∀ z, S.topShape.foldRatio L.modulus (.inl z) (.inr y) *
        S.topShape.foldRatio L.modulus (.inl z) (.inr y) =
        ((L.modulus * S.wX z / S.wY y : ℝ) : ℂ) := fun z => by
      refine GradedSquare.sqrt_mul_sqrt_div ?_
      have := S.wX_pos z
      have := L.modulus_pos
      positivity
    have eb : ∀ u, S.bottomShape.foldRatio L.modulus (.inr K.z₀) (.inl u) *
        S.bottomShape.foldRatio L.modulus (.inr K.z₀) (.inl u) =
        ((L.modulus * L.modulus / S.wU u : ℝ) : ℂ) := fun u => by
      refine (GradedSquare.sqrt_mul_sqrt_div ?_).trans (by simp [K.wZ_z₀, hm])
      have := S.wU_pos u
      have := S.wZ_pos K.z₀
      have := L.modulus_pos
      positivity
    have hb0 : b ≠ 0 := GradedShape.foldRatio_ne_zero L.modulus_pos _ _
    have hb0' : b' ≠ 0 := GradedShape.foldRatio_ne_zero L.modulus_pos _ _
    have hprod : a / b * (a / b') * (a' / b' * (a' / b)) = a * a * (a' * a') /
        (b * b * (b' * b')) := by
      field_simp
    rw [ea x, ea x', eb i, eb j] at hprod
    have hwi := (S.wU_pos i).ne'
    have hwj := (S.wU_pos j).ne'
    have hwy' := hwy.ne'
    have hD : L.modulus ≠ 0 := L.modulus_pos.ne'
    calc _ = (conj (s i) * s i) * (conj (s j) * s j) * (conj (κ x) * κ x) *
          (conj (κ x') * κ x') * (a / b * (a / b') * (a' / b' * (a' / b))) *
          ((S.values V x i K.z₀ y * conj (S.values V x j K.z₀ y) *
            (S.values V x' j K.z₀ y * conj (S.values V x' i K.z₀ y)))) *
          ((S.wY y / L.modulus ^ 3 : ℝ) : ℂ) := by ring
      _ = _ := by
        rw [hs, hs, hκ, hκ, hprod]
        push_cast
        field_simp
  rw [show E.proj (.inl i) 2 * F.proj (.inl x) 2 * E.proj (.inl j) 2 * F.proj (.inl x') 2 =
    E.proj (.inl i) 2 * (F.proj (.inl x) 2 * (E.proj (.inl j) 2 * F.proj (.inl x') 2)) by
      simp only [mul_assoc], hsum i, Finset.sum_mul, map_sum]
  simp only [overlap, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hsum j]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, ite_mul, zero_mul,
    mul_ite, mul_zero, apply_ite L.tr, map_zero]
  have key : ∀ y', L.tr (v i y * star (v i y) * (F.proj (.inl x) 2 * (v j y' * star (v j y') *
        F.proj (.inl x') 2))) =
      L.tr ((star (v i y) * F.proj (.inl x) 2 * v j y') *
        (star (v j y') * F.proj (.inl x') 2 * v i y)) := fun y' => by
    rw [show v i y * star (v i y) * (F.proj (.inl x) 2 * (v j y' * star (v j y') *
      F.proj (.inl x') 2)) = v i y * (star (v i y) * F.proj (.inl x) 2 * v j y' *
        (star (v j y') * F.proj (.inl x') 2)) by simp only [mul_assoc], L.tr_mul_comm]
    simp only [mul_assoc]
  by_cases hi : S.right y i = true
  · simp only [if_pos hi]
    rw [Finset.sum_eq_single y]
    · by_cases hj : S.right y j = true
      · rw [if_pos hj, key y, hterm y hi hj]
      · rw [if_neg hj, show S.values V x j K.z₀ y = 0 from if_neg fun h => hj h.2.2.1]
        simp
    · intro y' _ hy
      split_ifs with hj
      · rw [key y', hcut i j x y y' hi hj, if_neg (Ne.symm hy), zero_mul, map_zero]
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp [hi, show S.values V x i K.z₀ y = 0 from if_neg fun h => hi h.2.2.1]

/-- **The cells of a standard λ-lattice satisfy the equation.** -/
theorem turn_values (hst : L.IsStandard) (V : VertFrame F E S.sideShape) {a b : X} (hab : a ≠ b)
    (x x' : X) : K.turn (S.values V) a b x x' = 0 := by
  set W := S.values V
  have hat := K.at_two
  set P : X → 𝔄 := fun x => F.proj (.inl x) 2 with hPdef
  set R : U → 𝔄 := fun u => E.proj (.inl u) 2 with hRdef
  have hPm : ∀ x, P x ∈ L.alg 0 2 := fun x => F.proj_mem _ 2 (hat.1 x)
  have hRm : ∀ u, R u ∈ L.alg 1 3 := fun u => E.proj_mem _ 2 (hat.2 u)
  have hP0 : P S.x₀ = L.e 1 := (K.top_levels hm F).1
  have hR0 : R S.u₀ = L.e 2 := (K.bottom_levels hm E).1
  have hword : ∀ i x j x', L.tr (R i * P x * R j * P x') =
      K.overlap W i x j x' / (L.modulus : ℂ) ^ 5 := K.tr_word hm V
  have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  -- the click of a projection in the basis of `A 1 3`
  have hclick : ∀ a, click L 1 2 (L.shift (P a)) =
      ∑ i, (K.overlap W i S.x₀ S.u₀ a / (S.wU i : ℂ) / L.modulus) • R i := by
    intro a
    conv_lhs => rw [(K.bottom_levels hm E).2.2 _ (click_mem 1 2 (L.shift (P a)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hw : (S.wU i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (S.wU_pos i).ne'
    rw [L.tr_mul_comm, tr_click_shift_mul (hPm a) (hRm i), tr_click_mul _ (hPm a),
      show L.asc 0 2 = P S.x₀ * R S.u₀ by rw [hP0, hR0]; simp [asc_succ],
      ← mul_assoc (R i), hword, E.tr_proj _ 2 (hat.2 i)]
    simp only [Sum.elim_inl, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp
  have horth : star (L.shift (P a)) * L.shift (P b) = 0 := by
    rw [← shift_star, ← shift_mul, show star (P a) = P a from F.star_proj (hat.1 a)]
    have h := F.ortho (.inl a) (.inl b) 2 (fun e => hab (Sum.inl.inj e)) (hat.1 a) (hat.1 b) 1
      (one_mem _)
    rw [mul_one] at h
    rw [show P a * P b = 0 from h, shift_zero]
  have he : ∀ a, L.shift (P a) * L.asc (0 + 1) 2 =
      click L 1 2 (L.shift (P a)) * L.e (0 + 2 + 1) := fun a =>
    (click_mul_e (i := 1) (k := 2) (by omega) (shift_mem (hPm a))).symm
  have h0 := cond_star_mul_mul_eq_zero hst 0 (k := 2) (by omega) (hPm x) (shift_mem (hPm a))
    (click_mem 1 2 (L.shift (P a))) (click_mem 1 2 (L.shift (P b))) (he a) (he b) horth
  have h1 := congrArg (fun z => L.tr (z * P x')) h0
  simp only [zero_mul, map_zero, L.tr_cond_mul _ _ _ _ (hPm x')] at h1
  rw [hclick a, hclick b, star_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, map_sum] at h1
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, star_smul, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul] at h1
  simp only [show ∀ i, star (R i) = R i from fun i => E.star_proj (hat.2 i), hword] at h1
  simp only [turn]
  refine mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 7 hd)) ?_
  rw [mul_zero]
  refine Eq.trans ?_ h1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.star_def, map_div₀, Complex.conj_ofReal]
  field_simp

end Hub

end FarTopology.Subfactor

end
