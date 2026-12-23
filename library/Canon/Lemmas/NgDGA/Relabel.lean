import Canon.Lemmas.NgDGA.Basic
import Canon.Lemmas.NgDGA.Swap
import Canon.Lemmas.NgDGA.Transport

/-!
# Renumbering the strands

A bijection of strands carries twists to twists, compatibly with composition, crossings and
scalings, and the differential algebra of a twist to that of the renumbered twist.
-/

namespace NgDGA

open Matrix

variable {R : Type*} [CommRing R] {ι κ : Type*}

/-- The ordered pairs renumbered by a map that keeps different strands different. -/
def pairMap (e : ι ≃ κ) (x : OffDiag ι) : OffDiag κ :=
  ⟨(e x.1.1, e x.1.2), e.injective.ne x.2⟩

/-- The generators renumbered. -/
def Gen.map (e : ι ≃ κ) : Gen ι → Gen κ
  | .a x => .a (pairMap e x)
  | .b x => .b (pairMap e x)
  | .c i j => .c (e i) (e j)
  | .d i j => .d (e i) (e j)
  | .e i j => .e (e i) (e j)
  | .f i j => .f (e i) (e j)

/-- Renumbering keeps degrees. -/
theorem Gen.deg_map (e : ι ≃ κ) (g : Gen ι) : (g.map e).deg = g.deg := by
  cases g <;> rfl

/-- Renumbering is a bijection of generators. -/
def Gen.equiv (e : ι ≃ κ) : Gen ι ≃ Gen κ where
  toFun := Gen.map e
  invFun := Gen.map e.symm
  left_inv g := by cases g <;> simp [Gen.map, pairMap]
  right_inv g := by cases g <;> simp [Gen.map, pairMap]

/-- A twist with its strands renumbered. -/
noncomputable def Twist.relabel (e : ι ≃ κ) (t : Twist R ι) : Twist R κ where
  φ := ((rename R (pairMap e)).comp t.φ).comp (rename R (pairMap e.symm))
  L := (t.L.map (rename R (pairMap e))).submatrix e.symm e.symm
  R' := (t.R'.map (rename R (pairMap e))).submatrix e.symm e.symm

/-- Renumbering the pairs back. -/
@[simp]
theorem pairMap_symm_comp (e : ι ≃ κ) : pairMap e.symm ∘ pairMap e = id := by
  ext x <;> simp [pairMap]

variable [Fintype ι] [Fintype κ]

/-- Renumbering respects composition. -/
theorem Twist.relabel_mul (e : ι ≃ κ) (g h : Twist R ι) :
    (g * h).relabel e = g.relabel e * h.relabel e := by
  refine Twist.ext ?_ ?_ ?_
  · ext x
    simp [Twist.relabel]
  · simp only [Twist.relabel, Twist.mul_L, Matrix.map_mul, Matrix.map_map, ← submatrix_map,
      submatrix_mul_equiv]
    congr 2
    ext i j
    simp
  · simp only [Twist.relabel, Twist.mul_R', Matrix.map_mul, Matrix.map_map, ← submatrix_map,
      submatrix_mul_equiv]
    congr 2
    ext i j
    simp

variable [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
/-- Renumbering keeps the identity. -/
theorem Twist.relabel_one (e : ι ≃ κ) : (1 : Twist R ι).relabel e = 1 := by
  refine Twist.ext ?_ ?_ ?_
  · ext x
    simp [Twist.relabel, pairMap]
  all_goals simp [Twist.relabel, Matrix.map_one, submatrix_one_equiv]

omit [Fintype ι] [Fintype κ] in
/-- Renumbering carries a crossing to a crossing. -/
theorem Twist.relabel_swapTwist (e : ι ≃ κ) {p q : ι} (hpq : p ≠ q) :
    (swapTwist R hpq).relabel e = swapTwist R (e.injective.ne hpq) := by
  have hswap : ∀ i, Equiv.swap (e p) (e q) i = e (Equiv.swap p q (e.symm i)) := fun i => by
    rw [e.injective.map_swap, Equiv.apply_symm_apply]
  refine Twist.ext ?_ ?_ ?_
  · ext ⟨⟨i, j⟩, hij⟩
    simp only [Twist.relabel, swapTwist, Function.comp_apply, AlgHom.comp_apply, rename_ι,
      FreeAlgebra.lift_ι_apply, swapVal, pairMap, e.symm_apply_eq]
    by_cases h1 : i = e p
    · subst h1
      by_cases h2 : j = e q
      · subst h2; simp [pairMap]
      · simp [h2, e.injective.ne hpq, pairMap, hswap, map_sub]
    · by_cases h2 : j = e p
      · subst h2
        by_cases h3 : i = e q
        · subst h3; simp [hpq.symm, pairMap]
        · simp [h1, h3, e.injective.ne hpq, pairMap, hswap, map_sub]
      · by_cases h3 : (i = e q ∧ j = e p) <;>
          simp_all [pairMap]
  all_goals
    ext i j
    simp only [Twist.relabel, swapTwist, submatrix_apply, Matrix.map_apply, swapMat, map_sub,
      apply_ite (rename R (pairMap e)), map_one, map_zero, rename_ι, pairMap, hswap,
      e.symm_apply_eq]

omit [Fintype ι] [Fintype κ] in
/-- Renumbering carries a scaling to a scaling. -/
theorem Twist.relabel_scaleTwist (e : ι ≃ κ) (v : ι → Rˣ) :
    (scaleTwist v).relabel e = scaleTwist (v ∘ e.symm) := by
  refine Twist.ext ?_ ?_ ?_
  · ext x
    simp [Twist.relabel, scaleTwist, pairMap]
  all_goals
    simp only [Twist.relabel, scaleTwist, Matrix.diagonal_map (map_zero _), AlgHom.commutes,
      submatrix_diagonal_equiv]
    rfl

/-- The differential of a renumbered twist is the renamed differential. -/
theorem Twist.dGen_relabel (e : ι ≃ κ) (t : Twist R ι) {w : Weight R ι} {w' : Weight R κ}
    (hα : ∀ i j, i ≠ j → w'.α (e i) (e j) = w.α i j)
    (hβ : ∀ i j, i ≠ j → w'.β (e i) (e j) = w.β i j) (hδ : w'.δ = w.δ) (hγ : w'.γ = w.γ)
    (g : Gen ι) :
    (t.relabel e).dGen w' (g.map e) = rename R (Gen.map e) (t.dGen w g) := by
  have hincl : ∀ x : CordAlg R ι, incl (rename R (pairMap e) x) =
      rename R (Gen.map e) (incl x) := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 p => simp [Gen.map]
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  have hA : w'.gA.submatrix e e = w.gA.map (rename R (Gen.map e)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Weight.gA, Weight.mA, hδ]
    · simp [Weight.gA, Weight.mA, weighted_ne _ _ _ h, weighted_ne _ _ _ (e.injective.ne h),
        hα i j h, Gen.map, pairMap]
  have hH : w'.gH.submatrix e e = w.gH.map (rename R (Gen.map e)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Weight.gH, Weight.mH, hγ]
    · simp [Weight.gH, Weight.mH, weighted_ne _ _ _ h, weighted_ne _ _ _ (e.injective.ne h),
        hβ i j h, Gen.map, pairMap]
  have hB : w'.gB.submatrix e e = w.gB.map (rename R (Gen.map e)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Weight.gB]
    · simp [Weight.gB, weighted_ne _ _ _ h, weighted_ne _ _ _ (e.injective.ne h),
        hα i j h, Gen.map, pairMap]
  have hBH : w'.gBH.submatrix e e = w.gBH.map (rename R (Gen.map e)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Weight.gBH]
    · simp [Weight.gBH, weighted_ne _ _ _ h, weighted_ne _ _ _ (e.injective.ne h),
        hβ i j h, Gen.map, pairMap]
  have hC : (gC : Matrix κ κ (Alg R κ)).submatrix e e = gC.map (rename R (Gen.map e)) := by
    ext i j; simp [gC, Gen.map]
  have hD : (gD : Matrix κ κ (Alg R κ)).submatrix e e = gD.map (rename R (Gen.map e)) := by
    ext i j; simp [gD, Gen.map]
  have hL : ((t.relabel e).L.map incl).submatrix e e =
      (t.L.map incl).map (rename R (Gen.map e)) := by
    ext i j; simp [Twist.relabel, hincl]
  have hR : ((t.relabel e).R'.map incl).submatrix e e =
      (t.R'.map incl).map (rename R (Gen.map e)) := by
    ext i j; simp [Twist.relabel, hincl]
  have hmul : ∀ M N : Matrix κ κ (Alg R κ),
      (M * N).submatrix e e = M.submatrix e e * N.submatrix e e :=
    fun M N => (submatrix_mul_equiv _ _ _ _ _).symm
  cases g with
  | a x => simp [Twist.dGen, Gen.map]
  | b x =>
    simp [Twist.dGen, Gen.map, Twist.relabel, map_sub, ← hincl, pairMap]
  | c i j =>
    show ((w'.gH - (t.relabel e).L.map incl * w'.gA).submatrix e e) i j =
      ((w.gH - t.L.map incl * w.gA).map (rename R (Gen.map e))) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← hH, ← hA, ← hL, ← hmul]; rfl
  | d i j =>
    show ((w'.gA - w'.gH * (t.relabel e).R'.map incl).submatrix e e) i j =
      ((w.gA - w.gH * t.R'.map incl).map (rename R (Gen.map e))) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← hH, ← hA, ← hR, ← hmul]; rfl
  | e i j =>
    show ((w'.gBH - gC - (t.relabel e).L.map incl * gD).submatrix e e) i j =
      ((w.gBH - gC - t.L.map incl * gD).map (rename R (Gen.map e))) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← hBH, ← hC,
      ← hD, ← hL, ← hmul]; rfl
  | f i j =>
    show ((w'.gB - gD - gC * (t.relabel e).R'.map incl).submatrix e e) i j =
      ((w.gB - gD - gC * t.R'.map incl).map (rename R (Gen.map e))) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← hB, ← hC,
      ← hD, ← hR, ← hmul]; rfl

end NgDGA
