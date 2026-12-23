import Canon.Lemmas.NgDGA.BraidRelations
import Canon.Lemmas.NgDGA.Transport
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Option

/-!
# A twist with one strand more

A twist on `ι` extends to the strands `Option ι`: the new strand `none` is left alone, and the
cords to and from it move by the two matrices. The weights of a stabilisation extend weights on
`ι` by constants on the new row and the new column.
-/

namespace NgDGA

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*}

/-- An old pair among the strands with one more. -/
def somePair (x : OffDiag ι) : OffDiag (Option ι) :=
  ⟨(some x.1.1, some x.1.2), (Option.some_injective ι).ne x.2⟩

/-- The cord from the new strand to an old one. -/
noncomputable def newRow (R : Type*) [CommRing R] (j : ι) : CordAlg R (Option ι) :=
  FreeAlgebra.ι R ⟨(none, some j), nofun⟩

/-- The cord from an old strand to the new one. -/
noncomputable def newCol (R : Type*) [CommRing R] (i : ι) : CordAlg R (Option ι) :=
  FreeAlgebra.ι R ⟨(some i, none), nofun⟩

/-- The matrix on the strands with one more that extends a matrix by the identity. -/
def optOne {S : Type*} [Zero S] [One S] (M : Matrix ι ι S) :
    Matrix (Option ι) (Option ι) S
  | some i, some j => M i j
  | some _, none => 0
  | none, some _ => 0
  | none, none => 1

/-- Extending by the identity commutes with maps preserving zero and one. -/
theorem optOne_map {S T : Type*} [Zero S] [One S] [Zero T] [One T] (M : Matrix ι ι S) (f : S → T)
    (h0 : f 0 = 0) (h1 : f 1 = 1) : (optOne M).map f = optOne (M.map f) := by
  ext (_ | i) (_ | j) <;> simp [optOne, h0, h1]

/-- Extending by the identity respects products. -/
theorem optOne_mul [Fintype ι] {S : Type*} [Semiring S] (M N : Matrix ι ι S) :
    optOne M * optOne N = optOne (M * N) := by
  ext (_ | i) (_ | j) <;> simp [optOne, Matrix.mul_apply, Fintype.sum_option]

/-- The extension of the identity is the identity. -/
theorem optOne_one [DecidableEq ι] {S : Type*} [Zero S] [One S] :
    optOne (1 : Matrix ι ι S) = 1 := by
  ext (_ | i) (_ | j) <;> simp [optOne, Matrix.one_apply]

variable [Fintype ι]

/-- The images of the cords under the extension of a twist. -/
noncomputable def Twist.extendVal (t : Twist R ι) : OffDiag (Option ι) → CordAlg R (Option ι)
  | ⟨(some i, some j), h⟩ =>
    rename R somePair (t.φ (FreeAlgebra.ι R ⟨(i, j), fun e => h (congrArg some e)⟩))
  | ⟨(some i, none), _⟩ => ∑ l, rename R somePair (t.L i l) * newCol R l
  | ⟨(none, some j), _⟩ => ∑ l, newRow R l * rename R somePair (t.R' l j)
  | ⟨(none, none), _⟩ => 0

/-- The twist on the strands with one more that leaves the new strand alone. -/
noncomputable def Twist.extend (t : Twist R ι) : Twist R (Option ι) where
  φ := FreeAlgebra.lift R t.extendVal
  L := optOne (t.L.map (rename R somePair))
  R' := optOne (t.R'.map (rename R somePair))

/-- The extension on the old cords. -/
@[simp]
theorem Twist.extend_φ_rename (t : Twist R ι) (x : CordAlg R ι) :
    t.extend.φ (rename R somePair x) = rename R somePair (t.φ x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [Twist.extend, Twist.extendVal, somePair]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The extension on a cord to the new strand. -/
theorem Twist.extend_φ_newCol (t : Twist R ι) (i : ι) :
    t.extend.φ (newCol R i) = ∑ l, rename R somePair (t.L i l) * newCol R l := by
  simp [Twist.extend, Twist.extendVal, newCol]

/-- The extension on a cord from the new strand. -/
theorem Twist.extend_φ_newRow (t : Twist R ι) (j : ι) :
    t.extend.φ (newRow R j) = ∑ l, newRow R l * rename R somePair (t.R' l j) := by
  simp [Twist.extend, Twist.extendVal, newRow]

/-- Extension respects composition. -/
theorem Twist.extend_mul (g h : Twist R ι) : (g * h).extend = g.extend * h.extend := by
  refine Twist.ext ?_ ?_ ?_
  · ext ⟨⟨a, b⟩, hab⟩
    rcases a with _ | i <;> rcases b with _ | j
    · exact absurd rfl hab
    · have e : (FreeAlgebra.ι R (⟨(none, some j), hab⟩ : OffDiag (Option ι))) = newRow R j := rfl
      simp only [Function.comp_apply, e, Twist.mul_φ, AlgHom.comp_apply, Twist.extend_φ_newRow,
        map_sum, map_mul, Twist.extend_φ_rename, Finset.sum_mul, Twist.mul_R', Matrix.mul_apply,
        Matrix.map_apply, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    · have e : (FreeAlgebra.ι R (⟨(some i, none), hab⟩ : OffDiag (Option ι))) = newCol R i := rfl
      simp only [Function.comp_apply, e, Twist.mul_φ, AlgHom.comp_apply, Twist.extend_φ_newCol,
        map_sum, map_mul, Twist.extend_φ_rename, Finset.sum_mul, Twist.mul_L, Matrix.mul_apply,
        Matrix.map_apply, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    · simp [Twist.extend, Twist.extendVal]
      exact (Twist.extend_φ_rename g _).symm
  all_goals
    simp only [Twist.extend, Twist.mul_L, Twist.mul_R', optOne_map _ _ (map_zero _) (map_one _)]
    rw [optOne_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    congr 2
    ext i j
    exact (Twist.extend_φ_rename g _).symm

variable [DecidableEq ι]

/-- The extension of the identity. -/
theorem Twist.extend_one : (1 : Twist R ι).extend = 1 := by
  refine Twist.ext ?_ ?_ ?_
  · ext ⟨⟨a, b⟩, hab⟩
    rcases a with _ | i <;> rcases b with _ | j
    · exact absurd rfl hab
    all_goals
      simp [Twist.extend, Twist.extendVal, somePair, Matrix.one_apply, newRow, newCol,
        apply_ite (rename R (somePair (ι := ι)))]
  all_goals simp [Twist.extend, Matrix.map_one, optOne_one]

/-- The extension of a crossing is the crossing of the same strands. -/
theorem Twist.extend_swapTwist {p q : ι} (hpq : p ≠ q) :
    (swapTwist R hpq).extend = swapTwist R ((Option.some_injective ι).ne hpq) := by
  have hswap : ∀ i, Equiv.swap (some p) (some q) (some i) = some (Equiv.swap p q i) :=
    fun i => ((Option.some_injective ι).map_swap p q i).symm
  have hnone : Equiv.swap (some p) (some q) (none : Option ι) = none :=
    Equiv.swap_apply_of_ne_of_ne nofun nofun
  refine Twist.ext ?_ ?_ ?_
  · ext ⟨⟨a, b⟩, hab⟩
    rcases a with _ | i <;> rcases b with _ | j
    · exact absurd rfl hab
    · simp only [Twist.extend, swapTwist, Function.comp_apply, FreeAlgebra.lift_ι_apply,
        Twist.extendVal, swapVal, swapMat, map_sub, apply_ite (rename R (somePair (ι := ι))),
        map_one, map_zero, rename_ι, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      simp only [show ∀ l, (j = Equiv.swap p q l) ↔ (l = Equiv.swap p q j) from fun l => by
        constructor <;> rintro rfl <;> simp]
      by_cases hj : j = p
      · subst hj
        simp [newRow, hswap, hnone, somePair]
      · simp [newRow, hj, hswap, hnone]
    · simp only [Twist.extend, swapTwist, Function.comp_apply, FreeAlgebra.lift_ι_apply,
        Twist.extendVal, swapVal, swapMat, map_sub, apply_ite (rename R (somePair (ι := ι))),
        map_one, map_zero, rename_ι, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      by_cases hi : i = p
      · subst hi
        simp [newCol, hpq, hswap, hnone, somePair]
      · simp [newCol, hi, hswap, hnone]
    · simp only [Twist.extend, swapTwist, Function.comp_apply, FreeAlgebra.lift_ι_apply,
        Twist.extendVal, swapVal]
      simp only [Option.some.injEq, hswap]
      split_ifs <;> simp_all [somePair]
  all_goals
    ext (_ | i) (_ | j) <;>
      simp only [Twist.extend, swapTwist, Matrix.map_apply, optOne, swapMat, hswap, hnone, map_sub,
        apply_ite (rename R (somePair (ι := ι))), map_one, map_zero, rename_ι, somePair] <;>
      simp

omit [DecidableEq ι] [Fintype ι] in
/-- The weights with one strand more: constants on the new row and the new column. -/
def Weight.extend (w : Weight R ι) (αr αc βr βc : R) : Weight R (Option ι) where
  α
    | some i, some j => w.α i j
    | some _, none => αc
    | none, _ => αr
  β
    | some i, some j => w.β i j
    | some _, none => βc
    | none, _ => βr
  δ := w.δ
  γ := w.γ

/-- The extension of a valid twist is valid for the extended weights. -/
theorem Twist.IsValid.extend {w : Weight R ι} {t : Twist R ι} (ht : t.IsValid w)
    (αr αc βr βc : R) : t.extend.IsValid (w.extend αr αc βr βc) := by
  have key : ∀ (α : ι → ι → R) (α' : Option ι → Option ι → R) (δ r c : R),
      (∀ i j, α' (some i) (some j) = α i j) → (∀ i, α' (some i) none = c) →
      (∀ j, α' none (some j) = r) →
      (weighted α δ (FreeAlgebra.ι R)).map t.φ =
        t.L * weighted α δ (FreeAlgebra.ι R) * t.R' →
      (weighted α' δ (FreeAlgebra.ι R)).map t.extend.φ =
        t.extend.L * weighted α' δ (FreeAlgebra.ι R) * t.extend.R' := by
    intro α α' δ r c h1 h2 h3 h
    have hW : ∀ i j, weighted α' δ (FreeAlgebra.ι R) (some i) (some j) =
        rename R somePair (weighted α δ (FreeAlgebra.ι R) i j) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [weighted_ne _ _ _ hij, weighted_ne _ _ _ ((Option.some_injective ι).ne hij), h1,
          somePair]
    have hcol : ∀ i, weighted α' δ (FreeAlgebra.ι R) (some i) none = c • newCol R i :=
      fun i => by simp [weighted_ne, h2, newCol]
    have hrow : ∀ j, weighted α' δ (FreeAlgebra.ι R) none (some j) = r • newRow R j :=
      fun j => by simp [weighted_ne, h3, newRow]
    ext (_ | i) (_ | j)
    · simp [Matrix.mul_apply, Fintype.sum_option, Twist.extend, optOne]
    · simp [Matrix.mul_apply, Fintype.sum_option, Twist.extend_φ_newRow, hrow, Finset.smul_sum]
      simp [Twist.extend, optOne]
    · simp [Matrix.mul_apply, Fintype.sum_option, Twist.extend_φ_newCol, hcol, Finset.smul_sum]
      simp [Twist.extend, optOne]
    · have := congrFun (congrFun h i) j
      simp only [Matrix.map_apply] at this
      rw [Matrix.map_apply, hW, t.extend_φ_rename, this]
      simp [Matrix.mul_apply, Fintype.sum_option, map_sum, Twist.extend, optOne, hW]
  exact ⟨key w.α _ w.δ αr αc (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) ht.mapA,
    key w.β _ w.γ βr βc (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) ht.mapH⟩

end NgDGA
