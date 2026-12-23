import Canon.Lemmas.Soergel.Invariance

/-!
# Complexes that absorb a crossing by a shift of the internal degree

A complex `X` of graded bimodules has a descent along the transposition `s` of the variables
`x_i`, `x_j` when a right linear operator `D` of degree `-2` on it, with square zero, commutes
with the differential and obeys the Leibniz rule of the divided difference,
`D (x_p m) = x_{s p} (D m) + ∂(x_p) m`.  The complexes `R ⊗_{R^s} Y` are of this kind.

For such a complex the multiplication map `(R ⊗_{R^s} R) ⊗ X → X` of the crossing has a section
that is linear on both sides, and its kernel is a copy of `X` with the left action twisted by `s`;
the involution `m ↦ m - (x_i - x_j) D m` removes the twist.  So the Rouquier complexes of the two
crossings act on `X` as shifts of the internal degree alone, by `1` and by `-1`.

## Main results

* `Soergel.BimoduleComplex.IsDescent`: the predicate.
* `Soergel.BimoduleComplex.IsDescent.htpyEquiv_Fp`, `htpyEquiv_Fm`: the two models.
* `Soergel.BimoduleComplex.IsDescent.htpyEquiv_positiveEH_tensor`,
  `htpyEquiv_negativeEH_tensor`: the tensor products with the two crossings.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The operator `D` is a descent of `X` along the transposition of `x_i` and `x_j`: a right
linear map of bidegree `(-2, 0)` with square zero that commutes with the differential and obeys
the Leibniz rule of the divided difference. -/
structure IsDescent (i j : Fin n) (X : BimoduleComplex k n) (D : X.carrier →ₗ[k] X.carrier) :
    Prop where
  isRHom : IsRHom X X (-2) 0 D
  leibniz : ∀ p m, D (X.xl p m) = X.xl (Equiv.swap i j p) (D m) + eps k i j p • m
  d : ∀ m, D (X.d m) = X.d (D m)
  sq : ∀ m, D (D m) = 0

namespace IsDescent

variable {i j : Fin n} {X : BimoduleComplex k n} {D : X.carrier →ₗ[k] X.carrier}

/-- The descent operator past the left multiplication by the first variable. -/
theorem xl_left (h : IsDescent i j X D) (hij : i ≠ j) (m : X.carrier) :
    D (X.xl i m) = X.xl j (D m) + m := by
  rw [h.leibniz, Equiv.swap_apply_left, eps_left hij, one_smul]

/-- The descent operator past the left multiplication by the second variable. -/
theorem xl_right (h : IsDescent i j X D) (hij : i ≠ j) (m : X.carrier) :
    D (X.xl j m) = X.xl i (D m) - m := by
  rw [h.leibniz, Equiv.swap_apply_right, eps_right hij, neg_smul, one_smul, sub_eq_add_neg]

/-- The descent operator commutes with the left multiplication by the other variables. -/
theorem xl_of_ne (h : IsDescent i j X D) {p : Fin n} (hi : p ≠ i) (hj : p ≠ j) (m : X.carrier) :
    D (X.xl p m) = X.xl p (D m) := by
  rw [h.leibniz, Equiv.swap_apply_of_ne_of_ne hi hj, eps_of_ne hi hj, zero_smul, add_zero]

/-- The involution `m ↦ m - (x_i - x_j) D m`, which exchanges the left actions of `x_i` and
`x_j`. -/
def untwist (i j : Fin n) (D : X.carrier →ₗ[k] X.carrier) : X.carrier →ₗ[k] X.carrier :=
  LinearMap.id - (X.xl i - X.xl j) ∘ₗ D

/-- The value of the involution. -/
theorem untwist_apply (m : X.carrier) :
    untwist i j D m = m - (X.xl i (D m) - X.xl j (D m)) := rfl

/-- The involution is right linear of bidegree `(0, 0)`. -/
theorem untwist_isRHom (h : IsDescent i j X D) : IsRHom X X 0 0 (untwist i j D) :=
  (IsRHom.id X).sub
    ((((IsRHom.xl X i).sub (IsRHom.xl X j)).comp h.isRHom).congr_deg (by norm_num) (by norm_num))

/-- The involution commutes with the differential. -/
theorem untwist_d (h : IsDescent i j X D) (m : X.carrier) :
    untwist i j D (X.d m) = X.d (untwist i j D m) := by
  simp only [untwist_apply, h.d, map_sub, X.d_xl_apply]

/-- The involution exchanges the first variable for the second. -/
theorem untwist_xl_left (h : IsDescent i j X D) (hij : i ≠ j) (m : X.carrier) :
    untwist i j D (X.xl i m) = X.xl j (untwist i j D m) := by
  simp only [untwist_apply, h.xl_left hij, map_sub, map_add, X.xl_comm_apply j i]
  abel

/-- The involution exchanges the second variable for the first. -/
theorem untwist_xl_right (h : IsDescent i j X D) (hij : i ≠ j) (m : X.carrier) :
    untwist i j D (X.xl j m) = X.xl i (untwist i j D m) := by
  simp only [untwist_apply, h.xl_right hij, map_sub, X.xl_comm_apply j i]
  abel

/-- The involution commutes with the other variables. -/
theorem untwist_xl_of_ne (h : IsDescent i j X D) {p : Fin n} (hi : p ≠ i) (hj : p ≠ j)
    (m : X.carrier) : untwist i j D (X.xl p m) = X.xl p (untwist i j D m) := by
  simp only [untwist_apply, h.xl_of_ne hi hj, map_sub, X.xl_comm_apply i p, X.xl_comm_apply j p]

/-- The involution is an involution. -/
theorem untwist_untwist (h : IsDescent i j X D) (hij : i ≠ j) (m : X.carrier) :
    untwist i j D (untwist i j D m) = m := by
  simp only [untwist_apply, map_sub, h.xl_left hij, h.xl_right hij, h.sq, map_zero]
  abel_nf

/-- The projection of `Fp i j X` onto the twisted copy of `X` in the kernel of the
multiplication, with the twist removed. -/
def fpProj (i j : Fin n) (D : X.carrier →ₗ[k] X.carrier) :
    (Fp i j X).carrier →ₗ[k] (shift 1 0 X).carrier :=
  shiftIn 1 0 X ∘ₗ untwist i j D ∘ₗ (Fp.p1 i j - D ∘ₗ (Fp.p0 i j + X.xl i ∘ₗ Fp.p1 i j))

/-- The value of the projection. -/
theorem shiftOut_fpProj (u : (Fp i j X).carrier) :
    shiftOut 1 0 X (fpProj i j D u) =
      untwist i j D (Fp.p1 i j u - D (Fp.p0 i j u + X.xl i (Fp.p1 i j u))) := rfl

/-- The projection is a bimodule map of bidegree `(0, 0)`. -/
theorem fpProj_isBimodHom (h : IsDescent i j X D) (hij : i ≠ j) :
    IsBimodHom (Fp i j X) (shift 1 0 X) 0 0 (fpProj i j D) := by
  have h1 : IsRHom (Fp i j X) X 1 0 (Fp.p0 i j + X.xl i ∘ₗ Fp.p1 i j) :=
    (Fp.p0_isRHom i j).add
      (((IsRHom.xl X i).comp (Fp.p1_isRHom i j)).congr_deg (by norm_num) (by norm_num))
  have h2 : IsRHom (Fp i j X) (shift 1 0 X) 0 0 (fpProj i j D) :=
    ((shiftIn_isRHom 1 0 X).comp (h.untwist_isRHom.comp
      ((Fp.p1_isRHom i j).sub ((h.isRHom.comp h1).congr_deg (by norm_num) (by norm_num))))
      ).congr_deg (by norm_num) (by norm_num)
  refine h2.isBimodHom fun p u => ?_
  change shiftOut 1 0 X (fpProj i j D ((Fp i j X).xl p u)) =
    X.xl p (shiftOut 1 0 X (fpProj i j D u))
  simp only [shiftOut_fpProj]
  by_cases hi : p = i
  · subst hi
    rw [← h.untwist_xl_right hij]
    congr 1
    simp only [Fp.p0_xl_left hij, Fp.p1_xl_left hij, map_add, map_sub, map_neg, h.xl_left hij,
      h.xl_right hij, X.xl_comm_apply j p]
    abel
  · by_cases hj : p = j
    · subst hj
      rw [← h.untwist_xl_left hij]
      congr 1
      simp only [Fp.p0_xl_right hij, Fp.p1_xl_right hij, map_add, map_sub, map_neg,
        h.xl_left hij, h.xl_right hij, X.xl_comm_apply p i]
      abel
    · rw [← h.untwist_xl_of_ne hi hj]
      congr 1
      simp only [Fp.p0_xl_of_ne hi hj, Fp.p1_xl_of_ne hi hj, map_add, map_sub,
        h.xl_of_ne hi hj, h.xl_left hij, X.xl_comm_apply i p]

/-- The inclusion of the twisted copy of `X` into `Fp i j X`, with the twist removed. -/
def fpIncl (i j : Fin n) (D : X.carrier →ₗ[k] X.carrier) :
    (shift 1 0 X).carrier →ₗ[k] (Fp i j X).carrier :=
  Fp.lift i j (-(X.xl i ∘ₗ untwist i j D ∘ₗ shiftOut 1 0 X))
    (untwist i j D ∘ₗ shiftOut 1 0 X) 0

/-- The first component of the inclusion. -/
theorem p0_fpIncl (z : (shift 1 0 X).carrier) :
    Fp.p0 i j (fpIncl i j D z) = -X.xl i (untwist i j D (shiftOut 1 0 X z)) := rfl

/-- The second component of the inclusion. -/
theorem p1_fpIncl (z : (shift 1 0 X).carrier) :
    Fp.p1 i j (fpIncl i j D z) = untwist i j D (shiftOut 1 0 X z) := rfl

/-- The third component of the inclusion. -/
theorem p2_fpIncl (z : (shift 1 0 X).carrier) : Fp.p2 i j (fpIncl i j D z) = 0 := rfl

/-- The inclusion is a bimodule map of bidegree `(0, 0)`. -/
theorem fpIncl_isBimodHom (h : IsDescent i j X D) (hij : i ≠ j) :
    IsBimodHom (shift 1 0 X) (Fp i j X) 0 0 (fpIncl i j D) := by
  have h1 := h.untwist_isRHom.comp (shiftOut_isRHom 1 0 X)
  refine (Fp.lift_isRHom i j (((IsRHom.xl X i).comp h1).congr_deg (by norm_num) (by norm_num)).neg
    (h1.congr_deg (by norm_num) (by norm_num)) (IsRHom.zero _ _ _ _)).isBimodHom fun p z => ?_
  change fpIncl i j D ((shift 1 0 X).xl p z) = (Fp i j X).xl p (fpIncl i j D z)
  refine Fp.ext ?_ ?_ ?_
  · by_cases hi : p = i
    · subst hi
      simp only [Fp.p0_xl_left hij, p0_fpIncl, p1_fpIncl, shiftOut_xl, h.untwist_xl_left hij]
    · by_cases hj : p = j
      · subst hj
        simp only [Fp.p0_xl_right hij, p0_fpIncl, p1_fpIncl, shiftOut_xl, h.untwist_xl_right hij,
          map_neg, X.xl_comm_apply p i]
        abel
      · simp only [Fp.p0_xl_of_ne hi hj, p0_fpIncl, shiftOut_xl, h.untwist_xl_of_ne hi hj,
          map_neg, X.xl_comm_apply i p]
  · by_cases hi : p = i
    · subst hi
      simp only [Fp.p1_xl_left hij, p0_fpIncl, p1_fpIncl, shiftOut_xl, h.untwist_xl_left hij]
      abel
    · by_cases hj : p = j
      · subst hj
        simp only [Fp.p1_xl_right hij, p0_fpIncl, p1_fpIncl, shiftOut_xl,
          h.untwist_xl_right hij, neg_neg]
      · simp only [Fp.p1_xl_of_ne hi hj, p1_fpIncl, shiftOut_xl, h.untwist_xl_of_ne hi hj]
  · rw [Fp.p2_xl, p2_fpIncl, p2_fpIncl, map_zero]

/-- The homotopy of `Fp i j X`: minus the bimodule section of the multiplication. -/
def fpHtpy (i j : Fin n) (D : X.carrier →ₗ[k] X.carrier) :
    (Fp i j X).carrier →ₗ[k] (Fp i j X).carrier :=
  Fp.lift i j (-((LinearMap.id - X.xl i ∘ₗ D) ∘ₗ Fp.p2 i j)) (-(D ∘ₗ Fp.p2 i j)) 0

/-- The first component of the homotopy. -/
theorem p0_fpHtpy (u : (Fp i j X).carrier) :
    Fp.p0 i j (fpHtpy i j D u) = -(Fp.p2 i j u - X.xl i (D (Fp.p2 i j u))) := rfl

/-- The second component of the homotopy. -/
theorem p1_fpHtpy (u : (Fp i j X).carrier) :
    Fp.p1 i j (fpHtpy i j D u) = -D (Fp.p2 i j u) := rfl

/-- The third component of the homotopy. -/
theorem p2_fpHtpy (u : (Fp i j X).carrier) : Fp.p2 i j (fpHtpy i j D u) = 0 := rfl

/-- The homotopy is a bimodule map of bidegree `(0, -1)`. -/
theorem fpHtpy_isBimodHom (h : IsDescent i j X D) (hij : i ≠ j) :
    IsBimodHom (Fp i j X) (Fp i j X) 0 (-1) (fpHtpy i j D) := by
  have h1 : IsRHom X X 0 0 (LinearMap.id - X.xl i ∘ₗ D) :=
    (IsRHom.id X).sub (((IsRHom.xl X i).comp h.isRHom).congr_deg (by norm_num) (by norm_num))
  refine (Fp.lift_isRHom i j
    ((h1.comp (Fp.p2_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg
    ((h.isRHom.comp (Fp.p2_isRHom i j)).congr_deg (by norm_num) (by norm_num)).neg
    (IsRHom.zero _ _ _ _)).isBimodHom fun p u => ?_
  change fpHtpy i j D ((Fp i j X).xl p u) = (Fp i j X).xl p (fpHtpy i j D u)
  refine Fp.ext ?_ ?_ ?_
  · by_cases hi : p = i
    · subst hi
      simp only [Fp.p0_xl_left hij, p0_fpHtpy, p1_fpHtpy, Fp.p2_xl, h.xl_left hij, map_add,
        map_neg]
      abel
    · by_cases hj : p = j
      · subst hj
        simp only [Fp.p0_xl_right hij, p0_fpHtpy, p1_fpHtpy, Fp.p2_xl, h.xl_right hij, map_sub,
          map_neg, X.xl_comm_apply p i]
        abel
      · simp only [Fp.p0_xl_of_ne hi hj, p0_fpHtpy, Fp.p2_xl, h.xl_of_ne hi hj, map_sub,
          map_neg, X.xl_comm_apply i p]
  · by_cases hi : p = i
    · subst hi
      simp only [Fp.p1_xl_left hij, p0_fpHtpy, p1_fpHtpy, Fp.p2_xl, h.xl_left hij, map_neg]
      abel
    · by_cases hj : p = j
      · subst hj
        simp only [Fp.p1_xl_right hij, p0_fpHtpy, p1_fpHtpy, Fp.p2_xl, h.xl_right hij]
        abel
      · simp only [Fp.p1_xl_of_ne hi hj, p1_fpHtpy, Fp.p2_xl, h.xl_of_ne hi hj, map_neg]
  · rw [Fp.p2_xl, p2_fpHtpy, p2_fpHtpy, map_zero]

/-- Two elements of a shift of a complex with the same image in the complex are equal. -/
theorem shift_ext {a b : ℤ} {z w : (shift a b X).carrier}
    (h : shiftOut a b X z = shiftOut a b X w) : z = w := h

/-- The differential of a shift of the internal degree alone is that of the complex. -/
theorem shiftOut_d_zero (a : ℤ) (z : (shift a 0 X).carrier) :
    shiftOut a 0 X ((shift a 0 X).d z) = X.d (shiftOut a 0 X z) := by
  change ((((0 : ℤ).negOnePow : ℤ) : k) • X.d (shiftOut a 0 X z) : X.carrier) = _
  simp

/-- For a complex with a descent, the model of the positive crossing is a shift of the internal
degree by `1`. -/
theorem htpyEquiv_Fp (h : IsDescent i j X D) (hij : i ≠ j) :
    HtpyEquiv (Fp i j X) (shift 1 0 X) := by
  refine ⟨{
    f := fpProj i j D
    g := fpIncl i j D
    h := fpHtpy i j D
    h' := 0
    hf := h.fpProj_isBimodHom hij
    hg := h.fpIncl_isBimodHom hij
    hh := h.fpHtpy_isBimodHom hij
    hh' := IsBimodHom.zero _ _ 0 (-1)
    f_d := fun u => ?_
    g_d := fun z => ?_
    gf := fun u => ?_
    fg := fun z => ?_ }⟩
  · refine shift_ext ?_
    simp only [shiftOut_d_zero, shiftOut_fpProj, Fp.p0_d, Fp.p1_d, ← X.d_xl_apply, ← map_add,
      h.d, ← map_sub, h.untwist_d]
  · refine Fp.ext ?_ ?_ ?_
    · simp only [Fp.p0_d, p0_fpIncl, shiftOut_d_zero, h.untwist_d, map_neg, X.d_xl_apply]
    · simp only [Fp.p1_d, p1_fpIncl, shiftOut_d_zero, h.untwist_d]
    · simp only [Fp.p2_d, p0_fpIncl, p1_fpIncl, p2_fpIncl, map_zero, sub_zero, neg_add_cancel]
  · refine Fp.ext ?_ ?_ ?_
    · simp only [map_sub, map_add, Fp.p0_d, p0_fpIncl, p0_fpHtpy, Fp.p2_d, shiftOut_fpProj,
        h.untwist_untwist hij, map_neg, h.d, X.d_xl_apply]
      abel
    · simp only [map_sub, map_add, Fp.p1_d, p1_fpIncl, p1_fpHtpy, Fp.p2_d, shiftOut_fpProj,
        h.untwist_untwist hij, map_neg, h.d]
      abel
    · simp only [map_sub, map_add, Fp.p2_d, p2_fpIncl, p2_fpHtpy, p0_fpHtpy, p1_fpHtpy, map_zero,
        map_neg]
      abel
  · refine shift_ext ?_
    rw [map_sub, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, map_zero]
    simp only [shiftOut_fpProj, p0_fpIncl, p1_fpIncl, map_zero, neg_add_cancel,
      sub_zero, h.untwist_untwist hij, sub_self]

/-- The projection of `Fm i j X` onto the twisted copy of `X` that is the cokernel of the
first map, with the twist removed. -/
def fmProj (i j : Fin n) (D : X.carrier →ₗ[k] X.carrier) :
    (Fm i j X).carrier →ₗ[k] (shift (-1) 0 X).carrier :=
  shiftIn (-1) 0 X ∘ₗ untwist i j D ∘ₗ (Fm.p1 i j + X.xl j ∘ₗ Fm.p2 i j)

/-- The value of the projection. -/
theorem shiftOut_fmProj (u : (Fm i j X).carrier) :
    shiftOut (-1) 0 X (fmProj i j D u) =
      untwist i j D (Fm.p1 i j u + X.xl j (Fm.p2 i j u)) := rfl

/-- The projection is a bimodule map of bidegree `(0, 0)`. -/
theorem fmProj_isBimodHom (h : IsDescent i j X D) (hij : i ≠ j) :
    IsBimodHom (Fm i j X) (shift (-1) 0 X) 0 0 (fmProj i j D) := by
  have h1 : IsRHom (Fm i j X) X 1 0 (Fm.p1 i j + X.xl j ∘ₗ Fm.p2 i j) :=
    (Fm.p1_isRHom i j).add
      (((IsRHom.xl X j).comp (Fm.p2_isRHom i j)).congr_deg (by norm_num) (by norm_num))
  have h2 : IsRHom (Fm i j X) (shift (-1) 0 X) 0 0 (fmProj i j D) :=
    ((shiftIn_isRHom (-1) 0 X).comp (h.untwist_isRHom.comp h1)).congr_deg (by norm_num)
      (by norm_num)
  refine h2.isBimodHom fun p u => ?_
  change shiftOut (-1) 0 X (fmProj i j D ((Fm i j X).xl p u)) =
    X.xl p (shiftOut (-1) 0 X (fmProj i j D u))
  simp only [shiftOut_fmProj]
  by_cases hi : p = i
  · subst hi
    rw [← h.untwist_xl_right hij]
    congr 1
    simp only [Fm.p1_xl_left hij, Fm.p2_xl_left hij, map_add, X.xl_comm_apply j p]
    abel
  · by_cases hj : p = j
    · subst hj
      rw [← h.untwist_xl_left hij]
      congr 1
      simp only [Fm.p1_xl_right hij, Fm.p2_xl_right hij, map_add, map_neg]
      abel
    · rw [← h.untwist_xl_of_ne hi hj]
      congr 1
      simp only [Fm.p1_xl_of_ne hi hj, Fm.p2_xl_of_ne hi hj, map_add, X.xl_comm_apply j p]

/-- The inclusion of the twisted copy of `X` into `Fm i j X`, with the twist removed. -/
def fmIncl (i j : Fin n) (D : X.carrier →ₗ[k] X.carrier) :
    (shift (-1) 0 X).carrier →ₗ[k] (Fm i j X).carrier :=
  Fm.lift i j 0 ((LinearMap.id + X.xl j ∘ₗ D) ∘ₗ untwist i j D ∘ₗ shiftOut (-1) 0 X)
    (-(D ∘ₗ untwist i j D ∘ₗ shiftOut (-1) 0 X))

/-- The first component of the inclusion. -/
theorem p0_fmIncl (z : (shift (-1) 0 X).carrier) : Fm.p0 i j (fmIncl i j D z) = 0 := rfl

/-- The second component of the inclusion. -/
theorem p1_fmIncl (z : (shift (-1) 0 X).carrier) :
    Fm.p1 i j (fmIncl i j D z) = untwist i j D (shiftOut (-1) 0 X z) +
      X.xl j (D (untwist i j D (shiftOut (-1) 0 X z))) := rfl

/-- The third component of the inclusion. -/
theorem p2_fmIncl (z : (shift (-1) 0 X).carrier) :
    Fm.p2 i j (fmIncl i j D z) = -D (untwist i j D (shiftOut (-1) 0 X z)) := rfl

/-- The inclusion is a bimodule map of bidegree `(0, 0)`. -/
theorem fmIncl_isBimodHom (h : IsDescent i j X D) (hij : i ≠ j) :
    IsBimodHom (shift (-1) 0 X) (Fm i j X) 0 0 (fmIncl i j D) := by
  have h1 := h.untwist_isRHom.comp (shiftOut_isRHom (-1) 0 X)
  have h2 : IsRHom X X 0 0 (LinearMap.id + X.xl j ∘ₗ D) :=
    (IsRHom.id X).add (((IsRHom.xl X j).comp h.isRHom).congr_deg (by norm_num) (by norm_num))
  refine (Fm.lift_isRHom i j (IsRHom.zero _ _ _ _)
    ((h2.comp h1).congr_deg (by norm_num) (by norm_num))
    ((h.isRHom.comp h1).congr_deg (by norm_num) (by norm_num)).neg).isBimodHom fun p z => ?_
  change fmIncl i j D ((shift (-1) 0 X).xl p z) = (Fm i j X).xl p (fmIncl i j D z)
  refine Fm.ext ?_ ?_ ?_
  · rw [Fm.p0_xl, p0_fmIncl, p0_fmIncl, map_zero]
  · by_cases hi : p = i
    · subst hi
      simp only [Fm.p1_xl_left hij, p1_fmIncl, p2_fmIncl, shiftOut_xl, h.untwist_xl_left hij,
        h.xl_right hij, map_sub, map_neg, X.xl_comm_apply j p]
      abel
    · by_cases hj : p = j
      · subst hj
        simp only [Fm.p1_xl_right hij, p1_fmIncl, p2_fmIncl, shiftOut_xl,
          h.untwist_xl_right hij, h.xl_left hij, map_add, map_neg]
        abel
      · simp only [Fm.p1_xl_of_ne hi hj, p1_fmIncl, shiftOut_xl, h.untwist_xl_of_ne hi hj,
          h.xl_of_ne hi hj, map_add, X.xl_comm_apply j p]
  · by_cases hi : p = i
    · subst hi
      simp only [Fm.p2_xl_left hij, p1_fmIncl, p2_fmIncl, shiftOut_xl, h.untwist_xl_left hij,
        h.xl_right hij, map_neg]
      abel
    · by_cases hj : p = j
      · subst hj
        simp only [Fm.p2_xl_right hij, p1_fmIncl, p2_fmIncl, shiftOut_xl,
          h.untwist_xl_right hij, h.xl_left hij]
        abel
      · simp only [Fm.p2_xl_of_ne hi hj, p2_fmIncl, shiftOut_xl, h.untwist_xl_of_ne hi hj,
          h.xl_of_ne hi hj, map_neg]

/-- The homotopy of `Fm i j X`: minus the bimodule retraction of the first map. -/
def fmHtpy (i j : Fin n) (D : X.carrier →ₗ[k] X.carrier) :
    (Fm i j X).carrier →ₗ[k] (Fm i j X).carrier :=
  Fm.lift i j (-(D ∘ₗ Fm.p1 i j + X.xl i ∘ₗ D ∘ₗ Fm.p2 i j)) 0 0

/-- The first component of the homotopy. -/
theorem p0_fmHtpy (u : (Fm i j X).carrier) :
    Fm.p0 i j (fmHtpy i j D u) = -(D (Fm.p1 i j u) + X.xl i (D (Fm.p2 i j u))) := rfl

/-- The second component of the homotopy. -/
theorem p1_fmHtpy (u : (Fm i j X).carrier) : Fm.p1 i j (fmHtpy i j D u) = 0 := rfl

/-- The third component of the homotopy. -/
theorem p2_fmHtpy (u : (Fm i j X).carrier) : Fm.p2 i j (fmHtpy i j D u) = 0 := rfl

/-- The homotopy is a bimodule map of bidegree `(0, -1)`. -/
theorem fmHtpy_isBimodHom (h : IsDescent i j X D) (hij : i ≠ j) :
    IsBimodHom (Fm i j X) (Fm i j X) 0 (-1) (fmHtpy i j D) := by
  have h1 : IsRHom (Fm i j X) X (-1) 0 (D ∘ₗ Fm.p1 i j + X.xl i ∘ₗ D ∘ₗ Fm.p2 i j) :=
    ((h.isRHom.comp (Fm.p1_isRHom i j)).congr_deg (by norm_num) (by norm_num)).add
      (((IsRHom.xl X i).comp (h.isRHom.comp (Fm.p2_isRHom i j))).congr_deg (by norm_num)
        (by norm_num))
  refine (Fm.lift_isRHom i j (h1.congr_deg (by norm_num) (by norm_num)).neg
    (IsRHom.zero _ _ _ _) (IsRHom.zero _ _ _ _)).isBimodHom fun p u => ?_
  change fmHtpy i j D ((Fm i j X).xl p u) = (Fm i j X).xl p (fmHtpy i j D u)
  refine Fm.ext ?_ ?_ ?_
  · by_cases hi : p = i
    · subst hi
      simp only [Fm.p0_xl, p0_fmHtpy, Fm.p1_xl_left hij, Fm.p2_xl_left hij, map_add, map_neg,
        h.xl_left hij, h.xl_right hij, map_sub, X.xl_comm_apply j p]
      abel
    · by_cases hj : p = j
      · subst hj
        simp only [Fm.p0_xl, p0_fmHtpy, Fm.p1_xl_right hij, Fm.p2_xl_right hij, map_add, map_neg,
          h.xl_left hij, h.xl_right hij, map_sub, X.xl_comm_apply p i]
        abel
      · simp only [Fm.p0_xl, p0_fmHtpy, Fm.p1_xl_of_ne hi hj, Fm.p2_xl_of_ne hi hj, map_add,
          map_neg, h.xl_of_ne hi hj, X.xl_comm_apply i p]
  · simp only [Fm.p1_xl, p1_fmHtpy, p2_fmHtpy, map_zero, neg_zero, sub_zero, smul_zero, add_zero]
  · simp only [Fm.p2_xl, p1_fmHtpy, p2_fmHtpy, map_zero, smul_zero, add_zero]

/-- For a complex with a descent, the model of the negative crossing is a shift of the internal
degree by `-1`. -/
theorem htpyEquiv_Fm (h : IsDescent i j X D) (hij : i ≠ j) :
    HtpyEquiv (Fm i j X) (shift (-1) 0 X) := by
  refine ⟨{
    f := fmProj i j D
    g := fmIncl i j D
    h := fmHtpy i j D
    h' := 0
    hf := h.fmProj_isBimodHom hij
    hg := h.fmIncl_isBimodHom hij
    hh := h.fmHtpy_isBimodHom hij
    hh' := IsBimodHom.zero _ _ 0 (-1)
    f_d := fun u => ?_
    g_d := fun z => ?_
    gf := fun u => ?_
    fg := fun z => ?_ }⟩
  · refine shift_ext ?_
    simp only [shiftOut_d_zero, shiftOut_fmProj, ← h.untwist_d, Fm.p1_d, Fm.p2_d, map_add,
      map_neg, X.d_xl_apply]
    abel
  · refine Fm.ext ?_ ?_ ?_
    · simp only [Fm.p0_d, p0_fmIncl, map_zero, neg_zero]
    · simp only [Fm.p1_d, p0_fmIncl, p1_fmIncl, shiftOut_d_zero, h.untwist_d, h.d, map_add,
        map_zero, neg_zero, zero_add, X.d_xl_apply]
    · simp only [Fm.p2_d, p0_fmIncl, p2_fmIncl, shiftOut_d_zero, h.untwist_d, h.d, map_neg,
        zero_add]
  · refine Fm.ext ?_ ?_ ?_
    · simp only [map_sub, map_add, Fm.p0_d, p0_fmIncl, p0_fmHtpy, Fm.p1_d, Fm.p2_d, map_neg,
        h.d, h.xl_right hij, X.d_xl_apply]
      abel
    · simp only [map_sub, map_add, Fm.p1_d, p1_fmIncl, p1_fmHtpy, p0_fmHtpy, shiftOut_fmProj,
        h.untwist_untwist hij, map_neg, map_zero, h.xl_right hij]
      abel
    · simp only [map_sub, map_add, Fm.p2_d, p2_fmIncl, p2_fmHtpy, p0_fmHtpy, shiftOut_fmProj,
        h.untwist_untwist hij, map_zero, h.xl_right hij]
      abel
  · refine shift_ext ?_
    rw [map_sub, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, map_zero]
    simp only [shiftOut_fmProj, p1_fmIncl, p2_fmIncl, map_neg, ← sub_eq_add_neg,
      add_sub_cancel_right, h.untwist_untwist hij, sub_self]

end IsDescent

namespace IsDescent

variable {X : BimoduleComplex k n} {D : X.carrier →ₗ[k] X.carrier} {i : Fin (n - 1)}

/-- A positive crossing acts on a complex with a descent as the shift of the internal degree by
`1`. -/
theorem htpyEquiv_positiveEH_tensor (h : IsDescent (lo n i) (hi n i) X D) :
    HtpyEquiv ((positiveEH k n i).tensor X) (X.shift 1 0) :=
  (positiveEH_tensor k n i X).trans (h.htpyEquiv_Fp (lo_ne_hi n i))

/-- A negative crossing acts on a complex with a descent as the shift of the internal degree by
`-1`. -/
theorem htpyEquiv_negativeEH_tensor (h : IsDescent (lo n i) (hi n i) X D) :
    HtpyEquiv ((negativeEH k n i).tensor X) (X.shift (-1) 0) :=
  (negativeEH_tensor k n i X).trans (h.htpyEquiv_Fm (lo_ne_hi n i))

end IsDescent

end BimoduleComplex

end Soergel
